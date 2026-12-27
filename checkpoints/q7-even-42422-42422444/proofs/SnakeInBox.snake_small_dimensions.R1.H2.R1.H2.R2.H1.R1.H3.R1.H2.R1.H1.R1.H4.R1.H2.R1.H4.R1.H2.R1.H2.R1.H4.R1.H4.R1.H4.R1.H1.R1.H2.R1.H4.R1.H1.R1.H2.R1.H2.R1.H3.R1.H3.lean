import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s40409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 1053954470104891403) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762288046086) (lf 15033204832) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15101321425) (lf 1103486373450989606) (lf 15101321425) (lf 15101321425))) (node (node (lf 10268844169) (lf 3424613) (lf 10268844169) (lf 10268844169)) (node (lf 102816082665643) (lf 8633778871607937433624) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 837768493448773684) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411765419) (lf 8190984947447971807240) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456905) (lf 954846689523597323) (lf 11879456905) (lf 11879456905)) (node (lf 1369155862660481040) (lf 94568469331996) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134419) (lf 8634031091878768312378) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7969903248337021779988) (lf 974947) (lf 974947))) (node (node (lf 118209782210711) (lf 1138788) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584825526706189451290) (lf 8855446047466539712540) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441764505) (lf 1103464381204840456) (lf 119311441764505) (lf 119311441764505)) (lf 210014640521278))) (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 15100747921) (lf 1080980466318344203) (lf 15100747921) (lf 15100747921)) (node (lf 14027382921) (lf 810742497637990444) (lf 14027382921) (lf 14027382921)) (node (lf 59930162520133) (lf 1103512761998884906) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 6862963498122637312024) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 8265105214304626065460) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 6494019600652427411464) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 774704907143184412) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 9150548943038434689100) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 7231889373497756303386) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 954857684640038923) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 128654404042796) (lf 4228341815) (lf 4228341815)) (node (lf 14832722075) (lf 1103463281961631756) (lf 14832722075) (lf 14832722075)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 1053965465221333003) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476048404616) (lf 7822338316140471222316) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040878279) (lf 1103512763743715396) (lf 16040878279) (lf 16040878279))) (node (node (lf 647185) (lf 3473785) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 7822239225953552613400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 837769592960401462) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666798638) (lf 7231790286609372577804) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 86321931657349) (lf 85770967482396) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 7822239228152575868956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1008922871475208276) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575)) (node (node (lf 12550643867) (lf 819754097556504628) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 1103475377126588436) (lf 6241755165) (lf 6241755165)) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 98967590576260) (lf 1080992562758418538) (lf 98967590576260) (lf 98967590576260)) (node (lf 1679437) (lf 1080958476085919788) (lf 1679437) (lf 1679437)) (node (lf 197920146923620) (lf 999913474338046032) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8634031073187070640152) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 963870382527004726) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 8560262104693537964044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 12214919222) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 8265060165114212745244) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 1117010363385938006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410180968664)) (node (node (lf 86322065875085) (lf 954863185621057590) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 123158993305676) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321431) (lf 1103503964563554326) (lf 15101321431) (lf 15101321431)) (lf 3227941)))) (node (node (node (node (lf 286727) (lf 3309873) (lf 286727) (lf 286727)) (node (lf 14966841503) (lf 1117004867103031372) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 15704342628) (lf 1630403) (lf 1630403)) (node (lf 7181475939) (lf 1103496269055787046) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3228009) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 100065759117336) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 7822338320538517733428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 7010429355525432049672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 1008889885857349643) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 112160655638556) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076883) (lf 1008908577824047162) (lf 51133264076883) (lf 51133264076883)) (node (lf 811059) (lf 8781623037976501747732) (lf 811059) (lf 811059))) (node (node (lf 7896026205551489900678) (lf 16107266160) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466155454634) (lf 1116978477548732444) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711885015) (lf 1103475376321282056) (lf 16711885015) (lf 16711885015)) (lf 2105593))) (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 7527091331768779194412) (lf 14564335813) (lf 14564335813)) (node (lf 59930162274341) (lf 1103492971191943216) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 8264916047727113371672) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1008905279289163828) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 8191246156226359771144) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509587) (lf 819740903148535836) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 6715425576528734748700) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8191246171619522560036) (lf 958565) (lf 958565))) (node (node (lf 10268876937) (lf 1008900880973791243) (lf 10268876937) (lf 10268876937)) (node (lf 11732412989545260630046) (lf 102266661453876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14161633435) (lf 1103475376589717516) (lf 14161633435) (lf 14161633435)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 128651921014884) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8855355984270085161004) (lf 1663051) (lf 1663051)) (node (lf 16577847463) (lf 1103500669249847366) (lf 16577847463) (lf 16577847463))) (node (node (lf 81605370723245044590002182) (lf 3375485) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 9150404799263056248856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540220432) (lf 7822338321638029361206) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194319) (lf 7969660049559096819724) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235077) (lf 1080949681536499740) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691405335) (lf 8633895967397272535068) (lf 3691405335) (lf 3691405335)) (node (lf 122610110881943) (lf 1053958868151599188) (lf 122610110881943) (lf 122610110881943)) (lf 2023639)) (node (node (lf 6862900449933387776138) (lf 954862086377865268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570617411) (lf 131953610063926) (lf 5570617411) (lf 5570617411)) (node (lf 1810589) (lf 1103490770289606676) (lf 1810589) (lf 1810589)) (lf 3293463))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 1324087979878400006) (lf 1117024658043895920) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 51132727140421) (lf 9150666019036560490540) (lf 51132727140421) (lf 51132727140421)) (node (lf 2040041) (lf 1103503968992739416) (lf 2040041) (lf 2040041))) (node (node (lf 1187857) (lf 123154362793995) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 963853889852588056) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 8855446061760190873654) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 7969669061156398088212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 13691314252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 9150503880653881835548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106603545) (lf 1053965465221365856) (lf 48934106603545) (lf 48934106603545)) (lf 761917)) (node (node (lf 1302559) (lf 1008906381418037302) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 136353133035596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14967038159) (lf 1103478676735262756) (lf 14967038159) (lf 14967038159)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 1843359) (lf 1008922871206674443) (lf 1843359) (lf 1843359)) (node (lf 14430036163) (lf 136355146301546) (lf 14430036163) (lf 14430036163)) (node (lf 7181459491) (lf 1103512761730449446) (lf 7181459491) (lf 7181459491))) (node (node (lf 1400971) (lf 3391851) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 117657945423896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 8855355988668131672116) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 7674521149379438624776) (lf 7584194667) (lf 7584194667))) (node (node (lf 10134659219) (lf 1053925885017407512) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 10469802012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132995510293) (lf 1116994970223149114) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 7969759134248457289750) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 16644137080) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 98967589650476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 1103490769484300296) (lf 16711885013) (lf 16711885013)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 1080981567642140758) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 8633895976193365557292) (lf 14564237449) (lf 14564237449)) (node (lf 107598678076771388835266596) (lf 1103509463866605616) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238057828838834188) (lf 6862999526919656341528) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 1053941275965554740) (lf 14966972619) (lf 14966972619)) (node (lf 1080994218401956012) (lf 8560262102494514708488) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801155093) (lf 918820095219302428) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074917) (lf 7896017197248293535772) (lf 4094074917) (lf 4094074917)) (node (lf 9003002017000365523092) (lf 8855491109851092566092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 8191210143922015158310) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 1053936877918584843) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 120960373571738) (lf 1103492968776024076) (lf 120960373571738) (lf 120960373571738)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 131950455947364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509478091) (lf 8634031084182186917932) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108016365787955366) (lf 1103512763877933126) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 9150422813661565763608) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 8855355989767643299894) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317913600174) (lf 6272568601973985820684) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136348821) (lf 1116978478823964700) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7822257242551085383708) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 9150639019429028773972) (lf 118211661586583) (lf 118211661586583)) (lf 8121147497)) (node (node (lf 33537050976269) (lf 1008905281906409524) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 117660227125306) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 1103509461987557396) (lf 14832804045) (lf 14832804045)) (lf 3293467))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 6346382606463792283672) (lf 12282355879) (lf 12282355879)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475786) (lf 1071978764957499486) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288473609) (lf 10201653272) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1008889886126374936) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 1116992771199893558) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 6272631656766815633428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 14228217940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623129) (lf 8634031075386093895708) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769429) (lf 9150639026026098540640) (lf 66526963769429) (lf 66526963769429)) (lf 2105565)) (node (node (lf 4228112407) (lf 1080963975187660854) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 128657088397396) (lf 14295867589) (lf 14295867589)) (node (lf 53332690051161) (lf 1103492970386636836) (lf 53332690051161) (lf 53332690051161)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 1286289) (lf 116557561495636) (lf 1286289) (lf 1286289)) (node (lf 15637995717) (lf 7527082324569524437036) (lf 15637995717) (lf 15637995717)) (node (lf 15772442819) (lf 1103492970789290026) (lf 15772442819) (lf 15772442819))) (node (node (lf 42333143932933) (lf 3539307) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 954862083760619572) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 6272631650169745866760) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 1116976279800709144) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 6641602571436743295004) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 954875277900152908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 8191327228716233981974) (lf 2023635) (lf 2023635))) (node (node (lf 1677893641) (lf 837764092583575563) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 116559775957036) (lf 4094074925) (lf 4094074925)) (node (lf 15101272217) (lf 1103503963624030216) (lf 15101272217) (lf 15101272217)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 1117010364661170262) (lf 11476983971) (lf 11476983971)) (node (lf 15638077577) (lf 7822257251347178405932) (lf 15638077577) (lf 15638077577)) (node (lf 16040927431) (lf 1103490773510832196) (lf 16040927431) (lf 16040927431))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 810731502521712664) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 9150639001836842729524) (lf 16040845519) (lf 16040845519)) (node (lf 7584211023) (lf 6124985642184786214924) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235091) (lf 963856091224653852) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 8855247889082935050268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 963886875201421396) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 1116987274648551468) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 136351522422836) (lf 1564849) (lf 1564849)) (node (lf 6510321741) (lf 1103509461450686476) (lf 6510321741) (lf 6510321741)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 98967590576290) (lf 136347495727115) (lf 98967590576290) (lf 98967590576290)) (node (lf 13893198019) (lf 9150548925446248644652) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365385072806) (lf 999910175803162698) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 1695883) (lf 3383707) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 9150503878454858579992) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 954863183272247350) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 7674584201973245181964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309074) (lf 12080021511) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 8633913981795782049820) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445854497302812360920)) (node (node (lf 85837127663780156267462668) (lf 1080962875676033076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 131953878499386) (lf 14161633475) (lf 14161633475)) (node (lf 6510338135) (lf 1103486372377247766) (lf 6510338135) (lf 6510338135)) (lf 3473693))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 7822122132363240767512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9150404814656219037748) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 6051162634893771505672) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187981) (lf 810731505138958360) (lf 1187981) (lf 1187981)) (node (lf 1369121227842879504) (lf 1053925882802765848) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 8855355991966666555450) (lf 14295916739) (lf 14295916739)) (node (lf 8892402629997261095088) (lf 7305766418486741418004) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 15033171979) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8634040082585348653084) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498008) (lf 1117024657037197412) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 140753864851676)) (node (node (lf 1302679) (lf 963882479772155980) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 14362116182) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457348688) (lf 1103509463061299236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 1053954472319729740) (lf 14966579355) (lf 14966579355)) (node (lf 1468220762757849094) (lf 128657893703776) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15101272273) (lf 1103489671985922086) (lf 15101272273) (lf 15101272273))) (node (node (lf 684626317392527492) (lf 3457381) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361732267) (lf 9150287705672744402968) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 8633913994989921583156) (lf 130305886822541) (lf 130305886822541)) (node (lf 129207851638955) (lf 8781280757807751200776) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 954846693215076376) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 98966515908636) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 8855392020763685584954) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 8191291198819703324692) (lf 974931) (lf 974931))) (node (node (lf 6715326495144419672198) (lf 15704612970) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 9150593952646429409308) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 1103466580228128776) (lf 15101272279) (lf 15101272279)) (lf 210014103650366))) (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 1843353) (lf 1080980468130512980) (lf 1843353) (lf 1843353)) (node (lf 15638143175) (lf 8633886968994110799916) (lf 15638143175) (lf 15638143175)) (node (lf 59930430971973) (lf 1103486374122078256) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 7527046284777389129752) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 963869283015376948) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 7010528434717234380808) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 810733703893778460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 774704904525938716) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1008918473428697164) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019663920054450) (lf 7674611231267590848538) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84122774184073) (lf 954857688331354156) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 131952938975276) (lf 4228341791) (lf 4228341791)) (node (lf 14967005387) (lf 1103464381473275916) (lf 14967005387) (lf 14967005387)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874094915720) (lf 7896125292435443646508) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040878247) (lf 1103492972668338246) (lf 16040878247) (lf 16040878247))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 7896026202248525037592) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 8633913996089433210934) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194347) (lf 7305577262904345001996) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339658901) (lf 85768618082315) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152566636692) (lf 7896026204447548293148) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151126) (lf 8634085149367948017748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2040055)) (node (node (lf 10671579283) (lf 837768490630152203) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 123157516910646) (lf 4765294659) (lf 4765294659)) (node (lf 1843421) (lf 1103478675661520916) (lf 1843421) (lf 1843421)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1117021359509012586) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1116987273641754668) (lf 44535388921925) (lf 44535388921925)) (node (lf 197920146980969) (lf 1103509466014089296) (lf 197920146980969) (lf 197920146980969))) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8855392002071987912728) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 9150548930943806783542) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 6272568606372032331796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 30238650343447) (lf 12214951990) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 918820092602056732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8855491115348650704982) (lf 1777753) (lf 1777753)) (lf 958557)) (node (node (lf 10537312397) (lf 954863185889493046) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 13691027532) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321423) (lf 1103509462121775126) (lf 15101321423) (lf 15101321423)) (lf 3309861)))) (node (node (node (node (lf 155659) (lf 3326257) (lf 155659) (lf 155659)) (node (lf 1302685) (lf 963886877550231636) (lf 1302685) (lf 1302685)) (node (lf 14430101703) (lf 16107044964) (lf 14430101703) (lf 14430101703)) (node (lf 6778806339) (lf 1103500667102363686) (lf 6778806339) (lf 6778806339))) (node (node (lf 614411) (lf 3309929) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 8265060178308352278580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1062978719843958954) (lf 7674512142180183867400) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 1008889888743620632) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 116558702215196) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 8634085135074296856634) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 7969732112650693017622) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 8855491083462813499420) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564384921) (lf 1103478674856214536) (lf 14564384921) (lf 14564384921)) (lf 17248952545))) (node (node (node (lf 1204363) (lf 3211583) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 1008923973604081750) (lf 2617548835) (lf 2617548835)) (node (lf 15638077637) (lf 7822239236948668891180) (lf 15638077637) (lf 15638077637)) (node (lf 107598678076773038304280644) (lf 1103496269726875696) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350157) (lf 774702705502683160) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966989007) (lf 8634085131775761973300) (lf 14966989007) (lf 14966989007)) (node (lf 16175177933) (lf 8781541966586139164680) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122323) (lf 819740897712504843) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 6862999529118679597084) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1053954470105088076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 8560226089090658467876) (lf 958549) (lf 958549))) (node (node (lf 14563877013) (lf 1008900883859898412) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 112162266251316) (lf 12819325111) (lf 12819325111)) (node (lf 122060556353738) (lf 1103478675124649996) (lf 122060556353738) (lf 122060556353738)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 128649974808587) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175202411205714526218) (lf 9150503889449974857772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040648871) (lf 999907976779907142) (lf 16040648871) (lf 16040648871))) (node (node (lf 1187979) (lf 3391869) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 7527109335172172431384) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 8265060179407863906358) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 8191020978444014092300) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136316053) (lf 1080949679992307723) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309031) (lf 8855256896282189807644) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 1080980466318475348) (lf 119311441649815) (lf 119311441649815)) (lf 2023607)) (node (node (lf 1286173) (lf 963869285364187188) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 136351656640566) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 1103496267847827476) (lf 15101305045) (lf 15101305045)) (lf 3326231))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 1324087980348203014) (lf 1117024657037197323) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 59928820162629) (lf 6863008549512073887796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081641) (lf 1103509466550960216) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140957193) (lf 128651921014795) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 8634040080386325397528) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 8191029990041315360788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517438318590189256710) (lf 13690830859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 7896161312436369653788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 1080987063388242016) (lf 66526963769431) (lf 66526963769431)) (lf 1711431637323710524)) (node (node (lf 2080595991) (lf 100064887078966) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 117661971955796) (lf 13758931139) (lf 13758931139)) (node (lf 14967038111) (lf 1103486373316771876) (lf 14967038111) (lf 14967038111)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 10537345169) (lf 1008922874092453972) (lf 10537345169) (lf 10537345169)) (node (lf 14430101703) (lf 136355548954736) (lf 14430101703) (lf 14430101703)) (node (lf 1925347) (lf 1103478677137915946) (lf 1925347) (lf 1925347))) (node (node (lf 1663115) (lf 3441003) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 123155503644696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 9150503893848021368884) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 7969669054559328321544) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403094675) (lf 1080947480969019403) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 128653330300956) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8855491099955487916090) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251))) (node (node (lf 1677910025) (lf 810742499986800684) (lf 1677910025) (lf 1677910025)) (node (lf 4094124085) (lf 100067101294636) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1103492968507588616) (lf 14564368537) (lf 14564368537)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 1117010363385823239) (lf 11476967587) (lf 11476967587)) (node (lf 15637979273) (lf 8855256905078282829868) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076773038304034852) (lf 1103512762401538096) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 7527082313574408159256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 1080962874132430900) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 954848891969896476) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074901) (lf 8264952078723155656732) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834291348) (lf 9150639015030982262860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 8191327237512327004198) (lf 2007221) (lf 2007221))) (node (node (lf 32437673631771) (lf 1053936880133685292) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 12080414772) (lf 12819292319) (lf 12819292319)) (node (lf 122059885199514) (lf 1103496267310956556) (lf 122059885199514) (lf 122059885199514)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 131948912345099) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980291) (lf 9150539918246993887276) (lf 13758980291) (lf 13758980291)) (node (lf 1071984269831225510) (lf 936859781019861066) (lf 1071984269831225510) (lf 1071984269831225510))) (node (node (lf 1695889) (lf 3506557) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 7822338305145354944536) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 9150503894947532996662) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 7969669056758351577100) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 11543830572) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 7896044218846057807900) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 9150666041026793046100) (lf 122609976533143) (lf 122609976533143)) (lf 8121147481)) (node (node (lf 10478164980977407000588) (lf 98965107015732) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 123157785346106) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 1103512760522489876) (lf 14832803997) (lf 14832803997)) (lf 3375389))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 6641530511643681980440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 819754094939258932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535475754) (lf 1103512766159634536) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5435957257) (lf 10201686040) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8634085116382599184408) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 8855491097756464660534) (lf 5839151171) (lf 5839151171)) (node (lf 132506789224625) (lf 6493992585651732906004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615582834835) (lf 14362402902) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120606745) (lf 8855392004271011168284) (lf 8120606745) (lf 8120606745)) (node (lf 53332287332377) (lf 9150666047623862812768) (lf 53332287332377) (lf 53332287332377)) (lf 2007277)) (node (node (lf 6375596055) (lf 1053944574500093963) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 131955623329876) (lf 13758931077) (lf 13758931077)) (node (lf 53332690018385) (lf 1103496268921569316) (lf 53332690018385) (lf 53332690018385)) (lf 3195179)))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1138821) (lf 1138821)) (node (lf 15100780689) (lf 1053958870097805396) (lf 15100780689) (lf 15100780689)) (node (lf 13356277897) (lf 7822230229749414133804) (lf 13356277897) (lf 13356277897)) (node (lf 15772442787) (lf 1103500667370799146) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 136349643374616) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8634031088580233429044) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 6493992579054663139336) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 10470088732) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 8634031101774372962380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 8560262110191096102934) (lf 2023603) (lf 2023603))) (node (node (lf 48929945329673) (lf 837764098019508268) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 117659287601196) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 1103509461182251016) (lf 16711884953) (lf 16711884953)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 123154362826848) (lf 12013854883) (lf 12013854883)) (node (lf 15638143113) (lf 837764095402262572) (lf 15638143113) (lf 15638143113)) (node (lf 16040927399) (lf 1103496271069052996) (lf 16040927399) (lf 16040927399))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 8855247886883911794712) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 6272559594774731063308) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626131) (lf 963856091493089308) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 9150395794262824747036) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 8634040113371674230868) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 8191327255104513048646) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671595675) (lf 1116987273641295883) (lf 10671595675) (lf 10671595675)) (node (lf 2105535) (lf 102266795671606) (lf 2105535) (lf 2105535)) (node (lf 6510321693) (lf 1103512759985618956) (lf 6510321693) (lf 6510321693)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 136348770959460) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772278987) (lf 8634085127377715462188) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 1103509465611436106) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 7896161310237346398232) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 8634031089679745056822) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 7969732107153134878732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 12080701492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 8855274910680699322396) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410315284712)) (node (node (lf 10478164998020038557708) (lf 1116991672695062580) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15235375299) (lf 136351925076026) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001951) (lf 1103489670912180246) (lf 53332690001951) (lf 53332690001951)) (lf 3490077))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 7895909108658213191704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 7527109350565335220276) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900137643) (lf 6272523563778688778248) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879456909) (lf 819738704393715736) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1116976278525476888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 9150503897146556252218) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107209818288) (lf 7674701299961603538964) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782161559) (lf 15033524320) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 9150548916650155622428) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509781) (lf 9150666053121420951658) (lf 123709622509781) (lf 123709622509781)) (lf 7449862207)) (node (node (lf 1564831) (lf 1008918476045942860) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 128657222615126) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 1103512761596231716) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375405))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 1080976068271767563) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 131956428636256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005191888) (lf 1103490771497566246) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 106507) (lf 3506533) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 94568200896536) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 8855274923874838855732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458690250) (lf 5534689829625983565832) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1450129) (lf 963853892201398296) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 100066027552796) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 9150539925943575281722) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 8781587009179482718228) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 16107233392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911211163) (lf 1053928081826021404) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 1103472077786349576) (lf 136904298930391) (lf 136904298930391)) (lf 17249018097))) (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 1843345) (lf 1117009264881107028) (lf 1843345) (lf 1843345)) (node (lf 14564253833) (lf 9150395803058917769260) (lf 14564253833) (lf 14564253833)) (node (lf 59930430971941) (lf 1103489672657010736) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 7822194189957278826520) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 8634040095779488186420) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 8191120055436793167880) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220629) (lf 810733698323546123) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8633850931400998748188) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 8634085144969901506636) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 8560262112390119358490) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 963864884028997643) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 136350985551916) (lf 4228309039) (lf 4228309039)) (node (lf 14967005339) (lf 1103472078054785036) (lf 14967005339) (lf 14967005339)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 918828888695078956) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15235342503) (lf 936857581996605510) (lf 15235342503) (lf 15235342503))) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 819738701776470040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 8855274924974350483510) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 7453151215494289850380) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525703317) (lf 1053928083772227612) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 8855446078252865290324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712130775)) (node (node (lf 12550660251) (lf 837768496066019380) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 12214632502) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 1103486372243030036) (lf 1810645) (lf 1810645)) (lf 3227927))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 1117021358502264843) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 8855491092258906521644) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081641) (lf 1071971068376105040) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695919) (lf 85770966892555) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 9150539907251877609496) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1008906378800791606) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 7453160227091591118868) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836387863) (lf 12483354682) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161174) (lf 8633995046589074866204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 9150639020528540401750) (lf 53332287348821) (lf 53332287348821)) (lf 893021)) (node (node (lf 14832345237) (lf 963870384875814966) (lf 14832345237) (lf 14832345237)) (node (lf 55531042021381) (lf 128656551526476) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025162959) (lf 1103473179177041956) (lf 123710025162959) (lf 123710025162959)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3375413) (lf 286731) (lf 286731)) (node (lf 15100797085) (lf 963886877818667092) (lf 15100797085) (lf 15100797085)) (node (lf 1695943) (lf 16643981412) (lf 1695943) (lf 1695943)) (node (lf 6778806307) (lf 1103503965637296166) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155211) (lf 3342697) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 112160387203096) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 918833286741590068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071985919098699946) (lf 7969660047360073564168) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 83569594793995) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 117658213859356) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076869) (lf 9150593969139103825978) (lf 51133264076869) (lf 51133264076869)) (node (lf 13651122103079349665842) (lf 7969741119849947774998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 9150638988642703196188) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043033) (lf 1103486371437723656) (lf 136903762043033) (lf 136903762043033)) (lf 2105585))) (node (node (node (lf 1335435) (lf 3309887) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1053959967663112203) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 8264961094718503436332) (lf 14027366537) (lf 14027366537)) (node (lf 107598678076773038304280612) (lf 1103500667773452336) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124849165) (lf 8633850929201975492632) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730831) (lf 8855446060660679245876) (lf 16040730831) (lf 16040730831)) (node (lf 16175177901) (lf 8781587002582412951560) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 819740903416971292) (lf 29139004497941) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 7527082315773431414812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406036) (lf 1080976068271964236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 8781587017975575740452) (lf 958517) (lf 958517))) (node (node (lf 14563877001) (lf 94564711235595) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 116560312827956) (lf 12819325103) (lf 12819325103)) (node (lf 122060556353690) (lf 1103486371706159116) (lf 122060556353690) (lf 122060556353690)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 128652189450340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328513094792527882) (lf 7896161321232462676012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577519783) (lf 1103503967784779846) (lf 16577519783) (lf 16577519783))) (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 7822257240352062128152) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078755344) (lf 918834386253217846) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040943823) (lf 8559955859918876213260) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626117) (lf 1116978478555529244) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 9150404801462079504412) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 1117009263874310228) (lf 122609976631495) (lf 122609976631495)) (lf 16577650871)) (node (node (lf 15944730714125) (lf 963869285632622644) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 112162668904506) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 1103500665894404116) (lf 15101305037) (lf 15101305037)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 1117024658312331376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1103512765085892696) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 702645106632753163) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8855401009271242670104) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1053942375477182518) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 8781325800401094754324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546404981246148614) (lf 13691347020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421721) (lf 8265096193911231774748) (lf 3691421721) (lf 3691421721)) (node (lf 53332287348761) (lf 1117015860944076896) (lf 53332287348761) (lf 53332287348761)) (lf 2105589)) (node (node (lf 4228112411) (lf 1053942377423388726) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 123159530176596) (lf 14295802051) (lf 14295802051)) (node (lf 1008928926440472734) (lf 1103489671851704356) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 1286297) (lf 116557293060180) (lf 1286297) (lf 1286297)) (node (lf 14027382981) (lf 6715425585324827770924) (lf 14027382981) (lf 14027382981)) (node (lf 1859779) (lf 1103489672254357546) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 10201366552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 7896161325630509187124) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 8191029983444245594120) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 1080947482781679640) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 131951865233436) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 9150639005135377612858) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 8191210135125922136086) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 810742500255236140) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 102266124582956) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026649) (lf 1103496267042521096) (lf 136903762026649) (lf 136903762026649)) (lf 3195139))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 1117010364392734806) (lf 12013838499) (lf 12013838499)) (node (lf 15638143185) (lf 9150404810258172526636) (lf 15638143185) (lf 15638143185)) (node (lf 15638225095) (lf 1103489673596534846) (lf 15638225095) (lf 15638225095))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 7822230218754297856024) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1116991671688265780) (lf 14966972615) (lf 14966972615)) (node (lf 7584211051) (lf 5682263784414951669772) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801187861) (lf 954848888546885643) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 810733701544968220) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8781505956480817807402) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 1080958476085461003) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309471) (lf 128654940913716) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 1103500665357533196) (lf 1810525) (lf 1810525)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 131950724382820) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 963864884968865836) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108013066850189478) (lf 1103496271471706186) (lf 1108013066850189478) (lf 1108013066850189478))) (node (node (lf 1302667) (lf 3539325) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 918817893578801176) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 7896161326730020814902) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 6272586616372495335436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6641530511650192507012) (lf 11543085067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 8264979100320919928860) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1008923970986836054) (lf 135804116066455) (lf 135804116066455)) (lf 8121032793)) (node (node (lf 10478164998020038606868) (lf 1053941277911760948) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13624729795) (lf 12483067962) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 1103473178237517846) (lf 14832738461) (lf 14832738461)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 6715317487938654404632) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 8633895980591412068404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535279146) (lf 5460866824533992112136) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5436219409) (lf 774702701744422923) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8855446045267516456984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 9150639002936354357302) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014928) (lf 7969732111551181389844) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118207768879251) (lf 15033171975) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405189058061565976) (lf 9150539909450900865052) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 66526426865689) (lf 1080992560946430052) (lf 66526426865689) (lf 66526426865689)) (lf 2007261)) (node (node (lf 6375858207) (lf 1053944576715079738) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 136353669906516) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738600517712) (lf 1103500666968145956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 1843357) (lf 1053958868151468043) (lf 1843357) (lf 1843357)) (node (lf 14564335815) (lf 7896017206044386557996) (lf 14564335815) (lf 14564335815)) (node (lf 59930430972003) (lf 1103503965905731626) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 6641602569237720039448) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 8855392017465150701620) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 7010501413119470108680) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 10470121500) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 6862963500321660567580) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 9150539935839179931724) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 8781623039076013375510) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 918828887084204043) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843240088) (lf 1103512759717183496) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 123152013983755) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766020804) (lf 8633913990591875072044) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16577798343) (lf 1103500669115629636) (lf 16577798343) (lf 16577798343))) (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 9150395792063801491480) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 7822257256844736544822) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960527) (lf 6493920523659648335884) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670547) (lf 1008892087498440732) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751396) (lf 6863008536317934354460) (lf 134152566751396) (lf 134152566751396)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (lf 974935)) (node (node (lf 102814874558611) (lf 1116987274916986924) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105521) (lf 112162400469046) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 1103472078591655956) (lf 6241820749) (lf 6241820749)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 98967120789636) (lf 1080992562489983082) (lf 98967120789636) (lf 98967120789636)) (node (lf 15772246211) (lf 9150593961442522431532) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642341) (lf 1103512764146368586) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8265096191712208519192) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 8855392018564662329398) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 8560027917512914272268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 12080021515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 9150422815860589019164) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 1053959967663226966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410315284696)) (node (node (lf 10537361557) (lf 1116991672963498036) (lf 10537361557) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 116561923440716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 1103490770423824406) (lf 6510338127) (lf 6510338127)) (lf 3522845))) (node (node (node (lf 1188963496369373188) (lf 3375461) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532267569981440010) (lf 8264843990133075312664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 7822257255745224917044) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962059) (lf 6493884492663606050824) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 837753102634795032) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 9150638986443679940632) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761491) (lf 8265096210403906191418) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 8191246162823429537812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100615985488019) (lf 1106020) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455804051498) (lf 1008892085149630492) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564384981) (lf 1103458883646619656) (lf 14564384981) (lf 14564384981)) (lf 210014640652382)) (node (node (lf 1826975) (lf 112156897542155) (lf 1826975) (lf 1826975)) (node (lf 12027664488512300269574) (lf 131955757547606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179345) (lf 1103475378334548006) (lf 123710025179345) (lf 123710025179345)) (lf 3457325))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 1117004866834595916) (lf 14966579351) (lf 14966579351)) (node (lf 14430036163) (lf 136354475212896) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 1103492970520854566) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 98966247473176) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 9150422829054728552500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458690218) (lf 6051198663690790535176) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1712273) (lf 963853892469833752) (lf 1712273) (lf 1712273)) (node (lf 16174686383) (lf 102265050841116) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 9150548933142830039098) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 8191327227616722354196) (lf 811091) (lf 811091))) (node (node (lf 7896026202252887867526) (lf 16107044875) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 1080949679992897564) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509721) (lf 1103473177297993736) (lf 123709622509721) (lf 123709622509721)) (lf 17249018081))) (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 1008893188419813520) (lf 1117009265149542484) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 15637995657) (lf 6863008545114027376684) (lf 15637995657) (lf 15637995657)) (node (lf 57731139018789) (lf 1103490772168654896) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350181) (lf 7895981166252251250712) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448523) (lf 9150548929844295155764) (lf 14027448523) (lf 14027448523)) (node (lf 15906726093) (lf 8781415865796572561416) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004465171) (lf 810733704162213916) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 9150359765465805717532) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 8855446073854818779212) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 7305766427282834440228) (lf 991349) (lf 991349))) (node (node (lf 14563877015) (lf 963864887586111532) (lf 14563877015) (lf 14563877015)) (node (lf 4228309023) (lf 100067638165556) (lf 4228309023) (lf 4228309023)) (node (lf 14966939803) (lf 1103473177566429196) (lf 14966939803) (lf 14966939803)) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1117015862219309152) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874766004360) (lf 8633995055385167888428) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16577847495) (lf 1103496271203270726) (lf 16577847495) (lf 16577847495))) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 8633895965198249279512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 9150422830154240180278) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090799) (lf 7674512144379207122956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 1053928081825431563) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309043) (lf 819740900799725596) (lf 4228309043) (lf 4228309043)) (node (lf 122610110881991) (lf 9150593983432754987092) (lf 122610110881991) (lf 122610110881991)) (lf 16712130743)) (node (node (lf 12550627475) (lf 954862086109429812) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 128655075131446) (lf 5033746499) (lf 5033746499)) (node (lf 1810637) (lf 1103489670777962516) (lf 1810637) (lf 1810637)) (lf 3277079))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 1324083581831888902) (lf 1117021359777448042) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 42336231399437) (lf 9150638997438796218412) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 1103512764549021776) (lf 1974505) (lf 1974505))) (node (node (lf 7600842271574581133446) (lf 98965106622475) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 8265105198911463276568) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 8634085132875273601078) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 7674521155976508391444) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47832447000599) (lf 12483387450) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 8855355975473992138780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 9150666042126304673878) (lf 66526426882133) (lf 66526426882133)) (lf 892989)) (node (node (lf 990878240020267148) (lf 963870385144250422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 131955086458956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162911) (lf 1103475378200330276) (lf 123710025162911) (lf 123710025162911)) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 1302681) (lf 1008922873824018516) (lf 1302681) (lf 1302681)) (node (lf 1761479) (lf 131957099724906) (lf 1761479) (lf 1761479)) (node (lf 7181459523) (lf 1103509463195516966) (lf 7181459523) (lf 7181459523))) (node (node (lf 1269899) (lf 3359083) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 116558433779736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 8633995059783214399540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 8191020976244990836744) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 1053925882802143243) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 123155772080156) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076821) (lf 1080966172667314234) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 8191102048734865047574) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 16643981323) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 9150666010240467468316) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 1103489669972656136) (lf 15101272277) (lf 15101272277)) (lf 2105569))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 1053959969877868630) (lf 2886000675) (lf 2886000675)) (node (lf 15638143173) (lf 819749696892747820) (lf 15638143173) (lf 15638143173)) (node (lf 107598678058756990325784612) (lf 1103503966308384816) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 6715425574329711493144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 9150593965840568942644) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 8191327221019652587528) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 837755296490422283) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1117004865827799116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 7969849215037097885734) (lf 2040053) (lf 2040053))) (node (node (lf 972861642219094152) (lf 94567328940076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325087) (lf 117659824472116) (lf 12819325087) (lf 12819325087)) (node (lf 122060556288154) (lf 1103490769752735756) (lf 122060556288154) (lf 122060556288154)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 131948912345095) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893214411) (lf 954857685714108460) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787955398) (lf 1103509465343000646) (lf 1108016365787955398) (lf 1108016365787955398))) (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8264979098121896673304) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 8633995060882726027318) (lf 14027448525) (lf 14027448525)) (node (lf 16040943791) (lf 8781316788803793485836) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 1116978477548142603) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 7527109337371195686940) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 8855491114249139077204) (lf 122609976631447) (lf 122609976631447)) (lf 2039929)) (node (node (lf 33537051025421) (lf 1008905281637974068) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624713411) (lf 116560715481146) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 1103503964429336596) (lf 15101304989) (lf 15101304989)) (lf 3277083))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 85772107743256) (lf 12282290339) (lf 12282290339)) (node (lf 51132458639373) (lf 7896026217641687826484) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030076604459) (lf 1103509466953613406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 702645114081869848) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 9150548914451132366872) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1080963973644058678) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074417) (lf 8191048004439824875540) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279848181766) (lf 14228185172) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623157) (lf 954848889621086236) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882073) (lf 8855491120846208843872) (lf 66526426882073) (lf 66526426882073)) (lf 2105581)) (node (node (lf 6375596059) (lf 1053942377691824182) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 14227898452) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100780697) (lf 116554944118795) (lf 15100780697) (lf 15100780697)) (node (lf 14564253893) (lf 6862999537914772619308) (lf 14564253893) (lf 14564253893)) (node (lf 1859747) (lf 1103490771766001706) (lf 1859747) (lf 1859747))) (node (node (lf 42333143965709) (lf 3506539) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 128653061865496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 8265096207105371308084) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 8559964864919107715080) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 1116976279532273688) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 136349911810076) (lf 3959857203) (lf 3959857203)) (node (lf 102762974708232082422267924) (lf 8265096220299510841420) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 7969903249436533407766) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 819749693805658123) (lf 5972893719) (lf 5972893719)) (node (lf 4094124061) (lf 112161729380396) (lf 4094124061) (lf 4094124061)) (node (lf 16711950553) (lf 1103500665089097736) (lf 16711950553) (lf 16711950553)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 1117010363385823243) (lf 15235063971) (lf 15235063971)) (node (lf 14564335753) (lf 7527109346167288709164) (lf 14564335753) (lf 14564335753)) (node (lf 15638225063) (lf 1103500668712976446) (lf 15638225063) (lf 15638225063))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 7896017195049270280216) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8855491096656953032756) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 6051198665889813790732) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190675) (lf 954848892238331932) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 8633886960198017777692) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 8265105231896812109908) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 8781541985277836836906) (lf 991351) (lf 991351))) (node (node (lf 10404224882845061103626) (lf 1080958477897957420) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 860289795624386718) (lf 131953475846196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 1103503963892465676) (lf 6510321749) (lf 6510321749)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 136348502524004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 8634040091381441675308) (lf 15772262603) (lf 15772262603)) (node (lf 1108016365787725990) (lf 1103500669518282826) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 1433739) (lf 3359103) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 8633995044390051610648) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 8265096208204882935862) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 6272631652368769122316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822122132367603810436) (lf 11543863340) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 837755299309240348) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8634085150467459645526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872496543863466164312)) (node (node (lf 10478164998020038606860) (lf 1053941275965161483) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161600707) (lf 128655343566906) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 1103478675795738646) (lf 1826911) (lf 1826911)) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 6862891440528599253016) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 8855256909476329340980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355929156955920744490) (lf 5534653800828964536328) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 9731940489) (lf 810731504870522904) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 9150593950447406153752) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 9150666024534118629430) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 7969759133148945661972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100615985504407) (lf 15033491552) (lf 100615985504407) (lf 100615985504407)) (node (lf 171531867439128) (lf 8265105201110486532124) (lf 171531867439128) (lf 171531867439128)) (node (lf 66526963769369) (lf 1117021358502264932) (lf 66526963769369) (lf 66526963769369)) (lf 1941725)) (node (node (lf 1302683) (lf 954875280517398604) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 123159664394326) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 1103503965503078436) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 1253521) (lf 1053958870366240852) (lf 1253521) (lf 1253521)) (node (lf 15638077639) (lf 8264952087519248678956) (lf 15638077639) (lf 15638077639)) (node (lf 57731139264581) (lf 1103509463463952426) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 6715389545532692463640) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150539922645040398388) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 8191093033839028895752) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 774704900767711243) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 7527046286976412385308) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 963882477154910284) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 6272631660065350516762) (lf 1859763) (lf 1859763))) (node (node (lf 5972893705) (lf 954857688062918700) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 11543543852) (lf 1564735) (lf 1564735)) (node (lf 14967087307) (lf 666609718516678668) (lf 14967087307) (lf 14967087307)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1053965467167572064) (lf 12013887651) (lf 12013887651)) (node (lf 972891882010476680) (lf 9150422824656682041388) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15637995687) (lf 1103509465208782916) (lf 15637995687) (lf 15637995687))) (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 7527091320773662916632) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 8264979114614571089974) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960495) (lf 7010429357724455305228) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283283) (lf 1008892087766876188) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751380) (lf 7527091322972686172188) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232641372183) (lf 9150548947436481200212) (lf 52232641372183) (lf 52232641372183)) (lf 974903)) (node (node (lf 10537361555) (lf 819754097288069172) (lf 10537361555) (lf 10537361555)) (node (lf 17181425840) (lf 116560447045686) (lf 17181425840) (lf 17181425840)) (node (lf 6241820701) (lf 1103473178103300116) (lf 6241820701) (lf 6241820701)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 1080992560946429963) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634004080183119200394) (lf 1053936877919043628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 197919610052708) (lf 1103500669920936016) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 954846690597830680) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 9150539923744552026166) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 7305676342096147333132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 12080734260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 7822338307344378200092) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1080981565830103126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521933528)) (node (node (lf 10537361549) (lf 918834388602028086) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 1103500666028621846) (lf 6510338079) (lf 6510338079)) (lf 3195173))) (node (node (node (lf 1188963496839159814) (lf 3391845) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 96218878664867) (lf 702645111464624152) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 8264979113515059462196) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 7010393326728413020168) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187977) (lf 954846692946640920) (lf 1187977) (lf 1187977)) (node (lf 1369155862660497424) (lf 9150666008041444212760) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134467) (lf 954865382295502906) (lf 14430134467) (lf 14430134467)) (node (lf 9445818463007429755056) (lf 7674755343157132083220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782145171) (lf 819211) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051482) (lf 8634085118581622439964) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 1103463281693196296) (lf 136903762043093) (lf 136903762043093)) (lf 210014640652350)) (node (node (lf 10671579287) (lf 112159514984524) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364241534982) (lf 136353804124246) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15101321433) (lf 1103478676869480486) (lf 15101321433) (lf 15101321433)) (lf 3506477))))))
set_option maxRecDepth 524288 in
private def p40409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7480447b980ca032403287b9116e1f148518168a14b1b7426450a3868a09ca850c8350f451e6e032808b0f3640aa7c2c0651f09427e20f86f6a13b1b7417f509b878e41ca807d00f0191426616a8fe8a12f20dc421c8c71085425604882e101cd1ed603280c90f6a23143d1807b000a0982186c30d01cd424e0329092a02b069c2224839819240540b543fd81921ed43dc88c5116e1e8c41c83fd2127001c03d50918cce1952847c359076d42363378bd6a11701c417180e6a11317bc2655087820a039a842c35104c9420e1a8903ea103136c073507f8076028283ed0410fe93e1617f8f851fd140ae2498065205541ee03283fea0f303243da88c510a613227facff5019141de07c80e68f7f1efc06450758cce193a839c66f08991e5e0328796a0e31ed406447a78f4e22dc40382fea0df019403f506d81921ed446287a300f509861308266a0d7064c13250699f0a0bfa458c8cd11621c3203bc06500ed408e1bd83a89ffb41044034077807e01da03cc06500f11fb6032804100f10996032902310da1fb41328011000a3ff2811c0650f561f24811500fa01e09aa833c6f30621400600b80c920021e52832c06f040e15240c2483f905e20fa3d7c7af0191095e02c82b90466095a3dbc7b70191418e17386f4a0c30194075809d00f2417e82087b2a0bb043c0b448ab80e222aa13cc08904f1208e4668822a0b7416c096813116e1416e570813515011fe63fc801710da1e6282cc2e304e5415e3b588bb119a232a82ac561034e155a80fc0cf01b6407a829c6b30cb1414620785608f431e8443048ab85c622aa45ec8bf11791ef63de80c8a09f23341c9831710460dfa826c86910f2238242dc8cd10b5412e1c9831706fd412639e85d90f01411e18c83a106fd3f8607c8fe091af236446b8fd4a01303fc8045045895a039a3cec0f70f391fc646287f0a08703dc04147e9916e1fa2820c8b70f4d40fe03380c9202a05c2410c8d9104140f607183b6a0771fcc40282fa8f63231c3d84f598e1a1dac7ac88aea07340d43c050378e4e3f5481ac76b1eb2235a816cf4510f93fde3868ff710f9404e46387f2a01f404c3f447e580d240b23d7c7b5118a1eba3cec08d009e02ca3cdc83f01921e743df47938fca1fb43c9879b0f4620f480750338f7203223cbc0c90f6a1ee43c987970f4620e4807d00f00f540c645b8838a05f1fb4436883ca05b08bc133502b878e0ffa814c3c70a7e1012813c1931fc5409603380f1032603243da87b90f261e5c3d187c5204701dc001816885fb0bf40645021813a0be43d88805918e201280fc05101054076049901b894e039a808d0110191406645b87c4a02f199c37b50158f8a404e45b87b8a0231eec7bf816885fb1ef417e88098f362022807c00707fd3f8604681e31fc11f0646287c09fc701dc0648fe30f451f3e44f87ce9ff33fe43f2500d83d605a2805c80305f140260d28082a00f23143f2500580da020a3e6c8c70f9920d64628834a00703243e69001918e1eda7facff50f793ffe08881828f8f1f1c44f87ea9ffb05a403b8ffb8f823fe646287a29fef23644574ff584ca3fce3cd87ec9fe30bbc1b34fef8ce23fb646d8891919a22427f5c335172109863f680c90f361ef212cc259003e09827f4c22f04c93f9e17c8fe58192200c7f1c8c50f693f8602b80b29fbf03441db4fdd80e20bbc455c23104e51e7e3cf88aa9fb71cdc3bf8f479e8e1d5a7b9c73107e21744295475d9ee620822bfc7310afe1d7211ec23b047a1c8a3d0c7a111853f662dd85f69faf05ec1b34fd58e6e1e02407c8cd101d3f4e0a18fd18e660c6c19f4fbf8ed617e47df88ca9f9f16247e44fcd835e3f2e213855c9f931d1c7da4fa98e5e1e147d44fc79ee200da7e2c5f70e5613b4439885d0a293f0e39f87809f83216c7dfc8cd10e13ef639884f50b02174c0a2852c9ee7236440648118ed63dcc4084fbb89761bd27dcc731063a052c19f4fb78e8a16247dac7891f671cbc3ae48b391661c327d8c4e10df53ebe3eb885d917e21727d6c4ab020e039a7d5c72f0cca1d0c3ad4fa98cd61d627d3c85910cb23644324fa587160e3419482909f4722fc4084fa1861e0c1c0734f9f84820bb41484f9d8e223d6a7cdc2eb051d3e6617482909f2f1a9c2e3845709093e563be86e511ae23644524f938bea3e4645e88bf10e53e3e1c5838f012208cc17582908a9b154c2a681229f1b01b40808082867b1ccc19e4f8b83423e2608881549f0f0554018825c9f0b1f9446288029f07034c07182269f0320ec7bfc89f0f8d18f631a863d0e453df618e833c9ef7036406f80369ef31a647bbc7290c663dd63b588811ee722fc4674f71846a08dc3914f6f8dea1bfc1738f6d8972039a783c5cd09153bae7838eeb0a763bf27b5c7430ebd3da607f81f9034a089a7b3c11102ad3d962e6848e8ec3165c3b04f638e5e1d822afc13704a600da2acc55f0e3215627b0c4150ab13d7e3578f5d8e263d6e2ea87789eb323644644f5785da0a4a7aac239051d3d4e45d887f919a21fa7a8c2af1e9f1dac3fe88ad11a13d363898f4b8d5e17343bc4f498e421c640ff820106c9134626884e501cd3d1e45c8f4591b2235a7a1c71d0e32195432782f104e53d067a08d450ace35627a0c56b0ae234f279fc4f909f600da79ec69b0b7211c23abc7270ead) (ReplayFast.packedGroup 6 0x11cc42687d8a2cb01a441e90311fe640cc0068266a2c7022c24f8878a0ef023483b51618b8e16c28afc05b016945763d88836a2b70f1c8acc3ff1f5b428403d4f8183fa3eb2463c0670a7e231c7c08170a2af1ccc12e51558082454e078807aa2a3184c34243a98f7a20b41d4514f80820ffc8508078a29b013c05a514b8bd213f42d5514983fe04640e451478d5e12328a2c6d90d81450e1a68168a283047c18e81c8a27f07c41a88168a27b0fe421785c50a5944ee27e85c30bc216aa89cc11303ee07740e4513784b2096c18f833ea26b03bc023846d014144ce3aa8662a0770a6c116903a9feb021c03482db03da3fd2863c53902e13c5e01f807a9e03186c86346478c82191c3914ee59dca063c0cd8f169dcb3b940ca8f00a263401c84c512f8ba61de2896c351219544ae41f8404a2533fe4133505d86a241743e3826ca24f0c6c19e512590220ce2891c06f040a039a890c7a3200e444a88fc7ad10ae132a88ec2070305446e1de8778a2331a9c3455117803a401288ac2e70dde0c42889c34b213142c603790b0a22303ac01d8078a21f17443bc510d875e039a885c33f04b944261728209214d3db61048f6ca20f055c0af81150679441636891038c261a2a880c57d09ea3dca87fc3c3080943f636280e6a1f720bc3f750c9840a01bc86450f98b7a1daa87bc01507fd43d61a2826aa1e70b3c36d86c09edb0bcc7b650f18d4a1a2a877c34f201943b618b837ca1d711b404f4f719ee2096a1f4c2670fce1fbc419883f111a0fa420085670cc143a629f8170a1cf0de41db50e59ee2097a871cfe90fc943861e183fea1bf1aa416150dd840a436e0888182a1b3138c37f50d789b21bfa81dc2cd207609ea86ac6991135434e3538778a1a33dd431850cf85e6039a866c0fd090202da854c6a90589426e0cc8078a0fb0be47c2880687a741f403d43d187a60f44391507f87761de23f0c24d0fc21fd283dc0ff035201448025073919e41c643b85f4a0c3213c467502980a64012805d007201540867f987ab00f53d2e02b81e31e95403e0c6906e86d306143a6836286c30d8438d83689fd340bc1ff4f878eaa0dda7c2d04100f501fe032807e8f7301c43dc4f3d810a40823d7c0850f5d0986034826091b301a4807479b89361e6a46ac2cf1f091e4e03587928abf051c2af48d385a20bfa468c08b20e52336045909a919701ac7f448c7893a40a2462c08520c122fe3c68faa916f01747c348b380e642a2456c49520f5228e042907e8ec31cbc3b0407b80ca01ea03ec06500f918be394862e8c631ca431840a1810a028213dc08904f506de04381b6880301ac20043ff80d60ffa04ec085013910160358404880701ac201426980d209a2136c06904d9099e034826684d701a4135417180ce05c20b5c06702d505b6033816c82df019c0b7416980ce05a2225c08b0895027e042809e9143130479e43398e5a0ce228bc72b0a2d146e395851a8a331cac28c45158e56145213ec08904f91136045844c8a271cac28946338e5218ca315c7290c5518b6394862c900b1cbc402489f917e22ca433c8bf10cd220645f8880913723344654849919a21223eac8cd0fa9222645b8888903b22dc40e47e1916e1f8243cc8c520e11e4646287909083231444d4831918a2102414c8311051205e4188816900320c440047dd90621f7243bc87910ed21a643c886890c321e4430484f90f2213a3edc8790fb522564568894909b22b44264883915a220a3ccc8d90f31223e46c888e905f20bc451488d905e223242bc82f10ad21b643688a0911721b444547e390da1f8a435c89f10d5207e44f881e8f2b231c3ca4833918e20ca3efc8c70fbd1dae46a876a919f234c3b548cb91961daa464c8c90ed522d6468876a915f233c3b5470d916a1c323ccc8af0e19005e3cc80168f2b1e5400b47918f22005a865c37b03da0b5c1d4509980d24262806c10f00ce403282cc07120b1402603690088aff1d142bf4f9f81223e7a7ccc0911f313e6e0488f9a9ed71cbc7b540bb811a02ea05bc08d016d0d06399834084e701c4139445f8126117a14bc091052d0a3e048828e85230244148429381220a4a7aac0911ea90a5604882948eb31cbc3ac452d8e6214b20c1c06f030506260378188831701bc0c540b5811a02d2059c08d016502e604680b8830f01bc0c3418580de0612299c7310a6514be398852e8a571cc429545318e6214c219fc733067d0d0e39983428eb71cbc3ad475f8e5e1d7a0e4c08f03913ea63a18fa89efb1ccc7be50c985e641127ffc1f900de06847ff50c78c3200da3fec8ad0ff93d2e07c808d016a02cc7a58226a18b1abc16148058b121d143ac47c580de07e40d287c48fe720143f94f4b8f1e3d2a415c08703da0dec16d822f06a220aa861c6af0909020e0368082a0bb07b4034835120b9410e027806d208501fe078807e905709f43f988c7105543060fe85ff044d42fe2f690bd89fa16c2416c86d105941ae078906aa1771dc41df4265869e0992422c82f108942e60298f8c8107063404150b7810a03b41548045013942d601983f8a167023c10190a6a16307e407350af806a0fe2856c23104b542ae207855c9eaf02447ab50238e7e3d623ddc4b50cb103263dd80c8905720ac81150a9821212a407350a78212428e25580e68f5f1ebc05047c58306)) (q (ReplayFast.packedGroup 6 0x244294ac9571382242c937891d253e4ad4347896d0e4e16fc1ca876b0fba006c049802b011e026c2d887210446076c0ab833f25294ad60498091011e1a2c38e85b0a5673d143bf529f81260234353929ea5630d0c0928518a4df27042e1897a9217085410e890b13d11c363868ed190c2144a485c371121527064ab8ed11382247410a926ea55f1754245526f86e223ca4ffc6a313fd27062f783950e4e27ac49689c124de278c2db88cf10ee16dc2fb92ad8bae4aae2e492a98126023c2d749c1811a023c2e981e7042a054447d837313814a9e06a80cb044d4a962eb90369da33b4447c8970a547164c29652798d661dfa768c9570b7615c49508861003649e476887030a2a049489b83429da3258c4c085bb0ae217bc1ca8727136e0354065808d01221a843b588c910523d14768898301260244309868d0d660e843bf4f11913622ec771c7370ead3b4618c81cb072a09dc9308381069a3b4478881cd1dc606ac11352a1872a1c9c049808f119e1a3c351869713fe4a8438e9160a543024c048868b13054a36355928ca53f135c24549af8d3e26ba94ec88310254a0e046809106164a0a94dc12503cd4a663a490aaa52f172c2bd91b0a52b23e4477529381364a463b587dd03b14a3e4af824913014a36049808d09ba122a944c6090c5927fe35089fe91f3024c04785c5251123be477928d11f204d4481528d825e04b44e448ef91de249c0988936a51713b42b485149f4f16fc3a081670ad204bc2a18fa70a29218e40b8862a51313dc2d849b7936e00ac06a8183031616344c85287916a1e7c3725285a2ae0b1a941c6ad058949fe44a8826a4f722d4441862a936f259c4db83a112c549b644a867293df0e844f7515b8936456a4dbd26d136e247293bd0350efd49861ca9260936f49dc4b380d501ae0edc93d49b3936e298434e89b2936f1a4434b89b6a4f716d43b8877724f20e5c393809301220efc7ff833f06861c7c122868b24f649fc18588b511062604941860913054a0e31692818cba262293ec65d0c5949ee93d872724fa260c9308956a4ff006c016825aa4fb0c2c52aca550d321a4c5304a55949a1a4452a527b86260c6418b833f138149e64b1836f12bd49de06a802b24e2062a93ac69b119d27ae35089eaa4e7175c1d09036a4e3024c04790bc914700ec03c905f114549be4f1857113d149b601580d5042a060a935c7a10a2949a644f88dca4cf0bdc3745265a32e22ba931d1dd0a25415e39390568b1b1d142c68fb4a4c31a5c13b88c910420df211fc23f04821c8a92fc089059a1ef292ec5ed019e13a292dc49b078e101484bd097089949662ff85eca4af0424274525588be171c8fa52538116127443c525185b607d4819424d84560932927c255028e0d0a926c201070a0722925c105249307ec0735247820a49160fe80e6a4870b8415a924184660a3a91fc033244a3cfc0ab502981fe40a291ec8d7117148de0379236a47713f48cc4f1d8c1218c2784d22f01ce023c1c74eed8dce1e7c4604ee59dca3bb40c7819b1e3a19bc7884eed9e120654771866f1dd93c2677b866f1e1148e676481951d6548de0398558a46b041c07c8ec69f5b12547d68402a46701740ad409da0be0272918c877119d48be04882eb01cd48b63538686a45704340878eb49073019c41c522980c200da913c22d054609e2912c6150e961c8a911c0d301a21b42910c3090d5e02a416247f3859a0be43f98278a43f0b34116829b04f5487625183fea43707fc08c818aa4330e147cd5217873e09d41c44f3584ee1ad479a521587560c8c1c45213976e2ee432e8bb2a4231da490585d910b2483e7a2877ca41b17647e2c7690aca3f12786c34d1e19482e27685650a29480e2769202a4131da42b285d92092481e2fb920590ee2382901c56520921454900c85d11b9050e0a1833ea3ff094c19e51fd82960cfa8fdc5cb22d147e62e5852aa3ef1e143ad51f589fa16b20afc113039105660af801d02b147ce35a877e9f5f3ebc28a47d58faa21c28f8c4f71ee547be44a91a2a3db13dc29551eb8f121de28f4c6a50ef1479e07e84e8a3cb220444951e38f0a1de28f0c8b50f3e1baa8efc0fd016d477643088cea3b71d147d951d9909a11d28ebc5c509ee14b28eac4572275474e2e891d187e214c28e7c1c1239b0c741c751cb90b621fc31587070a25468e34891a2a39313dc29851c7863a0d02186c0b10619471618e833ea387171c05881c103cd470634b91bf9192223c33a51bd8e9a15828ddc74d06c946e627a852ea36f1e3c30251b590ba144a8d9c8b5112a19da8d8c4f50a5946be18d83408ff7223c3fd51ad8b1e14aa8d5c74d02f60d928d4c78f234f1ccc3bc51a585120e3a8d1c6b50ce946862e384570b55467e2e49198a33b1f6c467519b8b16156a8ccc1c10b59465e42e8514a32b1e343bc5193829e14c28c8c88f11910c3624784bb0bf50c1627b85aa84370c14186420d84360834073518f828a14b28c6c13503b1462e40082b0a31319743ab51878b1e18128c2c381230720843e9518185121a1a8bfc8c9062e20841c05057a0ae1d5a8bec289071145ee1449179863a0e228bbc317070145d61198290a2db022c042916ca2e7022c044916aa2e305441a1516f917a224a8b6c4c108e545ae3048676a2d31e3c3bc5167810e022c04285c103a6) (q (ReplayFast.packedGroup 6 0x178451b538d9286087451e538b83824d4a9c3c08b0112468c347872d2321462e2cb8a3d07c616445084a05a322468a4b5c96b0e5a1a3c4fe86af0d561a9c4d68a5314960e648c8937e9403462c44c499da70e1a3c0428089140a26743528249073228049c4c2b10ff645ca9c3c6ad0d5e28124b5d38712aa1abc4b553878e5a1a3c042808904920e649c2cf4f05614e0e1918362a70315f4295537d8b1e4df29bfc08b0112468a9bec4f723f14dee2c58558a6f300c400e825ca6ef1a6431553758e960d9c9b9c71f0ca94dc607892e8a6cb0f0c020834f26ca1e8c41a900707fe031c135536f869e064c086803d26de05a406180bd04d63fe403c536f807a1f247bf8ff30f5209ac05f909aa6db1c841b3536b863a0e2a9b4c3c308014d9e07e80b8a5d345649745365832601f29b1c05d02b94d861f18f1c9a634d84698869b0d3234aa698d3611aea1a7c69853618d221a543498d2c92330e6c1ce8c24920f172c29649039232240c2b389069d0b0674742535f826a480a462c03b11894d7634c863320e61b9a9adc0c7018a09b43e3816ea29b03dc8a65359963e2c8c1f18b20a6af0ad49aac23304b54d4e27b85aca6a3080c0af534f8c2e00da9a6ccb5072634427a3c7371e8e1df29a5c5b70ae2415a9a4c78d0df5112e1e2846308954d1e1c783b69f3308e47cc534585b60d2c46c53438d4e186422a8684a6832c04588824916054cfe329864f06be1d240c5533d85120b0a99dc05b01653a3674681931dd14ce62b4856d0ade351a99bc69f0c5528a65148a0f0ad6282a514c5710ace28a299ac5d10a614cce389870f0ac14cc642d88710bf54cbe7f98266a46348c42fd532d92de246c09a895aa65707cc29f816aa61f07c498753298b8e122a993c07300e21d2432a532585520282991c22b04d94c86390931f8e36158298ec22f04c14c6e16a87e4a633004c20253178d5a1de298ac6090d2618b2989c71d0e2e1572988c8430fcd4c3e16d90848caf1d2475446538cae1c5c329530d8e6e1df2985c4570d094c2635780b1091d4c1e06f802913d54c1612486a10c6527ae35586a508bd18be19a862e8a2f1d0427689eb0a2d456600a800522b14c0e2e391a6a2bb19a47d9409fa2ba027a980c69912594bfe3a2875aa5f713b4289514f8786453a757c0df01b601cc03792fb0bd93aa6039806f09ea157274ac07300de01b47578e950a763aa297ec7431f694bee27e855ca5f309b43e38170a41f483c43752f78e8e1d6a97ac5c90ef14bce4b088f106da256a978c07100de0c6c1b34251845620dc41e87df1fe6222c128826906de1982977d00525db007c13946838d021a0c32752eb859e0982132c19304c94ba63c98266a5cf0a5c191838aa5cb08ac971c2dd04cd4b860ad81550ba614aa96fc3ff018e099a263c4c71f0b3e1442a52dd8c261a3296dc6cd0c26193a847c2ef211d08f611e8272821f07ac0878170a5b303e40ef80b2a5af07c4086819122854b560d081848dfb017c1fc852908891be637c876f0df94b4e08e855103154b462e3844f22954b3e2c18605246e1342966c4490b5d4b2e13a84490d194b2645a88950ce14b1e2248670a58b4b149638a7f02622dba963c12d026a2b7a962cab9166a04bc64c52c3a586248c0988932a58704bc09689c6a58301bc0c2802b01cd4afe27a92bd8e9a1c8a95dc5911ee54ae6304862aa56f07ec91752b58ce23fb43be450b8e0e142c31852038b6e480a950c39d25414ab622b848ca54b213c44252a18d46026c94fc8b5109a11da94ac74d0aad4a36190813f068149ce35780b1058942d600e90b4a4df016c05d510381260244881512985ee1b9a839c881115126262bf928320e61d0c4c49129132141ce2bf9283131241cc894c65d130141ce32d875b13213ece3a1875b8f121d6a798c03b0f5d3c563c485951f65288e894807a8aff15fc4b349eb90b2162643285428aff15fc2c4890b8f1e1d0c48549e98b7e04bc94549e78b9a4a7a4e0c249055d25464ee813512a121a62db872b1499162643489908aff21a44c887890b12258c3c48a2313ce27042bf872f134e28ac506839513d627a42b98215120d27ae3478f5b13fd27a62db872b125915fe3c4808d011e174c2bf81e7042a0544483836d139927064e089ea93cf175c4e089e7255627a2511ca23255a258c29a9073136e036406b80d5076e17b41d08f15069e3cc2839c0d71e6b00b41394a61898241ca511c53513d7279c4f4c7891f660354065859b044d279e06c80d50126023c38c85ed0b65270606a80cb24e216342e48226925b48c42fb491da3ba482a2c4c58923b5242e2cb8fb290d3024c047872712ae0e544e0890b123a27ac49689e911f2278c2df85c3227616bc2d889e70bae13ac38c871d0e72159c95088c9113621a47a288bb0a821df43ab83fb0d66280e32d864e93671734946491d91f2255c4e0890b24de247439380d701aa26cc5018a13149a0edc1d08a230b824a344fb4a238cda036406b809114461b4479a4a4d863227ba501c3190b7e1c9c4f7c3a124c126ce4e0897b12ae2704485926f123a0e54049808f1366287c94f8a1913ee1a842e092730b5d26ce4ab89c1121649bc48e83950126023c2df92951366280c35185af13de4a924d9c73b0e4e4a3453089b3113622ec95a87570cba293295ac5750446) (ReplayFast.packedGroup 6 0x19748d1857122df45bc7715185826a0c5c8c281d8928b25146bdc72b073604d49484a5d9af61a646bb4a4994921a443498a509493292434c8a5ca3330bb4368516d8cce1bfa4ecc2b7012a06c413a844913b200940e381c3245e0efc3c690c70e561e248a185710e6e46649098757117622448b6889aa3332cdc8758900a31719dc3848609070232024ecc2b704ea024c22491450f1a276401b827f22e707dc073516d8cee182451bcc81072e2cd24ecc9d313aa27648d187891126276c45e8571146d459e2b88565194d451692683bea2874364502513d90ee225a875cc83072e2cda86ccb3b072e321a502ccbb140a32e286bc5710ae62af2863d0c719621a4465950c78d321a4c65b509d93a61a4c4ea44c781e6131a84dc5c12541423e030913c9e7b03b479e506b8ee64a12833c0f5213941860349250a0bb1cf49084fad895649727d3c0f31f59231e0f988c69f3f128c8a24f5585b64172791c2cf20d51e6e079879a91ab03c446a4f218d264d8278fc03d21353c76354933c808b01149924ed785c64bba535c1ef036d29962e392ac94b31cc495f4a4583e6431a126c03f049928f62518402945b03bc8754a2185ca492a50bc4ed1f4d28060fe925893fb042483349bb83e2450a4dac78b21b126c635590d691a3127c46848cd89362332465c2d9119526be2e591ac92ab17244aa49a18b8a4e2a4cec06126ad112e249844a92d71754984494383f24b5248fc6931e39243e102908e921b16dc90549098b9248ea3b0c7870ec123d61c988f48fff1a8c4d744698cfe3e7a149c2e91ea9074e0e9876912ba1a3c04280890d5a1a94355890d0b82243c14989a10d5a1a94355868f12ba074c3b4890d0b82243c149808701121ffc258845f0b4e00841e78f2123be11a479142938eee0a4c258845f0b4e00d41ed83d51211243e0428089128e247c4b58942921b1aac369899d13f91ffe35686a50d560cdc4ae8087011224343ff80d3017202dc02c890e8fff1ddc35686a50d56117c281802125b216b219bc7ff133202da0e9c3370d4a074c529895d0d5226d412480850d1e02244da839905622004396876a935b117c27b83cf0a6126864d080850112021c76a833503ba3aea149cf99134a039425984af05220a4c12089a9838216b438c8658934b117c01a83d923320a524d0c2591dad266600f8021132f0a44072845e92d745cc1248a0092ab07042d7494b8eee24ae0e089138b5a1c841c7490f83be3c7a47ac087011245da476c7770ede461a3ffc0d101a60a4401a845e866f074c4ae896b0eee1a3c0458085011223b447a83371496092415887ff109e11d41ef83e3143a13dc29585930b22243a47ac95d0e5a074c47688f50d1e0214044897f12aa4e24486c97f04922552484cf99052a0a4417582ed07161c6c32c48f58d1e1ab4529919122e523b61cd8399066e23b44a586ad123d23b64b587770d1e022c04288ed135a45cc44b884f08ea0f7c1f189a109ee14c40a2852b11ea16441b989ba91db25ac3bb868f011602143568a5322e6225c427847507be0f8c51084f70a62051429589130b220dcc535433794be1ab44d841d392ba25ac49581d30bae0cdc486884d10ea265c476821d121213042fc4997921a21344d4494f898217d2486c92b010e25ac396868f010a45b4484821d11da251c480c76b0fba075a19bc1d312ba240435485d712561ddc1c9839911da26644868847109a3d1443a81c1066e268427b85b10cf648541c68997073e3f0a19bc92b129e25ac3b78337043a242426085f50aca15c44d291db13752436495894f0d5225ac347808b010a11d448683e3134124064ae872d0d1e41844ae892b12d61a3c8b68909043a240249ac65d1e8d2406347895d12d602140458475125645b4484890d04461aa42308159044a02e450b92c507c624d40968900921b022c042868f12d611d41ef892b22da4df448441d392ba24ac4b5868f03a624248b68847109a3d144868a3d0eee070491d85ad0b5e1c841c5838f073e19ec8248a2c947b1a3c5208a3d0d5227ca520c72d072622d251ec9a907260e644cc49a98e5a1a3c45a490d92561cb434788b511db0e6c1cc89470d52247a0e9c95d125625ac3bb876f0d1e021c0458085121a181425d8107043a088c23988510fba23b44d481d3128e0e6c0eb41d381160214347896b097611cc42888010fba021c04486a923ae04940e98943123e0e64508c249056123b6230895d0d1e141c0ac8a110d5202e450b8131026a23b250bc08b010a022475d867b1d8928464a3905b22cd2436495858f13520cdc2cb859914b20dcc486494f929e26b219bc56312d61cb4347808b010a0f8c23a884b109a220442e851b0a26142c19b88b493531a3c04380850112287435489a1142e0e6412482b10ffe1f6c10e81d71269243e5328373121d253e3548a4a921325ac3bb868f011602140448a410d5226a451e839904920ac43ff884f08ea0f7c1f18a1109ee14ac8c58593148a0dcc484492b92d61ddc347808b010a4e1c1cd937f1126225c45e884f22da11d423983df097624ac9c683e3129e28448f68563231628dc522494f8eee1dbc302821d0ac6165c4a78a378cba3b8a495d37f12d61a3c9c3839b0116021444b8895109e237c8b684750d6a25e42eb877d261a1cfc39e8a3723163f2410e892a946f)))) (q (q (ReplayFast.packedGroup 6 0x2d544a28a3b18ea04d46814b558e5a2e2c5aa8c75026a35246d68d0098eb373c6e2877b1ba52d566898cf31a9e0e8409a8dc494a3171c3bc844f012608945078a3f233201c4388870f00e6196251fc30b1b4d1f4e393872b193d18a683884dd03ee07240188025052e425417686fa8693024c227834920e208042d485c704ea11248b48715031e492c1df44df86164d221a4c5a90b8e113c2298275012611240e38387070a0a143bc818f141e00dc26f83478152123c0828a3e831f1c3c397872500de01c403989d313aa276c84e89c706d615843048737137e272c33b84ed1126227c1a483471bb1018e2278275012611243e9818f00c618a48a4907124ba080452889d90f1a1e245aa8c750e5a464263acd7306de0d846744b559ae20dbc1b08ce694a3112413a8c7f1666325c65583970e561e348c88cac927b1cb43c689cf16a918a6227893d0c5128fe03082c8927b0a140e385c7089e114c13a809308921e34601893d147d273e8a28945116a47bc6b5493da28a1cb449e839b14a118a613a80930892273c6548cab141e1a4c304867711262204184878d0f120b246568caf048a49f2031c18f00c6024c22790710402112413a81b119fa2764942862916ab1cb46b48d0b1b5a35ba4ecc39307362d5241cc36f19c91ebe6b8836f19cd18a68a2872d128a45fc6844063831e171c13a84490ef21c940318c971a822db49568d4280c70e140c7844f0126118414c862908f248440d8801900c601b40388073139e24f44ec8f31026a1eba314c285070a071c0c787d30b8e114c04984610532123c31483f3006d18a60d8801900c601b403889cf127a276479881351071063e3e9818f2476024c227907104024a8422481b104ea13648ed925d229206c413a8c750c5243641c9839b0f122d5c5ad91ad16b94366395925d229206c413a8945147604d43c490d90d2245fc45788b51a22217444a8571267a145286ccd7906de0d8467746298c52320e1c9839b16b118a6395914903622e2c09a878925de15c4641862922fe344c32e8f108c531a643144c8386de0d8467646299aea344c18b8381104a3e8c42e83390c52146a63ac72b218e31d43c48c8321b215c4642cb39146e182432e916f0ced2ce659c83971909320e3b588b5105222548c54c758e56320c875876b10520e0418c836118e94b668f2862ca4b31a446bc5191a3461a448c8523ba5420a14227809309b648ec5074a51928a22d48f78a50a477006492c521189b6283a8edd1db0e5a4944908923b128a45fc67f52a1a5424b629abc8bb0ead4cf63838676947728ec8bf8b5697172d645c28dad17154b668c292d90062477a992c36f26130dcc54452ef9a2a29748bf52d9852e0b8496ac25d059127b6531836f13d94b0e64c8c9b257f1ca44a252ad87362512950c2850b8e123c1f9925984ba0ef4164418f831e4962948c36f168d4a1618583bea4b3024c22790710402496292ec23905d20a5a92cd071077e0b8414b8027249707dc84a51b5883e19628c2c01f003a0a5c07081c8a0e3034406782970062072266dc36f19b53cc6089815c9b8f0dbc5a44db78ad62b6a6d6c69922fd369e33389b09b472dd41b78b40831f1f4c2d485c7089e114c13a80930532071c1c38385050a1de40c78a3f941e00dc26d83f3091d28ee3488693170d063e387872f0892118400c806f00e201cc0ae836b0ac2063c25d8479147636dc039807100da018c3978a3f0f5e04d44a6836f12511ebe6e78dc51b8e36fc6e48d7f03ea011c16d84a101d61eba51fc07100de36b46d08da31b4e04d41a889289477271c4e9909d22ce27544e586090cee17648388896831f01cc038806f00da018c3978461091e0f7c51d818f10724b0c51f81351b6f28941b789e0947f01c4037806d118a24a46c68d8706a2360241ccdcf1b9637146df8d7f092e03bc0fa82db1e61063e6d68d7d1b4236bc6d98db71b46369c0fa818f01e61284086853f05b620e251dc72f138e274c84e916713aa272c304867709da1f5e8da88928fa706c4227845304ea024c224809508f602bc05487d713b2283c67e872d147e1cb451d87d316fa2d54349887a8fa70e6c8c68d7b0fa61a4c41091771a11451634886931ad533f663f8ca9166645146554a3fa4a233f46a08d430d2645fa51dcb7f1a160e6c8c24a0f8502071407349d9947628fc4e7893d141e1a4c6bd47d7856e1f5c4ec81b104ea11248ed924b24a21e349088d03a476340a928c39307362d42681c72d119245fc44791a31a05492e04983bf04030bac9268201004a039a91dc6910d26352a908c72d1a9e34046a4869910f5476e64c8b2f18fa326c8a2c7290d2618241cb91b293b309d40498449038e0a1401b8949943624cc4e3839b0e5a28544a2c69323b51f5e15b8095036209d422489d9128a00c401281c70232070c14b922f05da0ba439593490fae25246bd83bf0f1245141b0839324172d741b78b3ca28b45fc4648b5b111e468a4a4c72b1af62d6443dc39322fd1f5e9a487670fae1a443498b87230a343a3ebd349077e1e2452e89490ae21d9c09a918d0fae1f4c3ee88bd10ba208443d85150bf61c0c385875707021b7c6894945a28a1e344a291df83ee07228edc609236525265c28699171525160d882750126112414081c501ce29243c489451af625044a4894d235b) (q (ReplayFast.packedGroup 6 0x24963958925128a46fc4e1889b19461acc38088bb0ace280c3ab4c758a36074423a4b5593e6270c359860714bf1d243274a4b86464892524c5d9125928764928f1093e724948df49d787aa12bc22f49c3924a46ca4a3c721071524be2b885671aae25146aa49258d2a4afc64648f5887a015422248eb8b921062474c69311350d1e2b38d5680c7018c1a348e78c121a4c472cf750c590d1e2e3844f0126465418592210e261c5416182c50b5a0e2405781c5075a039c100c02704b9037630486932591018e06e85c700c6080447282750892239c26c834691cb021c0428c8313ae251c50e89f3231a460c47a43478b8e0804031827508920d1c47288e791d2273c47348e98e5a23a44a2919114a523a61cd8393125d239e4928b55072e270a472c087010a275c4a38a5f143a292c34c8d7a868f1e34185916c84030d1c1008c74868f31d4031834708f6239c2e387790e5e113c13a8093089248444728107141d239e91d8c74868f31d40e385c7089e114c142806304ea024c22489cf2496239401b8347141d239647588e711d225244728a49196d492e63a9211870a0c32905c7430cb147be3a48658a3d7024c79f852b0a5a0f3c09e8036a3c7091419c51db86de2c128e8c36f179146b61b78bc6a34748142fa4f918bee3e443ab51978ba20fdc8c94b5596aa4afc3938cb4a317044c0aa51898e4e1ca465a517f8ba245fc08991d0a2ff17441f8917ea30b1c9c39689daa2ff3dcc298859302a945de019802102b545be010825ca2d713fc01b51458a36144c19a850aa2872bc42b185671aaa1d242ab85590cce1c742808179267d44f6349916aa1d705ec9bd50d9911e2292109c21302b5320e64190eaa1af1d242ab50c78e8a155a84ec501006d41c632d8ee2a0b71c2c28a4f9d8cba1b9a7afc3ab25cd3d7625986d09e63158c2ab4dcf90ba0ccc28a4cb78e5a0e6c09a8cb7236622bc2b88707232d3716189838a9adf22446afc8a70dc90ed61da83649a9f1d0c3274d0f8bb2150a659c39b161d321607383af077d2b36280872293b318244ec862a927b14040bf91bc8f130a0407392b703f24c7c1c543498e5e478a186c78d2509018e06e8062831f15c428d40dd8f1203741a480b10b8e113c2298275012611244e78d6f043a086410a820b031e4254642872d059209fc68781b1037e357c0308d4f061a32cc1c98acd06e63412186c9cf077e0c3449e83931a1a0dcc567430d9b8a15c418688711046373c6ecc39322ed373e1b98a8a9b8b1cb465b934d0ece0e4c3048dc5227a19da6e2c30d0ae215cc5684d0f8162171c2d68d0f1ebd353e4e7821504ea06c46a78dad86e62a5a6a7c72d1a2a0e4c977418f8b8e273c1a48093089e02c43c48d6f01ba114c13a8449031e2ed468781bf0376353c6428c9d192e327c13f82e1042a468c6af82c9156a225c030857710ee0c32687cd0f03cd353e2e389cf08a606fc6a74d6f81ba0bac1058c8481bb009c06e82969a9f02c413a8093089208541de82c90466357c03090c724262ec486b830d10e221cc44888bd0cee1c0430487571969063e22791990b8e273c92e80b10396114c13a809308920a647ae87791f3a16b438a870f031e06fc0dd8c85059609fc1708d5f059200e4030921312d646d47188f3d1b71343e2d68215077a141491982c8990b0a5c073823317170c2416449cf8e5e47aa3c4c5c7038216b43908b8b1ebd0d263c485c706911e260498453089e1e2405881bf0376273c14b8d5f05c20b2403084d912d52d4e7c885fa940b1e341df49d9a3ca19da4e7c0270466086c16447898b8e10660e083498b5a1c4c8ca40638b8e113c13a844900c616b48fa871318ea10645029199139e1cb492885c704ea11248b487790f1232cc6a88d4f1a76350c6a4856b0691273e63e8b2f1936325464e83970d6a464473885d922d2325a20cc06318ea49742e385ad0e421c6438991f5089210646428a0504ea1de48b48789139e0e4c1cd89d916a62d5c5ad8b5d0aca176449ac6b51269273e3958945139e0e7c8c88d0f07420d8c6774cfd8bb217da642ca0519092d568638b54990b1cac2e38275089245a43bc8789218e33f48a19167190a2d564a28b55237d28163c68d6e8833018c63a85c70b5a141438e87190e2613ac8fa8a051b5a171c8b484189ac721844618ee28833320c3c68789089e466492e85c71ac61964328841f0832123a6b1cd63089e466492e8453012602bc0548d5f004e09fc07386510cb637644308dcf1b89376639588c3119e29742b38ee29b9f083c82d4dc5921a14542b38d709ac71cac6b18d571aca35742b883489b5b1c4c6b7c5c70ef1357e14b80dd006d344e26b85970c09342e217848e940b1c4c8758a049a07007c14b4a058b8e09d43bc878d0f122812680c6b51fb532de4a291911af132ce4a291911a95273e3968945139e32cc901813523222e1a659c9452322357a63fc061091d31d62e385ad0e261de43908b8b87760e2a502c7d30892431c9618a051192226c44788bb171632dc6528cb10e6e159c8c44b8b928a19d45aac6b5196529468248ca49477225446f877e8c53326c9048ca480c7018c100c78f04010d2632e86991e2108061a48a51230a3cc42e3844904ea06c48a4925d089e18a40499071040246648b487150e1e0dac3978a3b07260e6c9054a3b8e5a) (ReplayFast.packedGroup 6 0x270c4d289f316e217248e0c1c103ce46fe10a815a93e709d4224878d20a62c845b78399257d2696031899713320cdc4eb8b2f0b9226940e08459094e079c1fc815b035206ac21f49c38fae018c13a91bf0e5a0e6c4f9872d1f3209d44eb8449138546fe224806304ea1f5c4d449f398a2346c6a4916d04924bba4e1c39b257e313c4f991c09353306c1ce92c28faf018c7cc827513ae1124395878d1386414c3eb89a9171a45b459b8b2516ca2e141cc824907c6233c45a8f7710c2220c32d91450ac63daa4d4c78d20a626a498f872b237e44f495f88930732220458f9359a6823c828dfcdc716460e648d991bf0c0e4cc63598d4ea63f2da45c49331164d49464408f209353371c3958b2d16322cd41f1913d1126225c440884f1e4211d415689a88faf1e3482989c30e56018c7cc827513ae11243eb916d166e2c945b28b85073209241f1876b119e3ddc400884f0cb60abc23882f709761bfa829c5c916d707044ecc7790e2616b23ebc27508921f5c4ec85a10b924e3494892bf073228761b78b1a93b31cac3bc87130e1e1c442d681c11b8e276495f913d0732224c9ac8881143a4ae24eccdc716460e6482991be8faf09d43c48b6b0b921f5c4ec865b0ca61d24234865496d71e243bc87130e1e1c442d681c113b2287632d86549387018c4cb89991f3209d44eb81cb02ba28744e18b6b22da04d41cd872b263e4dfc4e785a1271a450c1f188cf10c248ec28d5143988e333c1248eef862a44925b5c27508920e6c3958945267e46fc4f9c6b316d5270e22492e70e56275c22489c30f1211241ce8919184230644e7913d07c6170c2d08893112e307c42e884f08ea11c40e781d11dde17cc28d49c393e6270c4a286b30c0e353c65a4a1d8f1a3e6413a89d7089228748a1916d026a0e6c3958f9926fe4e242e185a127160f8c1b7938d24a2339a9c6c32307560e2a9c5c36f199e0eac3a59382a7130e6c3bc87130b5a1dac0d893878fba07529bfd16d18be34ac9b0c09b269b1dac3ee81daa2db45b4350869f188d45b662f86a31a55450e09a839b04ea1e343958945267e233c8d991bf10c21c1c35985150ac615d42b8916d22854cfe34b86951889287650e92e798460e749734a1d97220e7439589f313862514359860723de194c651865b0ace287299ec1c103ce085c0ad49a993e6270c4a286b30c0e2cd42e489a8a6631a5430483e3227a09248f28630a63f319c6998d7704921a8c977c09b27094b9e39592e6932f00c40198996a5cf308c6588c8f0d460f8c96ac09b24fb233c4278474947f308c64786a31203026c480406380c61e3451f4b6d96c2345c5af85b916d9345e2dd85c11a2d2d862de85b70b7e2d82031c06324f9283e02c80b480c7018c2da8093050a1e34185919512921c4c22f85ad0052008450780f922ae0b22964cb750b823472956cd1b0b822dc2950d29d06714a1625386048f131a543498c8c80c7018c3c4927d8f1a0c2c4a482c3058a117c02c803504b935ee0d88d7aa4a3233c430818ea4971a543498d2ea1af03f405a50178976196c37a4dc78d2a1a4c5b14c8590c2146a63acf21254a11d25b5c6670ca5274e998851a9293129c25986fa925f1414424c1c70b591e2645f844904ea018c475892f12923214424830b0f1a1e246a889d319b51e26396830b0f1a09d44eb88eb012611244a2913d073622545ba88df0e6e199c4da86ff0dee2db425384e70d66117c507877d07b217643c48b6a925f22fc642884906161e3413a806311d6112480b892f171a274c6e34b798ac6159c63a8b78925f321403188eb0616212422489d704ea1e3480b924b0d3e0f8c396839b026a274c408892f19ea0c544678339109e49f2497c72d07c61a7c1cd8135119e218428d85190ac624bc27590d6a4971e3469989d306de333a80bc72d128a1a4c89e839b1126225c440884f250a3d7e5b489d3194b0dbc59f4c85981222fc424830b0f1a0a1413a806311d63214652839b1712274c9484ca58d2a1cb41858449119e46fc42786b309be12ec253847308be025401092d4990b1e3469789d306de33324e9c3ab077d2126185878d050a0a0413a80630892405c4e98849193644f444a88df190a327c4e785a11ebe329435986650ded3296636873f24961dfa642c44904ea326c89e889511be271c185878d13ae024c39b8667136a1bfc37b8c97094e139c359845f141e1df41ec85d90f123252424c76700c6275c4759251166e323c42488bf19712756253845e90930f8c4ea87371092158c2b38ca518eb13f486b484986161e342248849117632143ab48498ece212442d8c74a4a30c2c13a8449227a224c44b8881109e4944942c3e31e4249f623a8245012a0b22928c2750616494445f8c92a4a3112489e889710ee1e3433389b50dfe322c25d85710bf5274e185828113a5321632d86ff077e129c08392b693a7274c3c680930cce1bfc25384e71909492e1cf83bea02f0c2c3c692c30e56405c95f8c8f07c61a7c467884f08e211d425d80950dfe0b2432d82451eed405e395830b0f1a32c44f986b3202d46462b1856b2322350a6a7c6651a9d48ee2b18fa8a42319ac7b1492f8ac624bc8c8c78b22db170c27186049aaf477428d4cb79ada15946b04b5596aa196c50e47d7965a2cd459883e3227a13b42b387d693b32cb459a83e313b1))) (q (ReplayFast.packedGroup 6 0x3d7c06e86b30f1a30527afc5c70f1a24046064dc780c611bc4c9839b0b7e1cac224878d1b8e368c09a839b0b7e1cac2e391950e2616b40d88f5f0d2e3eee9c3876a9ebf0dbc6174dc780c6353c2374993976a353c3c689931b8d369e1768388932716fc2e3844f01263d7c1ce877913261c4c2d681c51f42369a7afc72b0892368e6d180dc9e6313743024dc7889216fc39585c7184231cc1ce86970e7e465438a889b116a236c44a8c150d6619d490b877e9b471acc60a4d7b89ba1bd26aec7491aab103c2ab4d4f8b8e323262bd2150756315a66dcf992705323690a83ab232a315e7cc870f2705305626c86670de92d8623a92a50c612d7e04d8c148f1312ec332c6b30de911be23787e116be19943c48b2f0b6a48544e78da296bf199423787891a2e1e2c2e08c890b6a2d7c4808d1c96bf48545bc47898fc216f42df8b2d0fc22d843c585bf0b7a16d43c48b6912031cbc3bc47898b7e16f490a8ca48ccb11bc3f087891616018c3c4866518a2346c04d8c9b08de11246a482490d461cb41cc876b119e200442782b308e60bdc25d89011aa21e1433586fe9203485466d48998cb610f2332c78908de018c332475b910218b432d875a8ccb11244eb88990cca1cb41cd89010f1a48545af824901ba239c359865b0dea1bdc253845f006a41643294b5f8f1a265e7d58d4c925711cc15984bb125524064eb8449189e314c06e8785120119963eb8c1b1912326464f839d01361ca406e8785119e1acc42784730cca3eea44cc7270fae22641cd876b119e20044278b5f242a2de404d84730976265c623c36f19b12de61b78cc8932f092406e88e705661acc4cb4b5fa42a27661b78c2a932f196c495c2f70df1226639387d71836322464c839d0136037446786b3109e11cc25d86670f1a1bd23c4c46f0fc2275c0318789160622645b28b25170a0e643518249117f0f8c45f8b8d0e56233c4578861110218c4383923b0a2522fe39588cf115e218444086310e0e2de4289489980c611bc3f08789160611244958b0313ae112444c83990f1a48544cb8805117e2e224cbc72b1b8e0e64457888116c62d7c59f86090492142c18a902291332c7c5918b270692168490a8899071e0e3458d88db0e3e0e7c39f899692571f844958399242a3294402929092571f8490a8a1c913321fc9ac480587c61a5439588cf115e2514427888108ea0a8c79047e18b9224aa3c4c06308de1e243f089d7089227648b6813507361cac4eb844913e6226404d8c151aee1e14467884f10c211d423983df097619ac402843d1aba158c2768514982b1cac1f1927c93e745b43958c4718be319c1f188cf10c2146c28c856309d613b48638c5693b345b409a839b0e56214444c809b119e213c1b7847507c648546764899a2da34ac90a914290a345b409a839b0e56311c62f83e3119e0dbc4308c310a3614642b1856709d64a5462b47e188924b9a3c4c78908de018c3f0484b826a0e6c23a884b10a221743ee8519231a13ac0d885ac8fc31f5c09a839b0e561dac3ee88990fc227643b889f316bd27663f0839b0fae04d43c689d916bf1cac3eb88cf10c21dac40b89d70892249412480dd11ce0ce4359865b0e160c5437a8515094e158c22f8f6307b6334c3a5864e924b3eac69747e187361e3439587d7089224943f08b559f56318a3f0c72b0fc124964eb8449188a312c06e89018d6619946a786f507b6275244cc72b07361f5c46788610ed6205c3ee813508920dbc48087710b420e3c1918899124a33344f9c09b03b522663eb872b11312406395839b0fae1dac40b813506de233c43084491202249490a8ccd13b3244c04d8d7a9387159c2b88d54924b1cac12488e706721c2c3aa851492031cac1cd87d706de1e3490a8899985e30a43f0c3e311311f5e349933e8f1311bc4eb806308921f5c3f087710b420e341c7839f0e361c7c19187890e56270c304890107c622641ce8919182a1cfc9988924938732d46108c73073a1cfc44d88db132f49e46a748998c12233c45780dd109e22043598471202e4cda3f0c7d700c61f843c4872b0892233c4278349196a324c61283e3013611d23f0c34912311f5e23789d700c60de422487d70b8616841c6838f073e1c6c38f8789113224044cb87e0934b196c93c86f48fc31cac3f0894491331cac6108ca90e6e0e742b8889b1e22236c32d877f0d66193a3ebc46f13ae018c1bc84490fae1e343bc89130362269444c49c189c61bd24d2c7110e1e1e2448087e1132f0e745c849259fde1dfa480c72b18320e7406e86b320e922663c4872b191a30841ce89008fc30f8c39588cf115e0374427888105b211d4790809b013208b43f092268faf1e343bc8b910e261c3c388839d0e5624947988b5488df018c22482750fae16d44e089c3134a0cdc2378b70866f265c4cc8337238111be3b2876916422d7c5b78249227a224c44c88811002247c23782b093871d943b481cb0b82345c9568c4119123464304913d0492224c44c8881100218b4157865b05ee26d24e0c7d70b6a0d242de85b70b7e27644e08b65138634924eccb691a52270e0e0878b13b12706224827500c60cdc4cc89970fae16d42de85b70b7e27cc89e88991002270c3b287690e9e1e348298f5f163e0bdc4e049f396c64cf469149c3965a4cf464547d780c6265c4cc83370fae) (q (ReplayFast.packedGroup 6 0x352412483990e5a22d446787fd0fb60ac413a89130362075a270c0630d5a1aac19b800909c22c2a3adc7fd109a225415984730ce20bdc25d86b30df1138627087f507361cb403180090ede1a3c22489970ff20924425824907361aac356868f1a3a267c664875b1a2e088c1b68ad28eb7182439688af0e861d6a3fcc6ad0ede3eac62944e18fea0024031839b0e5a1ddc49786ab260e1ab43b9868f08921fe42708249100a212e2e0809b116a037447387fd109a1acc32d892a900b24bc2d48b7889c31dcc35693070d561ddc49787f907361cb42248c410b820374359866709c227623fcc5a9188d1fd60048bac89e3040476b4099862a334a004c0630d56275c356868f08920cdc0048099170a2cdc5928b6504920e642de88be81331aac356876f0d1e16fc395809909e204d41cd87f504921fe445a88cf115e220c4308fa306721c24385862d0a2a196c2b187551ec634ca3fcc39b0b7e2d7a3fac39b026a16fc42889f289e316fc97340998b7e1cac6958cb118be026c09a839b2699002622488eb00120e6404c85bd100a018c35686ab066e13c447593070eee1dcc3b787f51f562e223fac92f0b524a42278c09911d60024031868f09e11afe445883c89e3026c09a85bd07321cac9a6409980c61ab4355833701321aac584409991d6002403186ad0d564c1c3bb87730ede1a3c2248099026a16fc1cc872b128a233c13a87db1ebe244a04cc92f124a0dbc2d48ccc801323ac03186ad0d560cdc00480630d5a1dbc04c8fab164d074e64288848133018c3568773260e1aac3bb892f0b522872004c7f913520f8c2de806311d61ddc0e9868f0da60de422481350736212c04c83e30b7a182439580dd116a251446784f10d7e220c430800904f24cdc28d87f51113222489944f187c616f439580dd116a251446782d91106218427849a980c61ab435588eb260e1ddc3b9876f125e16a4614836f1f56312a3fcc0630d5a1aac4758777260e1dcc3b7892f0b5230bc1b78b5489e33c8428c8247244e13bc27887f8933f0c8c90a83ab0e8e3e641b148eb80c61a3c224899f176623ac2de83e3100a0ab489e82a5054231d2156c3e30b7a224c44b8881109e3c8415684748b531d2c049938d242a16a44cc823f149600da4cfc46f00c5252e2ec877c866f1ddc19b894a91d71aac5d547fb8b7a22d23e9c5bd1009138635589d70d5a194c7cc921488df1ab45c844198b6e2d12109c6930d2e3082031c46f0426018c2e384191615018e109846f0b8e113c03184e10f16344c3c584dd0c0a158c04987d3073623ac4cf82490ff6286c6d347fb8f16137404984490d2e18243fd887d1106223c46086710d661bd437d865b1dc62894784499f89ba28546d348eb89ba267c6d347d389ba271c6d344e188de171c1a4806308de171c10984e107361f4c2dd8d47232a1c3c6a7836f19ad1f4e39685c7089e024c2248b990fa626a44758d509353158c2e3844f012626a46a191910f1a46542bb8d3b0e261c5457091f5202e27b24d4c72d135209243aa88e69353158c6a091950ad61c4c3878d551a711f4e5f8872d0b8e113c04984490fa623ae6a68a250492251406e878d11ce09d43598c8d12251f4e3968697116a220c3b588011e22196c34b872d09b22fbc12480dd123e1acc1ef88eb0df11386224806308de084c2e3844f0126306c4e38c9b1932325c3e9839d232a16ec4d487130e2a037413a85ad07121acc0e283ad1f42039c270934896d7418c37f49938bb240e24a0c32312471d2c1b3490189fa4a52109c90108de171c03182131b4613743c5860516d6248c4a08993073209246e386a10f16137422486090ff621f4443888f100219c435986f50df60bdc15980951a15416e39592629b47084c480846f0b8e018c6d1878d16d6371e1a48b8c9b47171c20c85c71246113c4a08993073209241a4872b012611244a68b830f1a46542db871301ba239c2d686b3191b196c0e28fa10ded264e1a48b2692830d2459d492388320d245c448eb891e0bdc04a82b28427240423782130b8e1064589421391d6240423785c7089e018c049892309ba1e2c3028b6b0ac625046d186090d261e2c26e8449191a287412482130ff5250626e89411b4d248e475890108de171c03184190b8e248c4c98da3873246543878d4f1439264e2e38449191a264c2db8c5786de2d124c9c78d0e56368a491c419232a315c94848eb920211bc2e388eb08322cda475c90108de171c22780631b8e13743c586050ac6414c3c588eb0126112449189931e1308447d04dc78b8e1e345b588eb0b8e113c049844912462ccc8ca85710e2616b40e28fa109b2264e304869313261bfc32d93410c5923ae4758b349a9f48541d58cda8ff71824349891f0c5a0f7c32d848f0dea1bfc04a86b305ee19c43fd82b293271824349821390fa220c44788c10ce21acc83886f4814f029c10981e6920311bc22780630126264c6e38135073616fc39585c71e12353c82d90750f1a092435089011ddf3bbc67a50758692319a82dc3491aed3c262e38d4f0f1a465438987150b5a27b60e2874f13da0dbc1b98fa1158e0efc10f83ad1e11408e82d8338a02f1d340bd855a9b4f46541128da69fdf02540ed4da78e2a369a7afc1b103a9369e1088fa101ce4d241d68da69b8f018c2378993073616fc39584491b8e) (ReplayFast.packedGroup 6 0x41ce83986eaa4db22d4304926ca103133c84053838732416a928d251115d4dfe1228f7ca2db1ca427047d78fae45b29acc72911cd4aee00f803125754cfe178823ca67b034c2f653318aea2a4a203c4ff080e0f723c4c87111b61e2298fc31d185b0cf4616833ea62f13fc391530790ba4b0a977c44907be1212961d2c30a294b9e18e8f8f1ef94b0e092833ea577056c83a47898e7a17643c452ad80b6079a94dc88b0cc14a462dc85b7191117e647088770bf149f635a873f0ef9498e35a923b9136236c3be46e9914e1ba2913c4b108bd48462eb8954a3ef12ec2eb85f4a3b321dc2fb51c189a61bd2863c749218d46462078444a31b08cc148517f881e297a8a1c74b218f103c32a507583ce03e405b50718a9e1c8a831c73f0efd405e1b78bbe9f570dbc5e14f619ffe3d825a9c0d516a53ea6255844f09093e4e25885ec831f16dc0c74f6399620e22798c02704860a2c0734f1180de01b40d74f09811e00b46894a9f86de2a7a6bad38d075606e40c283609a57054419f4d2585c203ec1884ce78d6a3d1a66dc38b071a02446584ccf811e02441c641bd837a344a658c329065600da647c08f011a079a148c2e10521321613a838c94c316e45304c7586de0dcc5634c65879e117a62fc6b52619316e27a9380985b07747c74c2989823efa611c5d90ad6468c9864b7987564e0a5a9c0e104123e9259bc27519092bce2ec856b1e8d2b5e1b68af6955b0c8c66d40a7812612bc4eb80a701cd2a0639688af116a3e8c3fe83390562025494d4a3f8b363daa50ec5d90be9267e260809b08e524be1248f768f0b17647ec475b96a61d5a2d4c5a90d3a1a6462f45a99aea1a84632459580ae02ca04cc1830ac1002600487310b8a1d6c00485c509ee16b40d889a101321cc422485a90f0a2ab498b899f139e1a3c2ca892f166e28746118cb1073a28fa497c92f16920db4540492f95e616ec1cd872d0b8a13dc46787db109e2b5c614892f03a92b5e1cd872d1a562b5c096914295e7339c1b68af28b2b16547d44a3f8e5228fa556c5a91dae0022497c125025a475c2ca8aac8b5300242e284f70b5a06c44d080990e62112461691950d1e1ab42d48b37191e28746119189073a2de22d4c7310b8a465435689a10b520e6c1cc8b248b531cb42e284f70b5a1cc48ca86ad0d1e06c44d0844918b616a46998b8d18ce2d545bc45a98b8a1cc48ca93070d5a24bc4d08c7506de16a45a44c758b8a13dc2d681b1125e16ec39687310b8a465498386ad0d1e13dc2248c75119e1f6c4278c29174131d6398836f0b52333a62dcd2516fe31d462d4c8b873209246454099801202643c2859124213b5e27b92ba9da309245ce4dc79f46369e38483389b470e645934cdb99b60e22691c74b0c2e1c8a68dc05701f602ca475cd130e3619644758f9905de0e3268bc1e10a61344e1c7838b05d60a42562c37315892c8e1cd83991645342e1b78bc499931cc435585d1232932967a98756991b0c8c52c4c85873e0e32237c71f071102660048731089213dc2e289a10b5a06c48ca868f0d5a1aac237809923122cec6498c25123231d62e08b78813311bc00484f70b8a1cc48ca86ab0d5a1a3c4d084490e5a02645938b89073209243048c5116aa22bc95f863104ea0c5490a8b4c98a31cc42e2875b990a465204cc46f0012171439891950d5a2e94004846f0b8a24bc39891950d1e1ab43558c7518a20e6c3969307089209243ad86090e5a171427b8731115e18c42d48098991722bc318cfa311020ce45af863098eb31441cd872d09ee171439891950d564c1c356868f125e11246318d2f013616a4678836d15f6164c29588b507be4762628c7310b8a465435589a1190a2d52237c009134231d45818c7518a2002439885c508de4652628c449001213dc2e285ad03621cc48ca868f0d563144393839d116a1dac42687dd175630a61ce8c2898eb002463a87310b8a465435693070d5624bc4d085a923b531d6628800907361c9c39885c5232a1aac98386ad0d1e13dc2d681b1125e112445a876b109a1f741b785a918ea2ef43ad8b9298eb30bc6148ccc8eb70e6c45a860909c2026c124865b0eb5314600485c50e62465435589a118a2321450e4c51801217143989195190a314262bc37314e9314662880090b8a1cc48ca86ab260e1ab449789a10b5232942dc8c5698a300242e28731232a1aac98386ad125e314427b8c74990b138c4764c75935e0f3c22f84a711d931462dd85c10e6216a41b78cca985b002427b85c5134230b42d64c478e921c8a5bcc8cf01361f6c4278b78985b1aac1f8917f09b214c402b848e9853026c5bcc47503b22d7e1ef81250a612d565aa8b690b722e0a5aac5c10b7634a2569cad30b7216ec5b14ad39a4617045be4a1d943a322c2e08b32943b16e42dd8b2c9437171427b8a1580c20174298466b8cd647da4f9c3af071127b6140927293b309245f744df8d5a137a4e3cf931dc526a63388fed2619265e191839092571a8444d48859da22212492c371157123ae13986588f131df43c485f48c3f187c7ac48bf87c63dda428c69f07c6416a425c125067120e61b78c2c900b0f8c8e547f9a71a20e2270c39909c11fd61cc87d289c3092447343378e1e1c4432740638b9a3cc2004c00900c61aac35687770d1e0cdc3fa84e11a364ab45b88c510136))))) (q (q (q (ReplayFast.packedGroup 6 0x51495149b9814e224c056891f064646b248fc0a7063a224c5da490984920e64950891e9127321431880a706460c4c39081c10b9224242d885e9137226b409288931f7a172452889a984920e6419c88131106247c1ef938091271c8448485e9038217242d889ad029e3ef422485d724e21824349831d065226a4359889306e223dc64d489386460c744df88929373029c3908c85121217ac2eb863106460cac38d8b371372158c10a8183215526e60e085c90e4216c42248323042a35d44dc85f70b6e2a7a6bac6930e520e6449685b71a570dbc1b98ac0966f029c318831d166e322e2b88bac966f029c18e86310382172464289090bae1c842d884490e2a2cdc4dc85f6966f16dc94892b3126a32724dcc87110de22447a2913d166e3f52475c7291915224e191832b06521c7c0a78037082207744754631990a02b42e980a7063a0ca438f83130e42482c4d081c10b6217a44d68125029e34ac2e986311372326a318c4490c121a4c12483990c620ce444988130ce2220c3599289123e196c1ef852b0a8e297a695c5d313b6326e2be91ea990b029c3909386935b174c29881e708fe26b2053c993014d31b63a48723028718549a740a7815a029c0e0938d1f56050a4c9c241132530ae69180368287050c0538bb0828730ac0538d75028630d65498371178530b61f785309857029c9058b53195d150e826854296a734ac05641bd8e5206f256bc12515ad2a7e5528371185529461b98a9e855b1ad415644e1a3b2230a1ddc371150d06f63aa84e0814f09044c989bd185a06f40e08f8f0716344c1c7801f004e0eec05381c1271a18a61b78b92814f3e641d783ad073e4e1c38e8719014e16dc0e0938d202d0eee0e0938d075e062c2e493870e26251413a920b0c5229441dd8b9094a315ac8b38c948c5316dc9488c6d192a326c95985d90c123fb464e43bb873e1724528862916a63b8c61a82a70c4e085400f815b0b3a4aec0f383b907763ce42418778986b08542ce92e71e152d4e45d88b911223d1489e8fd50892175c2d740a787321a842e481c10e6e1ca444d903911b6175c3bf85af0d66029c32c45898b1222e2528c729113622d481b88db112a175c52892cd22792b5e1ef8532937b26f4120cf0903823e3c689838f1f3209024dec0ad132713dc9c349458d1e46542d449138d263d4a3e9c57d23610a865df8371151d02b690580ad1ada318c6a68d770b6e1a5c39582a10e421c5438f831d06520c8c65a83991136236c678873f1aee07042e4919f0b62175c93e877d1af21e6635992b313ae23aa150c0ad241635b46a6872b1aee318c34b85b714b6070498f938d07160e3c7c78d13196a33c41cf8f9904820e6439f89931ac102b690592d9263e0a846b88c5d195e1e641918ceb0e42291c52181c10b9216c422487f51a5202b456b4799a4160a8498f8caf25b2482c62e82490732291c6b893990e5207049c6838b071e3e3c6898ceb073e3e6418a873f122609043cc8d5a8543482c9cc92d90e520a8463386090fa61c8438a871b0e3e0c8c61a920b18ce18244de9399038217249c3919f0b62175c5a985e9128a3e941c682ed04ea3e647f6865918d24acc4eb4945937a26e41d68b608fa7482c4de85b703824e341c5838f1f1e344c61a839f1f3209049c38c590fa613ac2ec8dc4848307041c7824107160ebc48485e904323cc23e9d20918b10a8696c931f128a0c8c38a83130e4216dc90593990e520a841cc82490ed6205c19c813104920e6439481c10b924e2413a8215071a2b241cf8912854316dc9058c79241632e43049399038217249c3919f0b62175c5a985e90892321464983e305421f4a642c9db13ba086495980e719760eb46428fec928b4b6498f920b128930563558c14928b16dc9cc872903824e341c5839f128a32e467a8249122525160e0838f04ea0e2c1cf85c90b6e4e64394860927220e6444d9389128a236c382844924221e029c8c1c1071e3e646898f8f0b923c249c881c1271a31e41c7824104ea0e2c1d785c904323cc422785b112aa1c4c2eb92b31fda32ea9cfc40f08793f5e3a68fd69aeb0c740a181bd1ae94e7627f8615188d074e1f181d31e414e6e27f9224a7331a843498c66a5b3482c5fa4a8191ba4122489c5c903821cfc18a8399150240e413a85d7122535d690a83ab1f322ab43a68d749fdb1ad493e8fed0ce54ace3c692b2855b1974152c6a10e524b6444d88c911ce229c44786e705360ac2150c2ad0cee0a8415252d9a5b2229c43f889125120a8415852518e5249427a9c7571ea64a22573c5750ace2b9a959c6ab1eb5219e433854296c3086407348a5a5662292152c2a516c11e66304872909da1e6443e880d123e144419c41bd806206f2056c5c90382114c0568cb09b8b226c46d873f1f863d641cf8dc4a72f2204439520b9f6e482a9cad095077d4e4e2eb9207a40e1e02973ca87174e059c5d7520b838217249c392e70e3a1c8427b8f09071e0e2c689802724164e4610a92baa4170ebc7cc8219245e113c4aa8f6d096a482a9c7c2b11fda1e0a9c5c4c124614b6630486e7053a0a9c96c82b08b5316a434886970d263182907c73d0d6a483c2fb538984922a0251dca3b05631824339414184920ac40a09288a70f17240e0919f0b622d4c7c94f759eea4ae20a0c801110d02b60a080ad03cd) (q (ReplayFast.packedGroup 6 0x463a47ec9df13e1235e4ad93c71e1e235c0d88fd512b64f1c39a807100de277c1b0839f07561e041b988db209e23f24efc0db004a4f341d593ca91af1d249e38fd501be036c2f687190b5a171451485c7005216cc22f85b512b625dc4ef839f0bee235c43749df92ee4f349e786b30d860dbc4f289df18454f3e51489770e6a01cc03886530cb63e429e6c07100de0d82499c5b70b7624ca4a7c5b9129d4f2e10a81c894a3174c5284fd58e9225cc2ec897693e30dbc4f249df93e213044ef4f0f86de25822a1cf0f1faa0d3c2a153c98bb224129e3d15d13194f162ec8a349e1f01c4037834d06963c3a9dfc02500324efa8dfd1bf02b94efe9df81aea7871d349784eef8bae48f2011c74d00e601c403780190046009c989855d0e261c8477753c18b7e146a9dfc21502b949ae9358756a77b0ac4122827505854eee356878d06161bda9dcc85b25f54ede3a592cd0e3e0daa9dac74b25e14c0617b83bea5734604144846ea3031aa48c04a438a6a28a451285651485419e7e8825c9e470b4c8334745869e3c8a2c2c7450b094a26352928898ab02c462a49458d2625124d6c5c913590ac634982b0a5231a4c95c404581da0112532c6a714c948fe2e1929096a717245a951ed8b8a47b28c4c72d2311250e0888942a02300d491f4f538e524c02244c0672021121e2448777090d3bbe3a68eef06ce4aec7a94fe99fd24b8a495c729125548162fa92050f014ece207858b08894ec6394889aa75f0c2418180e68eb30e5c66145858b0a1d629d6c7390ade1d5a9d5c321067d4ea60839044a48f0b9c923523da47a3b8a9d3c2c9058e0c0c14b4b8b951e0dcc5d640a5814a2e2a9d2c0e101c61b429d1ca2d06214e86046809309194e4604780930b614e260bf9312a70f05fc1b34eed99e23bb252fc4130d92297a9c0c6cb0df14d3e38c871b024502de07b80b6a5b3172496c531f8e9a157298bc71f0e2e0d92973c6490e454b6662685b12296080c07352cd8e96195295ec05f02b54aee3a69316a56749846b252a18636489294ac277055d4a462f091f4a5131b0c3434acd8e922b32908c08f01220e3a905d20b1a8e16e468e520b8b6e16f4694510d81264432904c209071547ae6789166a37b12ac2f651ad8b6e17ea5a9c1bf16a5459e27e92bc9d2742fc2d74a2d85c20b9c34341ff83fe0612023c04714593a36746819903223a4a88ec1ff0232060a886c3cf006d0436086816aa1db0c2c16450cd872643b27f6c2eb052d3e9639b905684f719bc13d4f938e420cfa7bdc36706c608140c249938e421c7c4c94f5380de00da79ccf930b613cc6229848486d30da41b04f0b8b9214140df8f0b244e16c2785c5c9189a16b422f81bf1ef506ee0dd85ac9e131d2c67887229ddf0d9c08e87229ddb1d345664dcf827600da6e2c31f064200da678c32519e135d602d90cc9abf13f46264cf1864e00da674c1bf0b61339e3a68501064e1c8a670c5d31e7e00dc09e852c999702c49574cbd82f60d82655d2950e9a32a6390836290f71cb443d4ca38ae232f264dc5c9190b06ec2d84c75830246f208ac115022e1c8a120c737048131c60fe85ec98ab17548a34c4d8b9216aa1a4c5c906912d4e28285ac966f196c7a34aeb875a4432571c6a90b9f173c8b44ae1814a0c24162492f873224ba533ca670ace15d45754ac58ade2b8a54fcd5315fe15a46b3450d80561432540ca810ace15d45534a81989a15bc5524a679a7615bc5704a63a2ea45e2501c36d153526f62ae911d0aad26e613a89a8935b07042d849a9889219da4d2c2491749264e1ee8cb0928b18243384783a05a1e0a49ad1ad176924965e38371152d247e1f18baa92132efc449c36f175920e639b88bb11b626943ab47f9881e160c22147f589ae160c9cf47af8e9619423ccc6b51dda3b8a286c01b02b6323a194c87f1abd090639e873f19c502b610e80a7814e482c0568d6d03824c7c3fc8ca8815b029c0568c08837b07049c640ad837a0c8c18e80ad014e085428641bd93263c2405680a7065216dc2dc8d19038209049c38f8f0716344c1c78219037a34e438987190e3a0ebc7cc8f310bb24acc2278d4b12aa339c25c84b5140518c65e2850f86de2eca286c50d158a31ca286c36f12490ca612080a7015a06f40e085c9270e0e2c9c684eb0e260e7c4a2931f065214341cc8c4f18aa373c540450da06e0dbc2ec8ce086531cdc3938c99194617649049038837b270c0a2c56b1a7102b6053920b028a32d44de87210646029c9058cf1015a4e1c7de836d15f5051618e8b52814f482c053831d064605140de87af195506f63cc8631037a174c0a280a706460c4c39081c1233e4e1c2d885e9135a20e409289a8837b1e6419480ad028a029c19183130fea06f41b78cd70a1a143c48447f5814e1e640568145064620e23ccc145014e0c745d84329865202b40a280a706461c5439081c10b92467c2d885d7089220e41b78cd70fea24d466592b319d10ca60568145014e0c741918c710e76182434983290e3e1c5439081c10b92467c2d885d7089224d495a87991959051605388931372247c53185d306461c840e0919f0b6212c44d6814518e9298e48f88932416319c1cc824914c64e6453389b90ba6029c191832b06521c8439481c1270e467c2d885e9135a04940a78eef006e16e42298d3294a3) (ReplayFast.packedGroup 6 0x1ccc5c58571152604d410e8a6ea8cb0a2490a4ff79fee18aa967c7750eda4b3c073546385de0efa997c83d04560b3c997546185ba0b3c719545f845651761678266a2bf428403e447f88fe0fe207bc443088a03dc240915e88cb105420f8e3e813f03bc4948465013d5166397873328b1516ea2589389eeb1a4c7ba5459994e1cbc3988d3f026a2dea7b7c76d0ee61bd45b5944b0e1e1c4c7b780e7096e155aa2bc0e30eda1dcc2558f6ea8ab1c3c38981fd03f2156a967c5e5259d514e39787310e66327c572812d16e951465ba81311675513e09287750e621ccc64788eea89b1c3c389840b0aae12ac2224951824a1dd439787310e66323c4a88a26a8931c54a24544b8e1e1c4c03780730ab9512690889b6a88f1b2c328529f8d3e4a7aa22d2470de9510e2ba8ae896ef328432d872f0e66510c09a8b772425510e32d8b110cba2ddc58a543d82622bfa5bbc70f0e22103c32787130aae12e42ae82070caa1db43b986cb16ee50f2a20c40b0972155a534c65b0e221c3c397871314d2103c9d9855d0aae193c32a808102f605e425c82f11e694ea636593a8a87f1b2c37b40f781fa03dc222543d80de04943ba87310e66039c79a8c8f02f623ba650c65b0e221c3c3b6872f0e621dcc389896f17de25c45fa865d17e6103c2ae864f0aae081c25c86cb01ce2dde27386ff0202111256dc73117d529ee3988733156e29ec09a8ada94171dd4389939093971cc43998b77194204d469b49398e621ccc5058939026a272aa1dc53b0a7239327f2c0f51fc950e63a5836a87030c5c13b8380a86f1cfc1d0839724ed40b68f9902d262950d635494338c261a1aa18c289051a096aa17c44922a150b617b8fbaa25f1cc4897542b85de3f74139823b067950a608a8036a84f4584a12d3510b554a561ca9294a847472c9ab5421850a0e3a05dc05701753bb67768036a48f12e49235073a0e618caa0fc45712a9507625c84b122a148261019208a83703c437193e4a7df4fbc03b541989ea1d340bd855ca30b1cc42e28778816f174c8c2404f809e02daa0bd2970b9615eca0ac05f0a55504e1d0831906f9504635a8672a513184c944540f8226045c2d6540d8ba614c2a05c6c322a150261a59404a80f024417693a8a80b0b6c135502f84d640bc9b4540388a60f72654c7191951500625192e8a7ff158c32d87551ed62fa29fec0eb00f54fee1768296a7f3174429953f78e5616fc44d53f59d823ae476184a304560f0c7f453f3981a26945dc4f359e6a039a9f8c2f30da14fbe7fe82f8a7db0f1c24d83fea7d7163c48353e9823a062a632c4a718c90dfe18c837ea7cf080c0e44ed58112021c76a4fe585a63f9479147f3845a0a6c3f9482b9d7e3acc75a8eb910563aea9f2c2cd05fd4f8e11c82e904e507fe08c81fe9f1301447c453e180a2056a9efc259215a4f7618d805d067d4f6e97287ef111a197a128c25107fd4f66007801504c1112e372844b12894f5e1df93d58ede0b0a9e9c6ad05851df622b91608bbb1ae42ee877ca7a304440c352858bc64a142d5539595d64e548bc53cf8e92103c32c53cd8d8a433a9e5c3731831495624984c88f0f155c2b0858b0306447407192550b6516163c38584a79316ec49653c79b8a00dc09b833ea78b16fc097851a9ac713b42b38d630a294ef632e869926e31ca482b870111c94dbe0a585930a5d4d4e0a88fd087b71c742d685b107b6489a934d2690f014a8639992a0a6031a9c4e743298d6a0ca498a526da37e47ca8f3c3b1077d46fe1cf9300a3331744247518f8c2619428c2cf3f0a5543a64a486c50d09429622e85aaa1471a6435a8fba8a0314042ae506d8c96110a80dc39711353eee3048883112a4ef43164d6f9ade19c27dac06122193cee23d91e68beb21c446d85f50db21df2799c72924d93c6616793709a6735dc34f8d329e1f07dc047810720353bae07a90a49d2b01948364a57812202341608956940f08c413949f1869e42624efc4a121fd26fe24a89478a7643fa081c10300da0824851494181220ba4073492989360f1c202490583e643a247ec68123311f562e2935283bb25cc9e381dd12b60dcc038806f1e1e0d841cf89770ac6176482488e110ee23c410a85f70b76246a2a1c6132301077606f80db0bda235c4bb806f00da07740d785430faa23f48ae891691fb15b474647d59f6a28d22a1c06f00da06bc2a189050aee3a322a1c06f00da06bc03980710ad63a349e48e951e663c649b78eea8a7b07044a341dd804a00648df897701be036c2f6807300e201bc012801909ee17142d6918f22ba23f439e87d513b615ac79d8f331e3214f42a189bf03ba277c0aa47d5a2ba13dc2e285ad12ee1f5449481dd129924a68ae9185036225dc09285bb07363dcc5038a570d3e3eea3eac73d09ee17142d681b1024a01cc038806f0ad63cec7998f190a7a150c49485bb073607543ea85f6925301c427b85c50b5a036c037802513e227940e48941125127c6012801903ba055247ed15d09ee272c51a88fd127227944f848fd89ee272c2e285ad004a00640e588fd02a9463e27b80df01b617b42e285ad12ee235c01280190bb2272c8c781cb02aa3c5447e8a34a31f13dc2ec893913ca4f241b98fb5278928a64bb85770ad6158c51489e51209413e2dc889a9fab128c1158fe893e30dcc48249e58ba6))) (q (ReplayFast.packedGroup 6 0x27c9d9809f0826012449c895d0dc238ac6c5803d1f4e103c71346e18e5e1cc439986e30dc2397c6ca858303322af45728af70b6e29a204fc41312a2012449c87750eda1cbc39887730e6601b407f88331cbe38ac2c585830862257471d86db0dc20efc73381fb05e6039c2598485241629a465a809f193d29a639787310e4a0ccc9188af70262351a419c413009224e4419858b1c5a1b8c53448338826012449c895d0dc61b647198e2d01fe01b4209895100921dd43b68773084a10c41df81fb1c4e0bcc07384b3090a38a471283e7892a1cbc399804b0786101441b883308c6324c56c813107cd257639787310e6632eca1e8d52808f104c02489390eda39ac731858b0b06257407f84250862393c71f83bf078612540fd8405044e20dc0e587b1008e410c6dc495d8e5e366c0cc8a9a92b31784302491fa88239b247bc70f0e264152474d44b219e39b241cc4b721611e1e941857e8827104c3c3858b16851e1e2098215043e012449c812528b62d0c5bb87871cd60dbc41c817b202e04d458248398e1e1c4c7e647879c5a397c3b683bf0ee61ccc4af87871eda39b437d86dd176d1e1e38787131aa9104e024893911d2104c3c3836f1522512c544944f0eda0efc0fd88388f0f104ca2780490eda0efc0fd89390e6623dc55b8787155e20e61d88839044a4b3a3c3c3450f0d104e49c804911d2513c3b683bf032206646ef8d9701fe104c38787131aaa01bc7168e5f1eda154c7368e491e46201c8188a3c91d3012449c872f0e621ccc474859d043a29ec1b98c95025e2cc2474c8e90f0e1ccc1b98371174d23a62c1944f0eda0efc0fd839f0e5e1cc43b98733076220e40cc837312ba25645d6895b176204bc581821901ce124447486ff242634aa474c65b08763f6c91e8d9514ea362a41cc733150e1db41df83b1289e07ec1cf87110e4a1dcc1998335123e04d454a8a9311e229bc2db8219277a039c54c90e9107223a46d64d2b9c62398c7ed923d14eb177c7f2491f8e621ccc5c5404992721c3c38a87310e6604140248b43123e0ccc19a8d830b16160ca278d89077237ac53a932506c6422c54a8b8b0eda1dcc6958a990d921bd2695d3bd0b6e2a4a53ac36f0e2a1cc40fc820b237629d409a8d2a9bd7247c6c4872f127201245a18d830b161cc457281351506513c19a820b0f0e0ee42c581050e1e1c54399836306ca422c2a4854b1bd642e4118844100c209726f5c7750e2637ac6fb877b1bf612cc2d54d898e5e1cc4098837317e9360e19a8df51cbe386c4a88d89217206946c14d89a8aa512c082944d1442422c71b8e0b0696362270dc3351bea39ac8c890b9042a2dda6c4d44b1b2e51340798f1f212a1e8c8988e1a923f2d0c0248939123d360e388870f0e264c9c207864f248e158248fc91f0e5e1ccc5dc491f820a1cbc3998d83289e36247b79213150e3f2c399873117161dd43b981991b3610c48218e3f091e247a7e5c73317653dbe387876d0ee61c4c5b586f51ede07f40fc90509edf513c1dc81050e2a3dbc8dd86c921613dbe39992f30d923e826c4c72f0e6639aca2a8f6f2425360e08287150e5e1ccc2c58e6b28aa484c1dc8f6f235628a25a1c73315b62eba4e5c13113952b6e56d8413026a2a4410a8b0c93971cbc577821528b101261dc80491396063449c87331686069c0d28d971b060cd46fa8adb04b204d414c82bd118b23146da4d838e662eba5a1c733175e1c54387836513961cbc3988bff06de335409a82151685272e548841395b61ccc0988bae813f0f8c64940498e1e1c5438983b9009218e431d83631452027c2c5944b248e155a04fc70f0e2a18ec1b186390eea1ccc38992f3248e158488e85ac80930ee408289390e1e1c5420991ab237606041b1944f05c6422c4e580491b0642e46c4404980de513c49c80491b12041438787130876410c2138e5f0aae39249678db50962089c72b81cb013d36266cb8d9d1f9636326c1cd85087637d24e5d44f21160b8c0378491289e196c96789cb1dc61cdc46188770e661cc45c58a35033200f45438a95152601f419985b70bf61eb49de934b01e6215c34f84c8946b066419a8a86939706643978a9a8827041449c870f0e2628a4209803d0332272c72f944b28aa03cc03c87a3106a103c2ab8e4920d612c44948e56939724e420981990b161e1e3978733150e4c9454d44138772272c21d8a350826108c388870f0cb1104e0fb8a29020a1c4438787730e264f8c171827321161a1c0188035082617a43c34a359b1a1c54399838b1b0628d49f188ab1b1236141bd8335175128d66ce82df1b0e28d43e492d71b023f2e2a4877b1b3128d61a5882d1fe6432c9918d89248636124e5c70f0e26365c3e28fca92731c3c389856328ce24e44e59455043e28d40bd9449081e155c2f4906b8e22039c835908b248e4f3a835c7110e1e1db41df8f6d05de196280bc72f0e622fd439890170e621ccc5d64a358ac61c3c38990aa94531c54016809100360234908906b0afd272ea33821515b651ac4e54939a8d6158c3978713289624e45148a349397272c2b89458a8df03cc0788e2aa8db422c3284269845609a2a35c22328cd4a9614083889da33b4460044778d3e11dc952863293b327643988b9893b31cc44ec5467833a519aa34c73117d9519e3978a9b28ce1ccc54354678e62) (q (ReplayFast.packedGroup 6 0x159c5fc499b8a7614dc6f049959bba39246e4943b1271257623d89d692a34824004493f838a4daa49dc6c3231d24de9f19288926316dc2dd8b0a925b32940734927823e0722490c6a5145a1b1c37b491d89ea311a332c1510cc9240e4cd89c5072a26523ffc1350a3119962e98c8e8aff15fc00d802d12ba254452a457f95121c9c049808f11f215fc4818d5525061ffc65d89311242247427e85b30bae249c33289c913a215c449646658126023c27e85b30bae49c43bb878d0ffe23e454487270cb624ec49b85711346027c7df88db09761994986493b8ffe23e45448727142627ec69589aa926f23e44fb492791f224dc4fb893e9243249c1cd8920924f249c1ce8994923b2a2447c857f1aaa240c9418cbb1262360c51587ff123a32d44e6491d91f224c449d891d196a283248ec727026a269c48e89f8927723e449d8cb58bb227da4d3c13523ba243469589a6945727445098a2b13f624fc4d584ed026a3ebc65a49f78e4e24b649685b90b6e27da6c4c5b92715360e6c185670ae228aa6c1ca0d0ad6284a2bfc5c70afe088c6524d55844615fa695d19d196932ee10a857e997313042fd4cb58732026c09a81da926f23e449b808f0ace15c449d923f127d2a061f1818e94cf13b42b3851494ab096c89349ff84ee46ca498c9310b7e17042dd89f71366284a498c9370b7a16dc49889b3127d24861cc892093cf1a3c8818a5493370e4c1cc899a9313006c016825c8fe703d43f947ff93fe1ffc5cb495d92ce26224a8d283120726049408a888aff035406580930056006c04788f9196a089c0ab85c30b621c8419f80d5019632d40478093044e170c2d88713005648fc0c280d901ae15fc8b492830d521b4455787210e320ee41b28cb88aff23e465a80d50196023c04982270b8616bc30090c1003600bc2bf89b307f2032c00d865b14cd15fe0658cb501aa089c2e1808f012616bc015923f030a16c438c8721242215fc47c88ef0e3a1804860801b02ae0364046802d06ca0ee454089e7090e4fc412f8a890e9e024432d864f083625744a889031ded2a06065802f0036196c1fc8a67a00a111a4a8c0d50056061404980911d1a2a045338ee512a132d610e8cb499731c7438c80d7005a196c1398650996b1724652c0d901aa024c0478e9299270234048876f058d2e26151829f1de52dde354910281bb1ca406e4b6f8d5e3d6a5a1c09301224b72598c71b0e3e193a52dc69914b52b6e882868895132a244c84aaf811a006c048802d04ba0b02544c65b1f6529ee0d981b5200129d64b3857e92a30234048895114ea39e414d8e7c94eb0a7c1518e9a94d31c6c9b9488d8cc622343f74a579d6e189c7604a258bda170c2d849db812248524e5c4f50af615724b3c091011e47324aec98314ae09dc4b349519cf63a641548ea0929b13f42d9491f8066140c8b08917a7ce16aa47bcca5252123a65ba85b71705239e2dd85b716dd21d641982851ec520ce01b81c719b51b8622785e30b55104e1448f1d07cf0b1c07d80b483bf3df48e2805d2861027e1ce85bb1135012634c8f9c808f24e439787310e6601242098951008e027c370883312ba0f9c64f8abd032206640978b3b03be397c21d8d9483bf1db43978733043a32bc26081df28aa365c07f8875077d077e397873319261dd43b98713087610bc6c0848f0a92077c2d643e79272104c02386e1106623a4199895d0e5e1cc4392821d07ce397c21d842f1b2a38ec0cc8ae515f62bdc288869924610f9e209883311d2082c10c821d00921db41df89171272011c04f86e1066a0ccc4ae865b12a21c4439787310e4a1dcc43a8423087610bc1f3891f15ca2bec57b88f70b6e239c57e845101ce4adc1798686923f1cbc398813117e9245e3978731122e04c451243e788261b84419895d0eea1cbc3b9848511ee06646c78d9307ce364247bcaf709822b6243ac70f0e2638b4a2588750dba247c07348e98e5e514c0988135150520ce370809f008e104c02489390e5e1cc441988e91aa604d410a8b8e91d3027c2c589390092104c04f89510eda397c716945528961b74736821f129a0efa419c951043e20ca43ac0e501c2397c71686dd11d120ce3978733196a32ec34c8731193e276c388876d0e4a1dcc1df8223041e08546578b3b0b6e253441980e715d64adc1d88c870d0e31e465c86b5286d20ce399872f19761cc464f85b7196a196c3888773081623dc2eb84b10bee1a1443a8cb91ea6428c48c46e1813e104c4a880490eda1cbc3b987330df61b844ed8833077e087c107894d85e63db407384b711ed20ce398872f0e66327c3b687730df6254455e812f16761ccc39789db0eea1db43b983bf0432082c17980e71292452a370c4130e5e1cc45fa84130e5e04c409a86e115f608545c446e1906604d409883350eda01243b986fb0d66027c023865b08261dd439787310e261d942db85bd0a2218cc43e888f129a1b844a284492276482c5c1932903be16c24a6caf715b2475489d8afd08922512419c13502620cd4199876d00921dcc37d80470cb6104c4a8872f0e4a239c370891715062bf43b683bf0432082c9e646e1826a1db402487730df6104c4a8872f042a25345c6876d077e087c10793cc813f1cbc209873315b6329a023c4130e5e1cc439980471a7e272c65340478eda01243b986ff008e) (ReplayFast.packedGroup 6 0xbbc08180e71d8e12c42368eea9dcb0b4c251834f04d63a6e3f587ef1efe20fc98c816c89e339f425184331d8243fc41d8f7f09e2063474d834d1d313a6e0b78e1b83e23a62278c4331d82128c73e843b1d9243fc41d8f7f21723adc70d84f1068a0ee475f819703e205ba70dc3fb27e9132607f900501fe10cc7608e7d094601b401080531d6e386c75c843b1d9210e487f8ec7106e40c436e80f52026215426484cb08c2119c2f98ecb03fa12c491389410cda487c75d4e1b9c3620f47f992e48cef33e476781a508663b041e18e9b1cfa128c6d08405107a3fcc33b8ebd21721f1475b83450e9a0ee475f82df26463ae41ab86370e46153c750c77b1d9519de76784a31cfa03fc0d284331d820f0c202903110aa12ec0fc86770dba03d47758ec90996119c2f785f3044e3b2c2d3859f03cd39f629a8e7d1d663a6e0fc8e9a9cfb14ec73e4e9b81fe069488b81849cfb10ec76446bf8786125412886271d7a1b8c35f486b81e601ea35fc6bf07fd09460418ec908623b041e181ad092a42e475b8a57009a094475c84f1235e0ffc5d98a95107a0dcc94d47e581063b242188ec1078606b4767880b0db23af485c8e7c8107020c1fd85630cb612ec21e408380aa1f94041849510d51f9602a84951d9e1f94435c4030a76402475947e58db220f42bcc88b2265020e2bf80ff00da125441d883d20623dfc7f98855010615e475e87e51d2515e607f806d05ce491c51080e721623b2c75f81f71d6648ac1a68904810720ec43580ff09723b2c29b85f30eaa020c2bc4e9987723afa749c0f50dc6132a3f2c5f31d9607f407382cb05da0bc475d87e51d7119de405843b1d99176e76484311d810a7625188ad2056100c14e8ec50bb619dc7654e7d94ae487435fc6bf0cbd367e03487bf04c2211400a844c9a27022498e4cf988723b1a632c01525c5288e07a899785ba5002436c47918c9210624d84951d8a3b1c04981028f4f02f498d87ef105e1e9c33788411d891e9e36d857f059e43cc24c84a51d8e3b2c4368005045e3aec17581030f4e39d2436c6db059e41a41334853859e01a413087bd05fa08a4117886d05323aec36092191f3619b41c18d12908307a406283d5097648d425780730db60b3c9178ebb26361fbc803882f0f461b0433689d708f23b048aa84211ce90f5636d80c503d20b3c763880b1d8601cc25783d510a63afc420922f1d764c6c3f78857105e3bac36084610cda117a429c1f503da214c76548419d8e202c76183d500e61acc17b865b0df21b6c06281e90afe0b3c6d088411d6a07ac0f78eb31d96154c2d1859f132e06140c4801d068a3c2413586130fde0f6c42b84611dd5265e0d382211ed63b248eb889d9e82304a420c0c50b4e3b2c0f98eb3023208649268ebb26361fbc42b87b58bbe132a320cec7059e13343da84950932125c7618ecf06aa3b2a266c001001a288a1aac1fd096a01cc32586391d723b34167857f099a3e040738ec701fe39d41e683551d890f3604584930f690d5631c8ecd01fe39d43258eb903fa36841aa8ebf0c823acc1e683511d8250147fc91548c831024207857f0c8201cc4208345280a401c3d1906f00f6063401c8185023a3c221aac40f01fe18e40fe84b51b4228042f684470b4608841e6864706aa0622423c7451d65133631c8ecd0c963ae416782ed0d9e3aec044822f263609843f7885703fa12d420785ed0bde180476386e309261334762846113ad20ae05e81f11d66154c0ff818d034a19e68378e74879b0f343258eb31b42167c42392270b4e19b4340867920fe20aa423c59f0c963ae403986391d9a15fc9238ebd059e3684230847d08f23b1c07a86e320fe3afc0f8884710a7169c75a48479d7e192c75c8417079e07f46d081b110a6154c4238841244e1b0c3408ebb132e0dec67c48538d2a106c73a48478c8201cc1e7809307e6103c42085a31e1121060c592d30236191a34aceb32472421233bc4950d2a2274420903110a60ffc77583c1002a0f0c23086771d811a56258809300e207a416986dd092a1b04336869507fe40c442a8eeb08c2489c2d380331d6a07b40f58ebf1d660bbc1ac80e7043e060a34acda107820f0c9138ec10b8e11f42d38eb503da41fc75f467790163b3416986dd092a489c2d385a30cda3ad484781ed03d63adc75f8eb30cee3ae436090fb04cd19de36e80f506b240ec9f18eba853b003c16986dd01ea125403587bf20f2215c41784cb0d8216e41e383c30796003c07a849500d6367c34a8475108e213444788b50cee0a7417e480b9e460b4c36e80f5092a201c401880b2062210442b921d08063e7c77584cb07820f1c2ec866d08c23b149138eca9cf720f43d5909324391e9e3d3807a9cf308bc9714e1b8786128c2024deb893203cc36e911f20dd279629689e502bd378619e8fd11aab01740ab4d2b955632ee3518ad4996b1a7c5514c8f8aea15dc6a04a8999e246ea52ac1810e9a156a0ddc5c90375119e2368eff08ce3b1a236c46d08c63b12515c0f31f0a2742509c667088928366c7847f1b2527ee399823104b927e603083f8914703ac45149f783ee07f42d6447f80b61cc423f415d80be057223fc3cf08fd27462319254939b1cc400f90ae9393262416349c58f5201f24d5c939134f1cbc4d394690ace301a4d3c72f0e6215942b58bf49347)))) (q (q (ReplayFast.packedGroup 6 0xfc43587ad10ae1e8c41a80f304a23b3c36c84cb1f4e40ac76284b10bb23b2a128c03f10d61e8c41a84b3021f40ac7624103878e0ffa07ac34d1d65020e0878ecd07d23b0c13c8ec904a203d475f875501061f14759853b069a2f2c97f8bc08107043c76682791d921d541f48ec301063b1c2168ec104a203d475f857f00da0d142138eb714ae040c759835f0ebe3032081c1f10a76424c08187cb1d7a20fc17189df1f023b2a213c25100a608c483343e984a2043c766857f01fe109c0fc83e91d8210dc75e82e3211609e445984af1d92121c23393fe886f0bdc2138251021e3b3413c87c51d920d7c21087550ebe192c76386f91d9e1b64609442784a203d475f810f1d9a3acc2138ecb0fca12d4764843b069a10da21dc25100da03fc0fe810f1d9a15fc07382f11d9e422c75e87e51d9203d475f881d100e20643e081fd03e20d340cb8f2302de3b1c29a8f1e884f10ec213446d8ef63b3a21dc64b04a110de0cb8f86884f3b3c12880f5084b1dec75f43e988623b240878ecd085a106c76380831d85094675c810f1d9a03fc1288ecf07d23af421290b9200a3adc02a8a5727b61b649fa84211d8d10960878ecd05ba06340d681a51d923acc1a7842504d50fa60878ecd05ba1b6c13c8ec907d206947598755069e223413543e987d23b0c0878ecd0db640a420d8eb714ae4f6a128ceb9021e3b341288ebd04f23b241f48ec3148a3aec21390290836295c4204427845e0b3c0878ecd031a0694759834f04da10963f5881f1f0d0fa60878ecd04f23b2416780831d8e10b476083e9034a3acc29d834f205d0fa60878ecd04f23b240418ec7085a3b041e182cf01fe401481480391d6e295c11583e884f3043c76681ad086e40a476384251d6e176c7614251821e3b3413c84371d8e10941288ec284f30b9c75c810f1d9a15fc07f827907720d8441c84c884f3043c7648ecd1ed60ee475f834b0eaa2f2a087c4271d8609e40878ecf1d7e11b475e843308763b04764863b1d720d2c26487c51d6614ec0f890930f9620fc9b444c980da0d840fc81a52012006c00e924719560612236c46d092a33e2236c4331d82132475c846d1cfa43fc33b883d1d663fcc417410f84f23b3c179810f1cfa03d475c84331d8243fc41e8ff307723af416786771d6620be3e281a5068a40a49918eb681eb03d444446bf87723af207ac82f01fe40140d68ec920123acc17781fb00da196c2bf80f50eaa039c76184910a76020c7638f81085a3a6c765937b107607cc7bf9093068a281c52b8f6b1ac1176e35f80830bb520be41788899d9a18fc31d8ec304f23b3a417c2ef003e09cc1ac8eb3068a01b407f81fb0036039c24880551d82014c75b80f51d861afc1e18ec707fe3e0441d84371d963dfc76481f3212503d603680ff03f615fc17780e709523b1c25b8ecf0db212d4765849107723af407a882f0be6132c4448854a147107476350938a76065c0b74a45896e03fc0368091256e0bb475f80e721620b6c0fe81f71d663b2c1a8922b148a1f247f9826a948b2914417c4251d911ede07280e10ef63c7c76546c185d23aec04482e31d7a0bc47678067059603d424c86dd0f7e1edc41787cd0d8219bc3bd8ec51d96169c75a922b211f0dec0db44f183e2019c1a8800d206640fc3f484f0801b002c00692f8a1133acc1ac8ebea10b08b416a8266a0f342242f6506b83063aca834c2cd05364fba81dc83520754156759819302dd40ee32584031d854006764865b0ebe067c3aa8a9a9fcb12647634fcd84ca3ae27e5c66d052d004e009801502d61f1c1334faf907620f47bf8ff302d600441334f9f80da04040734f9d834e3b227c2c3ff214241ba7b7c08905ae40ca3f6c06f06aa1fb476343558182031424a8493092e12647618ec51d963b3c049924706aa3af23f6c345031a05ec3f68ecb092205dc78fc6010bd91fb606080c7094a12847678ec30842192c20a8e751d723b043f68eff9ff209aa77bc4ad0bfa17b2779c3d124513bae0388da100ee01e475b80390462010401b83d11d813b960c6819f20ca3b223f2c06d01fe10c40fe8ec1084a10dc7618ec70786125421d8ecd0afe1f9425c80e705960bb41788ebb21c63ae2236c2cf05a611b475c49bf80d63af407a803f00f61e8c41a9007137e3ae4167822b144609b47678345097212cc7658ec524a624a40f981ef0a6a3acc90d8eb4937f3af407a803f00f61eb442b87a3106a124407a902b1d8a12cc76786dd053b0a7426548419d763adc75e82c105362e7a087c4a110823b2a081c9bf1d72065c7728071107620fc7bf87ad021e05b40b78eb5000602f40f881f3011e01e475f8ecb1cea0bbc07f84c902063db476687e51d8d3b964df8eb9032e3b9473a80f100ee1e8c3e0816d02de004c06284049dcb3b9426480831d993b960388ec71d36128c24d84a11d9e3b1476582f101263e0274dd0ff085a3b024dfc197059e0d3c115932326b63a6a33bc4c91d7210ec2198ec91d820b3c0cb834f08723b1c4df883b107a3dfc7f9816d09e3004413644c984f211b631d8ece84f339f435986771d6613c475e84c9031a3b9475c82d3094603fc2198ec121fe20dc41d903120263dfc42a846d068a0d349f18ebf1d7607ec1778fdd04e63adc114829b21ce09e2236c06d02da05bc91581e903e207cc0478ebf1d96) (q (ReplayFast.packedGroup 6 0xd76034808703de236406483450f9e0edc1bc8a6a85bf0d749a3426186be3ae435f82df1d76124403481191d6a021c06182611d8612d425784b71d963b1476781ef22c619bc3df87a3108a0f12130c35f1d721afc16f8ebb045e124408c8eb5010e030c6328ecf09723b2c0f7826098cb08bc24881191d6a030c97187ef1a2620fc0f78cc31d960f1c2588ec48d7f062475f80831cea03c435f42df89220d7c75c81191d6a030c16f81ef1d9612d40418ec3089b4ba473a42df89220d7c75c806902323ad404380c301921ef481987bf0f9e3fcc818884505be3b3c22684af1d863194661c49107fd113608c8eb5010e030c248835f1d7201a406487cf206640c408580311d8a330c14b837914d61132661cec50922021c06180690f7e211481990410cda0f12226cecb096a040e0818ec2878b124422683c7078a3b0c760841b082e39d4487cf6b20dd0b7e248810b006212dc25c84b31d863b2c7628a6b078e0b7a0c4c35f1d7201a408c8eb5010e046c061810b00620e7c0f681891442330c3e78d9f092212dc25c84b30f7e3b0c7658ec5108a29ac1e3837b121e11326cfccc30f9e062451081191d6a07b41cf835f1d72021c08e811b018600c40b78da10c8e3b0c8178ebb0c9a3fd433686811d963b142508d9ea05f07b4085908e9feb193433f86810e461d245124fcb88be171c2d64cc38312288408c8eb503da0d7c75c8069010e047408d80c31b42032466184950c8e3b0a661c18902323ad40f6808701860d7c75c806914420324015802502de12447914a21804a00ac0b780e9138a039c2568ec683130094015816f1d9e062407489c501ce3b1c2558ea0921f19b43268eba8fef154c7504391a1ee09b20c4cecf023205bc3fb87170e921d2c0c483911d9e0e7c019801d004a00c43bd8ecb121e12c4a0e868d0d52336c147490f804a00ac0b780e7044217b21c8c1191d6a0e7c1af8eb90236030c018864d1d760d2c1c847f79d9e046475a81ed073e0d7c75c8069010e047408d80c3021600c46d087230c26193475d822f06f61fdc13e866f1d8a243c35ec6bd0191243e0198025005605bc248849908be420476347f782161fdc35ec7cf036d19361c58296872307b41cf8069010e09d41bd90990722330c3f486bd20650d7e08c8eb5010e047408d80c31b42424c1a2835f06b21c8c75f81ed0c9a3b0c035900d0c263b3c487925d09463aec1bd8a211f371ef441690ca9443497475d8025005605bc07489c501ce3b1c253908d1d891936849811b023a36841af86450e4510de322864d0e450b7e22683791f950b66404867681870b2c0188ff5018609ca0f4c16f120a05c476585350a7617b42ff8ec88187030c7678ff51b420c9c81740c39fea0b2c018827305b23aec1698ebd05be3afc0f48ec31fea031c06180bf02160d141ac8eb30f8a064c8a781691d823dfc4ce87a900ee3ada0f4cff50c963b3c16f8ebf00560b4c75e81e91d8a12bc51041e9886e3fd40188449219e3afc0f4864b1d9e0b6475d8f9b0d524542867cff505be097a0f4c7c505960094015816f03d23b1c2548f23a46a039a0f4c0c3219e3fd41ac8eb3068a042c0c981691efe1ea48e281e904bf192c76741e9886e007401882d91d760a24791825f03d1433e7fa82cb212700c413944379fea0b2c01882731fea10dc76782d91d76497416f83ab1d7d243e193811906b20e2a21bc437096e3b0c2598ec5078e12e47658ff5018e042c019801d004a00ac6d083ff106e1f344878379196229ac80681211d69243e21b84b31d8a12e476584b71d863fd4165810b006205bc14b8ebb05ae3afc1db890f068a41164638eb2886f0b2c012802b006205bc0739045052e10dc75d5045805600947fa8033003a3684658902f8a0a403632192e6944300945104ff59d720b3c75e8f8785b63a627b5c19f1d91119e16e82670fde215c2334f558932128c24f8ec71d863b1404988b29e47271403c4f1f80d208bc04489c506963fd484c8eb50fd241847b78ecb03e23acc08c8ee520dd3a6e75d91211d7d20e617088389cfb0b9c8224cf98fde401c41f87a307fe001c03e4cab85c60c442588ec5205620dc4218cab119a3aea655c4b11d8a40ac41f87ad138a0ad478b8eb684f73aec11482d904f527f60f88264938b03cc3e2416f82de1f12444c41f1d8520e615a89fc82df05bc75c81f903ee07ec7598eb51d7e0d4441c88891eaa3dfc00289c494af08fc14b4a4581e21f12446cecf0cef0b4c33b488983f207dc759900d1d6905be0418e75107205ba420c083032639d20b7c1fb1d7e07f4765884102de11b2420c1fb1d7e07dc75a823b04723aec1c8837b041e2a2a0f4c03f1d6d05be070864b1d8609cc1a281e903fa3b2c25081f91d6614fc0b787cb107e1f9241cc1f9105f064c759481f894612648518ec28fcb14fc20147c5810639d23dac34d1d7d1e9e15a83108cef1b6c17f45db882a3b02264c0730afe039c91782ef05ca3aec75c8ebd011208bc07887a725d5119e16e8491096a12a42578ecb1d8e3b1407987b5079910ee8af8402886f0b34216c1051d79109e102818a87d315fc1f48ebf084e3aec06380bf0596042484588b3094e3b0c76283c7010639d49f183591d66064c7c243e985a20b7c1f44427859a0b641f4cebd1d9e0424256908a84f304148584251892a) (ReplayFast.packedGroup 6 0x22c75d81e91d8905ae3e28a4502d507a634081c7052d05ae0348eb3018607cc1324119a2ca4f6420240c98192046208dc4952469032608d8ecf01923ae40348eb303d6030c015816f05ce28840b58f9f04ca39d20b5c11b1d9e01a475981eb010e001476180670186124425984b90f7e3b14765883f078e14fc202411980d23acc0648eb9069e04640028ec3004a00ac0b781e902d63af217ececb1d9206de25c8a008233046c76780c91d7201a475981eb02160bcc1768ebf1d760dec08c81b68237032475c80691d6607ac0028ec30186128c1c8811b1d7a291417e835106be3afa08dc391000a3b0c0648eb900d23acc0f5810b05c20b9475d8ebf06f60d4408d88ca8723032475c80691d660e441a78122872301a475980c91d720d3c17ec0051d86128c0348eb303d6030c04380670f7e20fc3de8ff301920e4475c4123800a3b0c0348eb302160094015816f01d227140738ec70956129c76588c71d8903260d88069006203241778273064e1414091416b80d23acc0f58087018640943e240c980d206c49a78031019229140b540c980d206c49a78031019205ae75e9059064e0d92064c0691d663afc0648ecd0c763b3c07a80051d86128c0f580c3010e042c81f853502d614ec764853f1d9600c41e28ebb07520de4147925d05321aa4a0e80051d86128c0348eb303d6021c03380c302de0bf436e85ed0bfa3b1a1d4c0691d66021c0f580c300ce0ea21e2c0691d66021c0f580c300ce3e6a0b5c1eb0d821edc76340c99d7e06c40028ec300d20094015816f0cb605ac17880c903d3124424a8f22819301a400281b10cb605ac1788a211d6607ac0438ec300ce030c08580c91efe03d44828ecb097207a20b5d34f1662193c38e8122823b01a41a78eb2800b00140348eb302d604721afc2e505d63af475d8a451a2505ae0b58005068a01a475980670062192c31f905927c609cc7678ecd1d7a3aec17786db148a3afc0f8925f06bb20249f2416b800a01a475987b502d639d42488025005605bc07f80e705e63b3c2108fe482d701a4759819302d60304837416b800a01a4759816b1d8e097c08e416b8922042c06280691d661e8c3e0816b0a6a00140b7841d083e3b2476685391d960d5475e835d09ca17b21aec7ab10121e8c80380c109220d7475c864b11190d7600280691d6600940b7835126363afc9178eba86ab01a47598025005605bc88481091d7e422c1a88eb88243169c762411d869e3ae2002c0691d66019c061810b000a124425a84af095212dc7658ec51d8e3b3c0f9808b138a1efc81f88570a723b2420b84231d823b3436c89d0800b01a40908f7f0f52020c73a80051d72047475e82df2472105c8aa8ec085bf2914837425f8932097a08ec16f023a0b8c7aa825e800b020c73a81211efe1ea43e48ff3018606240028ebd01820472002c0c3000a01ea0c4d153000b0014136412180d23acc0b78da105be3afc1aa80bd018a07cc0f58ecb1d6a020c08f81211cea062475c835f06ba191c76392351d9e107c2648ecc86bf01a4759810b0a6a151c91c816c86bb047475e80c302de3684323826b1d9e1fbc36e885720f10d560348eb3021621040b442df80d23acc061810b004a07c40b480831cea48e420b841d08463b047638ecd06aa01044e2811d04c23af475c86e30c963a5437c898684c3133446c411d80d23acc03380c30216098417182e505c23ae475f8ebb03e2022408e9033138a3b1c20e90991fe610843e48e75247244fa13cc7c721310986012802b02de421a0c4c0691d6636840f981eb1d963ad42d2811f086d03d603480f4823b1fa484c41198fa220b48964069831201a476782f11d720bcc75f82ed1d76444c0c480691d9e046475a82f31d7e0bb475d837b04c2042c08dc11b0fcd01a60c480691d7a0b9417082e31d7e3aec75c811d0fce444a08ec1191d6a06240348ebd05ca3afc1708ebb06f60984085811b8f9a06da034c11d023636840348eb904f210dc76142798216046475a818900d23ae41778ebf05d23aec1bd8261148a021c06180831cea019425186bc80d301a424c881f09463b1c7648ec3082a108420f8ec11cea3b3436d91550af21eaa034c069148a09840c481191d6a021c06187bd1fe609e475f826102323ad4043934484f30bac73c8eba84c3062407280d102323ad408e811b0186009401580bd018a07bc0f68ecb1d7e3db404182ef1d9e39d475c826128023b0a130c16f1b4213242264189823a046c012802b02de36841af8eb904c2039c07482df1d9e0d7476283c51d86041c13c8ebd03120f54226c63d1d990626015802502de0984073923505be3b3c13c8ebd0dba126407481891d7e0d7c75c81191d6a021c42943c585be3b3c015802502de0984073835f1d72030c0748083280239d21aec2df1d9e127c015802502de098407380e903123afc1af8eb900d2046475a80870236030c08583c51d860d740bf854d076e3b2c1bc81ef200629aa1aec2df1d9e127c224802b004a05bc13080e701d2062475f835f1d72046475a811d0186042c1ae8a251d950b7e6d0816f0232046c08e81891d7e113416f8ec50c8e0f1476142df8cfa1a0416f8722889b098408e811b023200cc6d086d10c8e3b0c1e28ec51f9627ac2cf9194878b00ac012816f04c2039c074835f1d72030c24d80830899))) (q (ReplayFast.packedGroup 6 0x20c73a8075080a20dc41d90131efe05941a28265017a41520b2d05927c609ea03ac53f00ea3aca091c22b007e21ac12787e30f55040e038806f07720d82064c269002700fc810400f801e0ee40418e7500e23ae403780131d663afc16d89fc801f003c767857f0cb6020c73a816f02ca3ae432982dd019242540738ebb02060b9498d8ebf200e1e8c837818d02463acc91c81f106a2207c1304165801e3b3c2bf865b010639d4002816f211612442068ec3166207bc76384a709560fa47628ecb078e487441f87ad04a222ac75b803f02ca01f4009818d030509460418e75011609943cb80bd002507be0418e750afe00146d089c502ca3adc45582310e963bcc760826b008220fc3d6886a82cb020c73a803f22b63b1425382511d8d032616e857f010639d40b780e5092203249748ec3116612d42578ec71d963b1436c83cd08ce07bc0fa822f1d6a3afc75d8385248608ac75b40c9810639d4002816f002603240b2883d031a3fcc87a8182801f15fc0b782e701ce05bc2bf800f1d8e020c73a84b31d8a12dc761902b107e1eb4818808b09723b2c24889c506be3ae4324807b010639d40028da10006010401f8ec11d6e22ac1188ef3068a0d5c822435fa0c23a621aac29b05f509e625982e71f3d09ae24a90e084cb07cc0fa908883d303a403d41b7800a05bc29a853b1d660d640c54171859e2914002816f20821fa48378189031a48e41a2818282db12ec522864082d73acc0f8869481eb3aec9268eb4817f02fc75e8a451d9a12b40b78439083e10d42158e751d863b24760819f20de0f0c0b587a3106a401c083863b1d7205b475d8091280e42c407a8eb3018a251a0b6c107095a00140b7909913e20d14759818b216214d4006840482d7291417982ed05e23afc75d8eb90696426480387a3087239d40cf906e81eb01b403780c1908e39d205fcecd0c723b0c31d8eb9087239d421a842b1d923b0402083c302de067c9b2807d1d661e8c0378835001e00341ff40bd86b2109203ac00502de14d429b8f9d0309004e2bf8a451d7a2714763816f00ea040c4598ec3018202fc759882f002614fc76590a700e23ae41a78cf904d5004e4178eb30afe291475e89c51d8e05bc03a810311663b0c06080bd017e03d476590a700e23ae40098faf07fd03d64178eb30afe291475e89c51d8e05bc03a810311663b0c06087e5107620fc7bf87ad01ea4caa0b2c57f148a3af44e28ec702de01d408188b31d86030407483b91d7e059475c80711cfa429c7508ece82cb33e4a0441039cea291475e89c51d8e0304002816f05ce0b8c1708ecf1d723aec98d87ef107e040c761921d147a33e41e18535031a3b040c284292471040e73a8a451d7a0b8c75c82e71d9e0b8475d931b200e1e8c1728ebf138a3b1c0818123031a01f402085da824700140b787f70309040e7598a451d7a0b8c75c82e11d764c6c80387a30fd63dfc1728ebf032626ec07ac00300f903260b780e9138a3b1c2bf8a451d7a39f476788b301ce3b0c253921d078e3b12034c49f00d1030e35482c880d320d431f810280cf0f1c24f883507fd003e0848e7c801b024c2bf8ec51d9a126c4444005800a3b0c0648eb5001a128424d81211d950036091816b1d9e07a40068ecb001e059407a8eb9000a3b0c0348eb300ce030c012802b0106491c73a8ebd07fa05b441e883f1fe61eb40c4816320dd05b60028ec3001a3b2c0b280c91d6a24a4090416b82460034765816b1d7a05940348eb301ea3ae400780c309e23a620b5c0051d8603d475c800d1d96048c012802b01063e0473a8a231d8d048e0b280f51d72003476580c91d6a01a475980c30216169c762808b024605ac76782f31d7e07c4841416b8246032475a800d1d96169c762816501ea3ae40028ec300d23acc06184f124b63afc33782eb1d75048e0728165001a3b2c0348eb3021602f44e28a451d8e3af41aa82e705c205c47678ebb0f86210c091416581ea3ae40068ecb02ca2714522800f1d8e3af4072835505ce0b847678ebb21324c440914165800a3b0c0348eb30a763b2429a80f51d72003476580c3010606dc73a94011d9d03d607a82e91d76022406182e31d7a29140348eb300ce0bbc75f81f10f7e21141788ecf001a3b2c091c0c91d6a001476185a7119a3b1207ac0f5000a3b0c0348eb3021600c40418e75080620ec7bf8273068a064c0b6411d832641ba07ac0f5001a3b2c0648eb5000a3b0c0348eb3018604740b280831cea169c3cd8ec4823b1f140028ec300d23acc29d8ec901ea0034765800f01923ad4061810b00660074012802b006204743dc81f11d7e048c06981bf077243044df93c726f23ada091c535000a3b0c0348eb30a762804764411d801a3b2c0648eb50116048207ac00d1d9600940158f811d8d003e012802b02de03a44e280e709563b1a006c031001a3ae407a82ef001e0d14139400f801a3ae407a82ef00d23acc0f980051d8614fc061810b120a1f2c41f8123207e003c20240f5801a3ae475f80f5023a291475e82e30245047675f80051d86042c0348eb301ea241480c800d1d7207cc29f8067018640fc7b78ebb05d207a4236400d823a05ac75e80051d8609940348eb303e614fc061810b0246003481f4265800a3b0c0348eb302160b841728ebb1d7e0d4413c890483d3032475a80310112) (q (ReplayFast.packedGroup 6 0x5bc0c2821f001b020c73a800502de003c05e8ec300d23b1c0068067096a12dc7658ecf03e63acc08c80c1021e3b242f98dea8233003405e8ec300ce12d476581f31d66020c73a800502de06340cf81850a963b22033c00d00d23b1c05e8ec300e6019c75c800f010639d40b781631d6607c40f581f31d7e3ad4765922f011e3db475d8ecf0dba048408c88d4824302f476180671d7200340b18eb303e23afc0b78073245e3aec09087a3200e27c20b1c0c1001e019c75c82cf000a05bc0c58185068a063477f8121810639d416f800e818302f42078ec2801b003400780671d720b3c0418e75148a019406084cd206503060418e75001e019c75c80691d8e410405f8ec1017a3b0c20b8170817f01044354069801a02f47618073001e019c75c82cf010639d4522806502de12a409080bf0afe039c1768ebb011201a48199041018101a609080bd1d8601cc254816f017e15fc07382f31d7e0bb475d80671d7207d40f680691d963ad484c8ff91055048676780bd1d86003c0338eb9010639d4522841f083a05c476688070ced003605e8ec300e6003c0338eb9059e020c73a8a4502de1244006816302d648e475f922f1d76048476384151d82010403c87a3200e4c6a0b1c0bd1d86428c090c0831cea0314007806702da3ae2006c0bd1d8601cc0418e75001e019c75c800502de00340c18185068a154c7658497094a12747638ecf1d8a40741768ebb2132401c3d180c1a2aa176a006c0bd1d8601cc0418e75001e019c75c8a45000a05bc0c687ed0316154c7658497094a12747638ecf1d8a003480e906f21920bb474d40bd800a05bc09080c5018202f429a81850fda062a090c0671d72003c16780831cea29149744119868a00140b7818d02c641aa087c1a7030902f6060806f021e126c05e8ec4821f003c0338eb9059e291408c40bd817a3b1c0b7901d001e019c75c82cf010639d452294011d9e0bb475d931b0fde401c41f87a30802001c8a940c1801e019c75c8083018102f600780671d720b3c0418e75148a1254974406980ce0d2c75c406780d20bc4767800f00ce3b1c1778ebf059600140b7810f1d86103c138818b1d6607c4360406780d2003c1748ebb01120bbc75f82f11d9e0b2c52280831cea02f436d8ecd083e10ac7618ec10946010403d8e950f4607d40f680671d96048475a40bd85960bc476782e91d760bbc75f822f148a02f4127880327c9093e0448a45010639d403287f1106221e40fa81ed07463b2c75a827d0b4e00544688ec4817b0bc476782e91d76020c73a8a4509463b0c20a80bc845f020c73a8a450cda19bc762886d1d82010403d87a30f5620d440493e50db61adc766841f21c23b0a0b2c29b20f902f6760915506ba1eaa034c07102de0594763901d1d8a02f40348ec2817b0594763807102de12a4073857f017901a60b28ec700e205bc0348ecb095625040738ebb0afe02fc767866f1686260a034c49b011605947638071001e29140418e75045e3b3405f8ecf05a61e5c0418e75000a05bc13281f31d6601a40c187a3201d08be0078a45010639d40b7857f01ce12b476782d91cf50596038816f02ca3b342bf80e71d9a08bc2068ec2845f020c73a800f0dc629144058ecf09661b34762902b107a2024a0d83011d760a647cc4165801e18fc761863b1d9e0b4c087c6dd021e29140418e7510d600e4003803f115a3adc41e82311012096c14c82fa821f1b7424a80831cea29143d187ad106a215c14e4075859a0d52007cebd001e3b3403a810f0c7e3ae2087c10f1d8e3af403a8073010639d40b7822f1d6e059475d931b200e1e8c12782511d8a024c07382e705ca3b3c75f84991e3d09461178eb702ca3aec75e931b200e1e8c127810f1d8e01d4039800f1d9a020c73a816f0892124c78f8ebf05ca039c31a86390d1a3b3c3378982849f043c7638ebd010639d42488f1f1d3105960878ec71d7a01d403980831cea05bc84a8165133a12bc3698ec11d8a0104515422f821e3b1c75e807500e605bc11787a3200e42149728ebb1d9e12dc84a422f810639d40f7c03f10d5043e75e8075001e02f620f8ecc80eb003c7668ec3017a02fc76780751d7210ac76083c3021d01d600780bd017e3b3c03a816f00e20b8c79a908b212a2d0c90a808f01263aec75a8ec50cde27d41bd8e98821f128c7f48fd5045e3adc41c8eba817b01d4761816f1d8e02f4762810f1d76024484a908b1d7201bc75980831cea386c7c3879a821f3b0c0418e751d8e02f4762902b107a3fcc087931b1d71043e76180831cea3b1c05e8ec5205620dc421800f1d9a18ec4668ece817b3b1c05e807502de024c8458eb91d86043c76781ef11fa3aea0f7c495010639d44e282d525d1059617087a6817b01d40b7809321163ae47638ec3001e3b34377810f1d9d01d6761800f00ea02f475c410f85ba043a05ec0e501be03640b783b91d7e0b6ca0487ef107e02f4767810f1d8e429c750410f810639d44e29400817b020c73a80bf0966043c7634075801e3b3431d8ecf00ea0c2c14c80bd1d8e059474c40bd8922039406f80d902de429c2538ecb017a3b120b2c0831cea32ac7504075801e12440728ecd010639d488a83111d9e1bcc76389c50f2645649718eb902ca3adc01f8fa710d61e8c41a902b1d8a12c403a8eca82cb4f7c45540bd878e) (ReplayFast.packedGroup 6 0x4a7424c45518e9215722a7c20506b2436a2a6d2d908b6039c0ddc5eb0375152e1ce809b0b823d3c15945478b92070483a44f18c26185c14b44cd89c61672265c6a3013d132622b94270a0a055c02f805714c9129645286e4893f511437f449d9ec2181224dc55d022226f224cc31707260ce224bc6a71eb5124e1d58323235512269f18686889b2e642b8844d174911b618c88b0889b15945cd85730aca1634226446789fa4682226cfb7154d10b6350824910fe203c6d3862c884b181c38092790d0d108e041871d0ef9101639685b70ae604c4202872d0b6e04c489244058e164992200c2771bb10ff62b280c287ef3c0487843e98a9207fa1eac4f708ae509c29843cd873a0e5c61f43c58e56355a1dac01f0062055a1d4c14d0276050a05cc0f901710e8e35a82b08723045c8b543818ce649fc1be437b86364a84615435f8d5a46121aed42521790d6e02b90d686ab03e4180c05701690bf63c591e885f7162c85542e58cb219543598b3685c31a9c98542df806a0a3c14a82ed26850b7630d808285b300c400e825a85ab1aa414482c685971304372429d8d263cca13ec17706460ed213dc78d0d5a0c2c37f426d8d8e43f2134cdc5068109961f1933684c70fdc99a4261a7ba449a12fc14d0681094618d833d237609540bf8036849f17043b54239806e04dc833422f86363f5a0f8c5bf025e49920f6c033004205520dbd339036e15d42bb8d3683d7024c258924483d31dbc1df41b7a67206dc6ad41cd89ae3d920dbd3390ae634fa0c5c18b1dce0664748418b8322064c745418983122bdc572856515dd06260c48ae715b906262b88db682e33e0c2f6416f8e321c841b2416d83ee089a0b5c4f70e6e475c298856307be23da0b4c3170d260e6c124838104ee28440e6833882c70e7435192d482430e74351809b0b824e1208ec3f127f1046e3c691a68233199c9dd410f84ee0c641d0839506f903d62b380c2818b1aa4a1a82c30d6644a2061c4ed07c616f428940c1841217b2059c6a905121a2a045c1531436471a041c457223101de12a8153068101d647485bf0b76351a034c7710ede1214246806781fa02ca00ac6af1995003e7468197033e3a12006c49703ea21e2005c2f3249100162e3848e80071a9c8a84001800200340828ebd05a23afc1698ecf059e3ae4063800f1d66000c76180050f4640ec29a81b70a7e0bf2002c00d010639d40078eb301d20472001c00105a63b3c167864b1d7100060078eb3001a03a40418e750002031491a8fcd0006097c761400382360032000c00f1d66020c73a81930006002c3d588090f4620d43f8800f1d6607ac75a8001002a3ae40338ebd001a48d403b835306b6022c76180051d6e01a475d8239070a4864061925c80d30034074921f00ea19b436986dd24463b3a002c00d246a033406580051b4201a41358ec08117003c75981f31d9607ac75a8da10b4a10da03bc00d0006003c75981eb1d6a000400a8eb900ce3af407480831cea001403b8ebb20d23f7475b407784324932001c001002a3ae4045800f1d66003407480831cea01947f18003007e122475b834500ed022e6d080890116021c75d8ec51d6a08e41c2921924ba1aa42d0907e802b020c73a800f1d66064c000800b0f46401c3e0800f1d660034002821913e243bc07a400b801a03a4041867880030034216800d01d2020c73a8065001e3acc75f81f1001640cc3f488790f46000475c83510311000600080831cea005401f8eb700ef08c400680d104e500560078eb31d7e07c40418e7500ca0034074902700173afc0078eb3001a03340418e75000a0224045800b1d763b1400a8eb704663ed476080770f461f040c989ba817b0d441364077801a020c73a80bf2469005675f80831cea003c7598193010639d4005800f1d6607c400680e9069a01da000cebf002a3ae405e80c11d8200140448ebb0472022c762800d019a3ed475b80871d6a002c0008345001e3acc0f880e9010639d403b9239021e1e8c3e084171d8624142d38eca821f020c73a81e9001901de0b48ffb00ed030605e800b001e3acc0f8800d246a0d140078eb3010639d406087c1032605a2060c0831cea1e8c05f40bd801e3acc0f880831cea0d1403390251d7901a61188ef2802b003c1318360801f0034082800f002a3b0c2a98ecb0a963b240418e751d7a01a475c800d01d205c442a80bd1d8e125c2f984cb1d261b7476686391d9d02f6083800c802b3af40348eb9059e003c29a80bd0f4620d48038267002a100205ec0831cea0034074800502de02f48078182817b020c73a8ebd00d23ae40078535001a03a41a280bd1d96152448740bd859e020c73a800d094248d44358189000e44ac3f740699d7a003c29a800d01d2032c0418e7500ca00140b7806903061d341ac83571d7e0b440608ec3017a1e8c7758ee51d961284132923507fa000443540bd81823b0c034810f1d9a05bc0028183001e1d3429a80831cea02f480090651d95043e0b7800503060d5c007874d0a6a368431b80bd0e46153c76540c182de0014034818306ae003c6d08551086d01a6007800d01a236840bd80691d8615442aa823c80d3003c0bd818d001a03a406880831cea01a43d18077140e3ada034c83500d102f62508835080501a60078535001a48d424a840280cf0414006400f800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25844b2901b08da18844be402580da01cc220865b0ac6256c4c680250afa23c44b993ad118621dc27040df92e625dc06f80db0bda214c2ec89651fb2268448d44e192ee34dc3c2891a804b158c4ad898d0b3a4f0c01289e106e223fa012c98d00da01cc220865b12b64f0c74689770b6e13842758f910bae39ec0128019067e055c2e4919f227247d2746c73b12c113864bb85b70cb63b8c27088bb0bae216c73d92c289c316dc2708ee292b7256c4c6837311e23a2e11188d69d0b19744c2878d136139f64b0837111e1231e2c088c723ad369e6d3834084031e3400c80270402349412d4e7b80e601bc9904d5b80e201bc3cc8d5a9cf347a4053411b8d56046a70dce1b0681080600c82008b2f165c7e44a4394864bea73ac56925f5386e39089069bd7170c17e4dd98b8a47226dbd0070f46454a6d3c7210a61368605886af0591235e46b807300de07742c58eaf26f51c2e34f870a918f052c463461f8c3e416a6cfc59302963c426adc07300de162c98f4d578f16349269bc1511f265032693c973123625bc2df8a669a4b1ab48d34d238b96461a689c2e10e3a468267cc4f723a52af60e08cf9234a2af44d64cf98e422ce4146838e966b017c9564b23964630841ce8b3499ab21f444388211002205c0b44b678b764982598c395072e2c9a4dbc71f0e361c8432a933f166110ce2c9841ba3fa1c7c38d872102963f447dc87310a5e3c445b380d7136e08f40d78433083619525b3d1fd0e4233545b34cf385d62232677c593035d309e613839d16792d9e33c93c707da2d9a66ac31f23f9118e23186e499973db40f58684998747944a24cb99da22ec2655c7730eda1bd2632c08f22e530e62e09358985b1d342ae93130e4206da615c7290e5635325b5c58f0b9614ca577cf3f0a612b162de83e3253d06de95d8eec831306dc0c4427386360d92029c05304622bbc83d806d00a608c4814825d04e6035c5628b4301ca03847ee93e322f222ac1df8ae721761e3c10a85ed0e42249c2d64b679e7e4dba5adc7231673141459c4b4385f613fc84e4b398a0600da59bc57117e50f661ec92a096671abc0e64b1d8ace15c45fb4aefa0f6419a573c23122152b1602990088347068c088901f030918160fe8604958302cc2599180957b11746584aa7872e0e4c59d4a6b8b7217045874a5f8d52186c143868694ab01ec403803d000123ae14490a88d17159c562467191d62d9c2dd8d2688d742ec10f800a847f11ac62d877709ea1cc4345823f080e1b02235c6190c361b02231c46b08c619c2522cf9723ee468251fc731221d28f60048304947701b4028942894570e4c58e4a2580aa0fe2511c4fd0ab5288696485bf0b7a2da2508c61908ba1a32500c39d187127f64fe8a011592159c5614a018ad215d467149fd958233542b78cde93e313dc282815693d70fac3de49df97862f2c2b88bbe811343fc020915e810b02240428ede93a31e2c2e684dd0dfe122c07d89ba938b1cb49a649bf8e361c7c32849bb89164cec242499f933e34bc3518c62933f1a8434f8c4a933b4e6463186971aed261e22b8002823b164c08e494b8b2647c24a3c7290d32406a4a0c7291ee91bae26086ea92531b0c60a491f8bce2952402c40f1009245e3a68916923b1b3c8a849178aba05bc1778798921f035c678874d1fe22a22482c4f523f123f647e9451025e04b464f48fd95ca2a0c09a8abc91d716e42e08b8091d316dc59948d98d32324246acbe30d322f9a468cd730ae6354a466ccef0d2633ca465c43706cd231e46b8ea890c7218c19c418f8bf63f040c748b38a9245248fa48b18dee10e437d48a5a27248fa446c71b0e2a1c8452b488996720e4c1cd8b5a90af1c7c38d8721047e49749fd865090ab245c2d8485387424122423c3a11f851b0609c8149006d190634f86408be7041c2f941d58736075224bc4970d810bee3a482fa908b082477b42db8cce297a05ec2db0179210639e894a907b1cc448e483988a6247a41bc691282120c634b9294905f170c942482d8d4a43a23e2c0310f891f0e1cc87c28cf3164c33c435f8f1a0d7a415c6af26050ade15b8d2484f3024c13c481f8ba230b2370c5c30dc1203e0d18f8890170c2c9e9480780764ff2402c5812831200e2538f3a8fef12cc47e47f18a6e277a3f6c07112811fae35690ec860b1714182435583c60d523f4c6a528151f9e0428ed48fcb13d4a0b47e38d4223aa3e8c02f20211c36395870c8f9f13f496c47cd8d2628ea3e5c693271d050635081408f931a7c92847c78b76267a3e2c01d1e15074e2de81d28f871a8450847bf81e2456a3dec5c71e611ee61b78a028f6f171c7d447b5864a348a3d4c78d16d51e9e02e8fc68f3705540ac805f23d91e6638c936c8f2f053c09e814280c71e2c0314793887210cc4b5470b8b720f8c2b894228de716e465c46ef85ee12ec37546c78d5a44ba360cb6f014d1afe33492f68d7b175c7c846b78bb20e8481c469583323c0a340c78d230919f627b8a508cf305241fa852e85971a6c16546778e564992339c6070c5519261f6852a8b1316243ab46418b7a20120f8c72b03e118f6207874909ea155a31ac6af0ef117f61ce869d115d17ce256800a893b12748fc45db8e26446a2d2c669147d167e27b8a1b1ee1163634887988af304d49e041d5826a16fc0ea45558c5a) (ReplayFast.packedGroup 6 0x9c54a853d04e209bc76786df17f114f63a886df23e614f45fc4ed182e600da0dbc74f0afe196c6008c0b16222f5430986df17f2103c966827104de3b3c399831b04c206da767c40f0afe196c0138a950b1605ec8758b43128e23d236fc5bb0ea21d5439385d90bea406c36ac6df0daa308a766c39f240d3b2e1d980e690c713b409a88630a293b261ef8a4496fb239c2df8b7c9d8f0c6c7e88ec58abe0cf2761c6911811311e1c88c4689ff13fc6364ec18226055a75fc45d01653af61ef812528193aee35a82ca957b261455e461f8baa187a75cc7271f4a22bc1e28fa30c4e126275bc1fb1fbe089a24ec4f50b96127275ac57b1209127694b857b09393ace1ce892a944717845114eb18d263eea757c45d0d093aa613b87cc86ff0e847a288211f86175c1bf8ea183621f52212c27508493a6e35a89449d331ad42a34e958b9a1f82749c61324593a4636686cf01cd3a3636692db095e4542745c05904b93a16394927a9cfb0c3c7d84e79928e127a363c6c70e62174c73c4e7b843e039a158c87d111e0ac26e7c4f518d93716a07879a9b3f098c01b41939d62064c78d46ef8dde25aa6adc061226d349e1da8340847f08940734019803208fa665c01919952bbe00c8aee98cb00646324c2d803230b25adc01916b52ce600c8b38836f00640db4b4380322d0a235c01908d51e9e00c87a68d830064360490f8032243a3cbc0190f2d153600c854c8be700642f9449f8032127a1fbc01907ed09a600c82688473006411c41eb803207aa128c01904a10e4600c8390828700640a14c6d803231b21d4c01907510dee00c837a84db00641364cf180324072677c0191de5002e00c800a951300645444b6180322d8243ac01910e9338600c8f0890670064419492d803224b266dc01928ad02de00c80b6996300649d44aeb8032501a55ec0191ec5290e00c8f34943b00649d749e180323c3a4e9c0192729273e00c93c69383006492349938032264a3e7c0190f9d268600c910c931b00648f5498580322baa4bec01919c125de00c8dc492e70064678496f803242024b4c0191961259600c8cda92c3006495b47d180321f424adc019245d086e00c821a92a7006483b420d803208324a3c0191f0124ce00c8f6c9237006485948ff8032429a478c0191f41157e00c855e81cf006407344d18032134201bc019006d235e00c8f3e918f00647a1488583fe0d923f0c6af234d1c362768567260d188e3a0870c8c3f0064058896b18aa3c3c0f3461d8c3e1874311870c8f5f19743b483e30e6a1c04381888526ed1e8635789ce8eb716f41f1870b0e021c0c44293368e6b19049ab46bd8baa4c0233dc2750d0d195e35780b1058d151e3cf8699285a1b9a29ec39f197911c636c84708a53026c0ec446f851211bc05944e18a7a26b21c2c201070a1df220dc4b9217d0806309808283bb006404584f70382054455e877d0a8d063e09291c4830b006459c90a5006d040e4aa90530cf61f8206dc723019b006478040738d521de2038c35503c605540ac81171ee501be00c814d1b9d01b63c589c0805309bc3d74027981a0dcc5d940238222061200cd15d0032263447880290206008a00cc215131a006432d822312ee009c4b9856b0e721d5c45d885b00da0494693814b03b901b64c680190cb6088c4bb802712e615ac39c87571176216c0368d2709c24cb2036c06f00da33ba013c223118e25bc4bb898d0032196c039806f0ae216dc46b80270d7a4dea013d3c31d19009627686768033263400c80250032106c111897712de15c420d8215044625dc499807300da111425d86568033158c74582150446367c2c58977126625bc4b984ed0e72085448d872700460064013897d00e22614185895304b60e743508343024a4992038c65d0eae49ac45d8125128e47144b240238046256a012c22300de01b49df88c703b9008e011898d040200944bb84bb01b60334039806f00da01c447885770a52110c00783df044e04940a8896f0b6e063a294c20112ee2634011802500e2036c06684290a5234dc1134529804608044bb898d004a01c447885290b3901c625d82151b3e24c44b785710cae162c4b984ed143a01cc038887314d24c1a32bc07300de01b422181af07be04944e9402592ee12ec32d84350856009432b88f1042a106c498896f0ae21d6a32bc97701b603340c685770eae089c4618d3710ee46b44b7420184022632294d3c30051008e4c6895b0046080611193b51cf9062e35380df8b9a46a2012c73525e23a32011c06d00e60094222865b087e25dc4ad898d00de037c4b785710b6e008c270937b1ab6062a011c977131a256c012807300da10fc222865b01be25bc2db83df11e2008c4b98a430f424eb2011c97712de16dc2b8865b246e008c0c5c5d71d1a3e4206fc3df07e2106c4be896911e21a7c32b89770aee25cc9d688bb1172230c43f8f4510ee18cc122912701be2582012c95b131a00942c593c31cf900a61b88960804b256c012897700de01b44b9802911e2167429283f10a5225a41a1818b040213044c24029931a1ce4012842f07be158c4bb82150b2624c44b78a4310c2230c3ab8029003225f474283f8804b158c4ad898d00e601b422080250b26162c270c2150cb625dc393896f12e6246c498873909da1d5c45d885b121a290c0928fd1238a)) (q (ReplayFast.packedGroup 6 0x289480281430a060f3c18792cd163a0d4c502400d8cb604e43c6852504f61d2c20b800d06460eac9c69215038a3e642a0821b08d24b32006c74f02e2167427e8417216a196c09c857f001a4194042c5e90bd623c4502937500d70d4c55b400d8cb604e43c685250e9e05c42ce84fd0a6a10c420b90b504f63f443a58c750ac23b3c6af83cf08be0fe424886c90a8200e402d899906b2096434a800d010a1dec0fa8eab1d5a3a0c753806b080603bc8188f6e810b39fc7518e891dd63a72006c43b001a3c1451a8f2c801b0194079886b1f4e1e8c0428f371d020b5c006443b8ef63a0421d8fa703323bea740cf27146a3be234ac6951d4a3a047478e9f1dd70a8c7f546959dd610ec7d386949dd73bf451a8f289d9f149445981c90eee253437a83cf0d92117a766c8f1076209c436582f48487185c1214ec38d92193a292c6a50d861bd20b8cdd902e2475a28ec225077224cc37c41718a4a163c2be857f07da0fd44b983f10a3a1d2c2fa8c470c260f6c10181708a3b14748eb4d7b8c9e1bc485d424384de00a47ab824282db05b411381f904de50e267ec5770ad62a42326c74b0c99147628e84291bb132861d983b117d519361b1836504e205f4960416d86164eec3f086cb02da193228ec51d23ad14c63a5857f0cb60fb41fa8973185a09bc014824306d63d5c0ff938c8a3b14c428e8dd8992b1d3c013451d8e621d2c2bf83ed07ea14744b98722804f009c54a45318c2604e430a871d0f1615fc18285c50bea14c41f88f8308bd1e2e3c58d22988f1cc427b8722985b1cc446b8ce080a30fd422380510a652fae26984e701cd2ade55b86f8963b16ac3ba872285232c741484145828a3502148cbeb0ad62fb210dc65b127615fc32886f90c2e0e2410d829089e30bac278417782ee0d8237ec6fd08812bd622390430009190e3228643088a23d47c686f886af1c841ab8560956f403455ac7730eda1bfa4e5c5030a0a117c8ef85ae8fa300843e84905888a23d480248e982a63baa442c5d30e3a1e5c29648518b822a323f0c2c31d160b12109c21317691e9e3c586ab1af5127ea0a852c80c71e2c2bf865b0d56137424f80628ee31ddc3b886f68aaf155c55a856f1929155e2b38575156d1506364840d0ca514ae364912285cb13dc76741f180620c947bd41b78b7e23a209cc1390e9a06dc32e857f05ca160c20781f117e6328427a87e5120a272c1f6817f12e631b20f8c1b70cba07c417281390e9e160c2078ef3153215fc2838c2c85cb04e43a681b70cba1d3c393857f180a103c0a48a990aee0b945f9873109ea44042be8ed50ce22f9c2ab8b150d3e175c1b98fd9242621c48938fd120363b0c5ec42e5836e197460281390e9e052454c8577081e15fc28385b703e20dcc909831b224e3f446f083b50e6e00cc16c893d04a2175c76641f1836e197409c874f02922a6420783732426311c7e8414982f613f417d4139836e19742bf81390e9e05245f985cb04462a643c78373242608743f04149836e197409c82230e9605245ec816186460eac442938c829306dc32e8bfd09da04e43a78223153215bc1b99213043a2c541cb85bf03e2214434780df11a904e63a581b70cba1d3c2bf8f01039604e457a8c0517fa2a642dd873906e6484c399831b224e09847e885d9240e0e7c1b289f102221f443d341399e0206dc32e8bfd036e1974602816117e6164c2b585d923ae1cc43a5857f0cb6052409c81430a560c9413780290a820b9427586468a5715fc0a481390286164c32d88d7006e3dcc20483ed0c9e14ac21e83dd0966495c23541618ad61ce42dd81b70cba1d2c3a7872709da33f427685bb026a145442c88651dfe2f6419183ab06ca05846874f01836e19743a78c05162a2ff410a8a991e022fcc1b9935324253c062b5874f0b6e13b41b98cfda4260c6c983887319f93bfe1c983170c3935662e9872112e60fd48c945418e6e1d2c966865107f61acc2a0904d26192bd677f8d590ade2bd277fc5770ad62bb2616c37324261ccc18d82611fa237841da817f18593bde2f089009de705ec2bf865b05f6103c38e90eb259a179c2f2827101ce134404093b29ddb1a8c2a54eeb827e00da76fc4ed03e106de76f81b704462a543a781b70f1e15fc2e180270fc31d2c399831b224e09847e889f106f61c8c16c81130c261f841ed4adf8ade159c56f4ee787da1b02772c5c30e62163c8f891d70f36044c08a861307b53b7e10e81b7836e3002623c31b0e6615fc32d814d0752311c13792cc836f06dc6054ed58afe316e39885d318b61f4c1fa83ed0f2e26322fac73109ee1ed4a0683f507e20fb401b8ce10c261f120dbc1b70afe3b54399831b1fa62a542bb8fd126a604941d4873717de17d48b38bf88beb16dc2ec928b10b617d276ac74f1daa484c1b98a949dab08540db4ecf8e62286c872453d8bb21c9c29e4d898b7216dc68c46d58d3636220dbcc0118162c4436a81b69d8701743a58323271a485408982330dbf050c5ad46d58afe1b543998f7d238a01749c69215022608cc59c837a8dab1d443aa85bb06461d3c393802724262a541cd83ab23562fe42ec853d8bea1b5444d41b7836e302c5888ec3180230243938bd50b76406c3a887550afe14f4399831b04c21b7c2fa8bf90bae103c8b3893d028514f63938bd5072e16ec4648f450e9e) (q (ReplayFast.packedGroup 6 0x1d2c36582710ca110de50782c4886315fc32d827ba77609ec2f9830c87df1edc2f643578f4e1aac1ab89d087d32b7ca218d38809f49bc027844687b70f8c1e243b580a6110a1abc6b3258d0d4e1cd81350ced0c962c991d71dce47b217ac3ed12f90b6e85a815c85af170c3bc42959b12300213cc0350042096a0fbc1ff06c107266048697173d06ee3ea84b103e104e62058904810b13f40dd406b991e2a52004c139001201ac3a583ab04fa0c340fb8aac80d701ac09c8009041e0212035c1390012196c03583b10766014436483b90df106e61a9839907262e52035c13900d600242bf817d940a05c610788f080d7196c09c80090d921d2c206864f262e069480a40518afe39ea004c06b0272138c09c806b0012014432d827b043a05f2028c13900d6138c09c806b00a205b62bf865b0a3a1e2a028c06b043a1d2c32d813904f607f4004806b03da172c398857f0cb6163c02882251f1605544b98905287213ec21b406b80121d2c09c865b00d64e340b68171039205f405381b903ed07262bf865b2776072465841718f1a09ec29280a702f905b632d8139001201ac0b6878d0d8e4e34089921507560c8c3a5827b0a4a07f47cc879b147a0fa41b5406b80d604e426c817083fb0c6c89393df06c507261d9830c82e304e403586ab0cb600243c6827b0dfe1bd418786c9001a05c4105817d82b20ed4893826104b505c6355865b0f1a1bd436486ff061e00341d9827b0afe17440b88fe1091d05c6398874b00be148c1f78973201a0d8a035c139001201ac1d9817102fa082c0ac417d80d6082c32d81390e960724035817d076605c400481ed13aa07c20b8c30d02e107c627b85c5048505f632d813904f60024035901f02e205f420781f1088242d40fe417d8cb604e413d8171001201ac80f874f04f216740be90b5088d09e6035820b0cb604e413d817104b201ac3a581c9001209e41d981ed0cb609ec80f857f088e017c298815512e6190c088943884f3196c09c827b02e2002403580e30cb604e43a581c903da117c28f85270487215410dc1130b6101ae09c806b010b134c27380850d5a0032035c65b027209ec3a581c9001205c4035840f03e205648bb87c503fb4af49f0844083e3103c32d857d1daa13d48c8880f0aa101ae32d813904f605c4004874f00d616740be90b520f6111a0bed2bd27c2111a035c00902721d2c2bf865b00d617b4364840d096213dc2e2864f0b621e5c9a8406b8272002432d874b039215fc27b83050faa275c0af87970d02193c96686ed00d628120b8c74b0afe196c893826105b24f7c12d8143228607c2006c78d0afe196c478943f01cd002609c800909b204e400486ab0f1a15fc32d87a90dfe1bd418786c901ce084409c865b00121aac3d4878d0dfe0c3c2bf86f50d92039c00681c52719003609c865b00121aac3d4878d0dfe0c3c2bf86f50d92039c1d98fd104f6096429281710e961d3c006840f03024edc0fe835706c900363a5857f0cb6167448284090c962bd41f9897304860dac0be803680130034004816d027107de3c6857f0cb61a9474686c311e21bda0b6d215271a0eac191874b09a6139c1b181c50fd90036004813909c6196c09c874b039200247e8857f001a021407089470cb604e43a581c902d9021632d874b010a072694486c312764eec149416d8afe04e40048ca11fa21d2c32d800d010a07e40fb931702de16cc2d689d71af502162bf8ca109a61d2c32d8beb11e232c413882f50ca2185c14a400d8afe3284273865b06164eec3568cb1041605b438a832510ae1f82004cfd102721e3432d827b0a4a0214006832307564e3490a8f99287207fc2f08009227503be10888f0801b0214006865b02720f6c2ff878d0a4a03bc4eb840d039103be07784408393170c10e82d681df03bc1129116810b196c09c878d0a4a09ec3a58d4f010a003432d939f03920214006865b043610f20e4c65b02721e3429281c913ae02140068447081a410c32d878d0a4a09ec2bf80ff200a007c00e829504f217240f3820b1d9a319213cc0ff23be3da411385b3076605ba0e4c085001a2262042c65b027205c43a7857f0b3a103c27e81c90a9202120e4c74f02e2167427e840f0cb604e43c6852504f63f443a581c9064648540048b1d1f3211a432941c98e9e05c42ce84fd0e96103c2b08c75127a003432d84410ac604e43c6852504f61f5c7e887270392357c22490090042117c36482db0df2181c17b8b8b192a10c421d82790ed60f8c3138801172e2f944188bcc887716dc2de8be088630d4c1b9839915090d4e5d48395172109e6457888110ba45145da8ba913fe2e420e4c8b303921ddc4a686ff04f21bd2006c139001a0d4c1edc78d0afe196c2e191b70c0a178c11280e711e24e021a9c13902e242d400684170cb617fc077c5c30f1a149413d874b043a353c8ef85ad07b63b0c4e5400d8cb600340778353081e464407f890486a7196c0fa89050437103463841f5819e4cf2077c00d01de103c48040ef801a05c432d81390f1a14943a5857f01de10344eb81f516f2086c1d983b111e2039c37f877704320b5e4e585aa843704e40b8800d01de10340fa865b0f1a14944eb836103fe32a42d941f58cb604e43c6852513ae15fc32586f90dea23c43bb85af1e9216aa077d0b50e9615fc32d844511ea) (ReplayFast.packedGroup 6 0x196c2bf80050f1a30544d886c9041623c21dbc36f10ae2eb21a9c41919ae16ec5a0405194d62f842dd8b08800b001402883b7086633241a9837110a229ba1dbc051000a143c183c78d0d290abe399857f0cb626dc19e833f05b2017485681430ca905b60b68c2f0d2630c20b6c6970d4233b207ac33d067e0b646aa40518012001407a82af00a233240b687d7160e21ac393837f119101463c6857f0cb601442718307077e1be411286c900150146004800501ea0abc3c6865b060e26c402887d7160e21ac3b843078012001407a8893060e21ac583430781ea0abc3938605119220845898b01021e2c1a157c009160903d6002800901ea0abc1ce8397172a05b618e865b19921e342bf89cb238a0b641838f8f1166054c1df942b04b627fc1d68541006a2fac632845f02da07d418242af855e196c00280f519921f5c219878d00120efc4df83b709c605b21dbc1fb00121c9c11388cf01a21f6c1db831d238a3e3c0928f5e855f001407a8cc90c5200244e582f70866002412283070fae1c9c46488b50ffa0abc1bf8b94855f1c9c2a582af140a09dc5f24a0586e22b2a4e5c7330afe196c19e8343063e26dc20488e881eb001400480f5073a0e5c5ca805111270c74183833c80a31e3432d8f7d238a0efc16c805d1fba0ebc1d681570a820142183c3070afe196c45591750a8223d447840f58c0a03d2378c31f1a4d18163eb878d000a1a3c98140f58c520014393857f0cb6233c43088930de2138c4e589b50df21ddc36486cb044618142c18371151a2a3c54a80f515211816271878d0c0a08fa4e5c0090afe196c4e588ab0a8203ba4e5c733001215fc32d833d136e103407746f1912618a437887718e761c9c44d88db0f1a196c1df839f0ee249e437c47718cb600144e580090f1a0efc7ee854103f60b642bf84e7196226143b8865323be103c4eb80c10b5d272e004865b137f1e341df833d1efa07ec38d871f2856511c1db46f1912618a4002872705ee1bc412289bf17ca152c5d049bf8e4e002437888ab0afe196c2a088f106e20c1c8ba88f5048a0bdc45a87fd137e2a144188a8a937f002437888ab0afe196c2a081708de30c1c39980090e9e15fc32d833d06861c8438d871f063e26dc11e840f081226fc4bb8a3b0de2017c0a3859d088d23d61d791788c5323d466482b3001a1a5c1ce890101361c9c44d88cf10e21f6c4e5858f0c51272e004875517863f642eb8ea103ad24c60048bba91eb001444987d7056600344808675073a1c9c4678861001223d4122893091cf239c498c7c9178924060048bbc91eb1ccc004865b06860cf409289b714ce103c5e048e7801209141a18bbd178a2f0c0928a8091271e3400286958d564c0a340c39d072e305a314ca0523ad15e63b890bb0be61bfa287c6950b7e1a02031c62917210016031800488eb239c5be8d4080c70d4c23a806306de2c0c2e08baa88eb0dbc58185bf0b762eb42c78bb080c7018c8f883bb920224c45f6435380122c142df85bb0b8219d45e18bbd01bb163c8f84005800a084c06e836f0019037634b836f05650016002800d06de2e42023cb0107362e42006c009172500163aa800d077625440068005008e164c32d804f12a20964393850f06de2c0c5d5809b0ed6233c76d87dd109e189c23a844909ee171451e91d6808f002432d88930e4e22bc1b7885d17662c0c5d583e301ea026c562851b175e12ec0238749081e162c9cf93b3136e0f44512400d800a0acc004875513961c9c4a888af10ba220412c80090cb6003433a8593009e2c145d38bc5177a092404d8eda809f4d9c027400d801200349a08b471e422cfa006c009174e2f145de83e30af1001600288f50775001632d878d13620c3c26c80090e9e332447a80050ac627f42078904800b00244a882b30e4e196c464888f199223d433a800d000a0d5c383860906a631ca006cc571651001600489510e4e332433a88af10ba00141ef8579174d001600489510f1a305435982b30e4e196c35588c9111e332447a86750d9226c4187800d05ee13643a7800501ba121c82184470882103c2ce495187320e7458148f58f1a1aac60a86c90cb626c4187820f001919d60048bbe856700245e340dd8892254406e867504ee3302002c7270ed62004004865b0e2a26dc20788f5000a02541598627178910de21b82c2947f03e41624a3d8b6204940d881d8941f07c48eb4a05824a076a2f3c6af147d12762f3849c93ff1cc46e749d593960eee1b783ba93a323a419f49cba6122e9a4ccc7370efd25f658a839d1745247e2df8352920316fc2db8b0e91eb416c1e284ed026a31ba3f6c7ed02f9218e1cd8862916703841d78a62883316fc20c41c39672070c8b04899873a0e64595486b872e0e545804857976a2e445d488691761203e1c9839918751fb610f89848fab00243dbc33d0686051c3db47c586e22a523dbc7330afe196c4db87a9882225da3d3c11502ad122e054848a836f06dc59785bb192d14f62dd853c880306c4200478b8b7240d4420477b8b6e14f2376c5670aea2a4234acbdd0b822c2a340c5bd1611190e59b8c048bc7038406783108a932edc1b98a988a63034407284e88a4f0dcc5d54523820e13a228fcbcf072a2e6228ec4f50af6247a21dc43b0b6e16e45ee443b88762fb2248c571266105de1d9817688d3)))) (q (q (ReplayFast.packedGroup 6 0x1747b346458c8a0d9a5acc4ed241a19da511cb13072e2f5a2c3c74d0b0e05ec5114b5190fe224494892ef12892d1e912814319c12cde4428c8c96571ce42b590568f8b1f14948452fa37214bc0d781f927d121ae43585b70b7e2dfa315c62b164b1c1c28c4b1b8ace1cd258cc091011a0b1a33ad1410ce92726048808d13912bd6122902c86b70d6c223461d96d618741298e1a95e30e846804aed8b7616fc56e4adf8b86355a55bcc090d32303a550c9770679112e35a844a94f73f749f19178937325ac4d0801482a345c40a88d5b1a6d1bbe3778da0882310445c247a98e361ea428f47c5848a0f7c4dc46978d2e027a3adc7210f8919963558e7c83bb19940ee451d8ae21d6a216c3990859127628e849c91330e5444c432591f20c92014c617005120e62e3883894c7034c531481f8e4e30aa1c1c38319e513e627c881e88971a642254087810e29ea11cc23904b913262e384c882c717040b1437b8e660dea540c31b1bc129ae3488d6e93a7259c4e9454d89fa15322cfc7310b3d0f562e383d486bb13f41ae49e589ee2792419cccf1065104e354841286531a641944141873205023e3c6a30f8d21d6667887494c7036466d48cd919a1a643488cec9373195c4dc8c549403298c1cb8a0094c72d441ca8b20830f4f449d5818688bf117c1ce839516b1294e1cb8b1a88bf30f41cb8b24882300145b2873516e106ee3a4871f082225da0afc1f108be038c0af81ba949f0f44502c05f07f126f63a4840f09ea15f44de49b78c3a26ba4a6c73309ea4a5c3f2813f18d9239e12289128823104432c48c7a4e21f52435cd430b762dc2428ccd90b6e33923e2c31f11d2098c4bb477b8d6a229c46d926d0dcd18a633286288c3b0fd41f688e911ae4faa307c40f0e9213d424d91b88a832c2c1ce8b988a6321ac2a041298a62239a00bc39306e62a82002c129000a005c00483d784461eda094c65d002e231c5024017800a005c4d88a05002f04a41eb877b042a005c002857f129a10cc307861d12fa190c5f9839717b23df48e2880f048a04940e98a2517cd1dee1eb800518150f5e002874f0ef6197409480171802302410a87330cba00242bf865b16220e5c1ce8bd5173e0c744288433067e2fbc4078125026e0f5c35a8c6d20ba2fe2094c00500121f143db40178012005c32e8bc5000a1d3c3bd8129086626da51ec6b5108124c657885bb14fd04a649889b7042a04a2512c61508120fac2819402936f005c3e2c65d0f8924c600b865d118f0dc41118a948fab13f4636477b86de484a00bc017042a1dea00bc7d50ef6253421980168fab088c3bd47b797920dc454c43d7806a0f5c463477b800a00245e48371000a2a6227dc18727a213ec483470d8bae18f236fc58f23da47c427b882f141e0fb422f463d8afa18f230eca25170d0abe5868bdf17ee1f1c5cd41338e6615fc32d81328253253439980090afe196c00b865d18022fbc0948749081e1f5415787c904a6095419f88c7026e31b2094c0090cba2f1439d85710ef62fe200bc931129a00140948b15002e103c32d80090f921d24399857f055e1edc19f825504a6184609b86de802f00147a0860f13621cec5f9801717f9183e0028c0e825300140948c0a826726dc2048976825300143498c0e802f1c9c457885d000a13b43868a67062604a40998f590c3a18443078a53149e197c4458016944b197458a443d881610f2345c68b1a7a15d457646818d022c641ca8b2a890b171c357848f090a02bc054844f1449158627e85609477322c5d84a25930a21d2498c0051262197423a4a058cba00245e249cb93962cbc2de8b2c939716fc2e08c889387270c1b78bb69387474463b49bf962217045f149b180122f224a6c94d136200143a792128ac3103c3a48560936319740048d0a92a31ad4611494d800a1d3c4a892128ac325346ae85610b1644724a8c009000a4742498c93116e616ec6a249318b6e16fc5c04901a54a039a473c4ad0da122ce2be91b88c930fd402e85328a5b164c29685930c921b02449c5710ad634ea42bc1c510ae16bc390920890af07142d8485184aa051c8e3480f863a3b148e24005886200123e4c715136d05164e181448ee32a541b88bc48df3275c43684428d970e6c1cc8b008d2b2c141ce8b92808f2544023467582be0cfa2acc86b17a91506583839d172900362e98fbd0ab10016002800d0afe1504314c1511a6e0cfc302c3f507da25da2a0c541000915663a4840f0afa13d424d87d28a83002420cc21513a90036002821d0019026604284fd16a60262006c4190012001410c800d041616d43a7865b0c0a156436484d3081a150437c9059003e42bc21e82150b391566302878d0afe196c47880e70ab217b436589d70b561c6438e94630ca11816004865b0e92103c27e855901ca1b242698541195608f22acc78d0afe196c47880e70d96518c329417982f20bea006c005043a003228fc721064226f2159c33d068605344bb4205841208142ac400d800a029c1598215001a147c1b8860515250036006839512610ede4078c81072a3082159c00508320edc05382150fae1c9c467886105660dc45498a8f0c0b2a145458869152d0ace00482b30cea239c48043b78832001405387d700121d541db82b3126219d44808ba7178a3ae419a87c88a9725dc037833e8833) (q (ReplayFast.packedGroup 6 0x54e1a1843302a6295a508ca8b0866088c38549bf8d3e1a845cb47858a621c9c4df8bd514ce2f145cf8b110ee21dac1d09261286e34e4414837d18121acc13a8a108b3f001432d8cb117b1148619e859f0f0a207c510899f079a0c7c189876b119e20a44308cfd0686049429082231a72336c6768d11286e0e84a0986b304ea28445be8c73121a13b467985188a43207c4cf8a21119e21842904d1199c6334c66f83fd19d533f65108d111a0a341c67d83e309da4ac23c2c59f067a0c7c3908433136e2d544cf83cd17b61e14564c72918191e1646488cf10ee0dfc6718b4d159233ac302c56d0f09167e19e87370b3e18141a18125028e34041118cd70a6204cc82b8c411ac633f46994d0184462db2533cb9f0d462f8a302c59f067a1c84302459f8b3e1dc46b78343024a340428780c38e4e22bc42e8a6706e217cc5df89fd01862f02533ca8f14ce2a42680c69f0d4234022cfc7370e4e0cf418f8721136e01446b783430b3e226c0a988bb026634f43ab4d6f9516294c1cb8d2c8b3f167c3eb4521962e2ffc5fa89e91535036e8f4852101b50f6609d831b0e66094c0378cef07b231526b2c26f1ef535869cb93149abf2e742db8b98982f301c54d857317e9162639c8588956f305c55b4d5b96720dea247c96f091d1e9e35487a686b7410c1ad4d578c7641b26a2c96f0889350e3998f709a83136421f45818b0246e269ecbf715362ffc2b68c0690eb2c5c5f4809b174914a60288b9d161e2f841ce85288f7b21d41f587bc9a77330c8e34d39826e051c01b42b185624c5269bcb9b14ce2e625e6cd0d1a0a1594683468597b22f3c5ea8bd30d0a2f3269ac571151d34ce5cf8b9717322c6c5cd4bc9842a1eda385cbcf17a61c2c5e648e9a49634ca46ac8e911aa302a5ddcb11161e2c2c28e8b088ce319c45ec8bc9162a30146058a99072e23a42bb8bba9a5b0dc45374c27961e0e5c5e94a53984e0e5452948d58d362352693c8f923da2a7c8eb4d1998a631642b28c5c851f0a3c92086f09a271a7434c8b9e9a132c042dd8b9c99a32e84601809f162532de6008b111a122fe25ddc73b06e2415c32e8a9895172eec1b88a8a8c3b163c30e8c65006a0c7c03b4c6998d234a2640ccb71a992cfe4fe8c8120ae33441cb8b3e99a31cd482b8b41872e2d02640c69f0d323342302c60526dd01de03b833d04a62742474c69f11a9167e18f871b0b3e17144748c80868f0d1c6a14d0b9aca35c42b28d5099fb1a843518d1e97ef33f45fb856f1525335e1488c0717fe15945fa4c698aca3482625ccd718961a6c6344d098b762caa680c5f3154533ce6a383e31a5132160a989fe81331d242078098989b4a344de47bd8d5e259c8bc8875127e0a044b787bc94bb2974349925883c3175459c845322c2313464281e1237a4aba676cb7516f624345c14ce58e52434266dcd611a9a24346b64c6398ce25046314cd99bb210bc8eb4cd78d461a7469a4ccf806e0e44088855a9987104c02b82d498af052c7e847cb8bae1f2a0fbc1f7071528c61a78091019a3abc01b4915946215bc48a48e998ae23a2660c6e516a312ec5a84ca3994632fa619c6a1186532ee2db8d0899631b0c655c61322fd328613a81b10845325e35584d907e24662646c7f30dcd322e2eb86b31a2532261f18b25964a099228fc71b081e147a640c6051b4d2bfe3a4857d081e147c41e4a9f87da23a2345c68b153d2bf657e86b515fd30c66188c690d32318a63bc583253131960a98c4896fb35445be8d04989f319463a8d788a1722d41e2905b1106142a620cc4f0d3e1a846204c758d321a7c69a43e787ce0b0a627cc4f0d463462342c65d0a390bb6353911905da1a12639cd0725663162637c6a1197529e62db8a7898cb1a6c34c8d2e9893235c4db42df863a25dc16f8c4891cb1ca44724c61a23a43741c546878c761a1a62bc45d03e1312638f8c4512ed291e6b885d91ac928e65b6889d1aa635e469a83db18d20e745c74a279072171c6528036943f360c5138a470aca28e2257c4af0d191ea62c187a89433216c50c8515143d311622a911887a33ce42d643b588120f441da865491a3234457f4c3d88b6452a0b1c3e302c530ee61d869d0d361a646224c3b987631843518d2c98771a7c3508c48875f0ebc9b54c318d3a1a846bc4a57867a0d0c89387a90afa441a4c1c2c105921aa452b41d392da26044c181d312e130be159825304aa152a598c3951eed0e0e35483828f4f440c61045798f1a15e21e6cb31079a2d7222fc45f20ad191618d87330f4e2d943224c2b85c608f2611c0e501a60c42610c613159b2b3427fc4ff006d20f6309883c982f1a4c3488c0a8327250c0c945f386e22ef22acc5f3077d117e22f89130ab1059e54d81671795303e2e08eb297af064c0cf81971d2d0e0e0f4835507060b024e8c97713a112362e8848c972b04149d142ed85da0a3a1a7c6870d12024c066427ba50609ea1a5cb95069e0d2c7894b959e1a3cba03cc0f105fe3ff403c48ab91563f741df4653806600840ab4227a20e0d0a070c0d101c2089a1eec6150ca63d741ee4b93856a46325c3ccc32629286643f885b262a145450c405f80be01841a14b858d6a12925c0c71f0c2a185c4e8416782ce2ffa5bfc73d23e6236c42d8e7496fb09dc6294b73a74a12e42f64b7181ca40f25b2c33d067e) (ReplayFast.packedGroup 6 0x147400c888d018629c426080510e4e3e9459592870ac61acc35a89d502ea0dbc5df8bc100c62f1a0bac9d5175a2ebc5da806389ea4a6441e82d514be05d41964019911a01444e18a710982197434f87271f4a22bc4678b2b250e158c440884f0d661ad4031865d0a3a275411d836f260a258c5df8b0517822f1c1ef87c70e92006211dc4c113aa1c9c581895f175a2ebc5da909b0f8e13d42079299107a184c1ef84490cf247bc0ba823b13260cb2239c47311b3199c13d44738f1a223434f80c314e20144393889b119e213c46c865b000a1d5429287e90d861a943c484bb089232ac2398b9b01362c3246cc88d0d3e030c53880510a3a3e9459585630cce013c03188d906de34ca46cc9d512be2eb45d784f5081e4a6433c87c902ea27fa175d28310161fac18682eb19da336c107821f17d6256c05a84df003e1b149fd488d97560dbc5de484b8f1a1a948c247ff841e039a3f2cc6b072e2ca2376c04f0ce5006622480188d9706740ed45ff84924dc22abc57107c6099458787070ffd149e1b98a76893b002439b8ee307da23041d5946503d23a645da40c38446030a1f6c9cb0e4e1d5c45d8b210c822cb2061c0c3224e0fb42938c9500121e3c3938737093a0dcc46a8a8d14de2a641cd85c1119e22bc44d886111021dec6d6892117160f8c09a8b24893b030c893873707da149c64a80090f1e1c9c46c86cb0aae2aec5598a730b8212744908bb50ef6224444d85ff1561127664a8b8b0bca1ebc24e455791b21cdc3768557176e2eac7718921117623045da88910f3e182423188f68d97030c8938c9507da236400480310fc9149e61d8c9500121c9c42583730d962a145468a6f153209242e085fd1ef23e8c44083e30a4e2e2a425cc3b192a00243f28031150e1c9c3768bb717562e445818ee30b8222f42fe47e5950e155e5c58575176e2eac3d78c7c8a4f092498288e507be1c244258b6a893b155c4e58fa487db030c29391270012325444683ed093a1d463a58ee48ddb15bc5d7449d8e6e2e2c2f2849d18f917963768b8a87db002401883ec8a4f4a0c40587eb061a084411283ab0762039c05a84d5003e137c1368fec87db2e2c39b8c95111a0fb4508849d8ea21cd429343ed98fa158c2718667081e089448240318b1e172c3c7874d1d6a12743f291b107da0554018802b0222333c48785e5047d030e0618b3f028e054c3388770967f030c69586310cba270a061c2230185147e1cd91da818734ac4ea8771067a0d0c7be831f024a2a2c28f80c311f23192061c74f0e6e1edc34c850f01860e5c6968b3e946f2d5c51b4d33960a19ce124809b1db9045639891d723da1e6c1ef8673022934ae69587eb04460d541a189d49a57347c0a9c74f14ea3df40a94d1f84462752099c31b0265203e4b3880e838700740e14cb18cce32c2332c78d0cc9311630c8c448a7b1cf429e464d864e1932530c69b14c1006600c8580938b0e6c4e24d118e523fda35bc73d0d6d33f62b48ede958b1cac562416b8b8a05aa0e1c0d5038517d647c85f490c716fc431407180ae01c20c2d2a90309330e24a8f18992317146e291d6911b223434f86a12795167e2cf8b0e8a1b00b4046850d0eee4e9a63dcbfd23722fca558ca73072e2ac2483c90719212cb6596901b18f5236634f88d8960f0e6c1c98b0685ab0b546618dd899db0c347c180f912c1336e1d5830c96af0e6c1c98b5694ef0e6c1c98a768ac311242b04cb58fd60d541a14c9d89be1acc75849218e622482338ccad0cba001432d91270e6634ec64e8aef0ce132b68938146993b001435483da991348242f64c2d98062f9428e8bf086030c049d34aef8d864eea4d0c613185a00cc8a889a106aa2bba637c7310ba61aa488d49f3851246044f98e90920f32b428e8c9c88c71ad423145ff8e6224845da921504ea44f41118449120e17fc182414786860cf40a38132810b1aa404240998bae0262490c6a923f51f5e2e587310fad0a3e39986130f1a1fa494486a50a4a24848f4918517d64bd414785a1075d2d8e5cf865d17452ab656a8b630c0a347a28fc5830a3d299e1f186328faf1f5c61d8a2b8f1a47a24dfc9bf14cd22366958c6f19690c0602b830086d336b45da4297a4ba223414b803106d1057e50791d723da0f3c0af49078b964e3427b8907093e462a4f2c4f70b8a2792209c4f70b8a104c623489986460eac55681f70e2e29620fbc323075648547cc81f68d031a0444c839b145531f62878fa498e717b48de84b90df530f61d58fec93cb27941e8449189222e2a60dc74d20e246ea0dcc1b91f492df68b483ab172a42ea59ec1b9209e2eaa2a6cbb1175a06e49a54085810a02942e48c3d0a9a287414182c2965f1d5c46188770de52c86597901b18f92af61cd839316792a761b78bc094e33eac5d84a57844a09b2508c7510aea1e163c2839b07322c823c2cc1b073a2cba3a8c75107360e645384751953a0e74539459f873a0e6c60f4413924e0f4216ac41300b60b52180c3e70602034414b428b85162af2290cbbf17322f3c0878bf087b71e3c16b41538a420cf41a1872106260c7c0a981250a621c9c3c289bf0a1e284400287510eaa19742cf8a57177e0f6c5de4a578cb60e8493b86b3195528464df81250e4e1cdc4578a11110221745108bbf19122ef2510cfa50ac60e8481b85d71ab9))) (q (ReplayFast.packedGroup 6 0x147e11a8bba8a331cdc196823500a21a7c00c82450e4e14c446785571eee213c1f1870b02ea2e645dd8bed286e1acc3e3446380320cb416c8a75046a01443a78733048a18b447288830a62230418e91c51dc601743ea8cd684770cb400c82d914ea08d4028874f0e6628ac1fb8531047632c466b43f7863a47140ef805d07ee16841c741198d86046211ac23504460f5e2f98a8c855f084452b4235846a19741eb80050cb61e3c2718524846b118c196869f00321c9c1b882af0866172c2c78d2d11e619242e08c49046a094c19f8a85024a0e749b042af88c60dc428c82af0af61a7c00c824507c618cc43f83710e761e3c111850f8f6e1dec54b42af865a0064231850f0aea0dc42bd82af04aa094c111837111e6147c548450f8a1e118c1b8869f0032091445f857b84462a3a28fc7330a3d1466231832d00320dc428c85330af610cc2e5858f1a5a23cc324839d1892094c542457b95be15d6298831d0ac3088c07a453386e200641228533086634b461c8a968a671a7c00c82450a1e4d647bb83e317e1118e299832d0032118c2b0825304aa15d44b18c488aeb1e3c12282230e6e1a7c3db8bbf07c61cd42ba8633158e21fc3bd45618e661ac41ed44638a660cb400c84630d2a0954490825304461ccc3a787b7177e1ebc2ba89fd11f6147e3d48c2088c7147c00c869f048a118a2abc69f1eee0f8c5df4533865a006428f82450a3213c446c86948a3f170458245198e6637aa239d28309be0c34362822500150e0e66a9314865b2234196865d070600648e8865b04f609621c1c32d000a00643a7865b24262bbc12c432d8706170400c8245065a11cc1cd836f09e34d645e34473803209141968bb5262a21fc4538d1f04b229c475d88d913850cb61c185c10d3e0064122832d07360dbc231d3711eee158c1ef83e323da2efa196c7370706170434f80191a3e118c12c937914e223644e184c108e6271c7ca856b0d662ebc2a18a5f065a20f2239c5d70bb218f45d74463975a14745384383a3b62c0a175c57b0b0e178464842af8e722c6a11dc69f1f49054e1f1851881871cc427b87b50649018e359943480af184c670404f81361f0a00cc019009e449c02b8bb307362c4202bc019009e449c64a80c300c6235402b40638032013c8938c9501860bac4df8057801232dc60080090e6e4d2c4028bee809f006406186310ee23df40318cad086605bc00c86310ee232b403180c311aa08ec60040198032013c893805717560e6c584405782a6013c00491270032030c02b80470a3a0abc1cd8b0706622c545dd82d509820ca458942afa24e011c02b8b03176e2eb41cb8ba9242a0b5413a8bb50746436475d4153809e449c00c80c305d6011a02bccb31761013e00c80c3009e054c02b85f3111a3df40b784331519054e02780190cba270c338897c822b2d141cb8cbe80af04540a98f7d009e00643b380c3184e14740ba8057115222f40b78433189a1cdc5fb875682df2eec1cb8684822b030c538851d009e270c00c851f16062eb41cb839d17522e4416a8bb50c122e9c39d84c10ed21d9c35a89511f2a29ac5d785d70ac1013e0278063996a054a027c0190a3e2c0c1ce88d91721006603180c30032449c0288009009e19cc5f0404f81860064893805100c6013c1c180090a3a0abc3938fa5115e226c59585631102229c08a816f08c63aec107880517f651944f24463900a2ff20b7c56300122fcc4b882911d7605ec2078bf125324c4c48b90eb043e1aa4665816e822b158c004851d0e9604545c54383855e030c02780630032449c02880090e4e30145d8837315263e94457889b1192220442e88a7111e155c5f68383180618242318940870703141438324855f013c03180c30032449c0288383055e2eac5cb8be706e60924546847327790abe0618019224e018c02783830012147402887271f4a226c4678b2b0ac615dc453884f09e224141578b9b100a2e62157c727119e213c44d88a7115e22047d18b2b0a3a09248b6930511ca0f7c30387090672049463d82cb0d661f1c2c08533055e2fec3bb942e8f8f1c9c5dd8bf10ddb1f1c965812089e31c9c5428a87153229bc156824902420b2c3e38dad04ea1acc22492dc870701440048cb917c230149de85631eee0f7c1f191ed17d9013e00c80c30f1a013c185928310161fac1868ced043e07ec1d883ab01ce02d4278882d1a05013e00c80630186449c02880090706013c339cbab06e63e9454684738ae215ac5ee880517bd013e00c80090186449c02883830a3a018c7d28b2b0ac615dc23989050dda199c402804f173619cc58646ed81860064893800900a20e0c28e80631f4a2cac2bb8473120a158c5cc8bbb0cce1bb2482cbad100a2eba239ca85150e2fdc8b68cb11b590e0e3938cb9173a2f84587812126b209d49448c0280c7030c349869f11aa1a3c4df8be50616202c3f5830d0fd21b0c9a4828319da087c0fd8cf0803300640a9867100c50c063db843319b9018e031801902a632d446a823b8186054c65a80510e4e1cdc7d2889b269615dc453817500ae2a342198bdc80af0cf4190831f1efa0d0c16586eb0d660bdc1c182c90602015c51841758f6e10cc5f94063818600640a98cb511aa0cf43908f7d00a230d4219874f17862f4c7d28a2119ad00660618a71111a1a7c23989c30cba) (q (ReplayFast.packedGroup 6 0x1a402880cd063a259c0708f7d238a077c07a827905ba34e2066c9d5044629c4066857112110336028806902da275411189c30d320eec066416d80d201442e387290d560c1c8ca89d5202e28a408f822314e215c477188bb118205b41b78b03176a1a5c1d28b9082db15c439b8bc70d26244c9a58331174d047e2e386ab232a1c44389838523420b8425c817c822b3b8c45c8f450e6e47cc8df858c819b03842e38ca508ae215c39b8ee320ae22ec461859f0f0a472c43b80cd07be0b841578f9680d305b40288069022a047c2838433074e47c40ba89251516158c578411f822a01a41a0816d00a21ca41dd811f156e06ec2988c27144607ec32185710d6a2f3ca1b8b0a83f71cdc48988f7048a0f7c11341bb956e0eec39b80510e52415c3b588b5105206ec35786431d32300c9a58bf0837714842b88b9d180a0ab4601411f868201a41dd811502da01442e387370e9e115c0dd8699023e335c77183ef1f4a22e41a683a1184e21945e78bd109da343a08fc4fd06ba42f442a811f067d06ee5ec8bf3180a0e842b883ee822b01a41b7834102da1cdc39489c314e22ea458186990b760e5c82b88c906fe28ea034c0510b8e0d0465288390e6e06ec03484330eb60e9c8f88925067a158c473406980a20d040b68069119a07ec52981150d5e08d41218e9911823b8c65185711681090e3ac8b48846b33141cb8b4a83f70d4c39b874f091101a60dd80510b8e0d04652883908ae07ec034823504a625dc59c8243067d07ee1a0835302da1cdc3a7853103f612264ef905683770d040b6873700a2270c53889d503761a649a5894b177d0d060b6873700a21e3c244848b06e22adc68f882b04460d0428785311a5a4fdc547448b89121e3c0b6873700a2233468f882b04460d0429889250f6e2efc3bd93f716091226028818b1a3d11ee39b8ee320ae230474c8888884b4c14288842c83f71a64619416d80a21aac2e383070f0e1e344ea816d06160c343bc8b7103f6087c389895b0016202c16284df26f211ec42a416d80a20c1c4ea84250e52088c538816d06de2ea45818b91176a0c641d08b6682db29c4340816d091216ec58244898e6e01443a790570ac647c44ef44638ac648f2212c05107ef115c3f443ef9fb6322c91e43a7a3e2163c08c41c38e521a841248f508007184c35385c701c208d422b8839123a000c0418287006e070c748896f0915089e2e38ca5059620e4113833d06860c7c69c42278cda1abc37893a7015e089a034c5c701c2329411a883915410166353930308ae29941d3805900d10e9e7cb8a6509b616521a0c4d707e2348c4d78b6b0b463f84243405980b20d021d2c6af0616136464e42af89b63a4211dc2af04750cb63c78f4d135d0b2e4b386af05960c064b3831d099e136c4c2893f12010b2e4f584848477137410889b30b9a1aac33293491376113c4784201863a080211ac0af07e62992100c28922fa2b04910898483772af43f2411988ae1a9c27b910107e20c143be820307dd03861448200819b1c7430c861b148a0e141f9883280a3033407080510cba001408c8be680a30cb400c80e1048a033411a83d700a22f84219873717ba15c43ab88bb10fe216c46c88d50c5a4d2c383816f031e1452070c32d019a00640dd865d000a03845f341bb865a033411a89bf07ae2c24219873717c22f749a5839d172d044e0898c37073a2d3a089c395072e2c7a070ca750d86199c94487e9051e1e3435286f708b61fb492140cd819a001432e857f046a0cb439980190eaa03841298255086226c460281750c2604cc1f18acd067e2ff409285d90a2e0d3490140e1865a033432e80050afe196c070850708660a3c0ba40e1819a1d54196823500a2197434f8019048a1c9c0708bf307c625f428540e180320b64002857f0cb61ccc3528a2b0af20fdc9219288819b08d41968019048a03342198c350226038446c87b709820ca449240e18032094c2198737186a03843db8b2f0ac6349a070c30d061607ec0704113865a0334219823500a2006412281bb0f6e212c089869506e234b41ce8a8483771cdc61a869f0e4e13040dd83711a5a2a141ce909b20ae0f7c2b1860f17ed06ee34a873720ae3ddc59585630aee0f7c3078ac2819b147c196823500a2006412280cd02260e740dd823b0a3a23646168bf309820ca211dc32d003208d402880cd0226147c1ce81bb04aa094c39b8245186a08ec5e18c2d12ea30144bc8bed0d6a0ca481683e3097a130c1d383a51fce4d7211dc78d061a1ab4941830b03f6087c4e7843700663fb4140895b249a2fac4a484df0a0612e42d941bb973a14745cc41138032091429984f0819b0cb400c823b04aa06ec18e8967234a47140898ec10abe033475f41bb8a320cb411a823b0032094c12a846300a209140b7851d0d521cdc34f874f0e4e232445a905711ca3d14410879f19ae181c0dd870b07421094a0941bb8d521ccc4f1830105961e9c359848903751466196823504760064129825508c601441228c350a3205bc40785258c323afa28cc69f1eee0f8c5f644638d520c34941830b03f6118c070ceb701c23e0c4a988ea88c7273c10f803304da28c211dc66d0a3e0cb411a80510d3e1c9c11d84630c0e146418e91c503be04941c781b10a4a14742a0929317311496028869f0e4e2e74294839d2339) (ReplayFast.packedGroup 6 0x173426b80a521a61c540f280c5052e0efc1b18309056e0844783845116ee422a14bc0091dc622e47a28737073e0ecc3bf86b322a20894228895a83cb1c549bc89fb1ef5074e34c873707da149c63e41a38d321cdc3c7892106d20874304877b10fe4c549bb824507be0cb400c4181844600ba052c0af07e62cca042c1e520fd00be33381a3014a103c04287330636449c7e8824504aa094c09287a703020a5c0158093150200bc62a842b002900be065900501b200bc1fc84e9087e158c0e94297834602940428227a24e094c12a8fd107220604113813b06f5089e893825304aa3f441c8831b081e0024540865316ca24f412892990bae0e7c23141818afa349a042c1a3044e060404289db16ee2c6428686af003102160d181810922089c2a48699014a002477188c103f61abc74c836928ca021413ec73709220eec13e905706622c0c1cb8ba883f712440fd4181844e0294207874b220215f427a80190aba174c0c08c5b0196035c06c892c844f068c2a48699014a002412289890e6e089c5c584911dc6244c39a88bb06d221fc42d82a10c660f7c13e80b114c909f62488737122609f2113c98901c24de4398818b116e1e5c6ac9166831722cc1fa897313fd02960c591270316068c00485490156089c3578b19034600245fb8ee3118215240c580ab044e1abc74c83690d321e7c0628287052e368437780a507e60fac2158037002a0ee4228864c852f2fdc77188c10a92089c3578e9904fb000c1b4422797ee07ee77188bb10b621fc5c585490e6e1cd434c843b05420b7c5d540ab8d321d2c0b08bf700123b8c460879f015617441f882430dde0f541b440ab97ee002477188b91e8a00640fd8c5f01562ddc1b441fb97ee002477188bb11221cc42eb83050bea13dc224814f0f6a061474d8368815700642e980091dc622e47a28f4718be1acc1b486a914be31bc16480ab1341062e0d1874b03160c6c12a82531fa207ec113813b1ef618fc029827d0baa26e41ec86af08564e8213ec74f0b3a04ec18d87330e96293c21f8fad2556356a113c31b0e661d2c0ffcb651502248c08b86370e4507ee0c58fd10636068c3a5813f1ef618dc623418b848a068c3a7874b053200249bc89890e6e2fdc77188bb10fe216c13e859d171648cc32082a10d5e058411381cb0baa02c43c981e7041607fc007818b20fe446c1b082c503f609c414b42a19716235421d8be1269618b4383851506662eaa13ec74b1312068c070937904fa33e445b805d1ab2359412e427d83461d2c4c4800917ee3b8c45d887f01c2091446a862d0c0e09f46ac8c4684fb068c45b8cd8834705240d1912703460bd44a5821502e71abc3a582a113b60c8c13e921507560a04142836512de05cc4f5803707e61212150c3bb05221abc0048b1900062adc1508fa485eb068c10a801885bf0cc47d241a385be068c7e9825504a63f4409b82f512ce289a17acfd1144a157a15cc455188a4d0c15c82b50d9a11ac8a341a385be068c10a82b393124de435782450e9600249b18227242a0c8c5bc827d05020ae4573896f0b8e31fa113c3bb05221abc0018ab70565068e4c480e10e96164c08e83f11ee61b04390823304de48840bb892306c6068c1d880e712de089a16fc215018609140048b6d02de0b7c4b38b7713ce360c9b88737122610441cb89f485bf030c0b7825504a61ccc3a5831b0c223f420b7cb6d048a002446a816f242a51945c9829126e20b7c24e890685bf0e6c5dd416f91aa2db4148816f26e105560aa84f885674dc4150c47b19050a3e39884f710721ed43608d9e836f06dc1b98aed14f229f20b6c5cd27221b8407340b785ea02da0a3d05f100d046e0b6871d028d0336028811b042a033410e82a0819b0ab402880cd042a196c2bf800508620a3a08dc0cd055a01442ea811a819b014410e8051019a19745e440cd819a014410a82a1855a014431483d7186a147415040cd855a01443148215186a0acc2bb80cc85670ab402882150e6e1edc34c865d0baa1d5c12188bb1182249443f879f05660914319862d07be181c7cb82e10106082c57542b38e661754869833d0686053416f86ef19260fac15942df94ea0b7a1a0c893068d06162e48b5303090c0622a83eb0c32101a165c8af1b8e2392157c6b523e62e145a888da855b106402842439dc6045435a88bb11821dbc3cf8cc0846b17542418d16844f103421f41fb8d5e02c42ea92731b420a1c141825d07e6123a0ddc42f086a25aa0c5c8c51b2d05d6228898482db115c4d641478baa115c170941f0382215c20d40e1806a45ba034cae1130901661c9889a80a301a43aa80050cba15fc028816d01c205d43db8147048a000c283800503160eec32e8c050e5225f45b186a11256142c43883df148a1c8402c416d80d219744e180e180d201441fb8004819b34d461a406980d20de402880cd19920e9c0b6843323e224943db856301c105b602880cd12962752066c06906f21cdc028874f02da03340dd831d12ce3df48e2824500ba07ec55b822719ae190c27e82350d5e0c043de825313d60e7c4e7902d124908d64b3831d0e660b64636422787761cdc3948ee3122622ec5f891cb19a20f7c16541fb8f1e3a542b041bb9386242468f8a710ae224d4070cee311821e7c45d88910d321cdc48986b50b1a0e8c3f986e4819b))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4c011912727be05dc1309355242a19d4117827904720914219800902260c1c2e382dd07a232a41cf81550ea63d04816834082ab1cdc489886b08bd044e2198d0105223b8c7d288bb1402190408940a584460292033c4571f2e2994176801f00cd029610a802304b200640cc81cf0d1e062c052829109b2083c10f92d111e2039c9a483b105e232f2052c009004605542498ee3118621dc45d86a10d260eec12c801909fa029410983ef23421df41cf85eb124e46aa052cb9917422e7476480a482ab3b8c45d885b0e6e1a841dd81d3183a055460f41d383a634da0e7c199039e052414841d3973204d458041cf842a06641dd80230012011a0d1c24902dd011e0238fa48333008c10a8259129600620c5c6a10d322e8a0c0c17b05f62d0c137879882df1ca4165416d8e6e05562ec8f90829f21fc2168b5f2609052e49181111ef504e6350892e81c321fc2168ebd2609037e35083990bfd029643f885b0a26146c383862e809344047de8c570e9a0b9400c402f8e6213dc147802f14961ed4360402f8e6213dc147826306462d1a011c009005e01243998fd1224e017412280a501be00ac0658139200a09ec10e8a8123f624842c782bf03d20e7c01184f51aba18048c840238e6e035401182a117ae244c48840df814a012407086af01bd038609c80e1014a0124017912720523f4402e831b0e661d2c527821d16ca19144918365088209c41d984d08273088c05240e1814a0124055d12704a63f4402e8c48814b01248938fd100ba1ccc00480a50156024401580e102ae045493983bd16dd04564bd89710a3a25b2070c049014a02ac9a992a68157012489382531fa2017407080ab0a96175405883eb08a6451a055c049014a089c05280ab00920c6c5b2802f01c2449c7e8805d0e9e16743a589230c8a0d94138805307663512070c049005e029489382531fa2017418d87330156038409d854b044e1d3c2ce874b02860ed2070c009009202940558737005e09ec89382451fa201745408ec1216a0384698822716da1d3c0c4859d1226104482b835b1e4a073c77040e19fa22a0408b8653224e0174399805681570124052912704a63f4402e831b0e664d4c3e889d0814b01248938253048a3f4402e8fd3029604dc0a480a50d5e1aa40558d5a814b00bc0249127029209ec7e8813702963f4c122805d014a024404980d501ae0364882834f0bda02ac2e392a881572db406c80d50126023c09280091b0617b42d984eb1dc6286445d40a580923f448938253026e01746ad404980920874017827b02de1524024878f001202ac05286af03160efc5578211044a0eac1d8814f01cd02960b780ab005e09ec2a480490f1e00240aa8309060627240528369022a158c2f28211143a134409c40a582de055418480ab02b200bc13d854900921e3c004946501c211842e680731ba205b46fc8a351b360294802416d853242e415e8d9b1b72066445140e18032074c07090b90bca27e43fc415582de02ac017827b0a9201243c78009077e2abc108822507560ec4073814f1e9a05b20a7c01903a603842b185e513f2134421e40ab805e05bc024800904f6068c2a4404982de00bc13d8009009202ac35781fa815727240aa816f00921244055802f04f6152417b874b001216341b48e8d04162872024c0ab005e09ec0b7854900921dbc354836911f2174c398869900121cdc08a877b0ac62fdc43f8885236213d49488ce7029e0f7c9704049939202ac024802f016d02ae0aa818b139205540b780ab092200bc13d85490d320bdc00481fb0b1a06020c5c6af057e0062055c0490156440400c40ab89ea1cc43da8a1b04b90126017827b02de05542a482f700122fdc771858d11820da43cf80490d6650d415a80aa82ab05bc017827b001205542a48aaf0d32062c24881fb1b421754939824326f203841198369246600dc14180610c3d062e0b78737005e09ec2a4815504161d2c00487310ba6062c3b786a903d20da41cf83ab07620454816856317ee09148d884f51e96260a0c5c155155e00bc0c580b78ba61d2c3e9840f0afa053c3cb865504de02da0c5c16f155e00bc13d854902aa082c3a5800917ee3b8c4608e9906d2184c74685ed188e0c1422e8d5882ab05bc017827b001205549538549092207ec34c8ee30d5e230474c818186d2519413e415582de00bc13d80090a921cdc0aa86af0d5207a400c8369073e2bd20aac16f155e1cc415984f50316006416182c9015e1ed40aa86130c2a050c61e818082ab13d43988ce702aa33820c5d37901c222dc0c542b382de00bc39b827b0a921d2c0048bf702c21d5c4608e9906d2184c27b85c513ee104a0c0c17f151105ce048808d058905be1118215029200bc13d80c302de05cc00c416f818600bc13d82b302dd03163a5897306c60d941378ed0805f00240178181018a1ccc18d9127048a095412982b70e9a087433381ff1d6a312431e83df13ce175c319873710fa3d143c0839f06c618dc60d42b7818a00bc3c781810e96058410e81ff12421b7a150c737122a40b4517856f122107fe3a58fd106361ccc0ff429781ce28748f340c5818a00bc2c181e5881e3bda062c02f018a4a0c1868211044a0ec407384d50d92137a062c181005e1d2c0b0878f0012152434c81a30bca3b8c08a88c106d21e7c354821d03a6) (q (ReplayFast.packedGroup 6 0x480c0658bff0432039c4a487ce80ab02dc35f80171536301c5d28bf5026216dc02a40b78d7e000400b80b708621cc43c68a9b180e2e9408c8b170ba61b1c5158bdb182205042dc80fe828309dc18b83990e5249848df81c282331a8409685bb138a026c07fccc917d102de000835f016d032e1d58bdb07262a6c1d983b1073e2c5c7c1812d12a6046407040b780021afc00b87310f1a2a6c6038ba50d42092405b8b170ba61b1c5158bdb1822182413b8141262a155404a887d024a079c4108400816f04b42dd805480b330440478bda80ab0e6435081a280031afc00b8001177100c62db873d0bb20642000c1bd0d7e005c54d8c130d32000402a821d162e0e6c0188bf519fa07945ff4031843a1e3c490803102c2179c0af40558d7e005c6098a9b180e01545fa857300b101560de80cb00aa1afc00b8c0718261a64394910117d216e4260870d1f7d015635f801707360e4c58b8b3717b5000635f801718261a6454d81bd04b22e941248399016e2fd40988405180e08740ac8b171dea16fc0cf85691d0e2ffc82180ff200a0154000809b02de2fa432d87f4816f02dc10e8750816f1afc00b8ba5073209240de80cb09ea1afc00b8c13180e1a64394819d0cb602dc6ae8f7316aa175c6148be8833b304c603869915361ca47b98be90b7249d40b78877033a1bca065c6bf1a7a032a0dec1bd0ac61afc00b8bb918261a640e78bf50b062ffc276891f03a7087458b41cf8b1e06f62b186bf002e06f45fa8bb91536304c60380598d3207345d285b700b22f6c90a946504ea304435a81b90539016634c81cd174a16dc0988729072601645208677078a101443884eb07be0f8c3138be9148a1abc74c8c10839b09241cc8404837b158c2be80cb8d7e005c3948bb918262ffc60386990196176439e81bd162e05845ed839314c22fa435783f10162123422484571822182435a92b482c31d2c0b041bd87364f22065c6bf002e2e941cc8c0718262ffc39887290bb229845f483f1037a16ec58b84f70f6a032a0dec3990d321ca452441b987360e4c58b81bd17b506de35a82b0833329241998b58832313b42fb8fc510e60644433418ba0b61c1c742414d8636449c7e8814d027642b47bd416b8b223f220aac6131d22039c2578658829f246410e8da3167504f600b8399037a2c9a08cc6a90232126412282c90586025413a81db2306433208cc80d102a20843ed90cd03b609d404a90a8822b353c3a681f682271df48d091490406249c1b24111864e4e1a070c2c5059208cc61e40cb9bb213dc2e29197027a00dc22981e1060a16c464d8235237a121a052ccaf0b6e327a047c2490705011e3948f77115e0cd4440885d0c5500b65538c8707362d72015c02b184a0e54643402b87320e4c61f40239282044c631401b8b26044200bc023002e00b4048801b0056023406580d7014a096c4ab8047224e4a3c0ad808f043a006447789b300023bc41888b88811f002402380a5002e045401189570d42006c015808f251e056c248938d01c2240c0db937081c3023404785d503cd02961118023002e023c9c68215003600ac016825b144e0062023c8f9002f008c0528017008e1a3c350814f06363f4410e80f51fc21f5c1f881cc808f005c0528023008e1ccc18d8fd1224e098412d93df046e04642b1821d22ce27c407041198046011c18d8017014a04640118017008e449c130825b046e4f7c3c78fd10636002452c894306c20e7c1d883b309a23bbc6914119843a03d2070c78f128620bc1b083b1076608fa023c0170f1e029401180e1008e158c10e82590bca00642e684d712b1011e0118017043a00240238009014a005c77188bb10fe1cdc0708023043a056412c8019171616fc9a089130c6618b41b483df0a22181c11d86a71b7a2df403340e181c2158c00b821d0046096400c85cb0e621e3c05282eb09ee055441791ed23ae283c3cd847d044a41fc32640e1804609640528017043a006408c8373029e00240aa8ee3175222ec44883a701c1046600b80a5004600240a781190e6e3b8c48988bb06d221fc31686330c0e0f7c12c821d00320554033411984922a1a070cbb50c1205ac13b89a903e1005e00b91270046098412d823727be0b6418d8733014a459c06fc74b1ef5005e01180a5002e1a840a7401781c2029424880e1014a008c0048017036e011a00bc1bd002e038401180090e6e153200bc0e1014a008c00481bd0232037c00b8fa482330dcc0118119154a16dc554411986e6002408c8add1dc622ec43f8424823316dc5c54111849204e456b816e81c313dc2e28731014a03842b191d7093e2fdc3a6811903da1e6c4b9898d0222232c9c44119804602940a780e10ac6475c09291ed07be00240de91f10231053e5c883731509046608c8a870aee2ec208cc37304924c1409c8887102e126456785b91595044e09c8bb481c313dc2e280a50046002412c8ee31176038400c81550d023e94684814f176216ec58140e18012029477188bb09ee008c0de811901c2044c0dc40e181c2062a08cc0a50b8a00246648549048604641b4418b8e522cf45d84155874e2262089c11306e6307c2dc8c1882272aa42dc8aa2814b088c0528023224e4f7c117826126aa09e411c8fd1024a10cc004811302aa0c1c16e85a882ab1a7c35087651882358c6214113814a) (ReplayFast.packedGroup 6 0x10cc03a8fd1024a0984893831b0e661ca412d90ad26aa083c0fe802916f24b3433a83cd081a191c45793f109d6217433b842302a631a205bd127186231d452e8ec707d60ae2050c2610301023e00b834500020cbc025818d06ea20647e881370d7e0984893806d0e963f4c2198075224e09147e882610e5242b49aa820f03fa2de433a839f07620f3447293591eee1c040478a472071023e03a872911923d143a5812502aa03a42118a39017633cc3bf90390fce177482486bb0bbe28cc43c40579fa20ea43a59353224e0c6c399859d029a0ed4617404b80ae000418d873300963f441d4916680af00047e8804b02760984893805700db094c6ad405780021d2c0a6404b8d7e000489382451fa2098418d8733002e012c32d8b1700aa01d45408b650ca63b0408b892300ae4e340298271182229745ed8609072e33941ef806d081e24f44a3844080db449c18d8b651246014c3a58fd104c21674322844280ab1d2c18d8b81188d012e0008fd104c21afc00b804b1d824e34036805518ea132452e406d80023f44130804b1d824e3454081170ca60c6c5b286bf224e0914399801700da46ec94c840f00ae0e7c2b1893d0bae023c5c78b8d0d6a1e0c98a408f872e343468a8d611fb101b60c4806d072e2e0c5418b7500622dea036c1891a1a2b4468280311a0d01567e8865300ea0494893824504c21ccc9d888e510e2181c383898d00ea062433b8ae51a8e2dd43028d3e8097000402a804a80b32c5c1cb8bda80ab0984893825311ae3f4409f837a809f2a6c6038b170c0a2ffa025c0011fa204fc89382610636096c856801b846e296406f40018d7e005c4c8800104461afc02a80a10035008e26986a504da1bd200dc0010d7e005c0118493242a006c66d9465050a2974192814e8037008c000801b01c20eac249865b009e1e34025404f802e1afc618806d029d012e0be86a50d8a4702011c0010292005c35f801b0cb60004011804b04f62974061814e8097008c00b86bf005a0004025899d134a1ca403a876b115e200440b882910ba2c5c0278d0518a605a46a8404f826a408c24c8bcc8097252c023c59302bd008e35f801b002e196c000802304f62f6c18b8b1701862fd40a786990c4a359c44e8862804700b4603865b016e26943948bdb18622c5c2dd876b102e126409a80c317e9006e35f80171772000410a804b0f1a000435f80170036336c107821f052e013c1af86bf002e2c5c6088693008d006e39489a5024e008c62e8b8300b2006c90a8cc904ea048469440598d422e0c03a8d47026a068a00dcc5d170634340478d710d42049c2e283f716aa006a011c127134a1e34011807526b2016490a83ab04ea0efc17b81c301de319c08f899e80b301d409389a500b204644ce8115133d04669ac816f19622e3409a8d50822b1fa494486c308a20a4c332817712b632f202cc9a500b21a845938c3f18b2314c18b811880b3049c4d281590cce02da011c78d00b2164c09389a5027a2674011811502dd04f64d2813d1252267a09ec16f024a475a025c0170d7e2ee402580a1842a0002025c6bf002e04f402580170d7e00040508493029d056603a88e526b21c1c5c68d0b123e35420a7c075162e06e45fa8cd717fe04d401240a18d7e005c0258001162e011e35f801700ea1ca4016876b0fba06341a283771316263c5fa8bdb1036011c09a83e507c205bc1238795036a0752025c0170d7e012c000813d00b202820a0cc070b762c5a09ec6991825028635f8017014204f41cd802d171e4854a328275036e2e3209ec16f1eee045609283df1bb1028635f818d002e1ca41a28331066a304c1bb8b17116a206c40e889510861ec40508bdb242a519413a83a318210286394876b0fba22d444a889b114e301c4c7898b04960a6408a91e10dce1bac25f84c50d7640cc05081b303ad045608a8c110896250208ac2f7048a1aa47f782c88097012c35f8055802e2ee2025c05500021afc00b81150396012c09e802a8097005c35f89a5186206341a2812b009504c66b985b71aa504b66a885b71ae104ae60385b717e9012e0b788e51eee012c305860d06ee262c4c78bf5103604ac3ca411580aa005c35f812700ea0452093c9191b4504564d28c31022904662b28862822b05bc58b80ff826a2fd2077c16f0197314c09a8b2680ab005c35f8bb90002015406580e18e96353a065d215051a0c92036c3230e96184c62340558002085400b86bf005600040c6834500a901664a58b5480ab269461883771316263c6038ba5162e206c2dd813902de239402581270c1618343ca40018d7e005c0008bb8809f09b426984de8003000435f801700aa016410e8a9b0862196c03681151822013c5ed406d8d4a196c03689b50d8a03ba027cba504ee182412486a1162e04b424c88130ffa2254027835717d102de3a59289052624ea02cc05500021afc00b805906161ab4186821d042208941d583b1005a039c26a84df08e61acc25c80e1012a314447e8b1718222fd42df8eb10fb2076a02cc0550002005c35f8059043a2a6c5fa8131174a1a840a78b170b7e068a02cc6bf002e074c5d280b7022a016205bc5cb0e620bf202ac0010d7e005c05b805508622a6c6038ba517ea1a840e6405580aa1afc000830d07660ec41cf86ad061602dc3c680171536301c5fa81310b6e))) (q (ReplayFast.packedGroup 6 0x552037c3bd1b4101ae38f87170c3619fc677865680ab02c4532814f08ae1abc1708a5f0d121c7438f87110e2e0a0c3be813d19de260a012c5b5194a357c042876900d6033402a873f025a182405281590742023c32d802500de06c4823882911c61dfc8f986b3277604c2012c08500aa0e8418c873f0ec61da401281b1208e2094414889f11c614247e185f11a8d00962b183bb0876357c05880850b6a079c10a818909fa0092052c5b5194a357c042843b0776070410c806f042a082c0c492d1143a27b4073408f8eca0eec21d8d5f011e021406680550e7e1abc2da87690742411ca0982af036209d40379273042a0c2c468408f8c1220944138881112a1f1498a406f810a01542da8ca5077610ec6af80b10ed208640f38215041604947ff816901be039418190bf24e609fc6d0845304ea0a04122806f02b20294047941281bf07ac4a3801480d70eec21d8d5f010a16d43b4815f10a2001439b80df00d61d5c45d88b910463d140b0816b08760eec6af91c3038208647ff81690bae3f0c1cf838d09c20a040f5416b997633fa0b4c3bb0416086421d8d5f0d5e02142da85ad0b5e47d4389844f0b3a446c83f80e706960ba493941618d5e0e8491e85d72826411c13a81b124e6176c2d640859abe021421d415f9a9a16dc6b641599a0a16dc6864155967233a401b414f837e14143be414d8236029a0a5cd4b0b6e35aa0a4c73f07423aa209fc73f0ed20e843bf88db1046504c6509046827b175400a891b0b5504ee8f988df0f3e1f3434c902d191a2e1209bc4c12409026e04d86a32699049e0008770824330045fc85d9181604845888127026e3f62093cc0117f2158c2b592fd181904866008bf9024e302c6008bf9024204de4378f45147a210460486b30a862f544298001178904866058c0117f21764090894f17c604dc51e884118121acc4c34137981a2fe439e88dd117a1d5c00482150ee104866058c0117f217640908be3129e049e2b68565152a19f45f7412198022fe435786bd02420d2460541218bb2302476b8a3d17de23842b285b723b1047e5a6813519bd04762ec91a3108104665ff836f175d045e2dd85fa822b222c331411389a2102c2c18444822330c491d40cb81963092077c25927e637e2074c73f0f99036e0938919167502ee5e58a03177102863d9903104d501d600080cc80ab337c2db8cea80a7469438f80b280971cb41cd88b480931cac3fd402987c6062a013cc7900020db45e54025881e1d2424d401b89721eea000c0011302009400d80a1004e006c012831b1fa2012c2078261224e1ccc9cd874d04a630bc12887a7159a30f401b839116ca0ec48288075271218dc02990c1128e488437e40278036009418d8fd10096103c8ae8261224e1d340008d4327be07f407a871d23de0e7c10e86550d66196c54a8c0d191e3f6a012c001003645747e88125004e10cc7e98024804f1d2c00d831b1fa200a4137873304c2009c1d48b5a804f006c7e8812522ba0004012805500350096606800917f22c446068bef0b7e358a00dc01b044602ea00dc025003600047db802680370094024800101b6009c000801b0e8e19ac97b8fc90ac606ec2cd829518022fe45f788d5033229240188ab881b700040b58027842a009a05bc0af274d023e3ae849880af28fc21b4025804a000402b84fd011e1d343354057804a0124186839f0002015c012835f00910096012800109fa3f3c047c02702f60bea012c001004a002464a8c0117f215ac04780ee81572cac579856b0dae271a012c0ab009200047e485630b22166c23a92c517de058451b808517f2235401240858b8e1e8203ac74d0221012603a8223009101d60008c95009200042cb8c0c809302dc004800101b603a402485710b6e02ec24983b71f4a02144df821500e90126024800117dd03a60008c008093012405b40db816e000405d80db01d2044c60085b717dd044e0008c01016e02ec06d80e90522002400080ef82da2fe2074c78d042a164c12c80190d5613641f8811d192e1e7468d8d41088e038631c86fa81bf08541dd40db8002302c00080b7173e1a7405d8001001208545918cb6817702dc0008c94816f4574055c0011819023e569894b08e9021639b8009000201240e483b726962fba03ac0090e9a13f41f7839f022501260008049192901b630982930d0d015e5d98b1118022fe49af8bee80371cac3968c98802f15fc35a8ebb0dce282417b86af02e5000600086bf002e2642000c0010446006a000c01b043a015c00d8001063601b47e8912704aa094c1c880ab16ca31da036c0570036000418d80f50636253202bc01b043a1d2c00d80010636449c1308fd10f1e41ec014827104de4f7c62481ff16ca09cc1d984d10ca61d2c74a864513f21102025c13f190900a63a5814a80370004893804b00ae00a400d405791b24f7a014c74d1fa20c6c39983630052015c356808480af449c130873304b609e411b898c80530c6c3a6836702fe2de43c680a11fa209843998b6501b615f4880815e8037012c0008fd104c2449c18d801b026e1d2c33388d9028607f412d90ad08d200a4491821f0a55006e025800104c2449c35f866711b2015c856912704c20c6c12d82d9003603d2025c0011fa2098489386bf002e012c2198137014202dc047865b17ea050c036874b1fa6) (q (ReplayFast.packedGroup 6 0x2b1a039c0750ac61cdc03b875711723d14039857d0b262b545748a3d074e2be203bc59300ed01ce2c9856300e601de32e8a9480e71cdc597406f80024f8a036c985071100c66bf89ab1b2d00a616493d5015e0a1401b400f8052304c46c818d0052304c00780bb0e6600c40368bdb063a46542e280f480db063405d800f000200a46098031029a30345d286a10f1a1ca45e5873305ae2e941ce814111921dac1bf87dd060e2fd443a812f03b500c63c6873325e900a660687290002063405d869900522e94018815100da2f6c1ca821d17960e8439f8c07002a1adc81c809917fd01b67be91c500ba4d548e7403180522e946068699001e1ca4000818d01761ccc0a6803117b60c748e28c6101ea059c1ed804f180e027c4384031974a0e7460686990e5200045e5837906320f6c60381410d6e27bca1b8bff18221acc655861300da4f3a014cc0d0d32003c39480011796063405d8733005205340188bdb00b20f6c0a09437010a1acc35a88211822504c309867a806300a40078c0d132200040c680bb0e660c747be91c518c2095401891fb00ee059c60381410a4a2ffc0ac8c1080632f2c3298ec1234a0e3c4b28c1104ea0e7c35a80e88053303434c800f0e5226440c680bb0e6630bc3148035006600845fa802917b60c742e78c07002a305c01884ff17fd00a60c680bb0c522fd44c88c2f004200d460686990e5200045e5873f0e660e840148c1115c6301c00a8c1700622ffc1808be90982052c902402980022f2c1d0818d017618a45fa8991185e00840198c0d001e1ca439f87330c121ad48f988db11be11b42a384eb09da04cc6368bfe801f30340008bcb0e7e26440c680bb0e661dbc3bb800f1a4a01cc3578c1318222fa40148c2f0c5200cc0108bf507c616f40378bdb074247cc5bf88db17fe21fc9488133118d01be7be82bb239d00a60c680010ede1ddc05d800f1a4a304c399807318221ad43578be90d1e30343948bcb0e7e26440a685c1286e2f6c18e8f7d238a29ec12a8253057e0aec0f4838f073e0eb40e38ec109ee04ec01b8a9f0cb610241ee400f8eee303439480011796063405d8733174a003c60986ab14562fa46088029029a17040378a4d17b501be3558be90b822e941ce8c0d0e5204f48e2402998222e940c680bb02a22fd401480ad17b500a60008bcb10d2043a007cba50d1e30340008bcb031a02ec007865b00de30443538be902062f6c1ca802902a22fd41f1821d17ea005460b818a80532e941ca8be9181a1ca40008bcb029a21d42e080850ed60dfc3ee8bf50d9600a2081c18d017600045e58c0d174a003c32d806f18221a9c5f486130ede1a3c4c8831d1efa29ec0ef917911ea0e3c1cf83ad026e1acc9e7868d17fe169c08188db2092301c268821d11da03d2081cc0d181e040c0a6413780022f2c39f8c0d094a1dfc26088db180e303c10e814c80df1dbc347873f0c121ad43bd814910fe2f6c9bf862c801f2e94606872900022f2c0c680bb001e04dc5ed839500de304435a814880df01bc0af86a71a7a1b545f44137831a01bc007800117961cfc05d8f7d238a01749aa9179073e05a4608815f0d4e34f45ff8be90bb216e409b4169831a02ec7be91c500ba4d548bc839f174a00045e5873f181a19b48f980a711b605340a08eb282771ad409d4167881e1d244de857d0a0101be089806f1f6605841b88c0682c3000461a8af682273ecc000811300a9057e30980010e9232ac20786cf0f921954503833c82b315b42ec920e82af3a442a1414f80022f02018c0311491049e0008113819a049a06ec5650e562922037c06f001e1d8454d406f843a00040288126804f09dc0379260801f009c2c2800f017700044ea80ba801f009c000858301ba0cfc1a183212052003c108818281bb009c2c1878f01ba40a402f8bd70afe0844112811313a62292089c0e5022503767be88a480bf00047ff402780be158c06e8761043a009c0ac814d00022f2c5ff816717ea1d0427689e9142e21642eb88650a8a170c1fd87c9067e0cf4a078d5480bf03743b0821d004e00040c38159029a2f2c5ff816717ea1d04276812f13d215a450b8ee910b2175c43285450b86503c1fd815720f6017c22140dd8ec208740138001030e05642c7814f20f605840c9857f044a18742ca80dd02ce21d40af4161832e067c0a7858f132218747f08e7723e221d2013c1590ec2009c1b68bb882bf13ec769402782b21d84000802682b30dc410e800102ab01445e2414f9f264faa0a6c14d06e22c5a0a6c0011609052e2eb8184827f0a041d6838c827b049404d413180022752096c0f1243e00fc1e9412b8682342a08dc08f27e5043e10e8c0681630344173946c814b417c89a40858e521a64464406b9ba21de200ac43b000201ac4c386b3010a033400a406b810a03340358015802a2142035c085014a1e34066814b0d6a01aa052c085019a214400a86b3130e01ac35a8c15029500561dd8015053205340b583a1010a266409f88db00d6208c087408f80020ab43184085a2ba04aa037c6b50eca1da41be838110521c0447191f280d735a42db8d4880ab00045e5402580020ab200ac0010876357c35783bb0b6a009422b811b002a329402a84ad00d61c4c64d891d16c101ae22b811b194a01540588a65029e1abc97a806b01060a1c037806107d6) (ReplayFast.packedGroup 6 0x383c0b78e1f025a19b4325816b1ce619bc72d416f820e25820b5c023083e38c437c895d08c201146dc40ef85de05aa015c02b00631c4438787150e26129c2558b1c8057366c20f8d910856363c0808d851b2e008c6c5812b0e221c3c0158d87236a0bcc997936927da1fc44d38d931b3213941048cf0805700ac26b80ee805704ac1778d9b083e365c389802b00624a64102854f02f651240b5c96f01dd059e0118e2728be3812038c0230e6601ec03e80e3031a066c0388dc282c3008c7358d971c5a3924215803f01e238f403d83c30f4620d480383ff094639b431d8e0b02bf08ac96f41479c3e19b40964145804603c40718e2706aa14dc49c8dc281d7051c02240e3804603c40758daa809b038c6c7804d1b0904ae011876d077d04262bf80fa820b1cc41e7847907f1040639989890e221c3c3b68001115603ec8da865081f7008c3b6855881df05b4111852281c7010401f8dec81a71ccc067c08f01dd008e505802281630514640402382da008c11182150e6200540b7872f0e6604640478c0719ae2c5c5dc8c0d0bb20e6c7a98667026d00ae397873119ad008e39787330176008c0b0802b0202042411084450882158c1ef8731002a03ec084810101a6033c0c687110e1e1cbc399830f061205ac0008c3127e603bc6c28da51bde37cc5fa92132222125432a87a320b220d44e683ff080611842799383114500ae01187110e1e1dcc0158a2d01620c4400089370ca902c63b9802b0e1e3a341078a1c813f1c4438786548057008c3ba8713066e00ac25984b90b5500ae011802b066e02c418186d08057058401540238446038c3b6809f004605c204fc1610e221dcc07181050256059c0008b950e5e1cc45fa873324260054388816f0e2a0c244f98bdb0726046404f814e825705843978c0d02c2041409b816101de05bc39787310e661a6466b8bf517722ffc73584ed083a105c48f8e63162e13044b58be881c71ccc04780e30057088c08287330616096439793f302de00ac08c41058e5e301a015c731002a1cbc185899d0e6600ac0b782f70e2a1db43928773116a17640af87fd1bee04ac68c856514c632244188d0481c7103408280b106061ffa058c7110e1e178c61180b10621008e07180d3004505be0b680010e221c3c389840f02f20bec2c594491aba04144e0865905c617a4521416d8e66043c397813a82d71ccc4c48a1d04b105a6388865b218d03be397873301dd059e3978c0d02c31ccc04740ed84aa097a06cc69b049d029e07682a905f100ae01580a701b5035606a80d90bd9057e44d8788819b03343c840c18972030202bd24f1542094c4e7400b8616002c4b086ad09be136402b409f87420c64394873f09da17648248565013e1ada0acc15905460aa470941599bce0a7c6f4415383f22baa0a7c08f179503fe07f8bb8823304640a74151801e00120a6c00f027504a639590f8819b000409480cd12fd052e197810e8287082449640698d520a240344129a2ba263a089cdcb1b861b746e9411187623b2a087c10f06e24574007410f831a02ec0c686690225035e2c892fc8123024404980d701b22b6a062c03712d25082061c0a1226902ae1188e8a81070994383812e80ef213c450402f805e019e1118126805f00bc00080670ad629c2033c001005e2a745d7402f824e10cc148401d81b2050c00d4003872e16ec2ec80030d3613047df85350bde01dc00184610da63eb41cb869b098200bc35c873d0bb216ec00e8c71096212d472980671c8901de1cb800308c21a6c260802f0d7217bc29a873d0bb216ec00e86d31cc2148c25484a71c963964033c3c7212e4fb2017c5bb0bb217e4420401d8da619b435a923b003a3eb45b98e64803b39c40948e608007000c061839701561b4c2dd81cb06f2176439e85ef0b8e20e465280670e521a640a4903924761adc438839f0d6a1814041801d0e863c5403b401d95fa33d4017801d0189020e2dd839700ce1ca42ec873d0d3248ec35a80030156457406e8d5080cf000c1cb80ab0b76176439e806722ba1b4c6bb8a5d103e498a033c00301860e5c05580671aee28f447088770c0a252c57d40679dae030a001c10f0cd21d0c06186a72206184c0e583790006020c14980670caa105c3af410f81860e5c05586d30b76072c2ec873d0d4e440c4c383a700061acc40f81108187030c1cb85bb0396176429a814b021e211a0a5c5bb0bb2052c2b68f530d7e33320a5c6690b4a4bdc55f410f91b623840a488770b4a2ab2061c397015616ec3698d2f189e1ca40a486b710e2334c3028ad901ba030c68e40ab8b76176408780aa82931ca486a41418742418a09ed15d017504ee54d8075152904c60988c12826f04c48ae8c12826300040668c0a80db4844036412f8b7a054a08ec001202d043e2b5853c8207035c14540e98d361baa056c5b924e9027e93488db0c424ee204ec589069a48f204cc0eb013a2952039c6b5023900263048ce4800b00142c88593153500162c98073000a00043db40058b260264004809f01320014352878d225d027e0288a94813301d42be859315d2027c03a80990b1e164c2b187390eae22ec393893114fe332456a85d915e6271c26586b30976137c555409f8b26027c3148a86813f164c19781308133164c2c7859102c101ce2c785910b2601cc0b040778002)))) (q (q (ReplayFast.packedGroup 6 0x1c00c80231b2a38240098e2a805f001c00c80230e5e04c4069802f0dc6365470480139be651bc009945e805f1cbc3998023004b046c6f44007804a001c00c8031000e00ec017802500320114399804d0c76033a026c72f0e660964388870f0c9e10bc02681370dba37ec736803f27e601bc72885671f4d01be398873313b22eb2026ce671c8e37cc169803f22a61e8c3d5883510124fb40538e5508fe36ca022c733007600bc12c80250032110431d804d008a391a026c04d00ca39440388e408077009400380190c7e192c73180651ce500be0128007003200bc018cd9b1b2a18ec0328d9c805f00940038019005e391c727863b00ca3942017c025000e00640118773007618ec731844100620b246fc847f007e454c0178e5a8077009400c803b008a01bc720804100e309ac41f87ad22a501be01280658dba04da022c02328de1ccc7338e3b0946043c8a7403b80461dcc018803a805f42848154025800e006401187731c6238ac31f8e27004a00bc01dc06f058500be0118019000e38c431f8e271c5600946f4802b8e5e1ccc08d402580461ccc01880ab04b238946d582990185001e003872f0261001e0118025003238ac36c8e330c96006432d8023004a362c71584450ac611041ef8e27092a03cc39787310e660004087816d1f0a166400383cb079200547d39213029e047418a8622804b196c00c802b004a1b6c3718e670c96391c220802f006301844fd402f804651bc39787730e6637cc01f915b1caa11fc6d982c905522d8c9f9402580561ccc0878c0b00fe009408a87aa805700646ca86e3026d0066080802b0cb6019401784430032365c066803080330194015865b005e110c0808023003238b46f48e250c4e00c63978731181a2fbc20789a280330194015865b005e110c080804d0e5e1cc4078807b0f46401c0188019081e335c26b8755181a2fd45f483e31bda517c701401980620404017804d01e200ac03d87ab1116019432d84430e5e1cc46ab840f22661b6c6fd8e410c4e198405883e909ae085c00c4031820200bc02680f1005601ec3d5888b0f46401c0328df51c7a189c0188d570cbe1b6c7364031820201946fa945f1c1500be032802b0202105401780710062365c022803b1cad01160118e2d1bea1cc43b983cf08fe11e443680c1140a0b246da8019020900ee03280311b2e008c71681011bea00fc20a87bf1c9100c60158415005e01c42bf8023006203ac022803b01de251c0a28e2e8077008c3b98101007635d4161802b0cb6105403280f701fa01140758031005e01c42bf87110e1e038c01f87bf03c6042c4ca81530c9d042e255810a81c710546f787bf007a078c6de403b808a03ac0188101082a038c077803b0ee6008c1648731216a1cbc399803f22a61e943d887bf1b5e0aa485b81cb02ba00640658dc881df040401180ee808b03ac0188101082a008c230848101c60114077ce271bd200fc8ad4045808a00ee6f78da500761efa022c03f22a61e943d880450f7e36ba075c0310202008c077846108f212046f88e2901d636c2077c031020200ac20a802f00e201942bf865b00461cc407780fd01ee11fc02d8e431be238a41fc803f22a60f043d18835243a3974256810a81df00c4080802b082a00bc03880ef020200643b9802305921cbc399812b27e63692095c10100321cbc43a41058cda196c387872f0e621ccc09682a901961a0c6e040ef81c6008c0e580c11be238a46d88f1720be42da060c77501820412018c1010056105401780710eea00c46c9847f08f2041407780c193c22cd2038c65b0e221c3c178864e806303040158065082a00c42bf865b00e203f407b810b841a13a2038c0c1082a36440808d850046362c6be80ef039601c485b40ef9b0a008c6c58d7d05521dcc1648731216a1cbc399815d0032032c6bf40c1882a36440808d850046362c23084811afa0114038c7b320624fb2032c10100461c4438787150ee61c4c032807101820b0c3fb8b1c819b36143138d8e81831074017806f083a00bc03882f1095a04043b991050182027c3018802818300ac5b1872f1749027e01181591b56369414d8da880e31074015865b066d019620e802b0cb61c44387864f083a00bc015857f05e2251a017c02b0cb6027a015c101004600ac20e8429086a013471f8d9b1c62393c8a987a3106a00bc29a9368805f00ac21a8d9b020210a402680231c62454c3d1883501e21074727812b005e12ac1048845141639cc4cb80ef1c1d00be20e84351c9e10a471f83c31cde12841ff402b806204040158e6b1bea107c0b0402b805604ac080816b028e10ac026806502de01c40118773058620d480380cd01821cbc398945f02ce380c6fe93690fe20a6c29a8e0d089a18040178c5c819b379498d8de68183389c6ff8e250786057a032c101025600ac0b58147085601340b7806500e31e8c8a9807080cb0bbc2158835019a019470a8e1726d21fc41e193ed0a6a38741ff8e190412128c04984d101823882066cdef1bda4fb43f88df11bee024c4a34065906a0194011822d02ca389c71283c326d2033429a853b0216375c1ac842682cb03c41668164828f008c7188df90886393c078803f00f61e8c41a93ed1cb621b40b7814682d700ac09581010046107c20a8e311bf20134078807b0f461e9480387b128be) (q (ReplayFast.packedGroup 6 0x88c0268433011d0136047821500a200542c581550e762fbc6008571081e01347ff91c5067e2f5439083a127263572026c4fd0aa1011695c82890d521a249108174806b13dc3c789b70116163c4178035042208fa01ac03501a2040a017c6ab005d00c6099803080831ddc1644007800e30aa01fc007273900f600384968073001c31a4031800e31b2017c007232900ae003823c804b001c391402381ae252c093815123e1007e5ff807517f1006600383da8027412490083fc80230ff4900885280171acca1940078022158c389801925321dcc00380130e661cc483d801f0016008c3b686fb00221cbc34581890226023c10e88fc803f002c00f80068027002c0038013003f10e4210833680270044005800700461db439787730e661bec047811d026e088c603907b0026044a00cc16d034a001a008c00b000e008c3b687731162002c0088e6d004638b400380190872019472f40198022002c73680231c5a39ac36d8136802305b40d68006801705b400380230e1e1db439787310e661c4c040808f023a26445dc83bf044624cc0d682150352069458b919b026a335c6e64007800e0044388870f2122001c00f84e309ce002c255801100461dd4387876d0e260064015855d040e518c4964019800e138c00584ab18e1004600386670046004400584b5000e1dd438787150eda1cbc39887730dfe1bdc4da84e7083a006401c8d971b0236340128d8706d60d444ef4025800e008c3b687730079004600584b5000e008c3ba876d0ee6009400f84e709c6107420a841f0dee00bc01c80111c6a38946ed846501e206542bf930f007e380a008c025003e107420a841f005e008c0188dd7032a1dd400584b5000e139c27187730eda1bdc01c8e23008201f43d187c1200e01146ff913f002202f2022c01f083e008c718857f000e1dcc3b686f7001600fe1788e78806301043ba800b096a001c00f84e709c6008c3b9876d083e1bdc01c80f1006201ea01cc2f3028500c63d58025003e107420a841f005e00c400380230ee61db401c801e807b192c37b40318082001c36980311baa38040ca82d100f100c640480f1000e1b4c16782fe805f001c01187730eda1bdc273800b0da638f47168e6b22aa03c42bf87ab126620244698e36804b001c011876d0ee600640708ab48033002c2a98207000e008c3b6877309c631ca005c019003e001c000944900461db40b6821f042a0efc397873309b2134c005816f011e2e9405c8259013d006600f870f0e260064017855a8033007c00380230eda1dcc01280191cd210d437b81091cdd00660128023003e001c3b6872f0e621dcc00c803f1c9900664cd8018804b009400f80070e621ccc018810f02da00f42b181af008a37744cd84a10112376c26c821505b50116011876d0e5e1cc43b9803f89c6107c50f80fb0ded00f6018801f000e377c21a80230eda1dcc37b81091bc500c6012801f000e008c3b6877303e6006429c853f006238b472487451c1600e6325909e8063008c3b68773086a107437b81091c9d009638787131b3200946c080311b2e156c29c8018806336640128d8103e6007c003872f0e6200c4266818d083a10a46c88d8f0a7e128487f883b1efe04340d58d7e8063009400f802f883a4cca012c01f02da366401281a11afd009600380251b2e134c000944900461db43b989390a6e041c0fc8d9101ce107ca1f402b8b1605b2012c1a702d9007e00380230cce2ad200cc72f0e660462009c5651271001e00380190046004c00f8d8b1c2637fca37931b200e1e8c01187310e663c5c03d906f1bd200e401e818d26f2056c6e1401f8026001c00c80230ee61ccc012825905321f84114802b28de007c70482cf2016517200fc02328de1ccc3b982590fc208a400f829926f21cbc09887750eda1cc4371802f00f641bc01e818d02b636fc0358113198618e46e4402f8f461eac803880928ba0be41668dfc80571ccc00987730046009412c87e104520b143978131000e00646ca8d870dc61b74a2e8d9b1b3a1fbc31c883f0061004e399801304ae0064119915700c2017401c82590532001c3978131005600bc6ca8d7d1b1e1b8c36e91351b36367405086391b2100be39787310e6600bc6d98dcb013200ee04780fe805f1b8c36e802f1c7e380c7208cc30c7238e2017c0bf0f461e9441a87b104d644d46dc8dbb0c7236ba015c0231c56362c6d58e25014a02fa009c0070032008c388870f0e5e1cc43b98131004a38ac6c58de91bfe00fc11580130caa00bc7188299059205a40f7812308121e8c32e8627200e2fd45ff8e2504ce016c20b80c707f238b42308565098d004e01180251bd2001c6ff822b1b1600fc00c946f1c561cbc09887310cb6004c14c8f170192048c3d187a50d3220d480387df04ce0934a30836f062a18e45fa8e271f4e09ac456874109da0f2c68840258e5e001c098801900461dcc012802b1b2a361c37186dd28be366c6ce87ef002618e441f82c9006336449f6826b141900ae39780070262009400c80230ee651bc0158e090dc61b747078e11002618e41648e051e2e1e8c41a902b04d6381c23f8e0280571cbc0988025007e36dca2f4025800e00646c28de51be6330c37186dd1bde37e431c8dfa80271cbc009800700461ccc09880250dba00ac6c28de51bf6330c31c8dee8027) (ReplayFast.packedGroup 6 0x401d80c48043175c233401d807a035a00dc72d0ed6205c00080c4800f001c0e283af041e04f2003c00706060eb414093d6800f001c7be806a800f00f47be807d01b20c8c00e80290e3e016c46c800712d21c6c390802b004200e43bb80410586028c1c380e7003616ca01cc03d11b23df403e80d90e361c7c00e802900b60c8c390802b0042001c03b803901cd001e08a806700ca1c7c38d872111b2040450e8007004200e43bb81370126196c74c804a81271c7c38d8651096e29a2025c04b01ad00e600d85aa80433d744eb8658803b036438f8021143a2b0400e4021804203643908f7d007a034401c807701ce02d422c80ed058101de78e806500fa045403b80f9058101de39088d9007a040413a83870b6216b422481f5257e44f402f839b112e033406780d3012601da068c5c7008203e405a401d8042236406c832300720194195871b0e4200f450e8459003a1ddc1f380d1026d007600e85aa815f0e6c06b403981b21c8435785c70052114c2d885ab070e0b0c47f83eb218500a62e380390d5e0cac3908969005202bc50e82c7089e03b61c385b081b33df406c88d9026d036603e80d900ca00f408a80d70c121a4435a872d007a04041cd804b11360a7444a88db04ea048490a806081b30a2486f830901b10246144838d0d52024407681c501b103b6144838908de028c22e8968812701bc1f180d2804b014c012402f865e01aa012c02f020a017c012832f00760094197810101b60004396811b012500be07685c7005d03b609b800100fe03b401280df865e036c080869d01be03d6396809281df03bc09a80d281db009402f832f0075039638483130e0a048206fc2490229018639f807a804b01f418e803f0e92018427e80250c2e037c69c91c481bf01f418e805f01e90026004806481272044062405f8afa024c27a857d00be4a6206ac07f073a035a062c339062a01ea049c5c523610076072802b003901a6a09814104ea002a030c96701fd014e10a805c807b087402986af007a0ef40b980de80a7236408a805300ca18242e481c10e5204fc9c68219024e0904034839f012625542d885d701aa13ac39085030a0a49a41c780c504ea03b43e6807d062a0182049c069038204fc10c938d00a6024c4eb8f5d130a1164258812b16a61c6438e80c525da1962034c1c107161c84095405383820a24029838d0126116c034412b8b9204fc10c85b103d616b2093c4fd024e16b206fc20b038204fc10c80df01ce113c4aa41278bd617a449640d185ee09d435a8691022a0e8c04480bf11221304374406d8502039418e80d100d9048e4858116807700ec06b411f8bae16aa08bc22300b9040e000814e81bb0c7c8ff40d996ee055a04dc5c1013502b62db8b58802f040c00b40518b6e0372027c69920e500d64b38200801b045c7e093c4800b196c23086d3022a0014358800d0b72006405f400d80ca01fc35a82a4800b045439486d30cb601fc084800100a201c406c8035000a022c09183df001a4df405f400d81160e5401a8613098202b4943884f0d66003437680d6801b003408f400580a201c401a807f000a0e641ce807d03ba035a01ac1010b72049a002c6d302120004028807101b201ec08a87290cb611843b58f7711ca205c1ef8709006a01f412c836d06721ee40358005024a14bc10a80bf229a10e408784c11db100d64678877017a10cc57f803503ba013a06cc07b022a1ca405e807f048a046c153829b22e210cc57f80d701b2303c41488712826013c01a808a80a31b4c084800100f60454394865b00fe16f4028824502360a9c14d88af010a220442e88210106504c09291c70115014608a83e30b7a1b4c08487290cb601fc0288881115e17f415580d708ee1304093c21d017d048e08a86d300fe0424598405b85123c74560805a824320dc90b91f28203017411180150046040204ec0c10742027204fc317062a027a08fc07b01161adc00f411d8b721ada026c04d159104560268c0c80ab013402a40cb809a032a089c04d023d043e026887480b3013402c4017809a005a027c04d009d036e02680da805b0134016410d809a312a085c04d189d04260268c30820f01341e64105809a267a081c04d14b504060268b5481ff01344ee40fd809a29b207dc04d1a7d03de0268d6681e7013467140f1809a329a077c04d1a3903ae0268cd281c7013469040e1809a34a206bc04d162d034e0268b68819f01345c140cd809a2e3a064c04d164d031e0268c868187013463c40c1809a337a05fc04d180d02f60268990817301344c540b1809a314a055c04d18b9029e0268d72814b013467540a1809a33ea04fc04d198d02760268d048133013467b408f809a2d72045c04d17b502260268be88103013462c407f809a2e9203ec04d177101ee0268bca80f301345bd4075809a2d32038c04d17e901be0268b7480d7088c05d4067809a23a2007c04d001d01960268c1080c3013467a86b519ed0176026814c80b70c2450e8985038a0e32026c04d00ea049c1118c00809b01d4093804d042a2c42026c075011e016c093804d17f215ac219805d0bde00545cf8727073a2922026c0010099017668989bf060e302a026c04d024d016e0008127009a023c03a812708662fbc0008bc517f2159c2768067180204842ec84310139014634f8a66809b))) (q (ReplayFast.packedGroup 6 0xc2e28007048a0ce409292a280271cb402981011192223c001805f04821ad491d85d7060a11244a28114800b003409b800d0212000c011800900a6013406d8101022a046c00993b1114e022412c811b017e03a4260810f000a3b749b38f2a8027000c02f808901ae007c05f807f0f161b6c776400d801a000c004811500a6040442580650c12171427b810300fa0c543f140118006017c07180e101d61adc050400f8006017c0788bb1018e0474061400d91b201fa005c39b00390026001843300b9000e000807b0036000c1bc800900a6041c0058115010a20840a488db103e00ac39f83a1028200e4a0991f30d6609d403286130d1a112440f811500a6002403f807101ae058c044400380a601c40458009004a01741118cd7003e000c8e28125001600ac276867700120352005c1170029000e001807c801304540048123017d0026038800901120f8c008801b007a1304007800b027615cc28d800d10be216c27e80d7109a21c42e488a1129e112408f400b801e01c40048089002202f440f800300fa00ac02b82150026005c7be8cad00b2002a00bc33b007d004e001807d249e01c4004808907c6006c01e91c506860cfc02c824502663de2007c071001202241f1801b0982000403d873f007a000c03e8299005604940c7808b0742003c09d8343249e0cfc122813308ee013c7bb84a503a2010c1698f3c8023000403d8009011201c401e800300fa006c00f8115024602fc66b84c10022004c03980210115002e2de88b5115e220c42e80828013207c004800100c10026357800b0892002400b8053004e0064000808b074201ea00cc1010056016493b40178d664542004c02700161124001807d00a603742e38029005e023400480170066140c42a4017806e09a4282821a8013014c01385c700161124080802b048a045400b90c307be002200bc00300fa0454122802f0152023402980dd004e00a4357801900ca040400d802b0976133c194808b01ae01c40998017072e02fc03d80510222007c01f8250805f171c013800b0892000c03e805301ba0404357802b274e451c12283df022a002602c800880531abc12a80b6804f002c224800300fa0374014802700ca0c744b385c7000e095408a802f26d60e3c2d7839f04ea1f2a017c5c712ce07140e3803707d6430c036896e804f000c013807c8053000c03e8967005e006a005c00300fa006c0058967005200be35986b5008a0192014c00300fa259c003811504aa091400086af0032171c00d802700ca2e1c4a28895017e01ec46f8a3d24fa007c2eb84fd109200c2013c613006900861cf917b00c9002e00580530202000403d808b002f006c0158397074200e2005c05301ad000e001808b00160e6c034400b805e02fc03181010e5a00ac44d88a7004e000400d86d30052005c14486a90076044c005873f247649dc010839f01de0244260926711d500ee013801716ee018c080872d00561dac40b8055062a00ea00bc06302021cb4015876b102e22d444a889b11b6229c013801b00ca039400e8017000e091419c813500e100a6014806500c60404396802b0ed6205c45a88951136236c4538027003600740728a3d002e03ec09a803b86720914003402980c60404396802b1136236c013800105122ddc354800b108203ec03c8135000e091407a4027804e00bc03181010e5a0cbc01580db015600948ee806a804f01c4001808b0532009c19780250231009e01784ed00c600ac05f8565123e035a001c05d04460e4c03181010e5a00ac00180011192208444d88db00362fb4052873f07420504a0991f300721acc13a806501c250d402080aa8007000c014872d00c60404015839300362324410889b11b60c5c1bc803b0162000404e80c12096009c27e8847036201942eb805b0eee16b201dc0010036018c0808029007603241c983790e5a00ac025807500ca1cfc1d080df008200e4077403b8036000409a802900c6037c03f400380c600ac1c9800300a2007a014c72d00560e4c031810100362324410889b11b600a400180510002090407983a10282504c8f980488007006c037800301f500a603181010e5a00ac1c9801b0ed6205c46788611192208444d88db065e00a403b80890982045406b8247049600ec03880b9158a04bc08180970e0613bc82381410bba1aec04340778726018c080802b00ee09d443d81b10b8e13f42d8844908ae019495f811480ef018c06b8393065e018c080872d00561dac40b8029048a1abc1638095218a0c0c910872d00560e4c0318101119e1f6c2f7832f007607640d885c7024d01ae031832f0162032c486808080d3035c031c32f042a04f202dc0690181006e09b88d900b601f403f83990056046c09180150296006c09d82150075016e09b811700c6016c00a88d90056207c038807f017e007c0568a49024a0e548e2808a80c7335c02dc05d11b2018c02d88d9004a0854083881f067e049403584d901ae01fc04d808880d70cfc2c581a9081e284a031d12727be08ba02dc667081e1f22025c07501922934047404980ca09d403140418e5a16f4094804924ee20a442686b3219a09d4309868d022a11241f18471027100e639f88c924ee208435986b50072504a01ec0710b7a022201cc06504ea3a4a015c02b026e236408a86a100fd00ae34c81148053) (q (ReplayFast.packedGroup 3 0x13dc2e28005000200340048101005a002c03e872d013e042c3b58007102e1aa45bb80bb0cf2164c29691d7050e04948f183e6801700340018023021a00140008009005a04048c4876b0022205c007809f0176164c8eb812502360ce2003c0030046011c02e40058006008c004807d00a602bc00380050c2602cc2a186b316ee000c02982d5001201f4396805f00020904006810b00a604040019277073e171427b845d22fa28544b440078006002c27b800680170024002800b00f9001e03380650012001403e872d00a60404000800d0006017c3b5889b102e21c400980f7014e02640668605062a04ec07e800900fa) (ReplayFast.packedGroup 0 0x115d022e000c27b800114a20172000c0030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40409 : (runProg 6 (evenMask 217) (s40409,get4 s40409 0) p40409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h94 h96 h100 h109 h114 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4539,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u80 Z2489 80),Z6414,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u100 Z185 100),Z3778,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1051,Z4747,Z1051,Z1051⟩,⟨Z1963,(R Z5334 u114 114),Z1963,Z1963⟩,⟨Z2761,Z6728,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z366 71),Z4011,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4904 u20 20) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z5547,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z7159,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z538,(R (R (R Z4168 u20 20) u84 84) u114 114),Z538,Z538⟩,⟨(R Z1472 u61 61),Z5039,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2272,Z5962,Z2272,Z2272⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z802 80),Z4579,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u100 Z1851 100),(R Z5202 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2566,Z6490,Z2566,Z2566⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨Z1081,Z4770,Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z5383,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6818,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4056,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z4927,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,Z5723,Z2169,Z2169⟩,⟨(R u121 Z2963 121),Z7335,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4215,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u63 Z1566 63),(R (R Z5069 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2330 109),Z6030,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4659,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1867 100),Z5258,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u115 Z2651 115),Z6626,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨(R u7 Z306 7),Z3862,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z4803,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5425 u114 114),Z2044,Z2044⟩,⟨(R Z2848 u51 51),Z6893,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z477,(R Z4098 u114 114),Z477,Z477⟩,⟨(R Z1339 u94 94),Z4956,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R Z5768 u114 114),Z2210,Z2210⟩,(R u57 Z3034 57)⟩,⟨⟨(R u109 Z635 109),Z4256,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,(R (R Z5093 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u62 Z2368 62),Z6122,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z4712,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1924,(R Z5300 u114 114),Z1924,Z1924⟩,⟨(R (R (R Z2690 u20 20) u36 36) u51 51),Z6677,(R (R (R Z2690 u20 20) u36 36) u51 51),(R (R (R Z2690 u20 20) u36 36) u51 51)⟩⟩,⟨⟨(R u71 Z330 71),Z3885,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z4864,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z5475 u114 114),Z2072,Z2072⟩,⟨Z2891,Z7032,Z2891,Z2891⟩⟩,⟨⟨Z493,(R (R Z4130 u20 20) u84 84),Z493,Z493⟩,⟨(R Z1388 u92 92),Z5005,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,(R Z5805 u114 114),Z2241,Z2241⟩,(R Z3123 u92 92)⟩,⟨⟨Z683,Z4330,Z683,Z683⟩,⟨Z1720,(R (R Z5141 u20 20) u84 84),Z1720,Z1720⟩,⟨(R u109 Z2428 109),Z6222,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z751 71),Z4548,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u115 (R u100 Z1794 100) 115),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u115 (R u100 Z1794 100) 115),(R u115 (R u100 Z1794 100) 115)⟩,⟨(R u57 Z2512 57),Z6430,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z4753 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1973,Z5363,Z1973,Z1973⟩,⟨(R Z2769 u125 125),Z6739,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4023,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1222 96),(R (R Z4910 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2137,(R Z5566 u114 114),Z2137,Z2137⟩,⟨(R u57 Z2946 57),Z7169,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z544,(R (R Z4180 u20 20) u84 84),Z544,Z544⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5045 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z5982,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z4594,Z811,Z811⟩,⟨(R u100 Z1855 100),Z5211,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2579,Z6510,Z2579,Z2579⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨Z1088,Z4777,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5397 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),Z6866,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z447,Z4062,Z447,Z447⟩,⟨(R u121 Z1279 121),Z4937,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7549,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z583 80),Z4227,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1574 u32 32),(R (R Z5074 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2339 109),Z6054,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z4678 u114 114),Z882,Z882⟩,⟨Z1871,Z5265,Z1871,Z1871⟩,⟨(R u115 Z2657 115),Z6638,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u7 Z317 7),Z3873,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z4811,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u36 36),Z5454,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u115 Z2857 115),Z6897,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,⟨(R u28 Z1344 28),Z4962,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2222,(R Z5775 u114 114),Z2222,Z2222⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨Z646,Z4276,Z646,Z646⟩,⟨(R u1 Z1674 1),(R (R Z5099 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6142,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z941 u20 20) u51 51),Z4722,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1935,Z5310,Z1935,Z1935⟩,⟨(R u115 (R u100 Z2700 100) 115),Z6690,(R u115 (R u100 Z2700 100) 115),(R u115 (R u100 Z2700 100) 115)⟩⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z4870 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z5491,Z2080,Z2080⟩,⟨(R Z2902 u64 64),Z7049,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4146 u20 20) u84 84),Z514,Z514⟩,⟨(R Z1392 u92 92),Z5010,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2246,(R Z5839 u114 114),Z2246,Z2246⟩,(R u62 Z3193 62)⟩,⟨⟨Z705,Z4344,Z705,Z705⟩,⟨(R Z1736 u36 36),(R (R Z5146 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u109 Z2438 109),Z6358,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u80 Z794 80) 96),Z4563,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u115 Z1805 115),(R (R Z5188 u20 20) u84 84),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u57 Z2525 57),Z6446,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R (R Z4759 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1977,Z5370,Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z6759,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z4915 u20 20) u84 84) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2154,(R Z5575 u114 114),Z2154,Z2154⟩,⟨(R u121 Z2951 121),Z7234,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4184 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1499 u125 125),(R (R Z5057 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2282 100),Z6002,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4612,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),Z5218,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2585,Z6526,Z2585,Z2585⟩⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨Z1101,Z4785,Z1101,Z1101⟩,⟨(R u71 Z2018 71),(R Z5404 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2821 u114 114),Z6879,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z456,Z4080,Z456,Z456⟩,⟨(R u28 Z1299 28),Z4943,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2187,Z5747,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7602,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,Z4239,Z599,Z599⟩,⟨(R u96 Z1584 96),(R (R Z5081 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6078,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R Z4682 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1900,Z5273,Z1900,Z1900⟩,⟨(R u115 Z2661 115),Z6650,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u71 Z321 71),Z3877,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z4824,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),Z5461,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2875 u127 127),Z6905,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z485,Z4116,Z485,Z485⟩,⟨Z1358,Z4969,Z1358,Z1358⟩,⟨Z2230,Z5784,Z2230,Z2230⟩,(R u28 Z3080 28)⟩,⟨⟨Z669,Z4288,Z669,Z669⟩,⟨(R u65 Z1694 65),(R (R Z5106 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z6162,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z961 115),Z4734,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1945,Z5320,Z1945,Z1945⟩,⟨(R Z2740 u61 61),Z6705,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3978 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z4883 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z5497 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2914,Z7083,Z2914,Z2914⟩⟩,⟨⟨Z519,(R (R Z4152 u20 20) u84 84),Z519,Z519⟩,⟨(R u28 Z1404 28),Z5017,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2254,Z5848,Z2254,Z2254⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z722 7),Z4358,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R (R Z5153 u20 20) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2455,Z6378,Z2455,Z2455⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z798 80) 96),(R Z4568 u114 114),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1847 100),Z5197,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2550 121),Z6470,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z265,Z3809,Z265,Z265⟩,⟨Z1076,(R (R Z4765 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z5376 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),Z6794,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z4921,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R Z5711 u114 114),Z2161,Z2161⟩,⟨(R u121 Z2956 121),Z7287,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4199,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1518 62),(R (R Z5063 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2286 100),Z6018,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u65 Z849 65),Z4616,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1863 100),Z5225,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u115 Z2645 115),Z6602,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨Z297,Z3858,Z297,Z297⟩,⟨Z1108,(R Z4793 u114 114),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5413,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2833 63),Z6888,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,⟨Z1313,Z4949,Z1313,Z1313⟩,⟨Z2196,(R Z5755 u114 114),Z2196,Z2196⟩,⟨(R u57 Z3021 57),Z7708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,Z4246,Z628,Z628⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5086 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u62 Z2362 62),Z6094,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z4687 u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u109 Z1908 109),Z5283,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u115 Z2665 115),Z6661,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z4857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),(R Z5467 u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2884,Z6954,Z2884,Z2884⟩⟩,⟨⟨Z489,(R (R Z4125 u20 20) u84 84),Z489,Z489⟩,⟨Z1384,Z4975,Z1384,Z1384⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,Z3118⟩,⟨⟨Z677,Z4302,Z677,Z677⟩,⟨(R u65 Z1703 65),(R (R Z5112 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2407 63),Z6198,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3455⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1044,Z4741,Z1044,Z1044⟩,⟨Z1951,Z5325,Z1951,Z1951⟩,⟨Z2748,Z6717,Z2748,Z2748⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3988,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4890 u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z5539,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2927,Z7138,Z2927,Z2927⟩⟩,⟨⟨Z526,(R (R Z4163 u20 20) u84 84),Z526,Z526⟩,⟨Z1447,Z5025,Z1447,Z1447⟩,⟨(R Z2267 u36 36),(R Z5860 u114 114),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4520,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1763 u114 114),(R (R (R Z5159 u20 20) u84 84) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6394,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4540,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u36 36) u51 51),(R (R Z5174 u20 20) u84 84),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R u80 Z2498 80),Z6418,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R Z188 u84 84),Z3780,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1053,Z4749,Z1053,Z1053⟩,⟨Z1969,Z5336,Z1969,Z1969⟩,⟨Z2764,Z6730,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1210 96),(R (R Z4905 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5548,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2940 57),Z7164,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z540,(R (R Z4176 u20 20) u84 84),Z540,Z540⟩,⟨Z1484,Z5040,Z1484,Z1484⟩,⟨(R u100 Z2273 100),Z5966,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u80 Z803 80) 96),Z4580,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1852 100),Z5204,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2572,Z6498,Z2572,Z2572⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨Z1082,Z4773,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5384 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6820,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z436,Z4058,Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z4931 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R Z5732 u114 114),Z2171,Z2171⟩,⟨(R (R u121 Z2964 121) u125 125),Z7338,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z574,Z4216,Z574,Z574⟩,⟨(R u63 Z1569 63),(R (R Z5070 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u109 Z2332 109),Z6034,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨(R u100 Z1868 100),Z5259,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u115 Z2652 115),Z6630,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z4804,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,Z5427,Z2046,Z2046⟩,⟨(R u115 Z2852 115),Z6894,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z478,(R Z4099 u114 114),Z478,Z478⟩,⟨(R (R Z1340 u92 92) u94 94),Z4957,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2212,Z5770,Z2212,Z2212⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u109 Z638 109),Z4259,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1663 1),(R (R Z5095 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6126,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z917,Z4714,Z917,Z917⟩,⟨Z1925,(R Z5301 u114 114),Z1925,Z1925⟩,⟨(R (R (R Z2691 u20 20) u36 36) u51 51),Z6682,(R (R (R Z2691 u20 20) u36 36) u51 51),(R (R (R Z2691 u20 20) u36 36) u51 51)⟩⟩,⟨⟨(R u71 Z331 71),Z3886,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z4865,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5479,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2897,Z7041,Z2897,Z2897⟩⟩,⟨⟨Z499,(R (R Z4132 u20 20) u84 84),Z499,Z499⟩,⟨(R Z1389 u92 92),(R Z5006 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,(R u62 Z3189 62)⟩,⟨⟨(R u80 Z689 80),Z4332,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1729,Z1729⟩,⟨(R u109 Z2429 109),Z6226,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u80 Z787 80) 96),Z4554,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u100 Z1796 100),(R (R (R Z5180 u20 20) u84 84) u114 114),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2515 57),Z6434,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z4754 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1974,Z5366,Z1974,Z1974⟩,⟨(R Z2770 u125 125),Z6743,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,⟨(R u96 Z1223 96),(R (R Z4911 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2145,Z5568,Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z7211,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,(R (R Z4181 u20 20) u84 84),Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),Z5051,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2277 100),Z5986,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1856 100),Z5212,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2581,Z6514,Z2581,Z2581⟩⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,⟨Z1090,(R Z4778 u114 114),Z1090,Z1090⟩,⟨(R u71 Z2012 71),Z5399,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2812 126),Z6868,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z450,Z4063,Z450,Z450⟩,⟨(R u121 Z1280 121),Z4938,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R Z5739 u114 114),Z2183,Z2183⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7559,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z585 80),Z4228,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u96 Z1580 96),(R (R Z5077 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6058,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z884,(R Z4679 u114 114),Z884,Z884⟩,⟨(R Z1893 u45 45),Z5266,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u115 Z2658 115),Z6641,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u71 Z318 71),Z3874,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z4815,Z1129,Z1129⟩,⟨(R Z2055 u36 36),Z5457,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u115 Z2858 115),Z6898,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z482,Z4111,Z482,Z482⟩,⟨(R u28 Z1346 28),Z4963,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,(R Z5776 u114 114),Z2224,Z2224⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨Z652,Z4278,Z652,Z652⟩,⟨(R u1 Z1675 1),(R (R Z5100 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z6150,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u20 20) u51 51),Z4723,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1936,Z5313,Z1936,Z1936⟩,⟨(R u100 Z2709 100),Z6694,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z335 7),Z3959,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z4872,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨(R Z2904 u64 64),Z7050,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z515,(R (R Z4147 u20 20) u84 84),Z515,Z515⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨Z2248,(R Z5840 u114 114),Z2248,Z2248⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4348 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1739 100),(R (R Z5148 u20 20) u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u109 Z2440 109),Z6366,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z795 80),Z4564,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u115 Z1808 115),(R (R Z5190 u20 20) u84 84),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6450,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R (R Z4761 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z5371,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6760,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4039,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z4917 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2157,Z5581,Z2157,Z2157⟩,⟨(R u121 Z2952 121),Z7261,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4190,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1507 62),(R (R Z5058 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2283 100),Z6006,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4613,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1860 100),Z5219,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2586,Z6530,Z2586,Z2586⟩⟩,⟨⟨Z294,Z3837,Z294,Z294⟩,⟨Z1102,Z4788,Z1102,Z1102⟩,⟨(R u71 Z2019 71),(R Z5405 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨Z458,Z4082,Z458,Z458⟩,⟨(R u28 Z1300 28),Z4945,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2188,Z5748,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7627,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z602,Z4240,Z602,Z602⟩,⟨(R u96 Z1585 96),(R (R (R Z5082 u20 20) u84 84) u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6082,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z4683 u114 114),Z895,Z895⟩,⟨(R u109 Z1902 109),Z5275,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u115 Z2662 115),Z6653,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u71 Z322 71),Z3878,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z4849,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),Z5462,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,Z6913,Z2878,Z2878⟩⟩,⟨⟨Z486,(R (R Z4122 u20 20) u84 84),Z486,Z486⟩,⟨Z1378,Z4970,Z1378,Z1378⟩,⟨Z2233,Z5786,Z2233,Z2233⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z674 u16 16),(R Z4290 u114 114),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u65 Z1695 65),(R (R Z5108 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z6166,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),Z4735,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1948,(R Z5321 u114 114),Z1948,Z1948⟩,⟨(R Z2741 u61 61),Z6710,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3980 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z4885,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z5503,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2923,Z7084,Z2923,Z2923⟩⟩,⟨⟨Z522,(R (R Z4154 u20 20) u84 84),Z522,Z522⟩,⟨(R u28 Z1410 28),Z5018,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2255,Z5850,Z2255,Z2255⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z723 7),Z4407,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),(R (R Z5154 u20 20) u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z799 80),Z4574,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1848 100),Z5198,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2551 121),Z6478,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z1077,(R (R Z4766 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z6795,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z4922,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2162,Z5713,Z2162,Z2162⟩,⟨(R u121 Z2957 121),Z7288,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z561,Z4200,Z561,Z561⟩,⟨(R u62 Z1519 62),(R (R Z5064 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u100 Z2288 100),Z6022,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4650 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1864 100),(R Z5229 u114 114),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u115 Z2646 115),Z6610,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨Z298,Z3859,Z298,Z298⟩,⟨Z1109,Z4796,Z1109,Z1109⟩,⟨Z2030,Z5415,Z2030,Z2030⟩,⟨(R u63 Z2834 63),Z6889,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨Z1322,Z4950,Z1322,Z1322⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨(R u57 Z3022 57),Z7827,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4247,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5088 u20 20) u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u62 Z2364 62),Z6098,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4688 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u109 Z1911 109),Z5294,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z4859,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5469,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2885,Z6955,Z2885,Z2885⟩⟩,⟨⟨Z490,(R (R Z4126 u20 20) u84 84),Z490,Z490⟩,⟨Z1385,Z4976,Z1385,Z1385⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,(R Z3119 u92 92)⟩,⟨⟨(R Z678 u16 16),Z4306,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1704 65),(R (R Z5113 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2408,Z6202,Z2408,Z2408⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3764,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z4742,Z1046,Z1046⟩,⟨Z1954,Z5329,Z1954,Z1954⟩,⟨Z2755,Z6719,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z363 71),Z3992,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z4892 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z5540,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2928,Z7140,Z2928,Z2928⟩⟩,⟨⟨Z529,(R (R Z4164 u20 20) u84 84),Z529,Z529⟩,⟨Z1461,Z5027,Z1461,Z1461⟩,⟨Z2269,Z5869,Z2269,Z2269⟩,(R u63 Z3231 63)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4528,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,(R (R Z5161 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R Z2480 u16 16) u64 64),Z6398,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4543,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u51 51),(R (R Z5175 u20 20) u84 84),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2501,Z6422,Z2501,Z2501⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z4751 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1971,Z5337,Z1971,Z1971⟩,⟨(R Z2766 u125 125),Z6731,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4014,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1212,(R (R Z4906 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5549,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2941 57),Z7166,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z541,(R (R Z4178 u20 20) u84 84),Z541,Z541⟩,⟨Z1487,(R Z5043 u114 114),Z1487,Z1487⟩,⟨Z2274,Z5974,Z2274,Z2274⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u80 Z804 80) 96),Z4582,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1853 100),Z5206,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2573,Z6502,Z2573,Z2573⟩⟩,⟨⟨Z287,Z3826,Z287,Z287⟩,⟨Z1084,Z4774,Z1084,Z1084⟩,⟨(R u7 Z1997 7),Z5386,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z6826,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z440,Z4059,Z440,Z440⟩,⟨(R u121 Z1276 121),Z4933,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z5734,Z2173,Z2173⟩,⟨Z2965,Z7393,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z577 80),Z4219,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u63 Z1571 63),(R (R Z5071 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u109 Z2334 109),Z6046,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z4667,Z864,Z864⟩,⟨(R u100 Z1869 100),(R Z5262 u114 114),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u115 Z2655 115),Z6633,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R Z4807 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,Z5428,Z2050,Z2050⟩,⟨Z2854,Z6895,Z2854,Z2854⟩⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,⟨Z1341,Z4959,Z1341,Z1341⟩,⟨Z2213,Z5771,Z2213,Z2213⟩,(R u121 Z3047 121)⟩,⟨⟨(R u109 Z641 109),Z4260,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6134,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4715,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z5307,Z1928,Z1928⟩,⟨(R u115 Z2697 115),Z6685,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u71 Z332 71),Z3899,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z4866,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),(R Z5488 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2899 u64 64),Z7047,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4134 u20 20) u84 84),Z500,Z500⟩,⟨(R Z1390 u92 92),Z5008,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,(R u62 Z3191 62)⟩,⟨⟨(R u80 Z691 80),Z4334,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1732,(R (R Z5144 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2432,Z6350,Z2432,Z2432⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z788 80),Z4556,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u115 (R u100 Z1797 100) 115),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u115 (R u100 Z1797 100) 115),(R u115 (R u100 Z1797 100) 115)⟩,⟨(R u57 Z2516 57),Z6438,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R (R Z4757 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1975,(R Z5367 u114 114),Z1975,Z1975⟩,⟨(R Z2771 u125 125),Z6744,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4027 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z4912 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2147,Z5570,Z2147,Z2147⟩,⟨(R (R u57 Z2948 57) u61 61),Z7223,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z546,(R (R Z4182 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),Z5052,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2278,Z5994,Z2278,Z2278⟩,(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4607,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),Z5215,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2582,Z6518,Z2582,Z2582⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨Z1093,Z4780,Z1093,Z1093⟩,⟨(R u71 Z2013 71),Z5400,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2813 126),Z6877,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z452,Z4064,Z452,Z452⟩,⟨Z1282,Z4941,Z1282,Z1282⟩,⟨Z2185,(R Z5740 u114 114),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7560,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4231 u114 114),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u96 Z1581 96),(R (R Z5078 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6066,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z4680 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1897 u45 45),Z5268,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u115 Z2659 115),Z6642,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u71 Z319 71),Z3875,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4816,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u36 36),(R Z5458 u114 114),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u115 Z2863 115),Z6899,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z483,Z4114,Z483,Z483⟩,⟨(R u28 Z1347 28),Z4964,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,(R Z5777 u114 114),Z2226,Z2226⟩,(R u121 Z3060 121)⟩,⟨⟨Z657,Z4280,Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5104 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z6154,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u51 51),Z4724,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1937,Z5317,Z1937,Z1937⟩,⟨Z2719,Z6698,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z3975,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z4873,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5495 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z7052,Z2908,Z2908⟩⟩,⟨⟨Z517,(R (R Z4148 u20 20) u84 84),Z517,Z517⟩,⟨(R u28 Z1397 28),Z5014,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2249,(R Z5841 u114 114),Z2249,Z2249⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z719 7),Z4354,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R (R Z5150 u20 20) u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2452 u127 127),Z6370,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 (R u80 Z796 80) 96),(R Z4566 u114 114),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1845 100),Z5193,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6462,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨Z247,Z3806,Z247,Z247⟩,⟨Z1074,(R (R (R Z4762 u20 20) u84 84) u114 114),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z5373,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z6761,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z4918 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z5582,Z2159,Z2159⟩,⟨(R u121 Z2953 121),Z7262,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z555,Z4192,Z555,Z555⟩,⟨(R u62 Z1509 62),(R (R Z5059 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2284,Z6010,Z2284,Z2284⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1861 100),Z5220,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u115 Z2642 115),Z6570,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨Z295,Z3840,Z295,Z295⟩,⟨Z1103,Z4789,Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5406 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2827 63),Z6885,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,⟨(R u28 Z1302 28),(R Z4946 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨Z3018,Z7659,Z3018,Z3018⟩⟩,⟨⟨Z605,Z4243,Z605,Z605⟩,⟨Z1591,(R (R Z5084 u20 20) u84 84),Z1591,Z1591⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z4684 u114 114),Z907,Z907⟩,⟨Z1903,(R Z5279 u114 114),Z1903,Z1903⟩,⟨(R u115 Z2663 115),Z6654,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u71 Z324 71),Z3879,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z4853 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5464,Z2064,Z2064⟩,⟨Z2879,Z6920,Z2879,Z2879⟩⟩,⟨⟨Z487,(R (R Z4123 u20 20) u84 84),Z487,Z487⟩,⟨Z1379,Z4972,Z1379,Z1379⟩,⟨Z2235,(R Z5796 u114 114),Z2235,Z2235⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z675 u16 16),Z4298,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1698 65),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z6182,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z1023,Z4736,Z1023,Z1023⟩,⟨Z1949,Z5323,Z1949,Z1949⟩,⟨(R Z2743 u61 61),Z6713,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z3983,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z4886,Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z5504,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2925,Z7091,Z2925,Z2925⟩⟩,⟨⟨Z523,(R (R Z4161 u20 20) u84 84),Z523,Z523⟩,⟨(R (R u28 Z1417 28) u32 32),Z5019,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2258,(R Z5857 u114 114),Z2258,Z2258⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z725 7),Z4408,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),(R (R Z5155 u20 20) u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2475 u64 64),Z6386,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z800 80) 96),Z4575,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1849 100),Z5199,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2561,Z6482,Z2561,Z2561⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨Z1078,Z4768,Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z5379,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z6797,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z4923,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z5715,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7289,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4211,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1520 62),(R (R Z5066 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2291,Z6026,Z2291,Z2291⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z4651 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1865 100),Z5231,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u115 Z2647 115),Z6614,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z4797,Z1114,Z1114⟩,⟨Z2033,Z5421,Z2033,Z2033⟩,⟨(R u63 Z2839 63),Z6890,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z473,Z4094,Z473,Z473⟩,⟨(R (R Z1336 u92 92) u94 94),Z4952,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2204,Z5758,Z2204,Z2204⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z631,Z4248,Z631,Z631⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5091 u20 20) u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u62 Z2365 62),Z6114,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z4710,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u109 Z1914 109),Z5296,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2677,Z6670,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z4861,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5470,Z2070,Z2070⟩,⟨Z2888,Z6957,Z2888,Z2888⟩⟩,⟨⟨Z491,(R (R Z4127 u20 20) u84 84),Z491,Z491⟩,⟨Z1386,Z4977,Z1386,Z1386⟩,⟨Z2239,(R Z5803 u114 114),Z2239,Z2239⟩,(R Z3120 u92 92)⟩,⟨⟨(R u80 Z679 80),Z4308,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1706,(R (R Z5138 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u63 Z2409 63),Z6206,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3775,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1049,Z4744,Z1049,Z1049⟩,⟨Z1956,Z5330,Z1956,Z1956⟩,⟨Z2757,Z6720,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),Z3994,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u32 32),Z4899,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5544,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2929,Z7155,Z2929,Z2929⟩⟩,⟨⟨Z531,(R (R (R Z4166 u20 20) u84 84) u114 114),Z531,Z531⟩,⟨(R Z1469 u61 61),(R Z5036 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2270 100),Z5954,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4531 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5162 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2485,Z6402,Z2485,Z2485⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4546,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1793 100),(R (R Z5176 u20 20) u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2507,Z6426,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z4752 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1972,Z5338,Z1972,Z1972⟩,⟨(R Z2767 u125 125),Z6734,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4016,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u96 Z1217 96),(R (R Z4907 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7167,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z543,(R (R Z4179 u20 20) u84 84),Z543,Z543⟩,⟨Z1490,(R Z5044 u114 114),Z1490,Z1490⟩,⟨Z2275,Z5978,Z2275,Z2275⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z806 80),Z4584,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1854 100),Z5208,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2576,Z6506,Z2576,Z2576⟩⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1087,Z4775,Z1087,Z1087⟩,⟨(R u71 Z2007 71),Z5388,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2806 126),Z6828,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z446,Z4060,Z446,Z446⟩,⟨(R u121 Z1277 121),Z4935,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,Z5735,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7532,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z579 80),Z4220,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u63 Z1572 63),(R (R Z5073 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u109 Z2336 109),Z6050,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,Z4668,Z873,Z873⟩,⟨(R u100 Z1870 100),Z5264,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u115 Z2656 115),Z6634,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z4809,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u36 36),Z5429,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2855,Z6896,Z2855,Z2855⟩⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,⟨(R u28 Z1342 28),(R Z4960 u114 114),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2220,Z5772,Z2220,Z2220⟩,(R u121 Z3048 121)⟩,⟨⟨(R u109 Z644 109),Z4274,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),(R (R Z5098 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6138,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z940 u20 20) u51 51),Z4716,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1931,Z5308,Z1931,Z1931⟩,⟨(R u115 (R u100 Z2698 100) 115),Z6686,(R u115 (R u100 Z2698 100) 115),(R u115 (R u100 Z2698 100) 115)⟩⟩,⟨⟨(R u71 Z333 71),Z3911,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z4869,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),Z5490,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2900 u64 64),Z7048,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z503,(R (R Z4136 u20 20) u84 84),Z503,Z503⟩,⟨(R Z1391 u92 92),Z5009,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,Z5814,Z2245,Z2245⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z703 u94 94),Z4336,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),(R (R Z5145 u20 20) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2434,Z6354,Z2434,Z2434⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u80 Z790 80) 96),Z4562,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u115 (R u100 Z1799 100) 115),(R (R Z5187 u20 20) u84 84),(R u115 (R u100 Z1799 100) 115),(R u115 (R u100 Z1799 100) 115)⟩,⟨(R u57 Z2524 57),Z6442,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z4758 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1976,Z5369,Z1976,Z1976⟩,⟨Z2772,Z6745,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),(R (R Z4914 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2149,(R Z5574 u114 114),Z2149,Z2149⟩,⟨(R u121 Z2949 121),Z7224,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,(R (R Z4183 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),Z5054,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z5998,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z4608,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1858 100),(R Z5216 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2584,Z6522,Z2584,Z2584⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z1098,Z4784,Z1098,Z1098⟩,⟨(R u71 Z2016 71),Z5401,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),Z6878,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z453,Z4067,Z453,Z453⟩,⟨Z1288,Z4942,Z1288,Z1288⟩,⟨Z2186,(R Z5741 u114 114),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7601,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4232 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1582 96),(R (R Z5079 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6074,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z4681 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u109 Z1899 109),(R Z5271 u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u115 Z2660 115),Z6646,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z4819,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),Z5460,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u115 Z2864 115),Z6900,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,⟨(R u28 Z1349 28),Z4968,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,Z5783,Z2228,Z2228⟩,Z3071⟩,⟨⟨Z660,Z4286,Z660,Z660⟩,⟨(R u65 Z1692 65),(R (R Z5105 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z6158,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z958 115),(R (R Z4733 u20 20) u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1942,Z5318,Z1942,Z1942⟩,⟨Z2735,Z6702,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z3976,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z4874,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z5496 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2911,Z7065,Z2911,Z2911⟩⟩,⟨⟨Z518,(R (R Z4150 u20 20) u84 84),Z518,Z518⟩,⟨(R u28 Z1398 28),(R Z5015 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2252,Z5847,Z2252,Z2252⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z720 7),Z4356,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1743,Z1743⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z797 80),(R Z4567 u114 114),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1846 100),Z5194,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6466,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨Z262,Z3808,Z262,Z262⟩,⟨Z1075,(R (R Z4764 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z5375,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),Z6762,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4042,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z4919 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2160,Z5710,Z2160,Z2160⟩,⟨(R u121 Z2955 121),Z7279,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4195,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1510 62),(R (R Z5062 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2285 100),Z6014,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z4615,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1862 100),Z5224,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u115 Z2643 115),Z6586,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨Z1105,Z4790,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5412,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,⟨Z1305,Z4948,Z1305,Z1305⟩,⟨Z2194,Z5754,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7672,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z625 u45 45),Z4244,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1605 u127 127),(R (R Z5085 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2360 62),Z6090,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z911 u84 84),(R Z4686 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u109 Z1905 109),Z5281,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u115 Z2664 115),Z6658,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u71 Z325 71),Z3880,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z4855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5466,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2881,Z6947,Z2881,Z2881⟩⟩,⟨⟨Z488,(R (R Z4124 u20 20) u84 84),Z488,Z488⟩,⟨Z1381,(R Z4973 u114 114),Z1381,Z1381⟩,⟨Z2236,Z5798,Z2236,Z2236⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z676 u16 16),Z4299,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1700 65),(R (R Z5111 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6190,Z2401,Z2401⟩,Z3454⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,Z4737,Z1032,Z1032⟩,⟨Z1950,Z5324,Z1950,Z1950⟩,⟨(R Z2744 u61 61),Z6714,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3986,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z4887,Z1182,Z1182⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5506,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2926,Z7114,Z2926,Z2926⟩⟩,⟨⟨Z525,(R (R Z4162 u20 20) u84 84),Z525,Z525⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5022,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2261,(R Z5858 u114 114),Z2261,Z2261⟩,(R u126 Z3207 126)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4516,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1756,(R (R Z5158 u20 20) u84 84),Z1756,Z1756⟩,⟨(R (R Z2477 u16 16) u64 64),Z6390,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u80 Z801 80) 96),Z4576,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u100 Z1850 100),Z5201,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2563,Z6486,Z2563,Z2563⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1079,Z4769,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5380,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6803,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4055,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z4926,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5719 u114 114),Z2166,Z2166⟩,⟨(R u121 Z2962 121),Z7308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4214,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1553,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6029,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4658,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1866 100),Z5233,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u115 Z2649 115),Z6622,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z4802,Z1115,Z1115⟩,⟨Z2038,Z5424,Z2038,Z2038⟩,⟨(R u63 Z2840 63),Z6892,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z476,Z4096,Z476,Z476⟩,⟨(R (R Z1337 u92 92) u94 94),Z4955,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2207,Z5759,Z2207,Z2207⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u109 Z632 109),Z4254,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5092 u20 20) u84 84),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u62 Z2367 62),Z6118,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u114 114),Z4711,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1920,(R Z5299 u114 114),Z1920,Z1920⟩,⟨(R (R (R Z2689 u20 20) u36 36) u51 51),Z6674,(R (R (R Z2689 u20 20) u36 36) u51 51),(R (R (R Z2689 u20 20) u36 36) u51 51)⟩⟩,⟨⟨(R u71 Z329 71),Z3884,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z4862 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5471,Z2071,Z2071⟩,⟨Z2890,Z6975,Z2890,Z2890⟩⟩,⟨⟨Z492,(R (R Z4128 u20 20) u84 84),Z492,Z492⟩,⟨Z1387,Z5002,Z1387,Z1387⟩,⟨Z2240,(R Z5804 u114 114),Z2240,Z2240⟩,(R Z3121 u92 92)⟩,⟨⟨(R u80 Z680 80),Z4326,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,(R (R Z5139 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u63 Z2411 63),Z6218,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3776,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1050,(R Z4745 u114 114),Z1050,Z1050⟩,⟨Z1957,Z5333,Z1957,Z1957⟩,⟨Z2758,Z6722,Z2758,Z2758⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4010,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4901,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),(R Z5545 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2930,Z7158,Z2930,Z2930⟩⟩,⟨⟨Z535,(R (R (R Z4167 u20 20) u84 84) u114 114),Z535,Z535⟩,⟨(R Z1470 u61 61),Z5038,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z5958,Z2271,Z2271⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4532 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R Z5163 u20 20) u84 84),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u80 Z2487 80),Z6406,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40409 ok40409)
