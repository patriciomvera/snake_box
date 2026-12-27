import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s34242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064104) (lf 891813892429758502) (lf 57349)) (node (lf 6375612447) (lf 100066028093494) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 8412553067204515938358) (lf 5570617411) (lf 5570617411)) (node (lf 16040943823) (lf 1071957875511640072) (lf 16040943823) (lf 16040943823))) (node (node (lf 110511187435657) (lf 1053944576446644282) (lf 122058139484228) (lf 110511187435657)) (node (lf 125355869642884) (lf 14227505192) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314784459) (lf 1026937275756085306) (lf 129207314784459) (lf 129207314784459)) (node (lf 3211529) (lf 1071975467966119948) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 85772108038168) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470564) (lf 128650914381864) (lf 96768634470564) (lf 96768634470564)) (node (lf 12618104422856248672326) (lf 14228750456) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522869) (lf 999900282413105174) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 116561923997720) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 1053936878858616876) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029808365607) (lf 7305586267904576503816) (lf 61029808365607) (lf 61029808365607)) (node (lf 3449251) (lf 7305703374689027883040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597573) (lf 900814488306286599) (lf 8560226090190170095654) (lf 1597573)) (node (lf 14966841503) (lf 116561655595080) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 8412616117599299239990) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857454665904) (lf 7674737322161552801800) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 9887652990688889487364) (lf 128652189450304) (lf 130856380727406) (lf 9887652990688889487364)) (node (lf 1035923583015338118) (lf 102258876825640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1026930672914726976) (lf 1695823) (lf 1695823)) (node (lf 3326223) (lf 8560081965106489327636) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 1026904284635398168) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 981884785868062764) (lf 11879702699) (lf 11879702699)) (node (lf 122060489179290) (lf 125358957035620) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195205) (lf 1044953870872936470) (lf 3195205) (lf 3195205))) (node (node (lf 101715631349909) (lf 8486529178191163850776) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 1026922976333217844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805726941383) (lf 828750301493461000) (lf 135805726941383) (lf 135805726941383)) (node (lf 100064618266635) (lf 7674737335355692335136) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1409392645) (lf 14228185140) (lf 1071975469979385898) (lf 1409392645)) (node (lf 2617548835) (lf 125358553923684) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1026940574022533174) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 13691191307) (lf 118760543928388) (lf 253969)) (node (lf 1400875) (lf 128649974513704) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8053768256) (lf 14966972619) (lf 14966972619)) (node (lf 3277083) (lf 8781541973183208931348) (lf 3277083) (lf 3277083))) (node (node (lf 1243022086067363844) (lf 83568655499288) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 35737416605713) (lf 116559775793196) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005665) (lf 128650914381910) (lf 6376005665) (lf 6376005665)) (node (lf 3342673) (lf 7453250302382673575962) (lf 3342673) (lf 3342673))) (node (node (lf 10404224882845061103626) (lf 819749700650844204) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155389082) (lf 119860189790260) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731273269289) (lf 8191093033839028895752) (lf 57731273269289) (lf 57731273269289)) (node (lf 83568655269899) (lf 828755800930730020) (lf 83568655269899) (lf 83568655269899)))) (node (node (node (lf 319495) (lf 1026920777309929483) (lf 972891880533131312) (lf 319495)) (node (lf 29139809902627) (lf 126454307160166) (lf 29139809902627) (lf 29139809902627)) (node (lf 119311039013001) (lf 954873084648161338) (lf 119311039013001) (lf 119311039013001)) (node (lf 210014640652350) (lf 972874285930905612) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302663) (lf 128657491050507) (lf 8560289158177139441734) (lf 1302663)) (node (lf 8633913990596238000266) (lf 14631469096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839151171) (lf 1026937276695609416) (lf 5839151171) (lf 5839151171)) (node (lf 3244331) (lf 8560009908611962896406) (lf 3244331) (lf 3244331))) (node (node (lf 47830836387863) (lf 837753099346460696) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 112161729740844) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 8781280757807751200776) (lf 15772442787) (lf 15772442787)) (node (lf 3342697) (lf 1071975468905644058) (lf 3342697) (lf 3342697))) (node (node (lf 8043618172539944263818) (lf 14228357172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 128649974693940) (lf 105015911309471) (lf 105015911309471)) (node (lf 13355938164155175485482) (lf 7674611221371986198536) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 109961632899144) (lf 8191246171619522560036) (lf 109961632899144) (lf 109961632899144))))) (node (node (node (node (lf 548869) (lf 9060401192) (lf 999900283486847014) (lf 548869)) (node (lf 4228112407) (lf 116560716070970) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 900819985864589366) (lf 14161633475) (lf 14161633475)) (node (lf 131407411994831) (lf 7674701293364533772296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 900803497552822404) (lf 109960223064128) (lf 936857586492899398) (lf 900803497552822404)) (node (lf 56628540153895) (lf 128649974415400) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1026922976333447226) (lf 129207314768067) (lf 129207314768067)) (node (lf 3326217) (lf 828750302298767380) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 1026906487148806168) (lf 11879456909) (lf 11879456909)) (node (lf 96768634421388) (lf 900814488306352172) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564360392) (lf 13691191382) (lf 14564360392) (lf 14564360392)) (node (lf 3359035) (lf 8191210135125922136086) (lf 3359035) (lf 3359035))) (node (node (lf 1261025489527668744) (lf 1035940074682630168) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642841255) (lf 116560446799924) (lf 105015642841255) (lf 105015642841255)) (node (lf 108203214782563847118798918) (lf 8559964864919107715080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3187075) (lf 891813892027105312) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 119858311258156) (lf 8560289140584953397286) (lf 1204363)) (node (lf 2214797329) (lf 1035937875927810120) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848774) (lf 112162400550966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987))) (node (node (lf 86321394720901) (lf 109960223178824) (lf 936853181466968126) (lf 86321394720901)) (node (lf 26940786663461) (lf 119859250151464) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 14631403584) (lf 7449747535) (lf 7449747535)) (node (lf 3277077) (lf 118759605043220) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 774702702281457688) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 837764092986343468) (lf 11745452199) (lf 11745452199)) (node (lf 778327) (lf 1035953272848695396) (lf 778327) (lf 778327)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591))) (node (node (lf 119309428007061) (lf 100066027552808) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515672) (lf 109955995140148) (lf 1515672) (lf 1515672)) (node (lf 9076870068535266394310) (lf 7453205256490795139080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 85772108619800) (lf 972891879459389472) (lf 85772108619800) (lf 85772108619800)))) (node (node (node (lf 4630683653) (lf 14630158347) (lf 891813893100847152) (lf 4630683653)) (node (lf 6644097059) (lf 14631010390) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 8634103147273783115830) (lf 57729259986953) (lf 57729259986953)) (node (lf 974903) (lf 7305604284502109274124) (lf 974903) (lf 974903))) (node (node (lf 647179) (lf 126458065379430) (lf 999913472794427460) (lf 647179)) (node (lf 102816082665643) (lf 109956934729768) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 14630715456) (lf 16040845519) (lf 16040845519)) (node (lf 3244321) (lf 1071975468502990868) (lf 3244321) (lf 3244321))) (node (node (lf 86321931657349) (lf 83570937200664) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 1035922479140831276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6913040483) (lf 126458467909734) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 8781442897289941483546) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 112161730035756) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 14228750388) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500509225) (lf 7010510420318724866056) (lf 66527500509225) (lf 66527500509225)) (node (lf 83571944390680) (lf 7674638258362913259556) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 1368199) (lf 102258876825611) (lf 1071975470382039088) (lf 1368199)) (node (lf 55528894308389) (lf 94562295316520) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882211819656) (lf 8486403096093294919738) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3187075) (lf 118759604977676) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 14630871160) (lf 999917878491463760) (lf 1695903)) (node (lf 26941055131661) (lf 14228062248) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1026930672914841672) (lf 14698569923) (lf 14698569923)) (node (lf 3391789) (lf 8191093041535610290198) (lf 3391789) (lf 3391789))) (node (node (lf 84023517546408279848181766) (lf 8633913979596758794264) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 837769598262853778) (lf 1053958872580833324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1603338648727339076) (lf 6493920521460625080328) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3285391) (lf 972867690203217952) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 126454307012660) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844126878) (lf 128657491050548) (lf 105015844126878) (lf 105015844126878)) (node (lf 130857656139978) (lf 7305703361494888349704) (lf 130857656139978) (lf 130857656139978)) (node (lf 14631010443) (lf 999917875538673700) (lf 14631010443) (lf 14631010443))))) (node (node (node (node (lf 286739) (lf 125351036780555) (lf 891803990382641190) (lf 286739)) (node (lf 10805829783) (lf 102265051349050) (lf 10805829783) (lf 10805829783)) (node (lf 1459205866317692932) (lf 119858981765174) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040927409) (lf 891787497708224520) (lf 16040927409) (lf 16040927409))) (node (node (lf 221195) (lf 9060401216) (lf 1071965575314260038) (lf 221195)) (node (lf 88859811084653856798556166) (lf 900819985864507432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 119859250659386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3260685) (lf 972867689397911572) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 83566373699608) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 1035922479140732972) (lf 4228259887) (lf 4228259887)) (node (lf 14564262040) (lf 14631403640) (lf 14564262040) (lf 14564262040)) (node (lf 3309887) (lf 999881586957123606) (lf 3309887) (lf 3309887))) (node (node (lf 119307280507029) (lf 119860995751960) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 1035927976698888244) (lf 135802505322663) (lf 135802505322663)) (node (lf 128108608643239) (lf 7453178234893030866952) (lf 128108608643239) (lf 128108608643239)) (node (lf 3383707) (lf 999900283084193824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 100064618266676) (lf 118759605223466) (lf 1597587)) (node (lf 88521357631641) (lf 13691486294) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486173379) (lf 112162400829494) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023603) (lf 8191291192222633558024) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 8560181067388035842110) (lf 112711552868493)) (node (lf 57727649128487) (lf 102262634922024) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 13691191360) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 936830091722784788) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 837764094462738476) (lf 16040452263) (lf 16040452263)) (node (lf 14967062734) (lf 128657088512106) (lf 14967062734) (lf 14967062734)) (node (lf 3342663) (lf 828752501724708890) (lf 3342663) (lf 3342663))) (node (node (lf 119309428007049) (lf 13691486248) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414164371814629402) (lf 14630256692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076870068535266164902) (lf 8560009900915381501960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83571943833624) (lf 1071975469308297248) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 11074084997) (lf 8053489675) (lf 972881984928333872) (lf 11074084997)) (node (lf 15235063971) (lf 125358956576868) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 116560715317306) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 8560009903114404757516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 14630838358) (lf 130856380121156) (lf 1187979)) (node (lf 129205167038635) (lf 1053952271081603112) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448525) (lf 126451891093568) (lf 14027448525) (lf 14027448525)) (node (lf 3211559) (lf 7305604289999667413014) (lf 3211559) (lf 3211559))) (node (node (lf 702645114753925252) (lf 981884784525885464) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97318457409680) (lf 981894681472860204) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504023779) (lf 6124949611188743929864) (lf 15504023779) (lf 15504023779)) (node (lf 3539297) (lf 118759605092378) (lf 3539297) (lf 3539297))) (node (node (lf 120407060603027) (lf 1035922482765021228) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 14227783732) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638257865) (lf 7674593206973476683784) (lf 15638257865) (lf 15638257865)) (node (lf 10470121512) (lf 855785095276511268) (lf 10470121512) (lf 10470121512)))) (node (node (node (lf 40134926016521) (lf 112162669420602) (lf 936853188446388286) (lf 40134926016521)) (node (lf 88255274378863047984037892) (lf 1035922479140667432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 112162668986426) (lf 1663051) (lf 1663051)) (node (lf 3260675) (lf 891789696731480076) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 126451891093515) (lf 1044957173837004894) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8053768232) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14497259730) (lf 1053962172994764872) (lf 14497259730) (lf 14497259730)) (node (lf 3211569) (lf 8191120063133374562326) (lf 3211569) (lf 3211569))) (node (node (lf 100615985504407) (lf 119856968499224) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347742228) (lf 94566053756972) (lf 169328347742228) (lf 169328347742228)) (node (lf 127558718603428) (lf 7674512142180183867400) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359091) (lf 828753601639006240) (lf 3359091) (lf 3359091))) (node (node (lf 87971467575444) (lf 100066027634742) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926223028272) (lf 1053968763756265524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071985919098699946) (lf 8560081958509419560968) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 128653330538602) (lf 828755801064947750) (lf 128653330538602) (lf 128653330538602))))) (node (node (node (node (lf 1106053) (lf 94561490010123) (lf 7674737338654227218470) (lf 1106053)) (node (lf 12819095707) (lf 125354795368512) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 100063611715638) (lf 1630279) (lf 1630279)) (node (lf 1908945) (lf 999873890375729160) (lf 1908945) (lf 1908945))) (node (node (lf 1269899) (lf 125351036977163) (lf 999913478834339920) (lf 1269899)) (node (lf 127005338427555) (lf 1026920777309929512) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968260748) (lf 1035930176930496570) (lf 114362968260748) (lf 114362968260748)) (node (lf 3211535) (lf 8191102047635353419796) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 900803493189976088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 819749694476828716) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 14631469142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 8191246163922941165590) (lf 3440961) (lf 3440961))) (node (node (lf 101715094462601) (lf 83570937479192) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 112162668757044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108608413863) (lf 6051252706886319079432) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539327) (lf 891800691847757856) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 9060220980) (lf 972881984525680682) (lf 872488965)) (node (lf 88521290514576) (lf 128656551936106) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177416278150) (lf 116560447340598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135255098540210) (lf 1071975467697684488) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112711552966797) (lf 14631403531) (lf 999917877283504190) (lf 112711552966797)) (node (lf 57727112224777) (lf 5771886632) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 14228062272) (lf 14027448519) (lf 14027448519)) (node (lf 3490073) (lf 7674737328758622568468) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 837753097467363352) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 8633913990591875072044) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966964382) (lf 14630715478) (lf 14966964382) (lf 14966964382)) (node (lf 3342667) (lf 7674593216869081333786) (lf 3342667) (lf 3342667))) (node (node (lf 7969822186296669536392) (lf 126454307012648) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 8053588020) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498697) (lf 7305649318299359805448) (lf 57731273498697) (lf 57731273498697)) (node (lf 83571943931928) (lf 7674593222366639472676) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 738671712145571973) (lf 900819990092513334) (lf 7674737344151785357360) (lf 738671712145571973)) (node (lf 12013887651) (lf 1035953269090599012) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906183) (lf 1035930175722225722) (lf 128107668906183) (lf 128107668906183)) (node (lf 25233924214) (lf 828753600296828940) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695889) (lf 125358956118027) (lf 8560226107782356140102) (lf 1695889)) (node (lf 129205167022243) (lf 125358016593960) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027432081) (lf 1035940077903855688) (lf 14027432081) (lf 14027432081)) (node (lf 3326247) (lf 7010483406417541988374) (lf 3326247) (lf 3326247))) (node (node (lf 954848893111279748) (lf 819738703118647320) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3557187603) (lf 116561924161580) (lf 3557187603) (lf 3557187603)) (node (lf 15772475619) (lf 7453115184498247565320) (lf 15772475619) (lf 15772475619)) (node (lf 3457381) (lf 8191246166121964421146) (lf 3457381) (lf 3457381))) (node (node (lf 120409073901723) (lf 102265050841140) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 128657088397364) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459)) (node (lf 100066028216374) (lf 999900283352629284) (lf 100066028216374) (lf 100066028216374)))) (node (node (node (lf 79791760605869319544422404) (lf 119859250782266) (lf 1071961177267748926) (lf 79791760605869319544422404)) (node (lf 125355869642914) (lf 102258474123304) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 1053954475473846330) (lf 120410416455883) (lf 120410416455883)) (node (lf 3514795) (lf 8560181039900245147660) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 774704908015599640) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 1035953265466703912) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497259668) (lf 1035937873511891016) (lf 14497259668) (lf 14497259668)) (node (lf 3375413) (lf 101165136642070) (lf 3375413) (lf 3375413))) (node (node (lf 819738705199775878) (lf 918844285347495960) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 119858311135276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 8560036935707285307424) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 119858982518838) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 7379535399074901999670) (lf 1597507) (lf 1597507)) (node (lf 7449960527) (lf 936849886690279432) (lf 7449960527) (lf 7449960527)) (node (lf 9328558120) (lf 972874287675736102) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 90117) (lf 109960491499560) (lf 909828290939273254) (lf 90117)) (node (lf 2080595991) (lf 102265050890298) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 16040943791) (lf 855758700554993672) (lf 16040943791) (lf 16040943791))) (node (node (lf 684626317392527492) (lf 1053944574500093963) (lf 127555697705028) (lf 684626317392527492)) (node (lf 1368103) (lf 14630158376) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 1053958873520357434) (lf 120410416439491) (lf 120410416439491)) (node (lf 3227913) (lf 8560289126291302236172) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 900805697582202904) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 819749693805723692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672278) (lf 14631403606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3359031) (lf 1044936278686892054) (lf 3359031) (lf 3359031))) (node (node (lf 13745439023113) (lf 112160387285016) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 837769590141796404) (lf 135802505339063) (lf 135802505339063)) (node (lf 56631493189671) (lf 7674521149379438624776) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473785) (lf 8560081971703559094304) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204359) (lf 112161729118219) (lf 999917875672891430) (lf 1204359)) (node (lf 8191210140627843104918) (lf 109961632464968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 8486403093894271664182) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 972886380290555912) (lf 974947) (lf 974947))) (node (node (lf 1206973497100812292) (lf 9060679744) (lf 1044957171689521246) (lf 1206973497100812292)) (node (lf 1035927981061849222) (lf 900822184887795752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 109959216431168) (lf 5436465227) (lf 5436465227)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 3422740499) (lf 1035911484024356888) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 120410617757850) (lf 126458468663398) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227973) (lf 1071975468637208598) (lf 3227973) (lf 3227973))) (node (node (lf 119307817394325) (lf 1026904285978066968) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515702) (lf 1035930175722176564) (lf 1515702) (lf 1515702)) (node (lf 135805726941351) (lf 7010483398720960593928) (lf 135805726941351) (lf 135805726941351)) (node (lf 9060220939) (lf 972886381901168672) (lf 9060220939) (lf 9060220939)))) (node (node (node (lf 2483134469) (lf 14227505163) (lf 8560289142783976652842) (lf 2483134469)) (node (lf 2885984291) (lf 126458065551462) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1053962171786805302) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 14228185174) (lf 999907975236206660) (lf 385041)) (node (lf 58827831877675) (lf 8053588008) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 125358956118080) (lf 16040714443) (lf 16040714443)) (node (lf 3326235) (lf 972891878654083092) (lf 3326235) (lf 3326235))) (node (node (lf 86321931657363) (lf 119856968400920) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416572945) (lf 94563771875372) (lf 35737416572945) (lf 35737416572945)) (node (lf 663585) (lf 1035953273251348580) (lf 663585) (lf 663585)) (node (lf 3359063) (lf 828759098794573850) (lf 3359063) (lf 3359063))) (node (node (lf 1270031589404983306) (lf 837764099160358956) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 102816283967642) (lf 1026930672914726964) (lf 102816283967642) (lf 102816283967642)) (node (lf 66527500738633) (lf 8560027915313891016712) (lf 66527500738633) (lf 66527500738633)) (node (lf 119856969080856) (lf 972870989006585892) (lf 119856969080856) (lf 119856969080856)))) (node (node (node (lf 581639) (lf 1026920779927552054) (lf 8560226095687728234544) (lf 581639)) (node (lf 29140078370853) (lf 128653330415722) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 900822185827434554) (lf 128107132035209) (lf 128107132035209)) (node (lf 210014640521278) (lf 8560081960708442816524) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433735) (lf 128657491320938) (lf 8781650087062056714310) (lf 1433735)) (node (lf 8633913991695749628042) (lf 125358553464872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698586323) (lf 1035944475950366792) (lf 14698586323) (lf 14698586323)) (node (lf 3260715) (lf 8781370837496880168982) (lf 3260715) (lf 3260715))) (node (node (lf 47832447000599) (lf 981886983549173784) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 116559775973420) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 8781650062872800903194) (lf 3391851) (lf 3391851))) (node (node (lf 8043618171440365453450) (lf 10469687348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 8053768244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407411962059) (lf 828759097586614280) (lf 131407411962059) (lf 131407411962059)) (node (lf 14228357255) (lf 8560181053094384680996) (lf 14228357255) (lf 14228357255))))) (node (node (node (node (lf 155659) (lf 14630838312) (lf 1044936279760633894) (lf 155659)) (node (lf 6375596055) (lf 119859250954298) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 112162400370742) (lf 15235375299) (lf 15235375299)) (node (lf 1076488969238724782) (lf 972881982243979272) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 900803498022609030) (lf 13691314240) (lf 118760544862278) (lf 900803498022609030)) (node (lf 30239724199971) (lf 8053489704) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 102262635151418) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3178765) (lf 7305631310497920057364) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 1035913686403563544) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 94563771777068) (lf 1433647) (lf 1433647)) (node (lf 119311240331416) (lf 125358956970084) (lf 119311240331416) (lf 119311240331416)) (node (lf 3391803) (lf 891795194289618966) (lf 3391803) (lf 3391803))) (node (node (lf 88520954929301) (lf 1053954473192144920) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 100061329932340) (lf 105015642841239) (lf 105015642841239)) (node (lf 108203214782563847118798886) (lf 6125012661583527231496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3219847) (lf 909828290536620064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 119858310512651) (lf 8781650069469870669862) (lf 1335435)) (node (lf 4362346521) (lf 1053952274437324872) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 119860459126838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 8560199052099731406856) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112709673787525) (lf 119860190306376) (lf 118760007041086) (lf 112709673787525)) (node (lf 22542605918217) (lf 1026922976333217832) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 125358016593984) (lf 5302214727) (lf 5302214727)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 6715389545532692463640) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 7379535393577343860780) (lf 12819226795) (lf 12819226795)) (node (lf 778319) (lf 1053967671358210148) (lf 778319) (lf 778319)) (node (lf 3227975) (lf 828750302701420570) (lf 3227975) (lf 3227975))) (node (node (lf 101715631349897) (lf 102265050841128) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 13690732596) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 7674566185375712411656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 83571943735320) (lf 8560226086891635212320) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 4630814725) (lf 125351036878859) (lf 118759605272624) (lf 4630814725)) (node (lf 11208532131) (lf 125354795368534) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 1026920778652483638) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 126458065109003) (lf 1044949469739221060) (lf 385055)) (node (lf 129204361732267) (lf 119860189790248) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 1035953265466703936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277089) (lf 8560289130689348747284) (lf 3277089) (lf 3277089))) (node (node (lf 117108525703317) (lf 6863008534118911098904) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681310224) (lf 1053936877918748716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7181475939) (lf 128657491165290) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 855785094605422618) (lf 3440993) (lf 3440993))) (node (node (lf 102815008792731) (lf 116559776546860) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 13690912820) (lf 35738356244527) (lf 35738356244527)) (node (lf 13282128667113555558440) (lf 747672309497905160) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 83570936971275) (lf 972874287541518372) (lf 83570936971275) (lf 83570936971275)))) (node (node (node (lf 1630343) (lf 900822189115768890) (lf 104465953226814) (lf 1630343)) (node (lf 29140078338053) (lf 900814488306286632) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044949476249747592) (lf 8633977048683239768122) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3195139) (lf 999900281742016524) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 1053967664244621323) (lf 1044953874765250640) (lf 1695919)) (node (lf 24741897609229) (lf 14630436904) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 109959216545864) (lf 14698569875) (lf 14698569875)) (node (lf 3440941) (lf 828753600967917590) (lf 3440941) (lf 3440941))) (node (node (lf 84023517546408279781031942) (lf 837753101628162072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 116559776251948) (lf 169328347856932) (lf 169328347856932)) (node (lf 1603338648727339044) (lf 828743704423596040) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309935) (lf 8191093047033168429088) (lf 3309935) (lf 3309935))) (node (node (lf 86322065875085) (lf 128653330300980) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 14630715444) (lf 105015575691422) (lf 105015575691422)) (node (lf 130857656139946) (lf 7453277314084833198088) (lf 130857656139946) (lf 130857656139946)) (node (lf 125354795655268) (lf 1044953871812460580) (lf 125354795655268) (lf 125354795655268))))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 936839987327434790) (lf 548883)) (node (lf 12819112095) (lf 14228357184) (lf 12819112095) (lf 12819112095)) (node (lf 11953940559313576148996) (lf 1026920777310011446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958097) (lf 909801896486141960) (lf 1958097) (lf 1958097))) (node (node (lf 352267) (lf 9328836672) (lf 118760813297738) (lf 352267)) (node (lf 88859811120685952419553286) (lf 112162400288808) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 8486529196882861523002) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 819738698689347608) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1053936877918650412) (lf 7449485359) (lf 7449485359)) (node (lf 119311240331416) (lf 1035953272311824484) (lf 119311240331416) (lf 119311240331416)) (node (lf 3350935) (lf 1044917583901917206) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 119856968679448) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 1053942375476805684) (lf 135802505322647) (lf 135802505322647)) (node (lf 131407277777095) (lf 7674539163777948139528) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408255) (lf 1044936279357980704) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 102263641554996) (lf 999900283755282474) (lf 1597603)) (node (lf 88521223381137) (lf 14631403676) (lf 88521223381137) (lf 88521223381137)) (node (lf 927851487757353094) (lf 119860995997750) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 1053952273028038728) (lf 972888582937722942) (lf 95118293049477)) (node (lf 57727112241161) (lf 109955995140136) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 14631469120) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 118757188468756) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 981886984891351084) (lf 16040583343) (lf 16040583343)) (node (lf 122610177917086) (lf 125358956118102) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162443) (lf 6272640667264605274138) (lf 3162443) (lf 3162443))) (node (node (lf 6789122479188201341064) (lf 14228357160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814563866) (lf 125351036977204) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076870067985174806694) (lf 6125057697579801018376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 83566373568523) (lf 6494001601647080685604) (lf 83566373568523) (lf 83566373568523)))) (node (node (node (lf 10000375941) (lf 837769590141796363) (lf 936845484885573680) (lf 10000375941)) (node (lf 11476983971) (lf 126458468204646) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 102260353269818) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577773750) (lf 7674584201973245181964) (lf 16577773750) (lf 16577773750))) (node (node (lf 1187975) (lf 126452897726550) (lf 8560199086184591867974) (lf 1187975)) (node (lf 102816082649251) (lf 109959216431144) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448521) (lf 128650914381888) (lf 14027448521) (lf 14027448521)) (node (lf 3227943) (lf 7453178242589612261398) (lf 3227943) (lf 3227943))) (node (node (lf 954848893111279762) (lf 8412535036313332006936) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466419) (lf 8412616112101741101100) (lf 1466419) (lf 1466419)) (node (lf 15772459235) (lf 6493884492663606050824) (lf 15772459235) (lf 15772459235)) (node (lf 3375461) (lf 999900282681540634) (lf 3375461) (lf 3375461))) (node (node (lf 120409073885339) (lf 1053936881274535980) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592311) (lf 14631469108) (lf 4362592311) (lf 4362592311)) (node (lf 15638241481) (lf 972868788104249352) (lf 15638241481) (lf 15638241481)) (node (lf 94568470077484) (lf 909828290805055524) (lf 94568470077484) (lf 94568470077484)))) (node (node (node (lf 79790579942186610048679940) (lf 116560715268107) (lf 118760007991358) (lf 79790579942186610048679940)) (node (lf 125905692565667) (lf 1053936877918584872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1486230763019452426) (lf 119860459159610) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3318163) (lf 936825693676273676) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 126453166309478) (lf 1071978771601277022) (lf 2214731789)) (node (lf 1351106279510458380) (lf 125358956118056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 118761551708308) (lf 119860190183496) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244337) (lf 8191147084731138834454) (lf 3244337) (lf 3244337))) (node (node (lf 100615985488019) (lf 1026904284635594776) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1026940573351444524) (lf 1499191) (lf 1499191)) (node (lf 127558718603428) (lf 972858892499451912) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391859) (lf 747685503637438496) (lf 3391859) (lf 3391859))) (node (node (lf 87971467575436) (lf 900819991501799478) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926223028256) (lf 126451891093556) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 855785093397463048) (lf 1957999) (lf 1957999)) (node (lf 128653330300939) (lf 828759099599880230) (lf 128653330300939) (lf 128653330300939))))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 8191246172719034187814) (lf 1138821)) (node (lf 14966579355) (lf 126454307012672) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 954873084379725878) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908913) (lf 1044909887320522760) (lf 1908913) (lf 1908913))) (node (node (lf 1400971) (lf 126452897726528) (lf 1044949475108126800) (lf 1400971)) (node (lf 127005875298467) (lf 1035927976698888232) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 1053944575440011322) (lf 114362968260748) (lf 114362968260748)) (node (lf 3244303) (lf 8560036929110215540756) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 112160386908184) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 918834391084875820) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 125358553464918) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 8560181045397803286550) (lf 3522881) (lf 3522881))) (node (node (lf 119307280507017) (lf 1026940572009267224) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 116560715268148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407143526599) (lf 6125039683181291503624) (lf 131407143526599) (lf 131407143526599)) (node (lf 83571943604235) (lf 936836688792551456) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409359877) (lf 4295393291) (lf 972888581595545642) (lf 1409359877)) (node (lf 88521290481808) (lf 13691486328) (lf 88521290481808) (lf 88521290481808)) (node (lf 1035941177349128326) (lf 119858981945398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 8560289124092278980616) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 14631403659) (lf 1044953873557291070) (lf 6346382602072256233604)) (node (lf 57727649128457) (lf 14630256680) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966989007) (lf 14630436928) (lf 14966989007) (lf 14966989007)) (node (lf 3162395) (lf 972886381095862292) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 83567179104280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 837764096744439852) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610177917086) (lf 1035953265466703958) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178833) (lf 8191102050933888303130) (lf 3178833) (lf 3178833))) (node (node (lf 7969822190145161576584) (lf 128653330300968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 112163608395828) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273498665) (lf 7453223270889304653832) (lf 57731273498665) (lf 57731273498665)) (node (lf 900803497418096664) (lf 972868789983297572) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1105927) (lf 116560447463478) (lf 972886382974910512) (lf 1105927)) (node (lf 15235113123) (lf 1053967667600113764) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 1053944574500143162) (lf 119310502125705) (lf 119310502125705)) (node (lf 25233924200) (lf 7674593209172499939340) (lf 25233924200) (lf 25233924200))) (node (node (lf 1302667) (lf 126458468032614) (lf 999917877820375110) (lf 1302667)) (node (lf 6862972516324592599178) (lf 126457528238120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399313) (lf 1053954476413370440) (lf 14027399313) (lf 14027399313)) (node (lf 3457321) (lf 7305631311597431685142) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 837753097870065688) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 119860459044908) (lf 3959873587) (lf 3959873587)) (node (lf 15504007363) (lf 7674476113383164837896) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 8781541976481743814682) (lf 3359079) (lf 3359079))) (node (node (lf 120409073868947) (lf 10469507124) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 14228062260) (lf 4228341815) (lf 4228341815)) (node (lf 1630363545429098570) (lf 6494019600652427411464) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 102265051471930) (lf 1044936279626416164) (lf 102265051471930) (lf 102265051471930)))) (node (node (node (lf 84122371432581) (lf 1026922976333217803) (lf 108863999754308) (lf 84122371432581)) (node (lf 1026915284114751620) (lf 4295393320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509478091) (lf 112162669264954) (lf 129206509478091) (lf 129206509478091)) (node (lf 3547567) (lf 8191291194421656813580) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 85772107939864) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 1053967664244621352) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 14631469260) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391797) (lf 891813891356016662) (lf 3391797) (lf 3391797))) (node (node (lf 819742003801809030) (lf 900803494129762328) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512780695877238806) (lf 8486529189186280128556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 61029942616135) (lf 5903633718300100444168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375481) (lf 828755800662294560) (lf 3375481) (lf 3375481))) (node (node (lf 2214846491) (lf 1026920781068402742) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 918836590779252790) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 118759604944904) (lf 7449927759) (lf 7449927759)) (node (lf 102258474024971) (lf 8560081975002093977638) (lf 102258474024971) (lf 102258474024971)))))) (node (node (node (node (node (lf 155653) (lf 14228185128) (lf 936849888703545382) (lf 155653)) (node (lf 4228112411) (lf 900822190525055034) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8633913996089433210934) (lf 14161600707) (lf 14161600707)) (node (lf 16040911055) (lf 7305766411889671651336) (lf 16040911055) (lf 16040911055))) (node (node (lf 7379382255801213173892) (lf 102263642062906) (lf 130854232637508) (lf 7379382255801213173892)) (node (lf 30239321546787) (lf 125351036878888) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509461699) (lf 116560715776058) (lf 129206509461699) (lf 129206509461699)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 112160656261144) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 837764092583641132) (lf 96768634470540) (lf 96768634470540)) (node (lf 12618104419007622332438) (lf 126457528238166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768329) (lf 119860458881048) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 100059853537332) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029808136231) (lf 972859992011096072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506553) (lf 855785095008075808) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 116559775629323) (lf 1044953871946678310) (lf 1335431)) (node (lf 1318945) (lf 119860190478408) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 900819989085880374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 8053587979) (lf 1071978769453793374) (lf 9887652990688889487364)) (node (lf 1035927981531652230) (lf 116560715268136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 14228750400) (lf 5436465223) (lf 5436465223)) (node (lf 3195157) (lf 891813891221798932) (lf 3195157) (lf 3195157))) (node (node (lf 5570224147) (lf 1053925882802274328) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 8486322023603420708908) (lf 12819243183) (lf 12819243183)) (node (lf 999919527894007962) (lf 128657491918954) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342661) (lf 8560289131788860375062) (lf 3342661) (lf 3342661))) (node (node (lf 101715094446217) (lf 94568469332008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 1053944574500094004) (lf 12416630936) (lf 12416630936)) (node (lf 131407143297191) (lf 720650711733633032) (lf 131407143297191) (lf 131407143297191)) (node (lf 9060401163) (lf 8191246169420499304480) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 4630618117) (lf 9060401204) (lf 855785096081817648) (lf 4630618117)) (node (lf 2886000675) (lf 128657088807018) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 119858982223926) (lf 57729796874311) (lf 57729796874311)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 14631469067) (lf 1071965570347876420) (lf 647185)) (node (lf 90067113590792198824411146) (lf 112163608395816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 126458467762240) (lf 14966972615) (lf 14966972615)) (node (lf 3178785) (lf 999917874464931860) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235091) (lf 1026904284635496472) (lf 117108257235091) (lf 117108257235091)) (node (lf 91880723694654925561987088) (lf 119858310676524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 193520355377184) (lf 1053967671760863332) (lf 193520355377184) (lf 193520355377184)) (node (lf 3424599) (lf 7305703371390492999706) (lf 3424599) (lf 3424599))) (node (node (lf 1270046982769172490) (lf 94568469495852) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 855786745484361882) (lf 1035937872303685684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500738601) (lf 6494001586253917896712) (lf 66527500738601) (lf 66527500738601)) (node (lf 119856969113624) (lf 828759099465662500) (lf 119856969113624) (lf 119856969113624)))) (node (node (node (lf 1122439) (lf 1053942377691824182) (lf 999917876343980080) (lf 1122439)) (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906121) (lf 981894682412384314) (lf 128107668906121) (lf 128107668906121)) (node (lf 210014103650366) (lf 855785093665898508) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695879) (lf 14630838392) (lf 8781695123058330501190) (lf 1695879)) (node (lf 1417261) (lf 126458065109032) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 116561655300168) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 828752501456273430) (lf 3309867) (lf 3309867))) (node (node (lf 84022336846697872777953286) (lf 8412553050711841521688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 119860995915820) (lf 12550824099) (lf 12550824099)) (node (lf 55531981545509) (lf 5903624711100845686792) (lf 55531981545509) (lf 55531981545509)) (node (lf 3441003) (lf 6125057710773940551712) (lf 3441003) (lf 3441003))) (node (node (lf 8043618172539877081226) (lf 14631010356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192430) (lf 125358956118068) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407411765419) (lf 7010555456314998652936) (lf 131407411765419) (lf 131407411765419)) (node (lf 14228357259) (lf 972891879727824932) (lf 14228357259) (lf 14228357259))))) (node (node (node (node (lf 286731) (lf 14630060043) (lf 1071957877524906022) (lf 286731)) (node (lf 6375858207) (lf 1026922980091658298) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064261315) (lf 116560446881846) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1958121) (lf 8191210127429340741640) (lf 1958121) (lf 1958121))) (node (node (lf 1138699) (lf 13691347008) (lf 999907981276201030) (lf 1138699)) (node (lf 56628540137507) (lf 837769590141796392) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634004080183119200394) (lf 1026940574290968634) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195149) (lf 8191075026037589147668) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 85772108496920) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 119858310578220) (lf 3288719403) (lf 3288719403)) (node (lf 14564360344) (lf 126458468597862) (lf 14564360344) (lf 14564360344)) (node (lf 3440955) (lf 936831191234412566) (lf 3440955) (lf 3440955))) (node (node (lf 84122774184073) (lf 112160387563544) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 119858981683252) (lf 100617327796375) (lf 100617327796375)) (node (lf 108203214755541699262988326) (lf 6272586614173472079880) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3416479) (lf 936849888300892192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 1026915279751708679) (lf 972874287944171562) (lf 1597579)) (node (lf 4362346513) (lf 109961632743496) (lf 4362346513) (lf 4362346513)) (node (lf 127007083520195) (lf 1026932877441138742) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 119860190339144) (lf 7674737351848366751806) (lf 95118293082253)) (node (lf 57727112241189) (lf 1035930175722176552) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 126457528238144) (lf 6375989323) (lf 6375989323)) (node (lf 3211543) (lf 1044936278552674324) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 6862963498122637312024) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 918836590108164140) (lf 16040452267) (lf 16040452267)) (node (lf 778271) (lf 125358553628772) (lf 778271) (lf 778271)) (node (lf 3260743) (lf 7305631313796454940698) (lf 3260743) (lf 3260743))) (node (node (lf 119307817394313) (lf 10469507112) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 14227603508) (lf 34638576050203) (lf 34638576050203)) (node (lf 8781695141208057757862) (lf 972865489569316872) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 83572212170776) (lf 999917875270238240) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 9463472261) (lf 126450682724363) (lf 999900284157935664) (lf 9463472261)) (node (lf 11476967587) (lf 128653330301014) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 900822184887844922) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 8781343810401557757964) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 14228185208) (lf 122060286967876) (lf 647215)) (node (lf 102815948431523) (lf 1026930672914726952) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416017) (lf 1053967664244621376) (lf 5436416017) (lf 5436416017)) (node (lf 3227941) (lf 6125012669280108625942) (lf 3227941) (lf 3227941))) (node (node (lf 117108257235077) (lf 819738699360550936) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 94566053576748) (lf 11879702701) (lf 11879702701)) (node (lf 6778806339) (lf 1035953266674679908) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 101165405077530) (lf 3490145) (lf 3490145))) (node (node (lf 120407194837147) (lf 119858311430188) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 14631403572) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257893) (lf 7305658325498614562824) (lf 15638257893) (lf 15638257893)) (node (lf 83572212826136) (lf 8191147092427720228900) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 1122313) (lf 112162669387834) (lf 891817192172601406) (lf 1122313)) (node (lf 55528894341157) (lf 112161729118248) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769480) (lf 900822188109135930) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3219847) (lf 1044936278015803404) (lf 3219847) (lf 3219847))) (node (node (lf 7600842271574581133446) (lf 125352379449355) (lf 1071975472529522768) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 125351037157416) (lf 26941055082509) (lf 26941055082509)) (node (lf 981901281160872082) (lf 1026940575230492744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325))) (node (node (lf 87421443301523) (lf 112160387104792) (lf 87421443301523) (lf 87421443301523)) (node (lf 169328347856916) (lf 119858310856748) (lf 169328347856916) (lf 169328347856916)) (node (lf 128108474425509) (lf 666607516205088776) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342703) (lf 8560027928508030550048) (lf 3342703) (lf 3342703))) (node (node (lf 88521223348365) (lf 10469965876) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 1035953265466703924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130857655943338) (lf 7674638242969750470664) (lf 130857655943338) (lf 130857655943338)) (node (lf 126454307283046) (lf 1071975469576732708) (lf 126454307283046) (lf 126454307283046))))) (node (node (node (node (lf 548899) (lf 9060679720) (lf 118758396428326) (lf 548899)) (node (lf 14966595743) (lf 10469687360) (lf 14966595743) (lf 14966595743)) (node (lf 11953940559313576148996) (lf 1035927976698970166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958065) (lf 936823494653018120) (lf 1958065) (lf 1958065))) (node (node (lf 614411) (lf 14630838336) (lf 999910180299456586) (lf 614411)) (node (lf 88859811120685952352403462) (lf 116560446799912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8634103149472806371386) (lf 114912724082829) (lf 114912724082829)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 14027071633) (lf 837753097467265048) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 94566053478444) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 126457528385638) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 7674737329858134196246) (lf 3375425) (lf 3375425))) (node (node (lf 101715631349911) (lf 1026904284635775000) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 102258876825652) (lf 135801968320663) (lf 135801968320663)) (node (lf 131407277777063) (lf 972862191034384392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441023) (lf 1071957877122252832) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 102258474123275) (lf 1044936280029069354) (lf 7158066364012550996100)) (node (lf 725166411895472272) (lf 125358017052772) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486430125394151096454) (lf 1026937275487649846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859763) (lf 999917873659625480) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 109960223457352) (lf 972891881472655422) (lf 112710479093893)) (node (lf 26940786647049) (lf 13690732584) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 125358553464896) (lf 7449862223) (lf 7449862223)) (node (lf 3326231) (lf 1044916484390289428) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 774702706844860440) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8412553061706957799468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967062686) (lf 126458467762262) (lf 14967062686) (lf 14967062686)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211))) (node (node (lf 7969714099905612644488) (lf 14631010344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414162721943142426) (lf 126450682822708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841)) (node (lf 837753102634795032) (lf 828753601907441700) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 11074117765) (lf 100064618348598) (lf 118759067516976) (lf 11074117765)) (node (lf 12013854883) (lf 128657491460202) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 119859250200634) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716307161192) (lf 972867688861040652) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302673) (lf 126450683002891) (lf 972891882009526342) (lf 1302673)) (node (lf 129204361715875) (lf 14228750376) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027432137) (lf 116561924390984) (lf 14027432137) (lf 14027432137)) (node (lf 3260711) (lf 8781343815899115896854) (lf 3260711) (lf 3260711))) (node (node (lf 954846693886673028) (lf 8486322012608304431128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421747) (lf 8486403088396713525292) (lf 3691421747) (lf 3691421747)) (node (lf 15369789635) (lf 630578719186059272) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 1044936278955327514) (lf 3391845) (lf 3391845))) (node (node (lf 102815008776339) (lf 94568469954604) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592303) (lf 125358553464884) (lf 4362592303) (lf 4362592303)) (node (lf 128108541542600) (lf 8191102041038283653128) (lf 128108541542600) (lf 128108541542600)) (node (lf 10470088756) (lf 936849888569327652) (lf 10470088756) (lf 10470088756)))) (node (node (node (lf 79791760533807327459983364) (lf 102260353220615) (lf 999903583229689918) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 94566053412904) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1026932877709574202) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3350935) (lf 118756651597836) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 128650914381835) (lf 1071984269159415912) (lf 3288473613)) (node (lf 1351104630041640972) (lf 126458467762216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708308) (lf 8486529204579442917448) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309873) (lf 8560081966206000955414) (lf 3309873) (lf 3309873))) (node (node (lf 6715326495144419672198) (lf 1035911484024553496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1035947772606201900) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369781412) (lf 8191020976244990836744) (lf 15369781412) (lf 15369781412)) (node (lf 3424627) (lf 7305658338692754096160) (lf 3424627) (lf 3424627))) (node (node (lf 86321998758028) (lf 112162401124406) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441187619047604256) (lf 128650914381876) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449960551) (lf 101164197117960) (lf 7449960551) (lf 7449960551)) (node (lf 10470088824) (lf 7305703377987562766374) (lf 10470088824) (lf 10470088824))))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 8560181054193896308774) (lf 1204357)) (node (lf 12819095703) (lf 10469965888) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 900819986804178998) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638077617) (lf 1071931485487398920) (lf 15638077617) (lf 15638077617))) (node (node (lf 1663115) (lf 128651921014848) (lf 122060287705182) (lf 1663115)) (node (lf 127005875364007) (lf 1053942375476805672) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758972044) (lf 109956934729792) (lf 13758972044) (lf 13758972044)) (node (lf 3260687) (lf 8781397857995132813332) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 116558433419288) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 954863188103839788) (lf 7449468967) (lf 7449468967)) (node (lf 122060489244874) (lf 128657088397398) (lf 122060489244874) (lf 122060489244874)) (node (lf 3547567) (lf 972891878788300822) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007063) (lf 1035947771264024600) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 102260353220660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407143526567) (lf 6272613635771236352008) (lf 131407143526567) (lf 131407143526567)) (node (lf 10470088715) (lf 118757993775136) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 2483101701) (lf 9328656436) (lf 999917875941326890) (lf 2483101701)) (node (lf 88521156264080) (lf 14228357206) (lf 88521156264080) (lf 88521156264080)) (node (lf 1646665) (lf 1026920777310191670) (lf 1646665) (lf 1646665)) (node (lf 991351) (lf 8781650052977196253192) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 125358016593931) (lf 1071975471321563198) (lf 7526974222789667537028)) (node (lf 10920940892388331929636) (lf 125351036977192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040730831) (lf 125351037157440) (lf 16040730831) (lf 16040730831)) (node (lf 3195163) (lf 8191246162823429537812) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 112160387006488) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 900814488306450476) (lf 35737416605737) (lf 35737416605737)) (node (lf 778321) (lf 125352379449430) (lf 778321) (lf 778321)) (node (lf 3211601) (lf 6494019610548032061466) (lf 3211601) (lf 3211601))) (node (node (lf 7969822190145161560200) (lf 10469965864) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155454634) (lf 116561654906932) (lf 104466155454634) (lf 104466155454634)) (node (lf 66527500755017) (lf 7674584199774221926408) (lf 66527500755017) (lf 66527500755017)) (node (lf 116558434197528) (lf 8191102056431446442020) (lf 116558434197528) (lf 116558434197528)))) (node (node (node (lf 73735) (lf 100064618528822) (lf 8191246178216592326704) (lf 73735)) (node (lf 8338730055520019054755) (lf 125354795532388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 102262634971194) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449862207) (lf 8560036924712169029644) (lf 7449862207) (lf 7449862207))) (node (node (lf 1433739) (lf 126458467762187) (lf 1044953874094161990) (lf 1433739)) (node (lf 8633859947400709554314) (lf 128656551526440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 941365585509941392) (lf 112163608789064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3522857) (lf 7674566193072293806102) (lf 3522857) (lf 3522857))) (node (node (lf 30238247673875) (lf 918836588765986840) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840787) (lf 1026932876770050092) (lf 3959840787) (lf 3959840787)) (node (lf 15504007331) (lf 972854494452875272) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 8781587012478017601562) (lf 3424615) (lf 3424615))) (node (node (lf 6862900449933387776138) (lf 109961632350260) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 14630436916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098538) (lf 7305676339897124077576) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 10469507083) (lf 1071957877390688292) (lf 10469507083) (lf 10469507083)))) (node (node (node (lf 110510650499205) (lf 1035930177937129530) (lf 114361557975108) (lf 110510650499205)) (node (lf 125355399856260) (lf 109955995041832) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 116560715497530) (lf 120410282221763) (lf 120410282221763)) (node (lf 3383707) (lf 999917873928060940) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 819740904289386520) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 125352379449384) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 125358554316900) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424565) (lf 936849887629803542) (lf 3424565) (lf 3424565))) (node (node (lf 819742003734659206) (lf 8412616101106624823320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1026915281094344748) (lf 101717107957927) (lf 101717107957927)) (node (lf 61029942616103) (lf 828744803935240200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408249) (lf 828759099197227040) (lf 3408249) (lf 3408249))) (node (node (lf 2214846487) (lf 1035927980323160118) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 954865387798216758) (lf 5033730115) (lf 5033730115)) (node (lf 13503516619794991923246) (lf 999900281473581064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 102263909990440) (lf 855785095410728998) (lf 102263909990440) (lf 102263909990440)))))) (node (node (node (node (node (lf 286725) (lf 14227406859) (lf 118759605190694) (lf 286725)) (node (lf 6375596059) (lf 112162669559866) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 837769594302578742) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 7453340364479616499720) (lf 16040911023) (lf 16040911023))) (node (node (lf 900799099506311300) (lf 102262634921995) (lf 909835988728627270) (lf 900799099506311300)) (node (lf 30239724216359) (lf 126450682724392) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 119859250380858) (lf 129207314800843) (lf 129207314800843)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 119857237655576) (lf 10805715085) (lf 10805715085)) (node (lf 95119165653132) (lf 94562295382060) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307448473) (lf 128656551526486) (lf 119311307448473) (lf 119311307448473)) (node (lf 3522871) (lf 972881983183503382) (lf 3522871) (lf 3522871))) (node (node (lf 18143619751945) (lf 1026932875427872792) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 112162400288820) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427854647335) (lf 8191029983444245594120) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539321) (lf 101165807730720) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 119858310512647) (lf 1071975469710950438) (lf 1597575)) (node (lf 4362346527) (lf 1026930676673052744) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 116561924243510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 8560181037701221892104) (lf 811059) (lf 811059))) (node (node (lf 1206988890464952330) (lf 116561655423048) (lf 1071984267011932264) (lf 1206988890464952330)) (node (lf 8486322024707295297670) (lf 102260353220648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 13690912832) (lf 6376005711) (lf 6376005711)) (node (lf 3227925) (lf 936849887495585812) (lf 3227925) (lf 3227925))) (node (node (lf 3422773267) (lf 83570937102360) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 8633895976193365557292) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 14631469176) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 6125039693076896153626) (lf 3162439) (lf 3162439))) (node (node (lf 119307280490633) (lf 10469408808) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416630936) (lf 102262634922036) (lf 12416630936) (lf 12416630936)) (node (lf 135805189808295) (lf 7305631303900850290696) (lf 135805189808295) (lf 135805189808295)) (node (lf 126452897726475) (lf 8560181050895361425440) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483200005) (lf 14630838324) (lf 101166881472560) (lf 2483200005)) (node (lf 3422871587) (lf 14228357240) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 8486529194683838267446) (lf 44535120453641) (lf 44535120453641)) (node (lf 974935) (lf 828747003226963980) (lf 974935) (lf 974935))) (node (node (lf 253963) (lf 14631469195) (lf 118761215098948) (lf 253963)) (node (lf 90068884478223274941366282) (lf 116561654906920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 128657491050560) (lf 16040714439) (lf 16040714439)) (node (lf 3211553) (lf 1044953870738718740) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670547) (lf 1035911484024455192) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 1026915279751872556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1859683) (lf 125358956281956) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 7453277323980437848090) (lf 3490135) (lf 3490135))) (node (node (lf 10404224882845061103626) (lf 900814493943660588) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 109959216431156) (lf 1564735) (lf 1564735)) (node (lf 57731139051561) (lf 828753600028393480) (lf 57731139051561) (lf 57731139051561)) (node (lf 1035911486239457304) (lf 7305703376888051138596) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1237127) (lf 100063611633675) (lf 1044953872617766960) (lf 1237127)) (node (lf 29139809902597) (lf 837764092583575592) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044953874766045382) (lf 8412616119798322495546) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 3162371) (lf 891813890684928012) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 14630715403) (lf 999917878088810570) (lf 1433759)) (node (lf 26941055131685) (lf 128657088397352) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 119860189904968) (lf 14295916691) (lf 14295916691)) (node (lf 3326251) (lf 972867689532129302) (lf 3326251) (lf 3326251))) (node (node (lf 84023517438318590189256710) (lf 8486340027006813945880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1026937274816561196) (lf 12550824083) (lf 12550824083)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457387) (lf 828752502127362080) (lf 3457387) (lf 3457387))) (node (node (lf 88521223397525) (lf 125354795368500) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844192414) (lf 126458467762228) (lf 105015844192414) (lf 105015844192414)) (node (lf 129207851638955) (lf 792708305771692040) (lf 129207851638955) (lf 129207851638955)) (node (lf 10470088790) (lf 8560226089090658467876) (lf 10470088790) (lf 10470088790))))) (node (node (node (node (lf 548875) (lf 125353386082344) (lf 972881984257245222) (lf 548875)) (node (lf 10805829787) (lf 1053944577855930426) (lf 10805829787) (lf 10805829787)) (node (lf 55530236715075) (lf 100061330014262) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927441) (lf 8560145008904202862600) (lf 16040927441) (lf 16040927441))) (node (node (lf 106507) (lf 14228185152) (lf 1044943977549987910) (lf 106507)) (node (lf 88858040197222780681601030) (lf 100059853537320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456714) (lf 1053962172055240762) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3244301) (lf 828752501322055700) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 774702701744554008) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1026915279751774252) (lf 3288719399) (lf 3288719399)) (node (lf 119311240331416) (lf 128657491853418) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522875) (lf 118757322686486) (lf 3522875) (lf 3522875))) (node (node (lf 101715094462613) (lf 116558433796120) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 1026920777309929524) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108608643271) (lf 7305604282303086018568) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359103) (lf 118759605141536) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 94566053412875) (lf 855785095679164458) (lf 1335443)) (node (lf 10625612834976808763408) (lf 14228750492) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 127007486189767) (lf 1035940076695896118) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023635) (lf 972891877848776712) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 1026930675263766600) (lf 972886383914434622) (lf 112710479126669)) (node (lf 26940786663433) (lf 1053944574500093992) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 128656551526464) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 891794094777991188) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 774702703086764056) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 954865387127128108) (lf 12819226791) (lf 12819226791)) (node (lf 6376054863) (lf 126458065256550) (lf 6376054863) (lf 6376054863)) (node (lf 3293511) (lf 7453205266386399789082) (lf 3293511) (lf 3293511))) (node (node (lf 119309428072601) (lf 109961632350248) (lf 119309428072601) (lf 119309428072601)) (node (lf 1414164371814629418) (lf 5771886644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076843046387410583718) (lf 8191075019440519381000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 774702708119928856) (lf 1044953871544025120) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 10000343173) (lf 9060679732) (lf 1044936280431722544) (lf 10000343173)) (node (lf 12013838499) (lf 10469965910) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 112162668806202) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 828750301761896460) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 14228217976) (lf 127557845188676) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 1035937872303685672) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513254010252492816) (lf 125352379449408) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162407) (lf 6272586621870053474326) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 918834389742698520) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 918844286689673260) (lf 11879686289) (lf 11879686289)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 936849887898239002) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 1026915283510263852) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 13691191348) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659657) (lf 7453232278088559411208) (lf 128108608659657) (lf 128108608659657)) (node (lf 10470088744) (lf 8560081973902582349860) (lf 10470088744) (lf 10470088744)))) (node (node (node (lf 40134925950981) (lf 112162668757003) (lf 909831590682116158) (lf 40134925950981)) (node (lf 55528894275589) (lf 119858310512680) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874766045320) (lf 116561924276282) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 3227907) (lf 972881982512414732) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 126452897874022) (lf 8560289163674697580624) (lf 1187857)) (node (lf 11068262641749675245580) (lf 126450683002920) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307530389) (lf 1035947774485250120) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178801) (lf 7010528442413815775254) (lf 3178801) (lf 3178801))) (node (node (lf 100615582834835) (lf 83568655597592) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 1026915279752052780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15571132642) (lf 7305577260705321746440) (lf 15571132642) (lf 15571132642)) (node (lf 3482023) (lf 6494001599448057430048) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 837769596718497846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 125352379449396) (lf 35738356162593) (lf 35738356162593)) (node (lf 129207784521898) (lf 972874285662470152) (lf 129207784521898) (lf 129207784521898)) (node (lf 126454307012619) (lf 8560289139485441769508) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053391371) (lf 1044926379994939430) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 14631010368) (lf 10671579287) (lf 10671579287)) (node (lf 1459221259681832964) (lf 1053942375476887606) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16040730801) (lf 118756383162376) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155211) (lf 14630256651) (lf 118761215950928) (lf 1155211)) (node (lf 100617059360931) (lf 119858981683240) (lf 100617059360931) (lf 100617059360931)) (node (lf 13960323274) (lf 1026922977675739194) (lf 13960323274) (lf 13960323274)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 83567179005976) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 128656551641194) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 972886381230080022) (lf 3408193) (lf 3408193))) (node (node (lf 119307817394327) (lf 1035911484024733720) (lf 119307817394327) (lf 119307817394327)) (node (lf 7010591510958326464662) (lf 900822184887795764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135805324288199) (lf 8781343808202534502408) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473791) (lf 972881983854592032) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 102263909990452) (lf 1071957877793341482) (lf 1089541)) (node (lf 88521290514584) (lf 126457528680550) (lf 88521290514584) (lf 88521290514584)) (node (lf 1035937878814244998) (lf 1053958873251921974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1728691) (lf 1044953869933412360) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 14228750347) (lf 8560226103384309628990) (lf 112711552835717)) (node (lf 57727649128485) (lf 14227603496) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 128657088397376) (lf 14027448523) (lf 14027448523)) (node (lf 3424537) (lf 7453376399873705295892) (lf 3424537) (lf 3424537))) (node (node (lf 12013756563) (lf 819738698689445912) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8486340038001930223660) (lf 1450033) (lf 1450033)) (node (lf 122610177917086) (lf 128657491050582) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244363) (lf 747682205102555162) (lf 3244363) (lf 3244363))) (node (node (lf 7969822190145161576596) (lf 125354795368488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 128649974513716) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755045) (lf 828752500516749320) (lf 66527500755045) (lf 66527500755045)) (node (lf 837753102903230488) (lf 7305658340891777351716) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 11074183301) (lf 100064886784054) (lf 1044931877553078320) (lf 11074183301)) (node (lf 15235080355) (lf 14631010424) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1026922976333267002) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307161192) (lf 6494001588452941152268) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433745) (lf 9060679766) (lf 8191291226307494019142) (lf 1433745)) (node (lf 129205167055019) (lf 14631403560) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724066449) (lf 1026932878649098312) (lf 114912724066449) (lf 114912724066449)) (node (lf 3309863) (lf 828750302432985110) (lf 3309863) (lf 3309863))) (node (node (lf 954848892909928580) (lf 8633895965198249279512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 900814491527741484) (lf 3959857203) (lf 3959857203)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 1071957876719599642) (lf 3424613) (lf 3424613))) (node (node (lf 120407194820755) (lf 100066027552820) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592287) (lf 126458065109044) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227)) (node (lf 10469408779) (lf 118759605174308) (lf 10469408779) (lf 10469408779)))) (node (node (node (lf 79791760605864921497911300) (lf 102263641784378) (lf 1044939579503476798) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 100059182432296) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 1035940076964331578) (lf 113813212455107) (lf 113813212455107)) (node (lf 3449251) (lf 8191246158425383026700) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 85772107841560) (lf 8781695136252470034526) (lf 5435957261)) (node (lf 1351106279510409228) (lf 14630715432) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295908500) (lf 1026930674257133640) (lf 14295908500) (lf 14295908500)) (node (lf 3326257) (lf 855785094336987158) (lf 3326257) (lf 3326257))) (node (node (lf 711652314142883974) (lf 83570937298968) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512784544503578662) (lf 1053962171115716652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15571132580) (lf 8559955857719852957704) (lf 15571132580) (lf 15571132580)) (node (lf 3473779) (lf 8191102054232423186464) (lf 3473779) (lf 3473779))) (node (node (lf 87971467526284) (lf 116560447635510) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926222913568) (lf 837769590544482358) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833839) (lf 891813890416492552) (lf 61030076833839) (lf 61030076833839)) (node (lf 10469965835) (lf 7674638259462424887334) (lf 10469965835) (lf 10469965835))))) (node (node (node (node (lf 1335429) (lf 94562295316491) (lf 972891879862042662) (lf 1335429)) (node (lf 14966579351) (lf 112163609083976) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 981894682143948854) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712305) (lf 7453376393276635529224) (lf 1712305) (lf 1712305))) (node (node (lf 1155085) (lf 128649974513675) (lf 127557845844072) (lf 1155085)) (node (lf 819750800901554310) (lf 100063611633704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13960323212) (lf 119860189790272) (lf 13960323212) (lf 13960323212)) (node (lf 3293455) (lf 7305703368091958116372) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 119856968302616) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 819749695953223724) (lf 7449600047) (lf 7449600047)) (node (lf 122060489244826) (lf 14228062294) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178821) (lf 999917874599149590) (lf 3178821) (lf 3178821))) (node (node (lf 88520954912905) (lf 119856968957976) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 119859250151476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 127008828350631) (lf 6493974564656153624584) (lf 127008828350631) (lf 127008828350631)) (node (lf 9060024331) (lf 1044923081460056096) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630585349) (lf 109960223064116) (lf 1044953872215113770) (lf 4630585349)) (node (lf 1335331) (lf 14631469212) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 100063611895862) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 8781695088973470040072) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 128656551526411) (lf 909835981346619460) (lf 7527046280383705464964)) (node (lf 10920940892388331913224) (lf 126450682822696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893198023) (lf 128649974693952) (lf 13893198023) (lf 13893198023)) (node (lf 3244315) (lf 8560181044298291658772) (lf 3244315) (lf 3244315))) (node (node (lf 1243006692703223812) (lf 116558433517592) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 26941055115281) (lf 112161729282092) (lf 26941055115281) (lf 26941055115281)) (node (lf 778273) (lf 126451891093590) (lf 778273) (lf 778273)) (node (lf 3244369) (lf 828755800259641370) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 94568469397548) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 109956934729780) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500754985) (lf 972867688592605192) (lf 66527500754985) (lf 66527500754985)) (node (lf 83571944112152) (lf 8560036937906308562980) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 188423) (lf 100061329932299) (lf 8560181059691454447664) (lf 188423)) (node (lf 1351717) (lf 1053968767111741542) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 918844287629197370) (lf 128107668971721) (lf 128107668971721)) (node (lf 210014640652382) (lf 972870987395973132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695883) (lf 128657491288170) (lf 1071975471858434118) (lf 1695883)) (node (lf 8633913991695816810634) (lf 13691191336) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 119860996145224) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 8191075027137100775446) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 954865385784950808) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 1035940076024807468) (lf 12550856883) (lf 12550856883)) (node (lf 15772442819) (lf 8559919828922833928200) (lf 15772442819) (lf 15772442819)) (node (lf 3457383) (lf 999917874867585050) (lf 3457383) (lf 3457383))) (node (node (lf 8043492070650799079562) (lf 13691486260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 125351037157428) (lf 105015911309487) (lf 105015911309487)) (node (lf 1630361895557480490) (lf 7453250292487068925960) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 109961632866376) (lf 972881984123027492) (lf 109961632866376) (lf 109961632866376)))) (node (node (node (lf 110511187370117) (lf 1035930175722176523) (lf 14497022020) (lf 110511187370117)) (node (lf 1026915284114751620) (lf 13690634280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 119860996030522) (lf 129206375243971) (lf 129206375243971)) (node (lf 3178761) (lf 1044953870201847820) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 837755302798901272) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 126451891093544) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 126458065944678) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473717) (lf 118759605059606) (lf 3473717) (lf 3473717))) (node (node (lf 1253401) (lf 900803496411463704) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1035922480349102124) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731273252903) (lf 675614715459846152) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424633) (lf 792721499911225376) (lf 3424633) (lf 3424633))) (node (node (lf 4228128799) (lf 1053942378832674870) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 981886985562439734) (lf 5033746499) (lf 5033746499)) (node (lf 16040943847) (lf 1044936277747367944) (lf 16040943847) (lf 16040943847)) (node (lf 4295294987) (lf 101166210383910) (lf 4295294987) (lf 4295294987)))))))
set_option maxRecDepth 524288 in
private def p34242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a488b5235842203b2919c24b04f948c60b7813aa237026c88d522f865a182a916c06500a2021a34ec4c50b65033e34e80cea253014489441c180c20702501c117097203b2052d1b5014927be4f783d31405020e0c9806702ee0074041522b81da00a40bb46a98ed21aa2914c3ef045d1cee393867e8d2f033c39d8696a44f451c2d9434b80ba0d2a149c293019d1cd63c58734a44b026c19080ec891f0274247522380ba033c34b87890cfe01dc003913ca4430d3c07651bb819e46ec0b3521d82124872249c09d0925487e63c85f518ed4876034832301d900461ba8010a43700e405251918d061b821a5c2af06964642350c6a1019d486602e818502cd485e2e6827ca3fb1a0c39f51c58d2e033a89ec28105210d2e89e834a8ee71e343b9862aa3370f3c54646f380ba0aac01e80728daf1a0c37946d3830a03e4157830f00211a1e02e803f089e01d2008c05d0d0e1d2436b828f0022001c8cd468780ba1a1c35991c485271b4c14941c18242080c04983ad06ea07048fe92158d5e1afa8cec017019e46743355213825248420bcc06702f14846033821f02ed1c8e3bc8722a41f093418247318e261cc28dad1b5019d483602a82fd2417093413b46998d32033a8cfc3ad019e467c0e05209a3d60fda903c10906a148168ea822ea3af015c8eb520383420ea2900c05d01e2028403a91ff8d061a3a8fec12102c90b161d682c4a2db01a48b651fb864a0fa28fcc093058947de36d8782a3eb0cf41fb51f3879e0fc28f8c7930e171e3438546e38ed21b8a8f7c7410e261a52372c6e50e921a4a8f6c10905fe0d428dcc09702120bfc8dc51eb8efe1c628f4c323053d1b6e3b786daa387035407091c2a313019c0948178a2db0c8c8c446578c7a195a384d16d0e111dfe3c0877e8d3f1a7c06751e783020db28f2c35706d9478e1f8867d8cfa1c228f0c6470a52198a8efc35706d50fb610c83eca3bb16dc88b51db86b60f6c1d851af820e46ba3c7c7910f1e45fa041c10d0326020a8ecc4bd01d91b3e08286cea3af092c13b518d81aa036c8c651d386ae474a36fc2c7019e467436f514980a245228eac6c90d071de434151c980c20abc8e451d386d645941d851d18f221c228e7c115047547361b586f1a2fa195a346c6f10d19472e36f86f18de20d1a89cc04f2271472601d8072a38f1e2c34646ef8dde0d1a8dcc05501751b4e8dc86d2a36b1a5c3c4868a8d9f025c02680ba8ceb013402781f48ce71cc406786750d4119a636786d70cd219cc33f872f23691a6e34d80cea36b46d403b472b8ef21caa8e2c073000a05921a2c0a1068a1a34378c78b0de1470e0278082a38302748dfc4b701d946f68dd80cea36f46dc06746af8ef21aba8ddc6af23731de434d51b78d3a165c0b246f58ce61bd28dac009084d46ce02a8276a36317d458851af812e07b48c646ab8f121aaa8d6c42d0ba216a2336c05f0cd946ae0bf8082a31f01cc067918f0cfd46a6197806906fe0a7a8d3c7690d81465e8cb86cea34b080c0b251a38f121b3a8d0c06501051af63c586bc8e4f1e24393519f8d7a46763c5869883c302640f046d581aa0d42336c121019e1a6433686bd03851ac635887690da9466e0b2807323331aac8cbc7890cfd1a963c586a4a263027489851958ce61b5a8c9c7930ec71e343b142818dae033c339869e84f309e400f8280a323091414746ef819e1bbc8c7c7890d2d463602980baa31701a4197918984960a7a044c0650111443e88586548e0f0084019827683cb02640f243e78c7a443a1f2c3e701ce0f9233dc67b0e0d45968b28708a30f095412b8638a30b02bc24f51838c7e16f432a5181827a06d28bfc63d0cc545868b08708a2fb1df437dc78d0df519de3bf86770e320fc28bdc33707e11cee334873b099d45e632584230a0145de11083e901d614e28bac251006919f633e8714a2e7015413d51718c92198a8b7c22b07e545b633e871507e545ae38a87038f221c0a8b4c14b03e11bf637e83f30cee1c628b3c78f22cb1e4437c51638846437a3bac16306f11ae63ba862a8cf319e435c51618f221dea8afc11306a11c1633b870506f11d0e3c88742a2bb0efc1e0836505b9456e3c086fca2b30cac16d515786520b728aac481092d454e3bf87810e95454632483d306ed453e127824d078545361df83c30136093419582dca29701940878082a293019423280888a6b100c29a5147813a12fc2018492a28b04a40a851439c5e1114711514182a200bc13e4001800e00041878291227f0d1c89ec6cf0f121bba89dc0d901d208d2219c06b086544e6032810d033e021289bc72d0b2f1da4358458f8b1e165c31c513581be039401a4251849e094431c513380d612fc21951318982124a897c4c901d944b609784eca25708542995129821a01940d58082a24f068c289423d81a6038411c4237847a035411b512580ca118c043512381ce08e2890c065021e021a29ac09d097e122a298c53501d214c288fc4bb0a6d447625c84570865446e19682dea233094c16d51178cae15ac88ac77d0eab1e343aa51138c6e18bc10b821907354446097813903e1443e32b910d8cc2442e3bd91098f221e3a883c6410cb1441609c81de8cb7172432d51038c861962880c4e509ce00d287fc6590c4a0daa87ec35b07920eba87dc25306520a9a87cc2890579) (ReplayFast.packedGroup 6 0xa8400f8086a63f085c098817ca60b12fc98251bd83fa46f40b4531d8772456298dc5dd078e4c6616083bca4f30fa41db9278a62f042405f5315a2b61c62989c35f07794c461ed91032216198a987c0b903ed4c362a4856a8ea71d6c3a9530b8b8a19520acc12b03b9054e0ac801d02a54c261e391e0a60f0cac1f548f189c613c23f7c7ef11e14c162018434a6071d3c3b25301821602fa97fc4e309e523763be92ec91970f3c1d947ef8fde237446552fd8aa64bee2e9856ea5eb02e40e981f491bb2374972c4e309ed4b3e1aa83d306f12356319856e90ff074c426c4810a451fbe46587ef11ba138c09e863d109a4b3c43f81d30a3e149c46a91070efa1dec37d910925ca4bd433152cfa59e1c36386915b23c94be616883c2a5ef154c2f452cf8122024c96752e586a64b9297ac3c7077d4bce240851ca5e3074c28f5153a2a61962977c7850cb14bb631e8658a5d70cac1f452e98efa1962973c1d100694b961b6884ca5c7053c27b52e18aae155401a52df89c61472910c34d24414b768f583f2a5b71dfc88152d9829613ca96bc3c707e54b5616885eaa5a706a40f852d185a20ef2967c84d259b0d5c1da52cb849a0b72964c09501264b0a963c77f0ec94b163bf8658a587152c2ef43ed86560ee41f652c180c21cbc3959195257f1a6c0068290a57b02542578732a577025c08380ec8c57162c3af862aa573015c13e52b7a38e1ca295ac42725671cec03b52b18082017c07980a10ede1aac34552af807e03ec15d844f00ed1c462ac85e887bb0c441f7869f0e220f72956c0f5008a0292955c03f0886109c39d8074a553110c82a52a7809a02f2952c2170262077228bc51722094a8e1928350a54318e412880350aaa09fa94fc3ef03fe481294ec20906ea059294dc12b041e079c0ee51c5862a09148e2529980a21194043529783da08da94ac46101154a4e10e8176a48315849205291897614e2947c031025a04bc21d928d8b36168431c528ba49607ba203c407080a18e28cfc093062e467a8cbd19705214a26192915ea50f09043799197051d4a1622d8084a507019c10e80eca50300e4226807524ff47fc051527d803a468293dc5530add49e693983e8a4ef0c9c1a8523580ce48d293ac35101d61372939c3eb24e30d7c1e1512f844244ba937c3fb084949b630080eca49308740339248a4d70e4c1c58638a4d3131421d512f866644ba933c4c5087149962a985eea4c71a9c34746a58d4a04fa930c6bb0385497e01c80f1238949761ab83aea24b0444892525b806609f292cc4b90865495e1b586fb0e2e0fc292ac59308751ac63588294a4a7165c00b525189721372927c67f239149361b983a2a27f44fc148416b89fe05aa91cc25104fd486e3418076a43301448d0520187f6109a8e5c21d02f5471605086e5058d46468c88076a283081c399513d80e646648d24a038952133a3c8c33307d51e3618682e70486472c163419f821a067c3c5c04f23410d1618782a901ea010c17683448f13045426e4781825205da346c68d01410e7e21e8510872f0e5c318839e8cdb081c3364345811e0d12052c08f01491de6030913c85270184149434b861e0d2a334c0630cd10b1604982c48eef023c900477180ae45023b7c1fd24711db60358a028ed707f490c46d383fa1b4a3b4c08f24351d7602b827680ef017403b407380ba01ca03cc05d00f101d602e8074851f018414742c781260b1a0e1c0910385071e04881c6884f018c21340a1811e0282212c063084910ae031842a8853018c21441c58122071214ac06105290a46030829082d7017c0b5416780be059a0b4c05f02d1059602f816488e7025423940a3811e028a053c08f014d11d604a84748d731e0435c47578f021d723a2c7810e891ade3c086b68e9f1e043ab46e98f1a1ba2337c7790cdd1b363bc86cc8d4f1de435347338f124712333c7890ccd1c763c487328e371c7438d470f8e3a1c3a380c71d0e011b7638e86dc8e9b1d3c3a647478e9e1d1a3b3c76f0ecd1d7e3b7875e8eb31dbc3ac46718f2219c23adc7910eb51c4e389876c8ec31c4c3b047418e261d02392c7130e491d263a4876a8d971da4365466b8f1619aa390c78b0e4118ae3bb862a8ce31dc431540178ce2005a337c66f002d19ae33580168ccf199c00b520581f2017490251a58242017c8d2524b820a01348d051e980d247a28abc09b22ad456604d9158a23b01ac88e448b813a122a05fc097017d0a7e034829e891b02742464491813a1242153c069054d0a8e03482a2854301a415042a580d20a92171c09b05c50b6e04d82da85bb026c16e42df81360b7a88cc09b22310b8604d82e0886b01ac21a417580ce05d20bec06702f9021603280848117019404540bd812e02f205dc097017505de0338176810f01940435105813244120efc09903bd077604c81dc83c702640f1443780d610da21cc06b087144ce2019132a243014489050fb80d243ea924c33323b1491e0bf9188a48b15542065205a40a01ca921c2e504ed49062af8034a47f1bfc376c76f0dd9472607d91c882f7019c0bd51ab809a041403291aa887701ac21d513b842a14e2371d13b0a711b0637186c08e231d243884b6d8a522db239cc7130e7148f626a84968d771e2435d428185020a5291dc08f01ea0bb402180a0a47304740c08164a46f)) (q (ReplayFast.packedGroup 6 0x4faca0f8fa2a7d701ac77d8f98a557113c035806727d606a4785818525554fae227806b21814f0e8e380a2a5571f242de87c6a4af10f4035940721b941f62d88ead087a110c2249407219d3b2e07293eb21e120163e388c902961fb22d8c8050b6211249f68eca8f7b1bec1b845b181ca038403587bc8b5b16c431685ac900b133483e806b1d72187474f80691d2e0abc4024e41892a3902402c80525ca202a83ec4cd088618647584efb81c2034ca064ead899a01ac77d8ea71d4a112430c8eac9df73bec83e9087834636ba83ec4cd00d641f430c9096a0fb422c224909e9df7019c77d93cf08863be677c81851f0d3bee0358efb2037406c2278443211d406e83d844921053bee03584cd20ba01a430e8efb1cee110c80d4efb80ca01ac21e84cd20ba183c9c580e501a613740708e670a724202733c06b00d2019c02d8443007e400477d8f89063a03e40fe80730cfe1a0495e91c7210e12540518e66a0bb4224824c44320f9406e7ff82af208d3f869e1800f085539de035806920020acc824861d211d1336035806528124ad4a04806b00ce13349f68f18899b502492b80e501c201ac26687bd8a723af2266c4cd281250543de817f00d600ec08e93ed27fe39dc034806b203600ec071813f0d521a1437991c91fc247b482e47bda4ae5054a04843d01ca038403580670a224aac78b8ebb0a66060c97f87bca4af03840699257283f068411d525781ca038492b81a90a724aaa92bc13d282a1144a04843d0a22495c3e487bf0c82195c3be877b0df61d0c3d8836d0c521402a0ec06b00ce3b6c0c18e8aa83718f432f5419890217a2a0bc375063646f2a0ad4092827019403593ed1c49504628c8536a81f02e424f540d835e08eaa05c3cf22fd5026223843f01ca038403285391c31501e0d48510a80b1df4a01c6fb06d54dfe9bf8656a8030dd48db415f81c2034c0bf823b02bd4ffe0519263a4c604fa95ad3f91bed001e00a800725694ff603580650b82108c71353fb807e01d49f1c4130e421a026b6c06b1ada111c2268eae9adb01ac0328d6f087e35b20afc06700ca4f8a0aec15f02ba46729fcc447089a41ea9fbc67f0e4e10929fac447088a38ea955c06b00ca38d422390daa4af01ac03384471e2e06147d14ff786aa495a7fac3fb25553ede7db82b51fe93ee603480651ba23ee415a8ff6a7e70aa41558deea7e31d641b546d78dae0d1a9f7c0e100d6019c78e90d506ea161485a879121d94fb607293eb81c214e29f4c72108214f9e0328e34a7c73a149f18d6b00ce01949f2c1811af94f8e0338e8500ca3682742d3e3030a061c74253e39d12060c76b50e3830a3e426d7c0e101a608ea6c3c06700ca361c6d781811ae9383603380651b0e0dd4706502ba1c640a480d857b2055438e9f190e10afa438a9f1c57f0b0a43da9f0c3d322e24f7e1f893dd8e361e629edc2a91be14f660e981f0a7af1bec1b653d580d601a422482b320314f4e6cd82b11b3d3dbe15982bb1edd4f4617c83509d433a846b482b31d2536f67dc82b31b794f3e035806700ca3bec6fb81851f114f3615782ab1f894f2e1558e32a09301ac0328df7055e41229e4c019004a09f29e3c46501154f162f285e70b514f0e18792c0a7830c3c3bc46698cd20a428b5d16b07e54efe17193bd86be0efa9ddc2172773066c0bb53b784820c74148521ba4361cfa9dac04d020a02129d9c4c708694ec67c182af1ef14ebe07480d9032e08ea9d6c6090ab216a29d5c0d901ae182a9d4c31301ea1a6a9d3d187053d378604980911bc20ee46c953a5881618e20c5c18b02ed0a5618a8294a7470c8c17d825305b94e860f58158a6df0414043471380c6161419fc0950bb2091419f82910e261b6219fc33f0dcf0b1c37387138e2617f219fc33f26de17f29cfc0570ae94e76115939ba5ba195a2f1c4c30bc6102c246539982ee0e82915c06724554e5e31f8654a72b084c9995393890212729c2c55127094e4623d849aa71f02e4182538d87a60fca9c5d0851c02110c84853899b8e3ffc2219000a70f0a248055197a32e01da281c7430a054e162e7856ea707027404c8520a7030cdc17b537f8efa1bec8f2537d86da4dee38087870cb14de604b801b013600ac13e8306a6ef171488b5375812e026c18253738ad61d663ac86fea6e30d541b6536f8e921a7a9b6c54b0ad51dd604e809926d1193e3278774a6d7025c04c81f2a6d3138c291536786f24d8c32a53658c864d92382c7050f294d961bc865926c719ec3c353618652094c150535f889e0ae42b38acca6bb1a1c8cc8164a6b70c8c9aa535984b2096c31c535786ca18e412d83c2a6ab092c150466780c209043335353812a12b439953518576402a6a7c0f501fe353a9a7c6450cc14d36089934b842603b29a4c113268f08540765345a0fe113484b5343898e10e29a0c32105f2093416d50ff87e61c5c38c86fb0efe43fa3c7c78f0ef54cfe2de90f5204a161486e533da66603b404c83c2a567129422392b308513a7618783131d394cee02b8154a673469c34880a2a66f080c09081c6a3fb47f4267533581fa128c8dd533381360cac07653318cd61a028ddc05f2375485610181c7242a059a997c10d035a0212996c55b2657194431c532981620c12993c30d04860b9c1635325896615ec213532385da1a32990c0eb01b2) (ReplayFast.packedGroup 6 0x36e413f861924f5203e04982450cd51f1e02087a781e6028a2d8c06b00ca3bec71142298d4e1afa0aec04101e64ffa008c0110c320044032806b1c4e057411445838ade10ae31984f6845320542e185bd101e3a74409415d80d6019471380691b9a17249fe82b111de37a430b85ac824718642b7401180ca01ac7108df70022388c0d78da70a82504a008c06500d610f42888e22800b10f40358065002216c4002815d1c82048ca038d6e824710f4035806900ce019425885830246372c6bf8e1b1df6082c27f857f1b4a08a46f386170b5a234a114c57f05620c3c07f92c10856003c00a93c0824710f42c184b100d2019c03283fb088235dc6c481a909fe3bec1058db11bae184c035806900ca16b4091805b063a16143e387a708561cac114869a8b07019c0328d73280e358c6b284ff0b0605fc2884e4182ba001403580651bee032630c80c882bb0014035806502ba37dc719cdf5087e37e20aec00502b90e7e03580651b4a36ac21f8da6851f01ac032828f1c2238842258e26851f0a3c70d843f1c6505760ae839f0b6135c621f8dd09adb379c21f8dec9013019c0328d7f087e360a147c445051d05760328d6d1ae100162d8843d00d601a4002815d2002501c74b415d800a16c421e815d101201ac6b994071d15202600285b100d63a948438f8882bb03940ae80d3087a1374757803f089e00142d8801100d60894404901b1cee4f3c3078e672121202610080f901ca034c26e806b00ce016ca038e871d7e0614404860f0c3a3b0474f84b5055e01cc33f93530e663adc0478e4082bb3abc22680050b6201ac844815d1d713ac61ba86d29d5f01ac002907b0b623abc1cfc1a9073d3a762a8856e800b00140bf8e9c800b11242238443002212c4035806900ca016c7d4820b09fe3ac482e901b1ffe183c30e938b208e161407d82af1fc20012758c5b10886111c2248eb503523ac275ac0110886111c2248fa909fe1efa758ceb10c323ad27d4c0671e1a3c4e30c8f129e3b18748234e9d873e16c270ec71b07e135ce0d78510901301a40358e97061e0c7474f86111d81201616190fc8f4b1cd423945b180223a7440488051ae616c407080d3283e38722d8c8050f4a01ac86a85b10a823e8a3d2c06900ce111c80f8f1d20c23ea43d248099d3a00444048f9a9f3f19548be836c9013186440447a58962016c10584ff0f4a001607d82af061e1ccc8dd867f000a01ca404c06900ce3e7c2249067204a20247904f9f80d638fa404c4ff055e20227cdc06b00ca388c30c8ebb9c6e110470b4d7380d635cc75d84471d8535ce0328d72900b01ac402908b1d5b111c84b4e9d80d6019430f861b1b26091c8a18e269b2735f46c94e3fa182113c86e4e29888611248674e1d80ca36b42a08e2e9b2701ac03291431c6d35f6223844921d535e612287789aeb0aac9434d698ed247fc0394d5b86e60faa420c78f0cad20160328dfa8f570aa49e0479d83a64ef23a5c7b50d6f4dec8f2469f9f32111c7cd40c9819237fa32dc53927cd16c607080d3283d161e3be82498df64dc2123d0d508a24372025c249048e19c2008c0650022012c9f68d748b07019c0328d6303fa01a46b3806b1ade016c30e860f1ad235e474e80ff096616142c1842b001e004c8dd45838e5a1cac2cb869b0016059a025c01100d601940258df702ba388a147c4411c29048e71f84411c39012e091804b0751048e266801100ca37e409186191bfd012e2668011009601a4032817f051e37e46e38db7024637fc3078e010b0a20142e693c8851f004403281a927da38d2091c065002203262208df480970044266804b00ca15143a5877f0d6e062406481231bf6068c6d04123835206846d640c98f56196c3e4404b8022012c06486130096187c034806b0b5a0194091815d051e205447785c108434f6c6eb428f80d201ac2d68065267e38dc6e982ad102505760d483a8824701a403380651b8e35f47008de3048207f42598585055203fc3cf93c08193004430c804b899a01947178065099a38c46fc81a91c2a0fec02584411c660574064861b1bd9032603380651b0607f40348dd104820aa407f80c902450576032808f0122356c6c981eb0f39048e187805b0d321a7c9e0866b232a161c2c18123024a0a3c338815d0ef619543e440c980d201946e8830f00ce360c07280e100b6032421084ab052238a4368866b024250446c940118b62004421e94071d5900467cf85b5099a41f432b877d0f0a1e1c37d874d0e361514008825f06e2211c4788840802301a4955861900213f9695e867e802303e403480671e3a407c7f2818503fa00f41208073240a19fc8d1925707e20c6c008525780d2407c0338f1d061e1b4c148837327dd3ea60338f1d01c2034c0bf818504763ea283ed07d08863e7c2d884cd257223bc92b90c70c1e434295cc069004a173495c881525574aac15582b5203e18747fc52ab9f763f94157861d1f95495e03485850c32407a83ecf9f099a01ac30c90d49f3f16c475684cd20fa495c765925700d201ac2d685f300ce06a49f584431e26405c86586171df6415c9558f9ea7d701a403585ad0be6019c86c901d1e36185c77d905f1f4e4aae07d82af061e06140fe801107ce1f2292bc43d0892501c07280e100d614e486d507d8b623ab407080d300d641f492b844f2556))) (q (q (ReplayFast.packedGroup 6 0x19402d8025052636a46e78e131bd607f41fd804901fe0c3c14386bd238e19ac40782411bbe36ec333931d05b636441d593368ccf0b9417e80a11ab1196e0fe80ff2375107e13b85748527004406483e3002e032c1cf8285035e05fc14980048837127426e4293823a12ac0328293083e07f432d841b01fe18646f8465b8c3201a40328df1061e375a20fc065083b18646d8441b87fe12ac02d87a5050d0a4e07180e100d201942208dcb1b4a379c2bf81fd01fe0ac41878d5b05250e7e1cf809500ca35cc24a8e1308821864715439f811e01946aa8441051f18646af40cb8022005c0658065050a35b418783e3019206bc1cf80ff03fa05fc002811d00b6106c20e87a3051e08ba20ec0cb061e03fc07180e100ca0fbc704841d1bc20fa220ec0651c2a01240fe811d00b61a94143c6ad050e1a6220dc01707c603240d784cd073d0a4608e87330d4604fa147c6c90d8a1abc3998287883e059a142c0170c3e186c14740cb80d201946b88dca802f032c008844307c603240d780691ee6005c30f80cb00221124221800507c603240d7817f023a3dfc8e482af0cfe1aac3cd88148197005c0088449088600140bf805b01960a1c30f861920ad032e00b80110892110c0348619202d005e0088447088600141f180c9035e05fc03482910196404c07c844700b60a1c00b82851aae1bcc20e42858892111c22190ca802f016c143844708920a1483182ff002d0a1e0fe80f9023a4724157830f0cfe1a0c35591a30ed6108c20f92be850b07f407c8443088e047402d861b20a64724157830f0cfe1a0c3cf869b0d56107c3b540cb8886111c0658e73088e110c0349013011e03e401d805b003200946b18073050a1ab48e3924301410a160fe80f9007604743b7876b050e0a1420d841f2339032e07c8449088e00ec08e806900b6199c32d902101963f9a333c0f9088e039407080691cb6394c379867f0d561acc29c8e7a8cb703e4223803b023a196c477861b1f71196e07c84470076047402d80cb1ac6472420ec61b1f91032e04780ca8523110c035869e8197090406586f308364cc2065c2410556023c07886f30cfe1aac8d1866702ce1074065829087c7004432d83e309fe235a1f1c0110cb60f8c0028183088e047409e806900ce01943e481b5044a15143a8871b1aba364c80f88a30c3641848e4867f0d564a741f94d5d88921864765465b80220f8c714865b000a0f8c0c180110892110c08e80690c3a4aa480a91c90cfe1aac3cdc6b3253a210232dc01107c6111c22190c687c70014008813d00ce01946b783e3036a196c20f87be8cb735bc0328005027a019c1f181b50f3636b40088d5d0cb63aea6aec0651b5a1334717465b83fa01a40328dd3023a0394070861d1bde0c3c07f91bb09fe196a1f1c0111f36364c70f8005023a35bc0328e2f094a039407180e101a6016c11c8d5d1c36382c6d78e2706e60f8c1d58e21019e46ec8d384ff27ce4cdc89581d31b2938860328f9b1c4238ba713c0111f36364c0328e2f000a04746b784a51b5e038406982391aba387c02d91b71c43082ca0a4e1f80d201946e9830f063a37bc3088e389b5f01946d74e1b80ca038406982391aba01a46e9805b06360dd410491b71b5f040c30d8dee9abb023c0488d5d03d236526b7c065000a06046b78dac82bf18bc31b83a081930324002813d02bd35be0bf8dae819300440328d6f019238ca708c43f1be9032600880651ade0322145c041011e04740fe87a701e61a3c34586af0cde1ccc14581649ae710f407280d309b935be008844700d641740028d6f0022110c035806920363ffc8e48f1c9adf01ac80d8619000a004422380671dfa355e08e8d569acb429484a85d920651ace10584ff02cd004603580110d664fe480d861921111ace359801100d6359477d8e3e9acb1acc008843d00d618646b990c1089a4352359c01100d61acc6b28f8100d635bc30d8fa69bbb1a9c09f4d65800a1acc6b280109adf113c7cc4d6580d6019c76d811d027a50740348f751aae4722359c6b31aca0044002818700d601a403384cd20323c5482c8d632391359626686b300220014033806b1e2a04740c380f90076186c86c93d511df23bc0394d63823a061c6abc03b11df1a9434048d3879e21023a3c6410a021d1c97746b38d6607f4008806700d6186478d844f1e151ace008800511a61acc0c380f9007601ac30c861f11de113c15980730d02471c3d38e7091df061c01d8e7920be1e9c8ff91c88d670394069843d09ba12540c380f9007601ac02d86190c3e184c359831d11de113c15990bf1fca01ca477c31d030e03e4035805b21a6417c95e924e91a70044035806920221864227901c9027061c07c803b27fd1ace862844f21c916c61558fc6802f038c06983508023019403580671b0200146fb80110b62369c0fe811d0302059c35986f50b2e1ab421e80171c4213362a084cc802f01940358da701ca034c26e8017102601247084813a38e019403580671b0204740348dcd00b61e9c6ab8e11092a204c70f8ddd07fa203a409c0d3003202ec172806900d601946e6881305f636e46f482a9061e03fc1a3481381a6006417e80ba802f471c032806b00ce36046d3811d00d2373409e80e300b60064012930f0f8e355c24a8e111c3e01241fe880f012a005c6ee824105ba) (ReplayFast.packedGroup 6 0x440427b84f1212a14440a28edca12b13542e9849f05fa15da843c021016e41f624984d1093d41ee07483eaa0c714a46994edd806a102c76e506183be03a4249505f8c7a4b1280fd01f025613da82ec3c91c8122d600288b4a0af0014444504787a63902459c0051165407e27884f70a0e054274fc1db059a138c6f580350162127c27b81171d3d40760758492a03708641f45019837e4b3280bc0310042055280ac02f03c93e6609e836c804f009c7cc5013844a0fca808c33707ed3f9690486589fc319241e986609f7308c40764fb78efe4c2c5414fa9846605527cdc13d037e07d27ccc0e509253e0605c940f1d6a12dc2b78f7f8816124a008c54f0c7e00427bad16524b91ae62a786450d713dce1e7865722c249727b7d17d0cad3c7612d824d0ae13c6e8b386609ca71d9c1e38e529e2b085c09881de97270f4c5c94f1384be15d2787d4050cad3c360ef83be9e170f841cd4efd85120dea68cc5291a311e7e3de877c848f091c3cf4de7a212478268fcce51a5e379c68f4efb978e2f8c6f38bf29dc30f9c2fa8be69dbb15bc2ba8edb85fa3ad2765d1091b3d3b0608186969d7f187c24f4ebb8b8a48da75cca8917e22e4c6eb8bf49d6f15bc75ac619093d3abe9a28dfa9d4f008413e4ea5804a038c1714e9f80ae0c2274bc0e704753a2e966916523bd3a2605c82c903a64bd40f9851f025e062c31786371bde0efc9ca8213047601a4743c3eb03420e7235cc6b90bc11e3e3c786589cf7108c2c445e18a9e17d42f04e79879e325a73bc24d0ae939d692e870f0f324782739c4d7093d39c69628718819b03348f045878b0e440a733c79723c1396e8f08be09ca71e5c3304e41a5ba440a71fd1e125b61e52719c2750ae938b626a85d308d537be0588dee8d731ae43b24e2b841e03b2714c05f2379389e2bf86c89c430f3c8e9483f800a20fa70fd2c7272d386e31e91169c2b1df432a4e139d4e3a242a08eaa914f00144534e0d845623ea701c45f1c05381e129832905c5380e22985ac9bdf136424f4deb859207640764de78bea458a6f2d2c70cad378610782388e270c343894ddf8c924c42102c205233d376e7b793b09bb3023c9d44dd78b7e4e1a6e7c0fd2565372e263928e869703ec1a54dc99c5238fa6ddc0f7014536be192934c9b5b048490a4da9808202826d2c0f725010b1618b82c48eef00e43bb4d5784aa355a362c4a30d89199e10d8666831708440c54da382624eea6cfc3d322e11dbe02f876e8ed303c43b442938b220a4a6cec04d26dd145e10d85169b2b0ca488c4d739ae6362405f4d93891e1234019840925e20b826c4c01f0042361616e80eb0919001e2c280069b07074c2904d7f83a635f628f8637078535ee0488093259935ce06b80d905ba00cc2464d7189920cb40764d6f84da0bd26b6c13d06e135a60e986f29ac7092c14f4d6186be0e626aec5bb04ca4c326adc32305493566017801d04f9355e1be82a29aab092c1514d4fa58e19624dfc6350b5d23be2a98570902b18dc1ce480fa33201d2334c18700764a7a003c0070cd1202626487ab844214da14ac24505291e9e7ce8f0f256239d23d2c6510aa216a2123c24722851e8e1e182f922991e7e71b82479afa091a34fc0390d3d1e6e0cd846127691dae08292a68ea3093413d46f389c6147a0acc21b02b11b362ae80348d9318f4887865e8d8b0ff423946a584a6455a34fc0f11ad116c67db82af0b61199e26094108cb7157c23f85e8899b133432d89bf04d2273a32dc26304ca279a266c9a5136e09b44d3441d822608ea1f1c09d00ce0e541c691870c72102c01a439f85a20c02149c62d0c66461c147c32305410a2e08793c68193008421940118caa1dcc3be400580ce004400280c90516110c787428b80ce01946c240c980ce019400280c900220a2c1478efb1af50a3e2248067051e3bec30c8ee0851f111c0338efb1db90a2e0028011051e110c22480671e260a2a148c71d08e50a3e032800500ce004414784cd1b050a3e03280671afe18642208d8884e31a3c36682708517019c4048443088e3c32143c43f1c610a1632f80cda2161962065c2410f55001606480050751031633b8656802f17fc2d64005802e0f8c06481af02fe001408e8011087a0394069806900ca016c14280cb073e0a4c20e81fd09ba12540628dcb1bce355418780ff0f8e471c14340c5887a039406984dd092a07f408e806500b60fec02484410516033406284b3050e471c3d38d5f0c1e3582145c0e501a6137424a8065051e07f4034806500b603cc14582911bae3714189865a883b01946d284410839196e3078dd8852700441f1801701960e7c14280c9035e05fc002811d00d2019402d82930cce12ac1ff865b1b9636946f38e03061e07f407f94008cb70474034806500b6012432d8d9b1b3e368c1878209253a0dd48db86ad1a9e19ac40782411b3a48346cc465b80920474034806500b607f432d8de51b8a4a741ba831b0d5a46dc335880f01e609046ed8d53241a36d232dc11d027a10f407280e100d2019434f8dc90622196c27f8dd50a124b94299469f81fe07f408e80e501c2016c18791b70cb613fc29c8e0c8ccf01a4032805b1b52373c7098deb1c0e07f422080ff061e0dd471591b70966183c716429380220f8c00b80cb073e0a1406481af02fe001408e80e300d2)) (q (ReplayFast.packedGroup 6 0x1f7e266825909c6147c9438d69013a11c46a7847d08f227a43ef84e309ee04f46b488dd22cb4a7437d876306e2120c4e8826313711f7e27187df0fd527a6271929d1ad2147c80f847113ba27a471fd183261a1df26a7c2591ad211c494e863d1a9e38fa3f5c1d91d3e468a266c25909c635a43f584cd13da459451d84f11ad211c427189d504da152c95f85db22861d9295fc4e31ad2147c80f847d013a35a42fa8a6113aa09b450e928709c64afc3c985110fea293c2948d9f14020d7c32886390aba00d40a684f6a6e744cc2d651659ad229728a1d15b22c913363f59143099a09625b3c54f16cd13369768d690efa133495fc4e30df645966f58370a2870964271851f1ad2277c80f89e713ba170c4f3854b257e195a80fd01f09aa13dc029849e9bd704f427b47eb84b2138c28f81d9250e35a404e938108fa11e43f589ed14ba1fd42a58e9f24424594180801f04be407c27b89bd145a04f42e3937306e11fae9c0825909c6147c9438d69228611e423e81d909c602743ef8e9f244245948cf87eb06020d942a58dea8fbf0064002901f0fbd37ae12f8251077a18ec6f5514393b611e423e81d9013a1f5474f916522860d941de83df2716275a8cec35f07be0ef23f5c09d0fd648848b291430602007c1b2825f203e0ef44db8a2707be17248ce53a98f0e4bb29c0c2591ad24e0451d53878cba0fca9c0d381270e09629d2c50709e54e5e2618620a72b03fc065538b87a6440c823877b0a7e44248b853879ad218f451a854b1d7626c29c0c2591ad2277a9bdc4e31a47015c27b425984b2348c69253298bea120c8c9934e9cef39dc16e46778cee1952091c4b70926102c0914d2384b24ca494e8d2704b211c431e8d23268b353c241533f87d60ef2994d32904b24d1499f53778bb6464ca0d534599f64d14693536f87a63fda9a6c09d01d603a423b803507d60d9c1de53458a9618f451f934509aa337c2e1911704d22b829a2c63d0a96503c5b2826d222e1714570533f84b23482921c3372485387e24185b71c3d4ca612c8bd2a40b120c8c991dc94d309b41348a688e934814615472f8e921cba939d27307d60ef43189313853e16ca73bc5571ced4ba630f940ea40b0f1c98951dd8bea191432f477386aa1dcc97451c984ca445a862c4d5281d3a265f28a830a964dda733c2c1060d379e1af83c32392077a68ec1df240a0f025b4c01f23d12d9e21185bd16ce19623adc75b0ef52d9e3c1875f0b11290e11292d6947b152431f91dc8c9b0d54326867084b328f412c930b148a291c238863d0cb21df43b184830fc74a74521425988e2399c51e8259196e1f8c6bf82c1196a32e4961863d1a9d1f8e4e58a41148e09b42a5863d1d11096612c8a451a62074c31e851f1a3a18dc35cc3bf0cb20f1c6f3877a84b311c451e82591cce2d9c9438479013a1f8c0e98d7f0a3e0b0435284df0c5e18cc31b83bf078e0cac16e801f004a3ea4076939507c207cc0f88495027a288438b877d0f260fc419b8b690be617d431085b50d72195c89985b31a5d2da63308fe10c7a30e2510c6fb0ec643141b646b9878e16d42e88a2118721ae46974a2187ce195c2fa877d1a521d8c96147e388f22904523826d0a9618f488b85b50b86288426a92e90a9609b43f1809d08e21bec3b18d9306d64b0c2ed89f706a60b042f9849f077a4724310810907be03b25b3cb6716d22dac4e5863d249e35fa733cbd913c22f540e98d7f0a3e2f44160863725860efc3b383c71ccd39ee2a785f51cf545ee1e3917aa62317cc743530d8ec6120a985c1d30a3e18cc31b914d0ae94bbe328839c97c714a45f152db8c6a15ba963d1f513794b16136917da2fa440a960c26d06aa501432c52bf8efa1d54266856aa49f0b046a792c29f5302bc0f98fa903e9490e11283f6a46f17d45f9425984b235fc5174e89a57e445a743c3370c4138fe2418a369bdf09b46c9c35506d5362620493a49b0b173494785ad0c421e948b64d7d806600846be4d73a7021882241c54f0bea176a12cca3d145e36146c48d730d4a02746c981d303e603ac0748483226a147c0fa915d04b218bc0aa818b1d0d361601780311b0935f6205841e947b490c23c847d250e027451e8d7d03b2074c5238a450fc618f48b291a324420d945208301060a0ef42a5825f092a37ae91b91170b6a188251ed24308f202741648e891bde291c3f180ed1bd6493c1e383e1147a38fc4fb52bf8b8a26ca95ec0550179490e9218a2ea5730cdc18052b38b6e4e5a955c2a907e14aa62fa8bb4a54f042c05e529f8ba216b294ec5510b9a15ba947c5510b9a15c2943c4eb03b6147a940c4b7091949ce1af932ca4af100c25f848ca49f147c544c637077d2a1e5438a890bea4d3a921c1d30a3e35f42758409059a123406c80e9226a02cc0fa81f3029208ea91bc09d09860ccc8a152158c3646e42bb520583be49ca8ffc20f04260f028e4c35f07c20ef28dec3bd237708640ef51a3a44245941398300a33f125430f8304a33b27ec8cac65722fb0d54a025165a44200d48abc0b70609450e910932901d944ae25b84f109ca138c2495119a3ca0db41aa8c0095f317242de8af8a21f41cc872d09d0cba428286cc4f70296434e26a8510a1971e7c32c50c58c4e177a85fc09d220213c284ac14700691ae61aa86b89dbb0b3404e8027210e) (q (ReplayFast.packedGroup 6 0xfdc1e38225077a07dc160809f05e5379e09e822503e134de1318d928247048c52a4b918cae445c3be86272805297e31293f093d3014c05d47eba192435c2218e308f3f1e7c32b4027804e13343f58d0e804f1fac2668be90fd6009c2668a54804f009c12c87eb24e64362013c027099a09643f58a5513d2352a526cecb0ef527a64f48d4516ee09b431e8deb219527a66a581238c7a139424980e909ce18dc3178cc71a6e4e2c32c8c430ef63b748849308804f13343f58be90fd6048c12c849f253a133401389e9210e503c90a8a4d172213dc180813d1bce097c139934d0926102c2b785b50ca618e41a9836f0e021e1c32b8d4a949b009c04e9061059a44024f4cd4b13d240749c08cc68fd709642668d690fd628e2515c61b06111fae12c84cd1ad24a1c271851f013a11f423c8a2b0fd6407c45984f7093e014c01a89eb06ca138c27b813d03b23a249108e9f06020ef412f83c714991fae271901f11661fac94e84f709e2127c09e8053006a05441b28557035206442ba863904be475c3298397078e27ac526ca4d23c21ef43c94a2b84b2138c28f84cd1ad2407c4598a5f09ee04f4515929d13d63a2652d89d32346298a52fc47908fa027474f919e9457096427184f7099a35a428f901f1166027423c81d909b203b4895847d250e3a24288814d0352064401a82d3233e297c32991870baa28ac75c4a5f852e0f7c1cb4a2b94be296c4e98a6314561524322826d1ae53a2627184f71ad2147c80f88b303b2136407692870fd63a240a6803506ca155c16986390ade15d4329860f0c3a475c1ef83349d1335a4943815126f618642bb4a2187a6478246ec1631dc913362668a211a2228842668beb04b2133474488dd249e49ce272849309a2503a927ce8911ba4366a07825921b244aa83dc4f71f03052c28848dd9d12096451084cd004e451c04e847111ba18bc319863709ca124c07580e909a2130c9e3910120f60fac1de86a50b663e048c1cc4507a6332283dc4e50926130c07484e70c6e18bc8a38471217e493c76ec3bd0d4a0e846b081770296067427c48dda3063b746a38c4516f233241aa864904da0f4c46e87190f2a4e3429f86629dbb048c83d83651db9460e1af93c1230600cc24980eb1dc2027423884f7093e07ac8ae924f878e3e069948d489dc319442ae86389dbb407427b849f03d60f0a744ca21099a295a729c26d04d229d2662c053021202ea5c8cedd04b1288651084cd172212442058409091e130c07480eb228e11c4729863d249e3312729ca21099a2e4424784c3096e451c2388be50c7a36149a28be6998b00cc70f927317cd2e4651084cd172200bc019849301d603a466282cd1a3a02e47c0830704be18f47444cc5899a2e4412c8a21198a00cc24984d11ca62f940198493098603a40758365228e127c770862f0c664b1c5f385b3217e1a9499f52c788e2387a85fc6330c5e4b1a770c033092603a4075809d08e213dc0f58e1f22ba4d5c1f5865117cd394e1b2929d203a155c1de856f078e16d47704b9184b21334013809d1722421c8808cc5017242fc86c849e9bcf0d7c6f3812b07852e4612c8a21099a331483d8027013a2f948c193c92782460c31e854b08e2387c5c892e3004e451c04e8471093e13dc0a381eb006a102c98985f30c0e176c729915ca6274ddc31885b326261a9419783c097232ed49c58b90a783009c04e835f23064ddc9e093c9a2024f1e05a849ea783127c9d8c1eb09ed4dde1e183bf06560b728c1c4b72256124c20490d8a0f7009c0918d7d203a41ec24f849306be02d49a6507b824635f480e849f09260f0c05a81cf226933be075907a998b288426689e49443133466284910812123c07480eb04b211c48c18cef09ee04f45108b5b234718f413690ca99df00c46775183899a331412c9183092210242389377144318f427b813d1442432c160825f23460c1a9bbcd7d1a15460e24884090062123c07480eb04b211c4677cd1d058218f45104cc5998a09642668cef23054c362e18ab299df4ec46774d738b86445a677c54b0c7a3aec8a3847119de35cc317863309ca124c26185a90b6a445c8ddc26d14dd35ce238863d144213c427b82c1261933be70f863d0a962dd413691170b6a170c67784d51a6a127c294809f0cb24ddc3be85f30dd235ca830c63709ce41848dd83c2a307152c31e8ebb136933162668259198a460c9d8c63d08e2503c25b919f09260b042048a20a30711c4528929d0c7a4d145294cc588e2460c9d88cc3253a18f49a28cc4a777157432892c6a763451c238938105821a9480e863d144218bc31984e5092634cc26185290b6648146a14a2189ee04f432c8a210ef940766be901d1ced4e0631e93810c6e0ef41e386590ef61e1c884871b0cc614fc1f953818c7a13c427b930da346052c869d0d3093d4b1e14d85b2a57f196427b877d027a4f5a8d1c4f7027a07ac32c83c30efa0d4c9eb518393d22942830c63709ca139c83083c4a2cb18d41de4d4f827a18f486549e9824635f424f849301d603640748e770176007468e48dda2b637ac1b747df8b8a2a4a266c2591ad21f7c51d87df04b235a44f682590fbe237426649d58a522dc246ec4e31ad2147c23c847d250e027446e87f50fd523766b48a1d09c613dc09e8d6908e24a7453089d522ca481438b853f258d) (ReplayFast.packedGroup 6 0x1d12366c76704fe00ac1af92c084ff00ac13f933316f109fe36688cf00560d7c1b2863705a609b43b38d39188a4b8c13f84f70296267ca1583a511b91d9e999802a8d9b00ac31b942317d51a7652f856a8bf3156c36644cda42a0ef41df86a503964e621a0c1d3077d0cee2a591c88247040434b40cd8c7a1e3a04fd1e120be1e52015c09f005618f406690c902462ddc2a5869c824700ac13680cd219214c404f863d0ece19645c890cb0efa1dec3c2877f0b8604f437d876322121d0c3a682f306d60cec1a0862909ee13346878123247a33c2266d2c90bf2340c2668ce68bf318f429491e10a02506c1eb83ef00c617e434b85448ecf331c654854b1ae6133464f40cd813e18f401580cd0a622d941368d2519f6152c6b9934d19bd033604f81d3077e0f1c3b3863d019a2d8a3b3c1d30c7a09b43b38cb70a963aec55b4767a1fe379c865469d9d7629ba015c767013e00ac34e90c9108e2fa498d8bdd17ae4b8c720877b221247745f3932d1dc2493a720d10717b92f5e31e84df0c5e3edc3ca91e1078e0ef435283a10cb2056c281c5030ef51a763b38bd303a6508c1df862f0c660f7c1f081d307861a941609377004a007c1df83c7242a2f245ec8bd11f5214a499e919308f217cc2fa85210d3a2f5a60fc3d3045639023b3ceb9013e18f43b390c90a621d163a28b4527162c823a2c26d0e8a152c6b992c51856307c266c4cd24791d9e04f8767283d3ae604f8eb921924b065d8938b17193ae65e9876783a64c1c75c94248e8b30ec9608c42813f0b4c4679313013e074c6a58cc90a622fac5bc826d0ece34e429482790e8a3f623b3c1d31a7214a45f5813d0296053c0f38371133e1bfc37c822b1f5a1d9c8848f6b09de3b2c13f8ee11a91027e46783bf078643241e382c117d62de46a58d3923c2152c3c986e90ec634446b785df013e11c424e5313a626074c5f58b791992311469c826d0a5250ba989c3bf27924c4c98353c9919e052c09e83bf078e43245f58cc9133e50a46224c3b8c82190c61d474f8ba214423a2cd4b16f233240158af7067a0bcc3a7874526da35742da85c71a9233cc27b943f09be18bc31984e51a7214a432385011a22106426a85af278e4f22a1fcaf7074e171c8438cf2a83f30cc9c58cb2a39317148e448cf85a6233c69653338c6e508a969c6e90e2d233e6938bdb197234c42a588cd16d6233c0e98d01287e30e41af921525a60efc1e19377283e0f1c1f082c10d4a096c7d4933308f2148c6c1862f0a4e44bc26291930b6617d4697543f84da37bc1aa8649285e1be4338852709be4bc2a1ec103099d50ee38e868aa873171454a5115a22a195a3b9c6430ee550de16082f0a86b195488ad11526d948560179214a86702d40fb54078476501a8ddc269237550c60df81f0a8574c7c0bc802f06ce4dda8c9d42b23261992a17cd9f22cf459c6c9542d8a52264a5a4c5f5169150ae2a585dca8530d540ca542784d21d62a12c2590a41508e0e992f10a463ae4994542188fa468aa0fc149016a07d2a0ec26512211d666c9875926d9505613693f1a7e24db20cad16f262a0db20c7c18f032a07c2969d2d326ed504e2618d8909254b5e11592d6a6d3074c9b4540d83a64c62a04c4070875501e0f881f300a60552a02c331274d373e27f8dcea1f30cf487c5403826a05e29f6c42d0b514cfe2e68d2ea6174ca4291530787864c1c1df52d3803e00bc9f64749835e4b4a169d33f0e92074c98582d30c6e148c6be91f989821232169c2d307851d2699f874919f51b86121866f0dc247e22b9c5510ae50de61aa83789cef08ac1fb42d3a6ee0b4c73b540183e207d408380bea65715449954ce399c616f42df8ac699c7338c2e48ae4a7ff155c13b53fd86ca0ef29f7c3550c860dda9f6c15526314fae31e910da21a19629efc33d07e14f6e5e38bf30b822a2a9e4c37f27914cfe99f930b03a63ae49ebd3d50a71347e2848d1f1a613ae606d8eb8a7ab12ec23c8496a79f43ac7d7854121e14f2603486a52783468c1de53b1886616b29c0c09901b603741f592c6805702640159376a6af3bfc8038dfb20963e3c7589072a67f1d24298933f269b096491e533f8a624cfa9a2c177072d107e01980210aaa107a99fc74904b2127424b8097016a18642b785570aaa229c9275335a0f613c2994c4c10a714c6e2948bdca63345341df9313842607c2963c3bf0782026c8d152a18132026c1e0527381a2036c11d936aa49f468c01a9215839e4dda8ebcf97216a150485c51a386ca0d9c01a519f8132025c0fa515d823a025499a4c0f8cb2190c3208c0ea29b07c40fa8107047541f683e849ca1b312dc24947498e92432627187751ad2074c29184c11d7214e280fc63d26f93b2e2a785f526364d3a3a4c7491d96407c68847499d961d22843c14b20c3141c27c4edd89be18a46f54749a03e4a743a48edc997714a465d47498c7a32a4686854f0bea19643be877b0ec644242ee86611fc20b043a4501f892e127430c856f0aee18cc31a93b122993b766878497093a135404b88b31db940769ef86609f33098c1b54ee586be4c6276ec4971dba186496d4edd892e127430c80b50ade15dc319862d229a073c9504ecb813a009c26086670a6e3ae6073822122b93a7e09e937c9d1314a43644deb9f3213da375c25104ed0bce375871907e2))))) (q (q (q (ReplayFast.packedGroup 6 0x504c24b54ab8aa615d4a55856ea9630f3c1f954af8cae1e1c38d94af27be2aa2a57c3d317fd52b61b98509294a414c32e94a2a9574834a54c60d0bd5529e9ef931523bd38fe2a992f70bde0934a37441f8cca107a602c47d092d2fe61e983cf180a2fe471f8c02a94b403c8288e0b1f2e1b4c783549d89124bda902ce35207a41941a59022a153334c9028cd0a0b342e471a90db219a419446983cf08860cf455150539f5a42e41f790649bdb186424b486b8a8221ac1f790a91c12110c856486b9bda414c22190588ccb21ac2a985570cca02cc05c8097293a475ca4cc8a7006940ce89a803509ba038c819533f8882388a435c57505fa346c2b782730cca02cc05c929d012e52742da825f10d622d401a91d789d6074487f91f90a4521ae8eb852721fe13ac01a883f000a3dbc43551d7a8923bea87fc51d0a3e12340e891348ccb02e494e866508061014a4c4665a53a15542ba825f05fa0bfc2b785b51a36199405c949d09d2186431c860d0ca6347c284933f2892149c28f81e9294619745e8852721fe15048eb8383212d528e7d8906907de0f9aa50c1cd0a3d527605c8cfaa937040c2c28ff48ccb15542ba82fd1a3615bc12f80b9253a18dc1a9949b0c32183467d85b501721994658933fa8ae3bee32b828518b71df495486fb23be316a332d3050b6a02e499f851f0a1206fc0f4949d0cca3bec5fa466586d61be488486651c42510a332cfb10cca527e2a090eca93b3c3ca248bd18a522f4299fc5b50a4e51245e7836b0df244243329443079e198c322933ea93718dc05c840d293333ec933851ca63350ac0a381cf027607c40cb9318a92f00144448800a92b3bfc6fd904b200e1b4c7c7549394e229aaa48c5bf16a9523e0e583e1046205c4111548d997232146988bdb29170b0c7ba54538ca2516c31c5345a68a514a9e6c3cf17f1466e2948c8a98d317242df8c689f8f32ec1e78c64974f0cf433e8c6d1f8e2e9a33ec3cf27be19f41d94aa19542466c5474889911236dc9e68fb4a913098c177c33d05dd521e13182bca90b098c8ef548399720f3c6425481873a51fe09a86389f8f098c7e3547d81ae03541f4547ba0963f5c1739030a8f3147467d4fc9a8e2098c58082c315613f1e7e48fc7088e36d2a38cba705862fd2877c6570d9251243be92a90df60dac1318ab494e351c42e48a70a1c343849fa90eea8ef11142288df6a6274c4c1d083a90262063a538c5bd14e151d65b68ddea8e72d5ca38cb7f0b8229d2a37c5ef0c060b6aa36c529050951ae4658b2c91a7234c142545b86c2516aa34c06901c63ea2a33d1b1162544f65b6909c96930f94850907328ce2d227b0cfed20d238e47b08f23007a03ec15a913ca8cf0f3ca3248d39692234ca32cb370bea2ce2a31c3d523ad5186a308b4928922e042fa8b7e96932d245a554618d922d82a2fc16f036951761d483a302fe0dcca2e865d23ad51767f690691c72409c87681031ae9378e30692f6911322246f150bba1ea42ec32e90f0a8b70d8c01a545989761372819c60b0c411c4e1008712838340cc8048f011ea6070483a4e1d95e22a9c70e8ab895430f4c1ed8aa0a06f0014400433186620a827abcf57206e403483c81c11e090cfe18e833e8ccb197c332864519320f3c66842858c7a0a12a2bc529194d51568048dfd209a3c043698f90a8a731741ed8c18a8a314a469c544f8b7e22c2455c00511555116a22944d0d922ee41ab8c5ca89b4aa41ab8c5aa8970f3c33191f1076551263648841079e487aa23d4250379511665886570d921df438583b518b7316c2fa8c58a5534aa45db5443993617d464c4889856a0aa46e347bb800a22d4444886b0f760f3c9ce54419bfe413c157900aa87f07240a1823103dd50ae8808035028e13caa14c5270d9150961d483a302e206d2a11c2310445508605c849aa83f37ec34f8e68a79318dc1cc5399a0e6412c1f78f8ea69b0f3c1d74de39fe64f346f1534587a60f3c603533d825a04bc31c427f8c7a09fa999c0d901d208ea989c36307314b06043823301113ee61198fb8a49f084c1f44d739ae63fcc1598de2a42b20fc00290571eea21aa8e4c509048e38dc3bb8e7e9eeb477c1e78f7499e3154c67851938d920f9c1e7852910ed459e8b38fe0a19316fc32b505f879e4d3a7e9c42321193ede62a8f6f9ede477a7d4c06701c20fa41cb4eb989d6147a720c3a9268938761e783e69bcf0f247fb4d7385620aec6e34d258aa60b4468dc5eb19e318342b74cdf87e62d12467c63725c6074c4674c9f84da2e4261dc2c10bbd2f760e9852297af18bc2784b638c8a34fa2efc4710bbd29be1d4839694bf035c06a83ea91bb2dfc1368bf2919f18dc3ba94210a451d9e7e08fdd0bb23f4a2edc54b0bb51b360b18efe8d730cf470e44cd864a0faa179c6510b550b4e1e983f084ff191c3248c3e814f471c053402b80560b4c13f8d45219234aa13fc27f00560b4c17993330d9a3482179c27f00560b4c3b386b92192330c5b98d330c7a19643be877b0efe1d8c8848ecb23c2350c1e38651099a052c179833d15e51ae601582d31a42346c0e9863d0d711d9e13f802b05a61d9c864878f98824e2c661476784fe00ac1698cb50e8b4e2c61a46cd86be0d4c31b8be51882190c95f427f80560b4c46790c91a8d00ae13f802b06be1d9c29886cd1876) (ReplayFast.packedGroup 6 0x139c88080e103c91c662a98d1a8383067417f8273015a02e402a818f253a025c0e0856f0c66155427b8147206507060c7819d06de09cc02a80970b6a07041f287190a22052c3a484f728d2440238cc4f109f244040a587ba838318349068055012e070445a8251a2024cd20e0c5b5012e195c3c3871b0a621c64288814b09ee44040348978833b483402a818f04ee00bc2ab824b0ade18341b7819d0bd607020cecd9d03d207ac0f284f709f2086410b862f0a2206740d941c1831e015413b836f253a155c2b7825f03820f1c4ea85b5253a0944a4649d58b6a195c3c3871b078e2104a5c89d50a22052c0f89013197527561e385b5108213e409e814b075244f470e8cba8383275402a827706de092c017920d0a622d24288817f02961d24a2881f1032e07025a4cd9d09e213e431781ed02960ea430d839902f24d5a4eac05504ee0dbc30685b50496483432b87870e3625e629887190a2205fc0a5874903e208940cb8f57038219741f98cba8e3313e40a58ba686df138c99a425197d62de4648948b1a9506760ce83a2831f0944332871906de14240c746fd8dfa0daa0c7c6650e32183430d861903d207b42da82e5253a36740c7907f1bf6425c757904b21423d4402e803f01fa12a4189809112f215d47eb8635056a0efc3778ad3078e14b4420497983da3aa40f48f51023e024402e80b3012e09cc17e83c3078247fc818836706be49e48a6918b01c605fc803803500ea09141fc9330831f34940598d9d012e0ea41d1818f02fe0dcc1af83c305fa0b342ba8f610c66155409d80351166001433447199a4a02cc05680b9253a025c2b785770c6a15542ab82fd05fe0f0c0e7903286df18641288665253a0dbc2ba86350aaa155c28480b301720b946ce89791bf63e3c84b8eaf00ba03e438c81eb07863d4430d860d26c202440fd904b2142222418984a90ddd1c667c787191bf525e66ce809707520e8c4bc8143293125e6a2f81b50eff019c01a436f8b6a09443328d25253a14241b746698bea22c21b7c2fd017236741b786691bf63e3c7578719837a3aa40c3897886df0bfc17e8d9d03d60dbc1e1865706be0e8c6aa8dfb1d5e412c80382af15a50dbe3bd91090efa1bec17f82fd04be04f40f583c307820d4c1af83c706de0e8c6aa8a870e2737ec82582af200d19a61d483a3036a0d7c1c083bc8ccb52ac01545e396ee17d45ba441f8c8e2d8a1c9c6570f0e1c6c1f8877b22124f7c1738f73150d0d2e1cc819d833a0e8219ac32f05410946a558b49083e199494e85e300aa09dc2ab856f0b6a19a40578ded092a11e430d93050b6a015413b824b049e483412f88a71b3a1c4c128862f0a3614241c9877f066a0f1c2948c5b19810cd66ce833520e641447059039201e0e8c1b9834a866b36743bf80970e3219743068335214203b411883a88eff427492692048e33025c32e860d066a428407683a9031e088a1c9c5090b6a229c6ce8393078e347c4ea822503da084c8a6817f07e61c64874906521b638d4866902321e612a4a4d47198e2e1c6437d877f25da466c8ef8be293ab14244ea90e920ca40f486d90cd1f5a43cc7af84a902060c4c0498063087e07ec34b4d1f8666182a4eac50903e204f468f89d51662528c9bf94669a3f347c70ec6570f3e1dec3c391090e364f7c5434393812e0e4c306833501da08c45d3c3a9221d0e4e9cc83a90746063c1d042518496367404b82510a3e07a40e680ed0c1a0cd4329838307260dcc28494948e274c14238824b04be149c28a82510a12194c29c917706e6039c10a821f292a52943059425027a1c4c77d90a88e2714241e787131916510c64c916318d91c4e3cf8b9a8cd3015413b824b241a367498080bf01aa0364083810928fa4eac24684350a1214e429081bf03d62e9c62e8713217a41a48138fb11d9238e4157866898bb3174a304ba7a0a61c4c70e90bc8e27197425a8f9720a242bc81c900f0e2642ca2f1d29d0cca52ac4538b49083e367404b85750aee18cc2ab85e3015e02d46f68479006a074428f8fb70c66074428f86350a1245dc29c80e7042a087c150813b26ae050c1d445e38c6636747e390ff0a3a147c0549305091a178c0f481cd01d612dc1a883e905422e9c28494571f934e64a31945c9f8f149c7e391f90a46186c5d3c5b528c206fc62e8619174d3f1e262843498bb51147e38cd3058631727e3c285289a43ba5d3cd9d28922e9c7e494711c4231ea5d3cba715d13ede1a880e70a7138762849053079e466c435c65707ce1e1c1e7871b166214a4631886b0a5247d470e4b318a522cc25a4ccfb1692015412f94ab083e199494e82770aae15bc2da8fc71f6d52366648c5b8cae316c1f34fb799923edc5d84fc78b6a015413b824b005e02bc6ce86191f8d501ea468b6aa59f195c3c3871b07e614fc4204b13a8ca477c5894fc7892e4c14249913101d603a425084c306a20fa40f28fc7280d416632492ce9f8f05fc2848fc7216a414480790ab217a42bca4d8e0a9f8f0f3c82c865d1f8e43b471c844d21a1416682c944321e552d6865931a969315d42bb94ab0cca33ec05794b7295615dc2ba86350c5a52d405a86650aae107c94e861905c218b431a84971efe03ac074913505420fa498983a30a1251ec5a454b9844214dc07583e8a96f18741a8849701d63dfaa5ac60f2967)) (q (ReplayFast.packedGroup 6 0x32c468884e309ee04f463d83cf150e1c5c38a86fb221247945f98bf5246e4d3a1c9c66500560d141b792ed0f0e1c6c3bd91090efa1bec2f18ca9072616d44bc8577079e097c3dd45e38bc62d12543c3cf164129c6173925c92f331a45544393a5da1e1c38d877b22121df437d8c73079e0e4c3ddd3df23be2a1a2f1ca710bc519960c785531d6e25e42a98345031e15d43dd85530aea15bc30c860d0bd64bdc905814f26f601440fa81f709f2199433383b9266606bc70e817f28a242646fe8da51cd52c869ef8ade92f3154c0c78eb725da154c1a2818f164215d472d8e5f0f770dbc71f87bb0cca09344bc4e5f8aa615d42b787870e3618342f592f726c2482c0a7937b09ee07d40fb84f90cca18bc31b83b9044a4ebc1d091f5271a2a5a72dc5530ade15d41a2860d0bd6482c9bd8ca8969b2a9c2e48c62967719747e84b21a5da1e1c38d85530ade15d459f8b210c1a17ac160920b029e2cea590c5530aea15bc30685eb25ee4d84905814f26f613dc0fa81f709f219943178637077208949d783a116412cee3be870b03ea06fca3547578132026c1e1467da8e62cec5a68b1514ea2dfc5c083cf0c8a153c2fa86610f261e543cc86fb0eae1c6c8ef92ab0b150d161a2867d00562daca038ae904c62f6a6f1c3cf27bd19f693d818f1d6a19f26a5cd4b2155338e22193fa9773405416d467d8aa619f44ea8057241652a233ecce30aa60d140c789d504be07d430681bf0bd60b046f18c7b1d162ee433e8a8a9c3b41ac840865d2109378e59d8e8b1629338e2a9818f0c1a17ac67190b30ae9338e0fa8c5b83a633ea62ad3ab0c412cc60f281f291a714dc333886b84420efa1a2d29d19c60d14015886b18b6063c6f18345005621ac2bb825f25da1dec884877d0df6234c8578b31079e477c62a93ea9bc714248338e7f05da0ba47f58b77207d29c653894912925337e268939698bb31748168e6105d63f2a435c86b031e3ad262ecc5d05ce0bb472f4c5d9caa0ba47e14c55a362396a5fcc3d3079e2c5a1c9c6570f0e1c6c9ef83931551178e32b877b22122ccc5ba85e320bd2c4e1e783b0914f19747f4486b914e0d140158cfb0b6a195c3c3871b0b9a316c0c786190c1a2fe4a2485270a3a142431984e910d60f1c1f982251e262c4a435c4370a1200aca2485270cae1e1c38d910f075215d412f8b13044a06ac4354b1383ee528c09e865d16252fe62e688a70c1a0d140158cfb0b6a316c0c78bf903e607d429091272272480c2939177214237ec734904b20e63bec18f803d01f60ad49914bf98cae1df437d802b037e3174293851d0c663c4c82848a7868a33ec2da85cd18b6063c6be903d01d600ac07483e9098647e445381f303ea449c901910e914f00ac8fc84c301d603a41f488a728923ae425b925708e22fe412f8c5503ee04f4589865d0a12528a589c6570efa1bec9f58e1d28ca2c4c8ef91b098ab036491686570f0e1c6c112886a97f303ac32b87870e3600ac2ba86350c5a155c89a82a118aa08940f3933307e601645fc81ab073131560fb804f0292144c7e448a78a12443c4538b6383e6480c0fa48a7837e00aca2b8c5c868b49ec0c78cdf068a4bdc307849a868b173466f85b50aa6316c0c7860d0c3217ac9e386570902482c9b0930508fe02743c3871b114e2d8c0f981f5044a449c90190a11fae401c734908b20960d14176858529622cda5b1c2c10cae1e1c38d877d0e1606fc3338c5511962ccca578509155247d419e8225209607dc5b181a507512d8e0fb812b03ca2d8c10b94ac98ab2ec49668c54914f195c453920b0f0e1c6c16c8de3006a073c0f98a43258d378e82b8b41006a073c0f981f5224e480c7cb4cdf99be378a859c057241542be59491df160d337e66f86650b9a4c142da86570f0e1c6c3be86fb0aa6316c0c7860d0c3217ac2ba825f24160144126805703ee07d4112820f0cce4c740e982db01ae08ec0bf90af0a122d24435d38710d542be0bf8509169241462948bd123be314a66fc48719f52c8659083d319bd404e2468ec98aaa15ba62dd29d19c6316a6a5d0cd0cba434262dcd4b2026316c0158be31d921b548574d4ba0a2352a857c5390a1242ea854c61f0935352e5f190130daa0cdc0c7929d207a42a46a588d5215e089490492eca15f00ac0f981f70256079428e852719c651226a5d0a9202600ac94e8c5b1a960cdc2da86570f0e1c6c1f883f728921974284949ea153404c94e8be3207a00ac30d88d519f614742918527037e338c62e5051831e187424f4eb983a23ae281ecd7d09192f8e0758be2a0731424887503386420c9c2f550138aa6186c2b7500f86420b6a7e3c2c3075d3ede1158fac9f2f3f5c73482ed20953d8610b81769eaf415c45a800507ce0f4c42c46d581ce1b52764d47d2545352e08b927498b74eac93b4be381b20d425d3c0451b752dde12682e082eb085c098817496c708640f24b499cfa38d48668da521d127562a9857492f303ac16d48ab823a059a3ddc5530bd617bc30086659afa122a0e0c32b05c50676317910100ce0e720c7c19d031e19940598097038209cc99a84e3115644023a4c39d25260e620cec18f0382067431b93348383367404b85750aee18cc2aa855709ee052c0a781470c360ea401a8069292d06760c7809700aa48340ce827306de1c640e081eb09ee) (q (ReplayFast.packedGroup 6 0x8ec072806700ca14e43da83a50f733c048718dfc8f6b03840348023019a0f1c72047a98c5e039407087b9019a0f3c3da87a90a724bc43e1502780d2019c81183751e3d40561e380cc9c7b01ac0328e250b0a38f27f6c14b27493fae1ab83b09fbf0d6c1bb4fc98be60a12713c5851c4d140e06683750a06441a7e1c06706ea3c027cbc0f9045e475403a4f698a5223427abc52911ad3c76294885c9053237c43c92d5105119c61ab86709e371bec1ab8edd0ce13bee1ad83c906ed3b9e1af92d09d6f10ac2ba4ea5a5aa0b448b24e978c2a0c22748c5a5066139560c08e549d0302e424e4da981e636a20c5c129031539be03094169cbf017c8db43dd83fe0f72336c0910cd939560fe88aa9b93113401f80749b77156c2194d4f809e021268dd2dd0ca9316e193934897a33aa46fd81831dfd2d8e7b48e911caa4ac47734b498bd636542d94b31812e027424e49798132027429148a79b92385c99f8e36907f0e0c31c47bb8c0e188205fc105017d1dfe06a823316611c6631a862d07351a7e35e8680883f18f420f45a38b4618e21a2c3cf12950cae11083e884a319442d7419da3461a7a0c7cfdf114e3fb2052d29d031e0d140528719033a3bec13982750dea0caca3482508e330ea40a581f7035e13e2195c18f068a067477d825f0e320cac90a85530582346a38cc345031e067477d8273014a1bd413a82508e270a841cb46f5a33e0fb60a59272833b02941a2819d07da0d7c3ab86690aee15bc12f82750c66155434f84f7107e353c45a469fa2024c6401a46698aae09cc2b843ed833a0d14692818f065615dc3dd856f04ea09cc182855527023c4c16483ec865722d40029037289e19a20cec0a5068a34940c785b50c360c14184809b26c20b3413a832b07521a7c1af8511033a13c234fc5b5068a3494334818f068a029430d8305061209d469285b501364d84166832b22021444278432b829613e427b81f7032e18bc31b9101035e0e74334412d9c0e04b42d54259825e07d2113cf1d05c5029694e80a4825b17fc30382e2814b0d140c780a5044e04b477d869f04e64ba418286f50e3104b61a2818f06563d5c34f8259060a1dfc26c823b0396084c0fa83bf025a4cea12cc2f923fe1072113c0a507520d140c782591df609cc34f9333044e0c14389871985c6035c74b4713868a063c05283a904b23bec34f9333044e154c2b7818f068a3bec12f83050582485413a869f266649cc139860d25ee1c4ca4e803522763ae2389c69f091600c499d81f50693083c0f24227868a09d404482e5031e0be49ad861b0c2a1c64809822684b302941d48345031e34947ab827504e6022412c830526c20d240e981f5267600c48eb469f83ee07cc095933a84b309d404482e505f24d6c30d8615044e09642609012844f144c11343498a260ea43898ad6844f40c484990071cd237ec8508315048a176492f40a5831e0d1405288b5044e0d2477d86f504e609d434f830501360b8c075849d093e18642b785551efe00d40e8814303e91bd62a98eb6844f02940bf834505ca063c34f830506124d8411385090dea107c12f82c1037e321465c8e2117a2512a459c36303c91a7e05288b502fe0d14172818f1166097c17c91210e321eec30d856f0aaa187c28484370d3d1eee13982750c3615bc31a85550eae3c6a34fd1c91cde4f6c3dd897916c606fc71040a582fe0d14172818f014a0d2477d827504e61a7c182809b26c2127424f84b70a121bd475b85550aa63dfc75292e68eff50843108cdf0bca48ba34fc0a5031e3afa349c4d127210d260bf834505ca063c69285090d2609d41398349060a026c9b086f51cbe1a7a37ac1f503e62d8c89c8713283d1a7e0e7949886930b9430f8e6f06925082349c345065615da1a4c2590cce2d8a195c619281d02960bf834505ca063c1138efb04ea09cc28480a524f60cac182834d26b639bc1d18b630132406c2b786350c5a1554989877f07410cae9a082e301ae03ac1968348814b063c1a282271df609cc0bf80a50656186c182432b8a120b949b0934105c6035c07380eb06560cb430c922d0a721a7a052c509031e0d141138efb0ada16d4139827502fe0b9468d82cb0c32026c9b093410c1a1a4c73490072096018418780a48d274bdc284817f16c6406c3338cfb293a074401a806520ae2d248c9434989ba1882113c17f068a0b940c78d250a123d5c13a8c5b1cd239bc182904b26c2401c030830f014a427c158941f010e4eac0888620814b03d430c860d212e41fc85084a9008a36946dd80a51bf61a4c96086f51f1e089c1a44e6f8c3644849ad909f1bf6507c159900698b7063c62d8b628d3f1a7c5a4cb491a96197473790b51b4a382a34fd0691c72409c74082af0d3d3d5e18488b38c3615da1f6c3ed07d6084c0f94669800a3d5c33488b29e37468c01a81cf0f453c4e01a81cf258d3bee18383090aea0d342ab855305c53ad60a192309d0b3fac71b82ab204939861838309069a0b8a72fc5551d6d396e10993069ad70f3c78d91de98d30b0c4654b2185860bc2554ce851b424f946b54a8786ae2c4a4bccca319a2170456147bb993231b42e08ab08cfb098ca53466585ce0fc22f1c4e509ed0d1694e8344872717fc2f54345868a063c3328393093a127c6be912b20fa138c83d43938cca00ac1a283930cfa) (ReplayFast.packedGroup 6 0x9a41328b028dd70144375427180860bb4138923a90030abc72e47d9807a1f623facdfb030a3bfa3f8c02f02a11fb609081c28fcf4d6416d47db83fa06147cb47d9856a01ca3eac3ff0956109a3e7c03900e91f26238851c8f870d6c1d847bf843607723dac21f02f51c9604980911c891a5639286948f63044494a47a980a215bc13e47a1921608ac50d47978a5225023b7c21104750ca61298329053d1d866b1805101ae46823a5d14d042207c2397c1311ec11c160279144810b05ec0bc80d5003a021236cc4bf080610ea2e5c57d276e1b643b085ca85270a4c9ad85748bfb1cbc2fe466f80be01841bd416786f6059c02f925289c31abc33784e111551a7609e937e8c472e44311869c8def03ec36b80768d7b2d8453685bf0b8a2d7c94e8b5c8d43128c267465f8c7e17d432f440b8c66147c291840b23f1059e1bb837b0412059a34fc5590b5514be29780ce8a071d7c3cb43a5891214721a3c26b23bd019e03392c7026200d2140c5850afa423a12dc2d7059200aa11ec20f013204548df422d8d421ce423941a1a30e0a8a0b5c103068e133c3a086f681cb00ec08f80f903861a7c03a40e39aae10eca048033070e0a8a070c09b065203b2069c4ab07fe1092035c11f03f6070a025c2df05b6096c2f44023841605aa00cc5530bd5001611e806900ce006401191070ef6442400291e1078e034c41883a106be20cc1e78838800b08f40d08019004601ac02580050a520a142f980e2809708f400c80230752012a035c0d3047a068400c802300960ea402580e501c214e40bf81a9035e14a47e4800500d2019c0328529050a01ac7768f771baa08b474c406b80d6019c2c28e3d1f4a3c6475e822d81f21dbc01d880e81c71904035806901c6200445885b30aa2151c75d88ae81c701ac0348507253e2322069c373047a006401183a30095016e39184128097441c3bd864101ca038429c806b00d2019c02d80d301c63c743d08855050a0334780908d201208b418f84b307ae13f4713804b0501038e883877b221201a429487c323c1034e071806900ce140c7d440238032068411e884501a604f401141958ab24b52011c06900ce22440ca87bf203e4bb401183530f0e0e8438d92d681a706840698195800a1ed445440d38a1a4b9446840198032235a011c85d06aa22443d48194803300641d280e501c214e47ab817f01c2034c033823b1146361c1158e8d03063b7a00cc02300320e940bf815502a204f407280e10a72213c35e888523ca1be488491e1079e228a35ecd6911c91ac6323870523c10e963e481a1074a2332281c35f073906860d080e501c214e4035806900ce140c31e92ed0ef6442435e852923c24f9c86d90231e3e3b14813831b09fa389c08e82090306059402586b08d7b140c0d080e501c214e435e8f6925fe230a35ec00500d601a4033806521b6408c78f8e351d8a0a140668e27096610a408e820903061cb42cb81668a07068446692ff11c909260e98a8883430394070853900d2019c0118019004a09240aa817f0a0614a49f390231e3e42740d080051f5a03e435e902706363ac46ba90651fd209dc17282ff0eee39f235ec529019a2332281c8c3049308f43a58f690a06211446b86bd10ba1ec412447c39f864022124c13d22fe09243c947b18f521af60348067019a0f1c1d0835f10ee0f3c44845038e963da407280e10a72140c07280e10a724f9c06980670d7a1f2478f81850f611af60a587f48a07191c034902300ce3c7c03590db09fa140c423813d01c2008c00c87c302a2077c0bf8f5f040604848d286ad0d7a1adc0e347c380ce3c7c9f3814b0f9e06143e147cf81c2034c3d8c23b1f591d2e07280e10a72138c28f87db0f9e4f9c3a587d500ce3c7c96c81e70fb21ec23a5d3e709c6147c11e80670e961fd496c81e71e3e1f243ecc1851f591d2e9f3864700d601a403390db20463c7c27e850300d2138c28f80e100ce008c3a592d903ba1f641af901507411d2e0338f1f027a008c00c815125e2079c7d681850e951f3e271813d108a235c3e78357203d1f6e07280e10a7204f4294884509c614a43e78357203e3d5a3e9d3dd29610e9628388b4847b08f4466823d074a22d43e98507047a0e9407280e10a72228c06987c9047608ac1d48f908fa703940708539114618bc06988cd0fea4b643e4823b1f6d0e967ab823d874a08f42948890874b08f47b4823d074a18bc293851f037e149c31d86590efa1c2c294862f0fa63fac3e747d38c5e0f3c3e7c7e725e221da1d2c23d0a52211211ec63b0c5a039407086590ef6442411e86510a720e9444d91dd050a22742f985e9112a120444543a58c7619641d286510ef6442431680e301a6006401280cd050a0f3c2f9880b10521fb43ed87cf23ba1fc496a88590fa520a631792f10a3a21f48ee8881090221b2405c0e301a6006401288db101621e48ee88df10524b5442cc33d04c60d4413b8fcc874b18bc3ea80cd079e20cc9788846847b18ec32c877b2212223c11e8d9f106108f631d8005074a18bc5268859047a216a526c88f0c76293432c422d8f0e1c6c3c2874d045a151408183f6847b019c032850725b208f43ec81b506aa3a7a447c3a50c7618bc03380651072215482b8355111e141c96c823d23024df23dac50711851ea644883d310b90e963d480d301c2)))) (q (q (ReplayFast.packedGroup 6 0x37126eac051011137468a38fbf072536f616883069b3309a41ab91cc9aef38ec6bb8d991ba215046de4dd19f7a0acc6e04d779aee0ae41568dd50a82374271dce3b1eda3fbc2a08fe69c77408471d82ab1ef215048144e3b9b62150471d5021a79640828c9c879072614d49e24f0b82e20d7c78541958bfe06528c5c60324d9461e018802102a1460604e84c1268d34d62948d34a2c70d7c1cd50ed81f24d72459c35f116542d63178637073538e687690b50cba43a2705ce351c7219747054e239d62113471151618e5e0e6a6bcc3151af11fd63fa8f8ea29b0d7c89a51458be6006289ec2c3110144ee2f98e879d0e0fc289cc3d327bd44de28884f2a26b4bc45ee886b265144ae16885eea24f0e0c1f55121890217ba87fc0bb01ae042c8aa82dca1df440427b50e3892e127486bc10b0175434605a849ca17718d43168398a167129c10687328e730ccc9a54345868a0f4c1ed895a8d87013c9424009894e03dc0e186c3234e1ce434884730012028a857c097016a3c4a855c0d7053d1f660b291990fb1426625d913aa10b065c0bb507b8bb21b9a82fc32127a1415e194916d060d3c662238f18a0a3461c150459988ba16649908438a07f130c1938f76a07b129421f9200a06f08049a94fcf822e3f3a816c5e510a904e62648538826f04dc09c8fe8801b003491150278a3e124a80fc3bf05c53fa62cf85a70c71168e2ce85a29fbf115492c4fcf864e47627e6c197239d3f1621f926e9f874d641714fbf8ab217942d540c981d2035422d80c9010d05a689b81689f6f114c899442989fe10a27d9d1fd00e912be39487210825128e25183fd08e90cfe257833e9f5304cca3f4fa5844214e27cbc59f0c713dde032810f01d93da604983170d353d9625e85389ec3101c88e4f5f880644727abc43301b2021a78ec2130839020e10880829e3303f403b4b6996d2021a373c3190dcd3be616880270a2b130428a4d79812635e2006c003001a465a776c0950946488a75ec0ad03ed3aee9ef93151f313ac67588e17088e431a758c43f088638ba73cce79199d300e65a83cf19012fe65fc8c1307b6315a5fcc3d3079e300242dc85b07a60f3c6014b2997f22c641ed8b289beb3be46fa4ea187de3f1274fc0fd24361a823c6c0ff0f193a6e1fd93249d27131c74885a5006610ea731c01f0179395e25a87329c8b133c39e873508e938c6263843a95df34fc2e28aee9bb747bc2674dc990d6009a34fc5ff0d3d36d600984249ae7357c7ed900b055637fa6afcd5f05660ab46db4d5f9f6a0ae46e34d539ab60ca41c94d51878608641de48019002357c6a982b11aa1357e15982bb1cad200673188011abd25366b99440868b0d144a64d9b9bb64f4c6d849ad935a23da6cccf65056636626bbc2b9055a366a4d6c22b1359359e29b8d6301d9231e75088c71aee0abc74d48e3826e0772463ce450562359a210c42111c63724463842111c637246da4dc58222353a6d9c3d3279935d653d8a691579238e21082b705720ab46e248c7856236ca456c10f01151fa6718844921ad1f9606e80db1b0e0fac95041ef84be055e8ef8701275105560f787e502aa026400d802902ae025c0f941558eea07bc0aa814b0fd11f960f781550fca052c6b188c683df07bc06d80d1233e08e23f2c0db01a208e23f0cb5d11c507be3f08097013207bc3f447e1812e02640f787750fc91f46881916121f90556749809d0fa2055491e88ba82ab025c04c877502aa07bc3f247d19d26025c04c87d1115a05540f787e08fa33a4c6ba80290036172474f8097013207bc3e84e9fa6d6054274cc3a9073520ce4198d9e82ab1dd4014801b02a93a4e06d80d104753a3604e80970935397604b809b060d391615982bb1d2538f631886350b51389e7c281851ded372615982bb05723eca6e1d1df0df61c5c8f949bf8c6226fa6c3c09b013249c26c0c09d013617ba6bac8e91ac7027404c85211aaf037c06d8538993f1714134879e86d300cc018836898b700c427487bf8a461efc28e4c5985f60c941e1821901d9228e2e288a2982b2fc416693c097e300d40ed92c6972311f424e4b5f8aa600c4168836725aa49941e184c303b6122a5aec09b013a4992588c55704e615d253ac52725e529b691a81b8949b189c1b5473b8e76034a472c0fd1b91237e013851c91b7190c68d48d7929209b44d148d18ca20e82466c35705860ed2464c2691edd230e8058f0306ea41da45ac2c1257122c605683088a2b102428a8492915f0e641ce821d290205da0acc52302b21472454c2cd0785228e1348622913b132462d489b8902360a44ac3db0c8616fc44a93630cad21ae10d886a912b0a247ef4421912a10846e14895912a0abc1558fce912b3efc15a8ffa9123080c0fd82071dbd222e02e888a911f2c445d182c317e1222e02f80631b010096012801f278102fe31e8c9e809b013405f4885966a2c141348a6691030f6c1ad83ae872715641c9487d825604bc28f48798bfe1c4243bd06d0afe3ff2436c47d0819217631793c890b731641ed8c14800f12cc003485981e201da42ac32d05c5213e25c8438908f43f41e491e2908b20e47ed904f0552402a41cc839056e0ab47f948399f8a0ac47da4833a7ba4e32418d2590042021a414cafd151609b453a480f84c609945f7480b90162e3c1318b229017) (ReplayFast.packedGroup 6 0x36740fb84f90c6e167c2d284290b3215cc17283090c3e127c89985e9203e145c3398b6311661e9c2b38ce1089638e2459cec3237e3aca3d4cf57003e3fa41be87a5853e03ac21947618d4a44cc388442980a2092c032808701ae4d542148599268110a6028824b00ca021c06b93550ec210a2339cf211f5e39fc9588ec68b9f436c874844521e112be022843f07f612bc81e442980a2019404380d726aa092c85587a500a2019404380d726aa092c90b4169841613fc0b48428851f023c04a8e4a83cb22cc1de81e481c717a49a740dd83fa4ab2032c5cf02b6092c0288ed91aaa0a8419a80d72342019494c81b11dbd01961258ed906624d846aa80510542035c8d0827d003205fc07580e701ba0dcc19a828f0b9e056c03292331dbe44a43d4855525c2038c08d867320d242f482090df1f62082404980ff22ae12c429c90f28ce7119c150830b01d6039c19a936100be10f426a92810a7240ec7148ee321b6419485c90cd1f5a08243394ee3841612d48ab81650d6a1cc477180ff20b63a6c82a4ee39f463a6c7ce4e29a0ce43c47d790dd09fe12d407f8e289d23026409b45cf8496173c9198e912682092c02880651aaa0a840b7827d01ba4b843d44edf8e321ea276cd233268d3a46919824b1d2211849a0824b267d3a46919824b268248cc748845709a6092c1478d5526c20a8419a833101ce14e4185843d0f521c648948eef1db23b8c32e8ede9ddf3c8c7838ef31dde19747784f0783fe08047844ef39e2e024c0318f071e4a3bcc788867381fe19ca783c65d1e0d3a46919824b08ce3a44310934126b548ce2e99232a6a349e427a534f9c0e0c129a5c639269313ac2748034a68f092c9a0c05104fa15443d44137885a04dc01a45cf80a2468406b93550496173c3b0c5950b3a1ea22e7c5cf0b324d022e7c76100a2468406b93550496173c13e534180a2468406b93550496167c3d440a7814e1cf299fc28f066218823d2c24b0f4a09f281dc093012a40ea919c05124654cee89584c325a94ce602a827c858f091418a82c6a667036406a8538a663158416785eaa6530b4418245cf8b9e1e92992c1db09d604ea6b8c09b1ae145060489140876f08641db88e280030c3c07d80010ded1b5e07d82bb0dae4aba776c2b308a23bb2885d10322163f82991c02725bd4c8699089bd0b6e26e2990c5bb0b8a2982855d0ab010d4c66853828120154c561f291a3260d20fea2d883e80e700ec07c818700e54aae2e992aaa62718c431a85aaa61b02e483e52ff84be477a973d1c90b6548c61b19230a5bb141c47843b385820eca384c3c90e123cf2378c6f123c94b661e7939aa5af3f5c82582a9200d4b365288269136928a651485bf135d4b06261848aa573025c18152aba55615ba95ad2b50b8a172465052b5a61a2af2955d2e1245f09d42bb445588aa15ba197d0b5065e20524f7c9ef079e0f6c4f84f3d87921f0a799ca13079e2822794c635245d3b3e1ab826927e1363679e8f291e663b3c3698d8ca54f324c93a8cca862f0c6c18b8ff0a53f0ea4917529584be3882949c3cf019904b631a86310c6e4d640964e7d9cfa1ddc71a528587b6478293cc145029a00d293ac22b172503960fd80e49ecb08847b24429896210a262dc47d18b523262e288c8a4e3085411d525f895250f28ebc02f23ad48761579350a3d7114c8f550858a0e497a7e2c4a51f892da60878b688d87069c361503f813a40fa7e6c2111f99216610890848e0b025c90e418d831a1c123e7c0f10f9d038601c885880d301a40704e3b88c238ea392c08f0e49234e26088d2a4db0d8ca4043dd81fe0f728ebc01d23ad0cfe030833e9dc30d847704af98b862be2739c0ab1ce5499620284f6a3d712e43c44ce78a52339a8bac05722e9455e15182a106e60c2c72f4395871a0e5420350c18a3244c284ac32d0bca4b2a346c0f50d193a6e2208e9a902b18bc40a4eb189a618142178d849c473ac471190c09a574ad48444bf58c5a18d47df4be9829e051c2fc42a5865e0a925f0cae70b8a34aa5c9d4b123d64bb24f5cbe113d62e4c5f44bd99d9215bc319855709ee4b8c84a4bb78776455c8d14119810202b408c46e3842a1b8a5d2c4e31fd92e4e5fa91070ef6442404f8bd909c62edc5d2914d1725497e0a684f4a4a70a6c12e464f86b6193a87dc647079e47cc9ee8662a1ab04f4a184e239c464352153c2a721f60ef27cad2b30efa3c6c3bd4e279c4e37ca782cf951e0a0614700524d8aa64bec05246df81261b7a1b4c369080d48de16c825c9d8312a4760522f87360e741979050a4470f94839521b9ee23bac0c28dc6854f0cbc15352158a7e4e6a904c4a5099d1a5602284110d2a028a526c26d0eaa1bec526856aa40b4484319884ca4030f3c97680cd0f0e14fc38d94b08bbf189c2ef51ffa17616aa8f7c21f0a712e965f08bb7174a478e1e791e0a3b309e4907827ca3ab49042f751bf889646fa072c18701c94736271848102b213da87fc553224227549c9824d00aa0bf487f51c9880e10ca8dfc56719ad46de15c856727c601e28d8c4b70915469625684729e333c6425293f6a33707cc02981f0a333015c02a81f4a32f48bc68f83bca04304ac0ef4fe780a64a9a7dfc407086d3ef601982db05c20cb432d4f798ac24482339ce9b096619ca7b6c04501e64ce40e14e3b834e)) (q (ReplayFast.packedGroup 6 0x16d42d4855921ca1424887897b1cfa0df414d829d02aa1364076861f035631745b78e0698bb0c0499c830496df13642ac8027077e075420d80b70bf106ae2ac8509221e09e4352818f1a96458c2b38d9d03563174829852916dd439656a85c919a9382e97687870e364ad42da913300f649642198621066e2f8c8f984971c16352c8b18ad5089e0be42e283bd18cd39f60bf865102aa16d42d693130b560e8489986330ab605bc0cc91c924b214742fc80eb01b218841a882e51c16352c8b1844f00aa339c73e4c61a2ea4ad24bdd2b50752143c4be897b0a4e14c40669293078e1e74630497b8b6a0ea4287915712fa462c328910f07120e3c77f897b080e468a4bdc3a921ca427497687870e364ad484584ff22de25ea8d1d13324b2125a8c5c6510b5a4c4c8998407239249641cc80d90c425084951497d846e3e3c95a89ad0b8a17244be518186be4ad49f59175879e31828b5cf09029206ca8b2c3e11dbe00aa8b1cd4b1c164d7c0c7515795aa17142e48cd69f2f19441c68f9698c3300c2e18c60a28b3ee427b512f972e170c5d051298a3a147c013901a92f725ec2e18994a247181421785aca23b12e48e45115844203b2521ca4327b1440631b92e31de543e60a38fb8a1e7406c1f4924f044206ec28f807f1fa942ce32884df0c6618dc12883a10832056c2824e918ca20c9419391fe9bbf1cbc1d04db3878e027a571d08715c535e60a38f2299cb17cc9f54c9d813e32f2631c311216530960b880ec983b027c5254b93944233a2589c70327dd1c263368a2d0cda328c6368c2519ee33945e38cf30e12337429f93e1285e0cdc12f87e71d211bbe25a86ee8e23466c980466d8e2230743368711013e318a336c66d013e3272336c35b2206377c8858b9326ca1df43c384b50e161c6c4408b1323e60c343364c4d817207ca60ec711013e30723e1c3db221247443e191708d63058c35847c38a4e31343e1470990661c242938c4d837e1bca336c0ff0cd93026194937286ef0f6c1ad863d2216440c82e877d0ef61e1c6ef82010e161c0c38d84b511020ddc8f980ff1af11c466d98c091b660f6c62646098c124eb425f87109cff39fc38842e1a6b20b82877c35f04360efa86fcf15074142f626291c89f2b152431f8f9499eb16fc67a506d8a223e3a751c22b20b9373e77b8df320ea41c4751906d0076373a857c0d7224542ae131826517850b1616281f4a0d3364c9b8825f20cf04f4820505b9dba1dca327c3c9045645ac32750559de60e72820d30f24861f9a81ed11513d53a467488bc68e9705d43a5503b8c6618dc9734e9184da2d5a002c0051d211d8600287609ae300146b84673800a19ca80fc005269504de00281369fab00149a44fcf800a4d427dcc00522e93ec600292789f5f0014955483f800a20fa7d4c00526292fa60028be897b300145ec4bb7800a2eda7d1c00523a93e7600291808bf300142fc4f57800a462a7a7c005215d3d3600291c09e4b00147e74739800a1ce2791c00521dd31660028c58982b001460a4f21800a514a5f8c00517e13c5e00292e09e2700149e0423d800a08f244ec00511393c460028f129e1300147dc419d800a0672783c00528553bce002945a919f00144674ef1800a468a777c005258d3b8e00292249b5f00146d74edf800a488276cc00525753b4e002912e81db00140764035800a00d2763c00522013b0e3ec92d49d67148427492809cff44cc2d9497d845625f2725c00501724c3ca078e81047a07d23bfc0af0efd2d262ac8b489c7302e41834e2b8b8a16dc5674cf18aa633c4a0c4573800a21340ec92f30902455426c857323160b5c2f64e29800a21340ed92f309020ee48ea85ed225e1364055849a9c270b448b2912a97bb014c27b424984922f726e9c5bf21f10e960029349074a00d26b3c6390fb3001492046e58582451212cc2cd01720964204849c84b300147898035077209621a4c01d01660c1c175d19900ae0b161a481f6848703ec3ec41e187720782021c04305d6090c05086e5058933e600280b9060e1f9c1a6834f261e07d433984d1284211ec260847919f2009c7304cf9805e0b341a442f385360bca670cfa902ed2da61fd841096c7097c8be4aff9ece3f642a08fd4916702540488ed2912308ac2a246658792199487e47e781720c223d4c0c100e91e9ea0c863325e51e9615a8dd28ec318dc9a485c185b20f0a2d7c2d125f20f0431a835f04421e4496a45a789c644121ddc63907761f9a2d2c5a50b4e35342e38cf88b4f17042dd8cf68b4b2b4c57e85b915fd166631a86310c6e16bca028e3c8ae7134426c8d668327155c125857080f710cc06c911d010e131407480eb00f6064c33a807b223a10cc07580d901d213142cc81930b4a1884043804f006e36745b4842902fe1694899829b0c4210cc26280e901b203ac43c857304722f8c1838e61277e0eac1c785a71122384c08f813f0452071a2d3c4991e9a3cc47aa91bf1e9d064e2d285990c42021c027801d16d20a6c6ce8429226621e42d385730326077c96f8509093241fc84f9097237e3f5a0c9c62103ee0d440c983071cc20ee48b14673813238aa03dcf57003e1e943d486371eae007c8d4807b1b3a16942cc8429053a19cc1c983bd1cc20d4492c86208ce71ea47ab801f053a0dcc8d481b1033206ac0d285a50ec2) (q (ReplayFast.packedGroup 6 0x16ac3199478801b01ec32885b5001a134c302842f224616a428685fc801b0034293807b0ca20dcc0aa85b512fa14345378635071a0df41c48eff0a72085410d8f510122048453d909708ce0df47c78101071241cc1c68eff04120dcc2168e931de64284254831f1cbe1fd40c0804f1d5129ee8398eff041216d453d8fc90b5129ee7c78eff08ae37ec3fa90ed20fd29be286897d001a01ec53785b50bfa3e94328824694df25f414e800d00f619440aa84db1f4a03b410f8e98880f10647f484df080d25f60068fa50a72087c53747478ca247bc1d0400d80f619442da850d001a134c302842f224617f42d445a3831e4fac1e78c890b8a2a9a006c00d0a1a01ec32885b50752168c3a3869e8b4714341d4800d00f6168c3a3c5b50e8e3a4c23347478b6a425c84e81550c42443c6d785411f1d17f62cf84668b4714341d4800d212e427432885b50b4616ac9368607115e0d7c2a08f8f249e0e5c1088e408b47401c32886330c6a156c85d839d0e5e087481381770a4a35647eb82ad15c101a61ef85a2801b01ec26d84d50a1a19442da83a9001a15641c985ff10f21a7c8c980690b523d7c83f85010bfa0e2488745fd9bf619440fc829d06e618e48898f51221e0e3c9278eff1f1e1fd42cec12121d914061af81d9067f0f841df400d8a1a0ea484e807b09b6135421e865102aa140419f800d053a381c07690310b3a3a4c84585fd071a0e2477f907309fe063c1e78c7c8bfb0ea431c91131d6633ea2cec5b5214216a492b90930bb22f82006c4db09aa10f4328857902aa16d42d58251200e181c30b845724ae03b48258dfb129a424c0fc80fb061e12b4006433f8af218d42ad9281212612b419f8e070b3e1674818908b21420c642ec85fd0fa90cfe328857907320e74803872f043a49247a891fb25d64284103904b067e40c2280c6510a020a740b485a387c203b2280c35f07320e741ef928289e7492c2354407880e13cc2e28747197913ce3a38ab8880f1d1c20385c525263222203d293154d063e55c85c51979021e53d85c5176501ee0c7835f06a618dc03d863d0be6021c95a93eb079e4afc897418f80f617cc0c781af8a4e0a120c7c07b0be6021c32881af031e0a149f58407078e138c2d1834a831f01ec2f9818f010d10c627884e50855063e4788407050904b62ae8ec480f7021c95a85b500f618dc1af93131c7a0e241be913310f204b40c783d7898a0e1629885390357086c291418fa5be101c83a8d65079e31ac2e48aae80f7021c32881550b6a01ec0c7829b035614441c284c508610e162da8651031e0a6c63041ab8b6a05540d583d7098a40520d5c1550b6a0ea44be81ab217a16a20d5c63317d213ca03dc087256a19440aa85b500f606bc1c281ab053610c4976877b0e8618f420c91331fd24b7c26f84070a024a4c5a64c6182aa4724218c5a90c66156c6a541aba5da1e1c38d865106960f1c0d54385835e1944043838505360f5c0aa85b5202a0554218842b9f6213e21ebc1550b6a3b142d48433072b139427843858b6a16b42d58e871b7506be043851118c223c4203407b810e19442da8e0b1cfa18240139323080e01ec06683c7069606bc268862109364e8c1ca41af810e16d43288e0b0c124c8c203807b019a0f1c73e834b077e0a6c01392b5035e0e6c9d781911f220e141f784cb0c3e41320d7c5b50c124c8c20380cd078e0efc73e81af03520e1421585a8870b03a406c81550b6a49447f486211d8e169c0fb80b317c501ee2da86511c16182401380871cfa4ad4743807b09a2125a03dc29b0b6a19443049323080e009c31e815525da033484e90e70ef60f5c1ea83850e863c7c03d90158b523b16319855b1f9d01ee0bf80d9083249447f4843121d2137c03d8fb10a0238d48ae8ec49d0f05542da85ad0b5610c4319855d1f9d39f61d4851118c225f46b484069c17021c32881550b6a47242d493bb0c6615642ad9323080e31846a5cfb109ed31861d4851121390e5680a83bc848f0ea41cd821f19c1021e04385f32302021c2f98285080e17fc9f59157048e4ad41e783c70a4e181c3028155072a0a6c4bd8a091e123ae4055847d006a2dbe0a49432815714840e680aa92f7009c1df81d9015703b426c80aa880f339c2e190628157126c28e80ab1fa90e562848651010e17cc9f583c70732091c1d08199050a149c2ff86050b6a318401391c904a2229c319851d19cd091e04385f327d60f1c95a8651075245d40b4c35f22c20efa043c1690a4e40542da865102d2063c293850912f614c406680870b5238f431982470a724f546309135145d091e32885b512f614240b4818f010e16a429392b52526055410a821b21de28240f88149028617e2043c4c5086614e40108395080e035410a808703730df40dd418f8b5a16ac2628dba82d314244bd817f256a19442bc83730b6a4bb43c3871b031e0f1c06681ab053a0e241c7837f1dfe06e484584ff02d217242e18aec837344cc20391c91fd201ec06c80e9037206ec1f4912d1b0608e20d5c5ad0b56156c92c8e86831f14244bd8651221e39f41be818f080e382a0c7c509221e25ec73e837d053a19442da85a90ab243940c784d10355063e97687870e364ad42da8621066e47cc0c7940f092e009c504418f84f21a941a8818f077a043c442824721562a8a0d5d2b50ca2) (ReplayFast.packedGroup 6 0x1fd4a168f011bfa42047a9859d1f21032632881550b6a1a7c2d593130c6615741ce872f043a05dc09480c90c4247ec76f93768193380c27a406580f6001431e83a90ca216d40328621066e032471e85a9073618cc2ac855b0e5e05a437990270cb248f43c3871b18e647cc65440c982aa194403d80050b6a0ea400680650c420cdc14d863d085a167c09b82370372035436a8325009e032432c877d0e160c1c1c982d10582417c17d805902b604f41cd822306a606fc9be83b5010e0cac49c430780f600140aa829b085a167c1928651075204dc0b48e0702b642d427b877100a60c1a0adc63d0cb21dec3a18419000a056c397838d1f2e1bcc20384df285a14140c7832b84563f92192cec71e41013e237804f09f106e60aa865100f600141d485b5001a0a6c032842d0b3e04dc14e86210c7a3ddc76f870519c209e41cd835306be238c77986f300b204f49be89e4826f440431c839b1d8e1cbc6708211233501962da83a9001a0a6c14e807b000a19440aa84d5015604dc71e85a9073618cc2ac855b0e5e05cc24686f3277e00d497184f70ee20ea40328e1c826f01ec1d48453221d019651a8a550ace1d9a006c65123fd00160028065044200343028538801b01ec09b829d000a01940068155044202ac2da8651065614e421784c10b5214c4319852303b6168a032c0050a4e3f2403d800d026e001432881550b6a06e406c84d3085e130430486211c7a16a42988be30c66148c0328325066e18f41a483bd2746126c51743258c66148c0e89421064a02cc2fc40658c660a6c2da8de103d24534730806508d506e6328807b001a04dc14d80050a72085410d85b5037218841be83370c7a0014877834886fb05542da81f12336050c2fc93ed006906e603d800d000a14c409b8539042a087c29386510b6a0df42ac88790b5214047af84530372101a1bec07b000a135409b829d0a72086c10a829b277e28bc30f8c5d0e2207ca09bc005026e08842da807b224614e2192c55b03ee475c0a485f8826f16d403d80050a4e3f2489193130e8d02ae26984db01d9001631e81370cb21e1c38d80ab000a0f1c2da93eb0be6188419b83f1142502ae1928005071e0dfc1c4829b053a01ec006865102aa16d405585590c1217fc2d48f091fd244441be83a500fe45aa055c137000a0c9414e807b015603a453d802707d102ae09b807b001a0c94002837f05360a7432881551e1202ac80d815512fa147c8cd8fd4826f003403d8325000a0e3c1bf829b053a19440aa85b509aa134c26d80690a3615642ff81372325146e80d83c702aa16d49f58cfb0be6102c09bd0f308a616a2055cf0b15d5001609b851b00f600344df832505360a7431e8155000a25ec0558b4d066e0d2632c87870e360d225a6c5b514de18821a4ca1323e62822055c349015525ee23c8a7a81573ae407680ab1ce611f401a4005945e04dc4df800d00f619440aa85b51d720014302842f0b52168e2fc807f08d50016006813706923ae428d832500f626fc14d829d0ca205547848a6f0b6a18843828004869305c42d1400582aa16d40f981f7029217e400285a8826f146c4df832505360a7432885b5026e0e4c2ff919305b6188417d849e826f28fc67d851b064a381c4df807b0ca216d409b8605085e18845f18e391ab225ea09bccfb0a360c94703807b001a26fc14d829d02aa3c248c280ed02e2088c1a4813714df17cc23641378b6a188409b835086930a740aa918501da072414d8651296616d43108a6f06a104de0aa85b51c7a0d2409b4a6f9c0e31741be861512f705542da85a9069217e228dc9bf064a0a6c14e807b0ca205541af8a6f0f3a146c0138a2f14f625ea28dc5b50ab217fc43c85a91fd2146c1df4a6f937e0c9414d829d00f629bc00644ed89da34ca575c119005529ee302842f0995046678480ed1dbe0462537c65102aa16d451f8cfb291e29bc30485ff0cb603b47398f1094df009ca10802a937f01ec00684d509a60c9414e815509b603b40b88cfb145e168e0e6942289db1714575446da8da168a1bec42d09da3fa2192c6510b6a0df423683c712fa0c946728620864b0f1c2da8325169925f61e38d19019911b6006807b0ca205542da846d00fe2f842cdc39903320e82236c37d001a01ec32885b50b3626fc1a5846c8b3716d42cd897d0c2a4c4a4bec07b001a16d41be8651069611ba2cdc07b085a25f431e85b50cb21dec3a186510d3e29bc1be81550c4217cc303859b0b4642cc7708fc31e42317413c842114f6127c05a89b294f7495c28e497d80f600342da912306fa05544be860714f6020403f80ed02e223445f0c9bf085a3bca53dc07b001a0df44be807b001a16d43288be1137e374453d4be18ca20d2c236842d0ca20e84946816f09d929ee24b8cfa92fb16d432885ab262625f485d4a6f8b6a0df43288a6f078e0f7c53d8b4d99ca1a7c2d58633225129ee53d8aa7878e339253dc5b50ca21a7c03d8155224618848b28a3e94df16d4328835f00f600341be8d6112fb0e841a5819908dd17f618d8eec86fb0df41e38ce50b6a194434f807b09aa16ac2d6863324ae51e21bec07b09b616d4891800d0ca205541be85ad137e181c61283a086fb01ec26a85b50ca21a7c92b837d0c6e51e21bec07b09aa16d4328869f24ae136c006912302aa0e840b880ed0c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c38c839a8ecf02940b944f589ea0c0238cc7670fea289c5388a7b15064ad49c58718950705542da866905763b240ce4a7b8ece00143364a278b6a3a743b38a2694e316d474e8767000a19b40158a27944e17144d74719800a30842e287188ecf4a743b34a6fa8364c6c6c98a9694b33c4c182834d07d51d9e2bc87669487125c6028531004d26fe27b81a909e126e6a3b8df9089242224d0d08b089237ea3b3c5c30ecd245e48b891506ee244a4bec005135125ee5469201151d238e609895324ea3002408c63d0cc11fd63fa928f04be001447192ed0b921df437d881091c72a048be8a9491a32a8433048119836364c5de47f5800a09fc40887f51842328432c877b22122e4a3fac8110af21d9e3b385c90fe920462e285c3158d1fd695a87c9a5da1dec8848d9f221612d41e987870e361c0c3be86fb150a20446c9905927de411c1f881fd27291d9e0028a990b9230823a3c6fb1a6d1c660028a910b862a62388c05500ae07da382cf0903ed1bae0738ce08d6f0d7c76546798906167e29387c88b3b451c233451b8a1a11ba15dc01d085616d476481550ade18cc3169144810f051c27b40058b3a00140aa85b50a36167c04392fb1d9218cc31690f909ed021e15d80050b3a021c304ccff0b7e2b522cfc42b0009160e8eb8cfa8a370aec2ce80050b3e160c97d86330c5a182428d84f68c1316d496d929e8b3f1674002858309bf141c26f4583800a160c2ce459b9c6211aa2c1c087145d064e05d91b918a9021e0c992fb0c5a18cc2da84d5270a4b6c94f85830a1a021c237458382aa16d42c18bd90a35064e97d862d0c6616d493d84d50aee4e1496d819308de119c214859b0dd6127c17f8621098e347a0c9d2fb09aa16d42bb938502aa167c0c981b11c5a168e36c84968b3f4bec2ab855509aa4e140b7819b006a38b402a86d90931167615d8005014a0e6c514451b8252054402b842a8a0347e401344f5a57a0c1226fc5b51d9205542b786330aae3f3a0c9c635032510ae2da857687eb37ec75481871f1d064e3168192873717242de89b883270e740c9839a871f3b242c1856f0693155c7d8432b89b21344076419383260cd215dd29d00090ae606c80e904710a7697687870e361df438583cf02ae29c48f9418994861e72002c00506560ae41af829d06920e24976822b0f0a1e1c33c871b071e16fc6a18a590f3a50341e3813d07ea0aec0c4438f800a0a7415c8af3136e1e741e3838e853b001415c85b70b8a4bb43bd910915ea4c843ce83c705390cae15c8005065610ac2df84df1a76027c1e3879d1a85137e002832b085616fc52c442b800a0cac0b98ae3136e0cae00285b70b8a05cc990908715c90ae6002842b065617cca3682b8885718f419585f3000a16dc2e28aad157e0f3c886440786fa0d241da85bf254d0ed6555927515790cae2da832b0c420cdc00283b50c7a10ac2df8ccb080e324a215c63d15562af4203ce7123e50ed62db85c5155a480455f438f813e0ae2195c00502e61354195824706fb16dc2e28aad124649d455f432b800a05cc26a837d071a2e941958d0a836b06d429482b8836b14a40da438d836e33f21c4cccb0b7e2af213dc033004209ea1bec00502e613540dd4349924216fc4d0432b8b6e171457a42b995da16fc69d429da3c206d2123cd130b7e2b620ddca35036f16dc2e28ada836b16dc577417395f238ac57c8cf51599012e02585ec82b3138c0ac41718a522bb209bd1bb150504b6040865d1c020ae47ee40819be60ae47e8407f8ca20e641cd829d02e648aa03dc4e30c7100360da83810379001603d8005001a0204553807e81930f1c9f5407f8a0e19440aa85b5026e05c4109807f025a013c179824680ff141c32881550b6a03241c4837f037606dc7b0807f028a17e42d440c98a0e05542da80c8826f141c19581550b6a02ac3108349026e119a1a4c5b502aa141c19580ab0c42448c7bb846e865719440aa85b5053a032609685aa810301ec002800d0a0e05542da80c90c2602040b8832b08cd020603d8005001a032430986050c0e141c0aa85b501da0204237432b885a3a4c4688637210a3bca123c5a9085a0c92064c00d00f60014283865102aa16d4123807b001a0014064829b0a0e0554216842a848f04b42d4413785360a74216842f0b3e3ec476f87051eee0c9413c8058819319440aa85b50b564c4c31983a1210a05bc2fc4065a38611aa006c065078e33940064087a496127a032c651001a0ea40b48a6e801b019400683c70a4e0332006c3a900ca19442da800d1c7a16a41cd86330e5e087c9858530801b16d41d4800d053601ec002863d00ca032431083370ca20554216859f026e091c31b835309ee04f49be80871fca26b42e289e6819319442da84d31f4a14c429c84e3043e1c642d4845309e1019603d83a9000a19440aa85b500ca03ac07484d3085e182453d8e3d2776009c1f4839b02ee00740948f2280cb18f42da8065078e032431083370cb21e1c38d80cd060f14a41f8818e82b72aa4a1640c980ca01ec00283a901920e3c14e863d0ca20dcc0aa85b509aa136c055806903f2084c10c86f302b616a4319830708c213dc09e832b1e0237f48408f531f221ee42ce432ba6361adc63943078de60c1c8e187f5285a4272183c63309e9088e31981b997d213da0adc45708a6) (ReplayFast.packedGroup 6 0x55408c80ed015a0c248ec807d0a35166600281550b6a072c06483bf0b3210b477880b323320c223e4c329053e092c1804545825a00142da818f074607341cd8621069a1514074842f22460fac2cc8a7b06520ef44d28fd120d6159c67e45458b6a04b43108579073600140aa8edf03f21b5c98985ad085a495c01289a507ca1514838906f1ffa41e422d831d1be603f4776402582aa35440e582fb004a36bc0f946d78b6a18840aa812d1dbe0d342bc82e5000a0ca414f8255006608fc6a8848d134a0f94838906f20f240bc254907a8b0719643bd910911a1063e096818f073607340aa8faf0062160a113c367087506be018801d08aa073c1b38fa90786084c17e81f2831f0e3430f812d073607340aa82270be6181c67d81af031d182642a8c5c800300046f944298df6442453742278b6a00141d18429044e0b9430489a507ca41146f9907906261b5c83546098b6a089c26984db05ca055427691d904fa0bf41b2824b1aa2380c076904b1bf641fc18586d689db007c8cc871118ba096c339442985ca00142da83010652380c3fa85ac860f477c6c98c00844f115c21485ac839b04b41cd81cd09b628bc058849e839b00140e680eb060e04b42da839b044e03a426983eb09da15dc97d8635057218241de82848c13417c17e8cdf093113b62768307800a073407480eb0b6a0e6c1f593850c0a10bc8918e3d06520ef41834227800a04b42da839b039a089c30481d9000a04b41cd84d3057205547d78031003a03ac07483eb08560be47898285800a0e8c38c80cd1f0a15048384227873604b40aa86091f5e007405e85b5000a073407581d909a6188418483050be6132412f8227250e001431e86590ef644243be86fb050a29bc2df8d348c1304b42da839b039a00140ec84ed8c7a18220ecc4d301d618148918621053e398c82b41d783b2075c290863710d5075e0ec8522839b04b41cd800502aa07342768faf003a0e9c8d0815303ae11541b383c723964c942868bd1285a03320ebc4ed07364e140eb44ed839a00141d3850d046e3e3c4d685c5148110ee76f82f91aa10736002827f025a0e6c0aa84ed1f5e07340eb8455078e3e940028155073604b432c877b22120e8c7d78031087616d433482a327d6198c9438d350afa15ec8004455806200747898eef0592075407641d7800a09fc2da839b025a19643bd910907460f940aa8faf006210ec33482a3003a1c649f5866310ee17cc2938d351faa075c31084d5250214720ebc1551f5e00742da86691faa00c41a68edf08aa075c24685248e33001442d85bf1541115626a857723da127a0e6c1cd09d9038e2a887190c0e038c22a4719844e0c12276c00504fe18241cd812d02aa16d418384ed1dbe03b430382c90c420c0418284d5257913b61cd812d060e001413f86590ef644241d184ed0e3217cc33083c70f911c6617285b50e3218843ef87f588ae4284825907f1bf60c4c36b47c9a836149c3e48a828fbf1c64229862089db0e6c183800502fe16d430a871909da10b41d5800507461f7c1e38219043a027c7a88dad1dfd1f7e012821b221d1f2601381d915121492276c307000a0e6c2da871908a6116c276402582aa16d40129313077d13b618387c9078e3e9410c809f004e148427647c9873616d40028719085a05543e48025865200948f447c98b6a039c00283a30af24c4c4358d51077e009c70e905f0ce6125c57f8d730fbe32942b387c8860f00141d1812d073616d44d2854527d617cc18383370c42380c194830104963172183c9a5019a001413f86590f0e1c6c18347c390d64c1a38cce3d0b5a0ca46a846098712001432c877b22121c0c30485bf0b6e1c6454c4609a64234a22a2c005134a488a123d1530a8906de4f58baf173a2c2c4028b8a836b16dc4ca4193836e091a096c39b032606d4096853d82aa4bec15d8633010e3c5a096c53d025a182229ec1b503260e6c2da84d50aee101e9e393ff25f506d60c9802b0a7a04b4203800500560f943e1839b0a0e2e9429881b521711f0e0028bf90b6e216a29ec193073600ac002812d071a13544d283e50a790e261c487678b6e171455f419383260e6c2da876725f6155c2bb82bb04ed1c661e98fe10bea15f49f789ea832728bc096839b0b6a135438c849f0aee01540c9412d8fea00ac1cd812d270a245c4bd87df0c8619643be870b0ef61f0c4408d0f05862a5a4bdc7df12fa31d496285c514f1245e3fa802b0fea04b41cd84d5093e46149e3923d210e4e142bc80050b6a4684235914725ca0f944d283a7231246bc71382790102245a096c12d039b4e141cd418f8156073475994a0825b1fd4015839b000a0f944d2818f09aa001413c83a327d64bb406690730be61dec7018461025a1c0c1418bc927de25ea0c7c7f5005626942da93eb25da1e1c38d913b013e063a29ec005074641c429e80cc952f51d44be4a838a5213b253dc62122da16b238cc5b51426289c38c4a71946a17144d84a2987a6027a22ac5510b5a11543104a27a2061e1c38d910b26220b4a4d2c005154217145fc497d94ce171459a47df800a1f7c61647f587364e143b3c767134a17144e747678ece17143fa91030efa1bec69b89e68feb00144fd476792fa26dc96289a68b3b135491e88f10b391c66002943918690e6e38c876707361c64514439b8e32)) (q (ReplayFast.packedGroup 6 0xe6c00480250a7a00042da804f00ca064a027c00107360024012853d09aa064a012c00100120e6c2da8025009e01962ce923d0a0e127c36c84f2809f0014000812d0b6a0094004839b02aa013c7d78ec909be15dc00e823700ca0d348f6807d07ca0a1203ec2f9003a089c0748a5880cb3b2431093ab2342166a027c0010325009630f80650736135426d80050746013c95e80011aaa002409682e5087a06bc0dd84df04ea08dc4d691a11efa393c6d08f711f0e011401240658c3e04b41cd84d509b600141d1804f04be18f4004815509ea0b3416480ab00ca3ebc97d84df05760754205823723423c8c2989189120a04f4a5a87b880cb0e6c26a80010375013e000839b09aa16d42bb81ba804b0c3c37b4001825a00041cd93850af200141d180250c0e013c4d283e501c5013e01286070be60024096839b270a019400285b5014e1854027827d00fa453c10c879080fb476413e82fd27f9013e12f827f074601449bd894d0cb21df4214877a804b0194027812d000200141d1839b270a00944d283e501790196004804f025a000400283a307364e142bc8065134a0f940818005025a00041cd8009009e01941f283a3270a26947e8843d20f201f47fe82ad0b96159c835407d800a04b42da800107360024027806507ca0e8c9c289a520e241e4254862100fa0d3c1a6857905ca0ca414f90571c7240bc0178033047e157436b86e701d210bc2ec817d0b5241bc317849123f23fb428f91a1274202046e740658b6a055401286050c0e185474b8301016602b416680ed033a3b1c21684f71fda0192012c5b502aa18841a6815b014e448c2d68edf085a0092053c11906520a7c1f593fc809f04b4000800507460e6c9c28579009e26941f280a7017a040e30380e38c2a41c417290450f9218240818ffd047e0c3c0e440bda0e216d421e81550c4229ec83c834d069e47b417c916d085e12a40768e65205e3ff40fc808f01ee0c640308696814f029c3038005025a000402783e507364e144d283a31fa241c42bc861505ca41143e4860902060adc7fe823f0379029e002812d0b6a000402783e500120e6c9c289a507463f44310834f00fa029c2ce850720d646842b38081076a2482053c005025a16d4000804f07ca0e8c1cd9385134a41c483c84a90c420d3c2bc815503b21b5c05e8edf1ffa39940fc831d055a090404780f70ef101f61a690791fa24e142da801f014e47a4730906f0b5a02dc92b404f825a0e6c00281550b6a063c027916d224610ec03e9312809f063c30a804e80fb18540c7404f825a063c1a685b500020e6c002815b009e48f4521807c809f00042da812d000a00240c7834d02b60d3c1d1839b270a05540ec86d71dbe16b46a89257059a013c76380e3234235cc4d8404f887a00dc027850708b608dc6b989ad1f163e3474f8da0831f00241cd93850b6a063c538859d247a141c01387710a2a13da0c7c12d000216d431086070c0a0e6c9c28155061229c491e80b1016e063c076415b8c6e18c49d3931280030e6c0968009000a05542da800104464e1430f861302b61f24194829918b9056e7018bd70b55000630f8000814f007c17191e920d640bc7fe85670bb20ab457d4001800a029c09683e507364e144d283a309aa136c2bc843d0b6a00040ad41c9856244fa000d2bd208a0b9427a91d9065201444a6800082b70014053812d07ca0e6c9c289a50746411426a84db0af210f47e882b702b506f6187913e82b7411417284f506120ca43b5800180023ff2053c39b09a6136c004812d270a056c30f8613014e13b413e91d9229e092c0f58e0309f1029e309861f02aa088c180830905920b3405980a70155056e096839b001200141d1861f09a6136c26a938502aa16d427a832905920b340de8d5904fa014402b937b129a056a0dec15509b6135427a832909a60c2441c8fe7017a1dac972801d02b714c40de89ad046e05e40ad8f90837b141c53681bc831f009c5218ef110d505b676380e302a23c8a071c50709e1029e0aa85b5033a3b1c216840d1c7a3722004c00907360734862812c80fb009c86087c28013073409682e5073610f400281550b6a063c1d1807d01c63ebc334801d0062002407580e909420fac788816d085647b438c90711cca03dc05384ce82db04b42da818f00fa038c0e6839b02aa3ebc0188005001203ac07483eb0cd20074788863d04a90026002812d039a063c03e80e3073605547d7816d0062475c248811b07460f941c6834d1dbe07e40e4846d23da07cc10a871920e241bc83a8f4b00123992236c5b50aee038a1c6c12d0b6a0e6c002863d039a05547d7816d0cd2095615183a30c4217cc2c181af800a0f942df885b1ffa0ac4822416d806200740e783671dde0f0c12d85b502aa182c9838a5f0c42084c62c81f281c70e3403ec005025a16d40c783a3039a0e6c0aa857900fa3ebc7588669251e007401891d7091a038c1a6834f1dbe47a48f6822703f250fc1f291a10a1a37ec8499007212e41cc07e85fc81c74a3c1cd812d02aa3ebc00e85b50cd23ac400283a3039a18842f98607053e09fc29881af07ca038c05680ed02da46844a6858282db07240b69422835f00c400e8f1114be06ba03ec07d0c2a151208cc329053e09546a8407d8a8a181c30285f3025a063c0e6839b00fa1664236407d8b6a) (q (ReplayFast.packedGroup 6 0x2f40408caf196e052c67c8b6313d510ee6ce8dc6885f19543be87630eaa10b2119c2331d7910b62a5831d26d9103e72e8edf116203b21dacfaf01490dee96485db25860c6437043238eea22ea179d2fb09aa0ab42ab91b3093d09de05292fb09aa0ab42ab93c7281e09da155c14b0eae0aac7d842bba212288205ed38b0179046636c8468817b046450980bd13b6049600086430caa1df437d9371024a364a05eca1313b6000405e8a1885570d941668193878635448104119823202940c941b7a4c21a8a08cc19302320ab412f917d1759064e08c8193000232d432186550efa1d8c37d83230769064e6528119810204640a58eb725ca097c8be8bb082330004040814b0232064c64e8bf900564bd46614193817a0aea08cc2f319550206000808102322a7460b895703262c9c0db89ea8327020408c89ff010204644f58c3701020464432842d0102046454e88a31891046608c80810002190c32a877d0df627ac6c993711376097c134813d148a3adc52d41198556064c00086430caa1e1c38d877b0e061df438586fb010227ac1bd80839b26000420780831a6e0462207ca730cca2aba1bdc02b055702044f581930102000432186550efa1bec3c3871b20d21dec3818add07a6020a0c9c0010c8619543be86fb01022b040c98b4b1a6e27aa0c9c0811142064c666842d196d064e0408ac10002190c32a877d0df627ac071c2691b250206040819311fa02040c980011226038c49586570efa1bec0158937290a252a0c9c001055602040718193135227040db89d685570dec0c9c0e30102064a0dbc6570f0e1c6c3c186db0555064e0db800103262a545c486570f0e1c6c3c186db163a0aae19e91f504c60afc0c3879e832700040c9802b036e195c3c3871b081e0aac5818de317050aae32b87870e361e0c36d877d0df610bc3cf91df162e0cf415591f4885f195c3bd877d04be098c9478b25162e18fc2a78f1a881f299453b829d151906de5478b851632000432b877d0df652140158bf68327064c32b877d0f061e1c3aa86fb0db61c6c0db880b26da2c8c5c7833d23ea0dc4155c187057d06de54c8a65017e29da0c9ca8f170a064c60940e3881e02040db8001074e08dc0718f8f05563e4a207c081036e0004200c9d713f6064c4d4437b810227c20dbc1b7010249cc2168267984e431405241b78102000413381b7186a064c5c441b7800202040db82670cae1df43b1837b00022e3c31e8323170d0dee45188e3259e31041e3840f1859099e32b877d0ec62a642a58e1b04be05f454941b78102215c00081b7182610b460641b7951e2e140c9c54b04d2386a092c25f027a3ada041c6431b2619dc15493ee810302040c98001010604920b3d131004d049611b83a7024a097c0db919502cd06de092825f0c8619543be86fb1b26276a092d28f046e0e9c0db842f024a059e706906c824b08dc1d3906d0c8619543be86fb1b26098413383550ef61c0c3c1875f0f4210ec2a782890c9a16341bd8125080213f43e0816688770d543d091e71df910be11b83a7135a41b20dbc3a70a22285404289008107064c2e980810002190c32a877d0df60e9c11b8f93010638346c9818f84be0ab2041c0810002064c2e983a7046e3e4c4d682ad270a0e9c6aa8dd71435020600086430caa1df43858193085e00ac040845504be465421d818f0056000432186550efa1c2c1d3848d036e1444041448d96ee00042e99385206a35546eb888e88db053c0a38f1688ab064c15680a4810310bc0c9802b0002190c32a877d0df60e9c040825f16ee364c5ca8b07058640d481882ab8ba61442040c42f03260e9c94784550102144c7eb8ab70556401c15186a51ab600bca3d8179125e1b345a140818002020222ac193055a115475b8575029e051c5988f1688ab000432186550efa1bec5d58ca926e2138c09e9136887729e47518910885f064c9398001085a0e9c05280818ba60202216c0a50ba60ab47d7866904ea35e2155c2ab055237ec456904a885728845ef4193a716064a17fc2b50ded020e1d386cd05fe4c7c8c480832515064e0c98a190326284c0008193017a276a0c9c0010c8619543be87550df6064c2158abd168e34dc5d9442ba6da10a65348d7504ca2c1a0c9c0010c8619543bd8703074e10ac55e897317660d5465e864302c60dec0c982890852332a215c0010c8619543be876306462eaca138ab48853058c366874f1e05103e4678340881700044fd89c1017e275a1daccb5168237bc5d6439b888637fa1c6cb89186a02fc58e4323a86a152c18ec25f02f9021617f80850d990bfe366817b231208441fa42f3817a2eaa15dd2e51761038e07189f0805300a422a42b786463a420b9c1730b490ab62e98576853f157417941e18432078214cc11524e10a3e01891d6850b02441474255824a1382120c05d231d089e01e91b6844717146cc41d986263b020eac4471e3107369508bf0800f0c740034067a542019a0e4cb3117b106f69508c1483774a8478941af817e152c58f8b170c823c6a0c9d1890e95063e4948805127105f671c8c3b1d0104b6207854d0ad104661e48b3882072864115890881c708ac47e40bd8cae1df437d854b20b5029e317903a8103143484f407d986e2e2458e88cd17f9013e2ad842d09d221b2012c2ff262d002609e92e48003) (ReplayFast.packedGroup 6 0x21043198a7493eb3f842bf8d9e93e30b442bd49d39202274c03e89f1139a01f46b184e325e6149c4208573165127c605f89e51ac6138c2b991cc83770b640dd49d78a4e1e9a4e9ca13271627da4e0cd63135925f6890897d059e3f524dcc0b7272526b6240912b1c2618cc71449a98902138c96f884d04364f5a4d2c4e312fb506497985f3285125ee2948a48920324bc12f890122fa27d2480cb8717560f4c480492f8b6224bc51a46a586ca1a924bcca4b23c628324abc09f187924de3cc8fe0925f277c45189b092570f3c9674917a5a245ec1cf49138ab23c82480c09f17951a962b092368abb157435245158abe145203fc36300fd095602f82548e0b467c3824259813609621d2d383074923f604c8bb6844f113c11348ef83f63db2471c20f0de523461aa8357151923368de92f8891744ac99d848a917721ac29c48b18be63a9226fd13309bd22b659188951669228667e88a31791223e24380268b634a3c2d8486da636502a2d8c2ad014a16c2432c3c7066e031242dc35f1bbe0efa42bc3a9213d215647892e51f6214422d8c77113aa0ab431e86550f061d7c50f8a39146e39ec51842a98b620aa46dc483989c64b9494d850c88db18cc23684f6900b18cc79447f597ea15d2162c01d029e0b12352c36124a50b8632886a505be446c17080eb207501360d3804c8fd314c484e908b212e37ec2238ce68fbf087c37947c998162e1c7b98bfa8f870b640ce47c1821e0c223d2cfd71bf60ad482547a18ca601ea3c8d0df077d126630e84988ef340cc90347718b6a23bc000476b9ae6452c42245358bfe0e4c43c83290a6a16b23adcf17203d097631c825d1d8d1d4e26a84688e9f4c149d985ec855316c46e682a91bd11d2e2ac8e7e8e3311ec076430f85e24b4c9ef40dda096422c7c7907f2126401c7348eff061e018c25580dc8dcf1744310402580aa0092370c64306b64d9a36bc6d908cd06de97281b68d9b3c5c97d46c18b6a49ec00046a3935a3e3a34bc32b0c41193600f80ba8c13406c92781f28bfb10e42ad4569884615a22a2c545006917e62f585ed0abe122a2f8d07d00a6435c05d849701b23dfa2edcf570bd515167ea85448b4b16946c045d9806a12247d145cb8a92162a2d2c63312f1046608c84968b3f3cf42cc90fc8b370b0490242c786b60f249b241c383f604840e186c1058d166616081bf240916261158a1c8b07135424f457f8a4e17cc3d3457b877a35441f5448d97ea12322bcc57907b60f4c627457997f60f3c605456ba7063f5428f44e983a613a424485228ad315242c487530ad5156e317862d0819155e2af8fbd0a29013602681ad03ed15363f4845127ea38922a2c489081914f670790b7088e42c2025c43527664c14075804a8a3751bc2f4451588fe17ba289c4c10bd91436985851e89fb3eac2238fa689e7091437344eda60a4ecc97b43cd879a13b4225844d1c6d13b6717844f21d513862ff887918120e4a26fc5ff16910e7686788a7073a38da246d1330919136e0b9909e885f10bc6e3440b8a62102a267c4cf0afa15fc84844cfa00215ec806448da68617c200cc3930032175222ad08b1d5a37ea217d001088e4012143ce19050e3892205cce7213910062f585ed013a1f621e6d0cf218e114470b43af875e4fcc6df82af1f950ebe7fc87a51f750dd683a8f0106ea40221cec44d24b243aa1c6c9b907190c76695831d209237e21c6cdff2136111c847431da7f23842183d091201a15fc853426b866a0e72133c75b0ca906de75b8b310bc641f402a8f23162202ec06c810b0926125a0d7c35f18b63bca092d32d0bf23c82041c4830b3e4772040c64116cd01f6041807d13fe020c03e8081186e052c9728c4280fb06bc09280830002195c3be86fb060e27dc133802b00fa2e248ef8bfc80fb020c09281af060e27dc000808104ce00ac32b877d0e161bec0bf8b1d181a2e245fe807d04d60d5c8f282c3075e047c0db426784ce27da183c0010106195c3be86fb01020c1c18e834704be275c4fc800980121e7a1a3cb311d6e15d40a2814d1e2d0c760a5802b1d6e4b9412f8b8d23be2ffa183cb310efa1bec5888455091a3ec409e85550aea097c1b889d6835f0c1c04180810002195c3be877b081600ac1c6817f02960c7438586fb035e2e3c5918c01223223341a382c3023e49740dbc13f079a06da0d7c1af25ca2e3218ecc13035e2e12183c125010602040008401063a133c32b87870e361df437d814b0c7a4104217825f171e310497a8306863b195c3be876313ee30d42a5831d1c35133e32b877d0ec6304c2a58e1b063a27c2246c48d1d6d11560a58e81281e178c97290d8824b020c0408c2713ea052c9728c2a817b09fc32a408388aa02f409289eb0c86000432a877d0df61e1c38d877b0e061c2c0418b4b1a6e2b0222ac0bd024a27ac32180010caa1df437d8d9304be0d547cf813d08aa00ac75b8a4488ab02f4092845513d6133c0158a5b000202fc4e944cf8c86000432a877d0df61c2c3bd87030f0e1c6c0414455817a333405e81251696000405f89ea824b02f422a89eb099e049452244cf817a11544f580010c8619543be86fb14b6038c4dd4455817a190c00084550caa1df43c386fb0e36133c83489ea899f02f422a8643000219543bd91091442341a248ceb71622123613a8f2288ab)))) (q (q (ReplayFast.packedGroup 6 0x228c56b440989c221e414f842908121224534933488530a7c32885591b0210a4880807b14d110a62ac8d81118619442ac8d810bfe138c3e48428853f15646c085ff10f20e4ca0c847f053e1f246ca88c30ba21d2a461d2e312251f262ac93310f910a7e43c847f0ab217fca0c8d8110fe0a7c3e4c2c5064913865368393058217fc2708329006e1a7c98985350c5e2e9489a85b9074e0f9446187c894db17442ff839306524cd43a5c62f0e9529a62e891930ca214d252fc27914be4bf452d4751a3321d4252fc02b16ed296e0528278837709cc0dd8fb1092129662c99342949710fc90444b18d561c9c27f84b11b6a1aca187c33d061d290e22884451c09083e0fb820f03e928f672d83be8f83492c3e0808a946f03b491a8213216928c602e80631bed1b4607893c30da11e8e3d191fa800f37f47c89009214a423407c800691af235c49a47798c5e1de2234c4ef08d1289e80084b120110c5600283e6848b091418a86de85274d84150829301ae13d23f5d361066a0ef2143c2870fd5111e334922f00690a1e1438447089a430a50dc6331c663b1a197c32f0285083e107841c8a0714a428149ffa4ce1b6421b84050a3927de36c884f092d0d262e992fb20c23b241a447bf89021efa281c6470a0527c6195849a8a0747742818e7a8a9b15348704929868e16c2487c5532831238e5fa856e915f01440cd90548aaf19442ab48a18d9e046243fc6510726365434f47df93d609a43ef4137826e46ec1328b0c8fd3039c0bb47df93d609b453945b38b66243c13489288eff461c2f1441f883e198a371c6e311c515a613685688ef318cc31b88ae8b731cbc3ef860a8a8b4b940a781470fb215122b4c5b90ad11d26971819c8e33138c8a646d7872a3c1c0a784f88d1b44cc24e466d80d200a2332d2f3283244844269333043635c2305c4e30a1916ce136941c8a3712048aa93930a36007c86b4557a5de04a43a444df827200aa21ac35f024910a626f887887d7158c2144389859e0e921becd9d245a0c86088849e86371b5c24b42c581660b1212bc8a115a908ce0a582328463039c074860a8377145423f82fd0939050e1f490b48113026c95c403780fa1d9c04480b9006e4ca41a6861513e218d496a40378ece022405c82e50ac60f940a184d509b219b42e186190c3e1f9c9c7922d06520e8c05e894d1cda41dc805904f006e0c6c34641438ece503c04440bd817247643f3408980fa158c04484d5017a16d42708172817b1d9c03e808909aa136411881390fca0c8430f8613017a0e9c0458dff209e0e9c2b182791fb60ad409b40bd8cb604e426c84d109aa02f40dd814304ae10d43198635266a234c28490f521ba43c481285851a690c8630c80888463022426a866d0b8608c41f28563074609e483b8fdb165209945504231811213542b1876700fa134430785d500320ca411880a7266908c6044860f00fa158c26a85d50ab2506433685c30b65050e2f485ed04b63c240a18b6f0fb106ee4fb82310e31022603e80890b6a05543b3832106fa0e4c2ff825b0cb618849e386d507d606ea1bec5c50b6e16d42b18388864301f42da85c50b6e1d9c2b1855706fa15641c985ff0c42506436a8321240e457c5dc81f28aaf01f42da855707130e245138a9a8aaf15641c985ff10f21884a0c847b0daa3b8c807802f0efd0e369e38a17037502263b3807d01124f1c50b87670fca01f40dd8139078e21fc06640bd8ab20e4c2ff887913ee096c23d8f088113155c1d3876700fa02f42b186650cda0e343bc8879278e022428891330fd11de62b185d513fd19962ab83a700fa286c03e85590bfe174431087790b05155e2b18a310cda01f41d18665071b155c240849b10f236742ea838c8ccb1d9c03e83a3146202f433283930bfe0ca43a5862f266a14c41f2903894631d9c8438a3100fa15642ff94190b6528c61d1807d143702f48aa866587ca14c443f866520e9285e23f849693ff0f94332907690ff4c6c05f8b6c8ccb2ca443f80bf0cc9240637d870b120127f6165938e93f311fc01a487f947a188c5f3413990fe18cc09c46658f0e1c6c3be870b171a2e7c3328bb093ef2dbc0a1889a8b672d9405f8bd2874b3ae41d244d789ae46122d5c5b308b216aa4f7c5f328d9050e0e7814303e10e36025838c93a73b1c6b3489b8cb617ac16c80348e3317ac2f4825b0e3104e624094191136075c09c497d80663a9a480d1e521aa3faa3b0c1d325e2466c3b041bb83763c4247ec14f25c915fe1f3857f1081095e151936104ae17aa3b3c97d11fa16d403e89010ece17fc2ac81952832274c26a8621066e27bc4fc89f726de09b44e649f7a6364f824f7c07d0ece17fc48085592832285a4e9c07d12021564a0c88fd0b8628923b3c8fd0b6e01f448087671382294a3b3c8fd0ece16dc2e1938b184525f647e897d0b8619b403e89d3120124de2cf89372831274e2db85b509aa270452985ff072618841608337142e211c50549c1890248f24bec9010b6e01f44fe85ff0ab250644fc49378e1e17cc49b48fd93a601f4480897d13ca270431e88fd078e27bc33b8337073e097c8ca89f893df274c4be8901138201f447e83c71976210247ec2d10a2a3a9496883c10c2a23f24e0c97d13de027c52449179b7a245c05b8ef092fb01f448089d31382358c4dc89ef12fa) (ReplayFast.packedGroup 6 0xf1c37681d3286e0f021b3cca519f602f433080bf0dc233f43be87870b621bec38d825f06e2477c09e818918dd095e33080bd05ca00ac641424981724e4a05ec6610b3e092405e8d0119f60d9c12b879d078e210429392f11052360a12bc0bd18de167c12480bd0dc2095c3be46e18cae34022d7c1f50582406212bc6fb1a022f248ef825f0b62095a1b3c0bd19f63294680859f0492198403e8c270bae190c32a877d0ef61c2c38181b918de0f2437090fd1e7a3bec0e188da8373074c16885ae817b167c1248661017a06e46938cb906ce30e45ed88f3190a04e40e992f50e8a34c21b3c1b90b3e32e405e83670cc106e62cf80bd0cc202e412481b904be1d6697487e68373188c0dc8bd28e8b313409e8759044a4dc412f86fb0fce1c5c80841b9a72606e21d9c65725b20f3c3be8787044a1c2c38d8c4d07e20cdc0df83b3271d0fde1ab865726fe3c3c4638786817b198413b8d2d196a348405e807d186a04e464088f317a902f633082771a5a32d46908249017a1f9c19b8657018a1e1c1e3871b0f3a4104640813d26fe2f5205ec66104ee0fdc97480bc87ef198413b8d212332074c3f142498cc21d1468082771a5a1d1465c82490cc234041b3cbdb06ce230c64243679a02349c33081d325ea1e74626813d078e08941f987170df60dc41348ae884931d146938d01197205543308c391202074c97a8c4d027a08945ed93710df61c5c1f983f7078e0cdc1a082490fce18dc318836708fa3ee2480c745187219846808cb9190a2f6c479c3c911091d16330800500021d146598ca504ee02e42408139196a126c2e184d50e111d1600080050e8a309c4798cfd0b6234945e4825f18de364c6f38ad507921be41588b1291e71d142e28ad48e8b00143308277006e1d122cfcb6b0cc22d945ac84df165e2d041e7859f0a4e23cc58e8005242923ce1b9807d25e618cc49b459f96d618f43308b6516b2137c5978b41079e198c3c9870b10262c742cf807c9027001442044eb8f26089448041d183a213ac42647e38cc209dc65a8c8111862f523adc27304ea1d6a1c4c309060202cc1c446618fc6204c5208767148d166632483db0cc21e4c38588810b32476a409c7e3145e28fc5238cf100f919e633c865e8fc71f8c5208a47102627823f1ca3f145e43fc52287e3148e001432b877d0ec6153c2fa83150bba0f1c7728f329027228c4d946dd9f320dc41ac833d0e361b748fa8813057d233e4678a608b5f16bc6bf48099012234c2f648cf919e1c3c64c8d150272352246ec2d111a338e49c78d590c2a187c9e38ec2919f34543878c99005623cc05c8d2f1a921d260e984e3119e2e441e182cd0e911de61d48778918f097c38d90668e1f1c3c5f947bf89c61efa387c70f23be1c04463470f99a20f3c468925d0e1e231a468c25f11a20cdc16082e706022dfa468ccd1079e0fc46e187170df61c2c8f2925d027a0b0412f8a611a2a38e446e8d4d1d6e34ba463ccd10f32478c69f48c3879e221605c88850e2e1bec38591e51f363faa442d4b123e6089419b8c4d0fce06fc94a48299df235fa407c2c9060917660ed85d8900302943f8c5d317b11f4e1fe91a52876028a27ec4bb2229114600f87f0888b13f42288449088a36aa228cfa108a2369a3e4c8290f92203c7298b148f932bf44078b7c8e971f4c8f146ef8dde2efa303c33d0c0d1bbe3a58ce9014a288a111c3cf044616dc96c8f73017e0f9c420867701fe080418c86ee8e9733ac4518ac88d3f0f1c7734667800a02fa303c263164248fca42460584ea06f22d4c667004d165605289dc8a6b09d4139803489fb13f46d844358a5243ea159cdf31ffa0acc83b44299b36231c400804124c636a2207c1072579102620492fb0ba615542a9928108d5102694e930525fa495a1f6c18511c90fae031809509561a6a17fc74114950b8e11582e187d635d45d98263168d021e12885b502aa00040028559072621e42ff82e10d3e16a41298403010e00dc8c9408789c64b8c043803485c3094400285c50c5e18c431d82e1027a00dc171913514fe23449be42e384a200042da8005006e14d2170c62f09ed0946204807d029f1944027c14f009e4b9421441b98c4640f20a7c40900fa06e427884e50296053c1d48779053649cc78341b9828e053c204807d09de06e477083ed17d200d48d68f808373102403e814f028e13bc0dc8d87086906e60a583a90c0a181c2778563037200cc4be82e304a20354a3e840f0f02158c1cb85950c2a40d47ed904f20ee0fac17383cf110909460a5814f2342185499a843d0ba237fc84190351fb6413c01f830d05ce0bfa0dcc4ef029649cc0a78be91e4104de01582de809f102409b84e30eea4b8c03e81b91e42013c99a41b9826e1dd45f492e4826f04dc31986f5037104de128813709aa4cd209bce8d04a24b8c20480370c723c841a985e3281e04f432b877d0eaa1bec1b689eb026e4db2128c4090ac618dc12893c71d1a00dc763829b09c248f417044e1a826489a170d3c71d1a3b1ca10802b05c209e42ae425189ca18dc20484d5223a134424990d104a22cc47634251806e4eec14d860f04a110262ac83931b021384328840905b20d7c31c807b1d8e1d2c53484d5278d1d2e1c9840905b215646c084e10ca20d7c31c8ec700f621e42ff91330b5218649e38429979a)) (q (ReplayFast.packedGroup 6 0x29c03b900681df029c03bd27d242240240218461019d010e053808a802708940bf806d030e486c74a90070252045c8048043002605e40bb855701d210e422980ce8027010c0368225022e061c74a921b025203e40bf900101de043c0098fff27120fec0a880530d2a3962009c21d077e04a40368fff271205e442e8399294218ec79a8a27201208940f9821d1ffa039c800820101f20174036801309f6043408383fb007e087407c805d00da09340e28427024e1a0403b888905f61b52093c24d1f6a08fc1fd8ffd01221c843358415024e15942b3865d0c55071639481158e422da2009d00107f600fc7fe820101f20174036926f00261ca4398810726361c84344824d082a01dc1348fb4821f01b411282f081df01b411282572435010e0368225200e045c80481871d2a486c07c817f0c6e18c431a80ef1cb200e408a838b06be0d847fe8fff038a010c8008a270dd60cf401c9009040203e43e990031ffa00e4804805d021e0814086cff1062e0432102c08f05b640b4172900d01420c7c8da4043825205dc39780db1e6a1f4c80184030db244cc7dc85ab1f6a40b40218ff0838b3ffc01c806d087a4e2489987d3200504560368225030e3a54923921a821f3ffc7fe808f00ba49bc395869b06220c7c7f98615201903be0368225022e061c74a921b01f201740bf80ef021e4622009d0011fe208147b480130e564e24212410f842e3cd410e8ffd01ce014c804820106be0d842b581071fe20c5c1d68c87021b0eb404881c5234e14ba083cffd05b60bec17e8ff311120fbc55d40ef8c6a18c41b340cf8a824012053c115200a4ccc80484a7014e043c07781071cb2023c2038f71021a044c6e38ff300ba00e4803820b02663bac06787ed1e6a0a4410680a11ffa318c34540cf8072017404786bf234e1a0c34880cf01c20ce4050420d82263fcc0868dc7014e043c1db829103ce1ddc0c18e94826704cc42c420ba666402405382070416083479a8eeb1ffa0e2c98f4407822a401499982958a824022083c115200a4ccc804810705290eee0728f3486cf05fc670921a8523029c31a86310c6e035c17282e907763fc208bcf71022e371a053d333022a401406c80d501ae402425385411ee2401c0868ed90226371c72c8ff3052240041b3845914b210e4053858e86cf043c08a900501de47f41ad4291a0120a4480180d501ae036408a90050a823dc476c8e59011e04346e3805d02263fcc087836705ca0bb41748fb51fe24254806852d03b10d9e06a80d701b2045480285411ee23b6472c810d1b8e129c08780ef1bb61da2148c115200a15047b881131fe6035406b80d91db239640868dc7094e0ffc1b3876905221a2a1b3c115200a043c07780d705ca0bb41748fb51fe24b2c2eb8e4486b74874070433d8e5e3cd212bc17f0e5d043e8038115200a043c805844b1ffd043e19e843d14b2403408a900509520cf421e80ef01b203548998fff200610cc2268095006200846e3932f021e04149dc8f711fe6396477582570626017c0fe91b4867b04548029001087e3ffa19dc1fb03fa3cd46d18eea85ef066c77542958a823dc212bd23b0f8e3ed474a81a72291045608a8613201907fe10081ff20123d947fe411782fe486c0c392131d29045612b81151ee208040858e590222371c25a80ef022e3fcc1898fff00ba376434192af2016035417b9389052a3f7c95682e50e0d0bde6e38f710f9e0bc60bf921b030e1e0474a4295811e371c02e8699238e3fcc91d8fb484af4ccc80440bd84ae0bdc17880bd06760b0c423833d05290bc61788bac852b095c1b9829500fa2ba219dc2f1052a27aa178c2f704ae0dcc14a807d017a0bc465c42f78cc202f417282950056095c1b9807d19090a561b3825706e602f41728661052a137c17b8d21006e349a17bd24d0cc10a561b38257052a0bdc12b80bd196631fc69083c90c922b8419e88470dca407217bc257017a0bdc6598c7f07920d6c5e9826d061f1bf429f942e85ef095c1b38295852a12041ed85990be61e9c2f68527058245c48f88880852b095c1b380bd18a22a9489c93dd13e9095e12b866106ce02f41728c3309be2ff414a83cf152a19f45c44295981a095e14a866106ce02f417284df05ee0014a418c8504ae0cec5748d2d061e16ec161870f10fe34c217bc367017a0b9433082f70677029426a840705590bde3308367017a0b9426f82f70cc20d9c05e82e509be0cec6428cb929062f6c1ab826d23a650547ba81bf0b3634c219dc66106ce02f417284df0cae02fc3bd8b9b175a442496c853f28150bde65a8c81125634b212bc6610c0e16d41b380bd05ca137c17b86b9067602f412b8d310cae1e1c3688cb68d7319843038367090221e44e085d4867702f435c94830c7a195c19d8787196a3204368c71b1bc51ae605e86b9190a0b0c18746b9817a18f432b833b0f0e1ae465a430f817a32e46968265061d181e2e980a485ef19841b380bd05ca137c5748aa5156e0f3c96c853f10250a5657082f71a4e32cc05e829517a50bde0028d2685e334c43038ae8852b098c19e859f0caa43243128f990dfe1b6c3769487057e0bc417b829500721b422cfc33d04c61df43c386e90df61b7417b4367817a2b546808bc904c6167c613800506cd167e05e8ca515aa0cf467d86611a6e379c7fb86ff18de) (q (ReplayFast.packedGroup 6 0x3cd477584ff023e060c35940459ffe401c04e8013014e40140e28dc700ba03f4472867f0d76043c0f99001097e1b648998459201604bc775804501da3e7433981f90426402479a935d1ffa129c8a083d9038d01160538013013a401c80281c503e6400425f86d922661164805812f1dd63ffc6e388e50d06039c8028dc701fa017405380451ffa08243dd80771dc63da47f8404586660112097c197042205ec097923483e7004c7ff81c51b8e2394344874101fa292c7ff410f802a3a5408d811d021d07160da8e59200e06b492541b5a00e006c0d581b5087a44cc9c441b5802a401c74a801b0356371c7ff8049002603c20d5c1ad0f61069e21f84a503171acc27f81838d6a1cc493740f7802a3a54108821707763dc2020c73b00e9006e8038183200a03dc00a8e950082006c80080a30d161c740c54191852a3dc20c5c45b2266400c80286c51ffd006e80280151d2a01042528fff087e006a0c1d0050026371c6d28ffe82f305e40cb900682f30844053823a82c3005474a804100263bac08e8ddd002a3a5434787c682a7005474a8e550d5a471c3e34043892a05e47ff8e590d1e471c04780f30d5e054c79a8f5f0085054e00a8e95023e23ba021c0430436146488f4043a002018c00a8e950026029c8048a270402010c34c88ab06163bac10b8f4c822f12dc05381170306371a08bc18b2002064433f86850e4e1b2c25b8013014e3ffc26e845f20163a6c806861703fe05847f98f4d02a6045a0c8c0f9002a3a5401d806d00264e2403a418b8316371c00a8e951e6a12dc05384dd087a03920c5c4b7014e060e23084dc82f3005474a84950f8e39620b0c013064e0ccc7f98ffd02a703fc914404389fe010c09ac4ff05ee401a099c45b035a022a097c2b7000a25344934127898a504208bc2191ff9045680683131fe50436229900681e31f3c078927e814312ec01f900102aa017c00980a701f207f43ed86871fea19fc26786bb0e663d941858ffd01da0f2c10d93371e69005600a80bc80b7069c6a74015802a401a014c987131a16dc4c44015802a401405384ef1ffe00a4283805b0f16371a02dc05b002603f401f88e50d021a24390874116d2104420b900107f20ff422c90032016027436c8a030ace40347da8dcb0b423ee202dc0a7087e113480086c31b8d00a67ff8015200a004c053802920021b0c8998dc7200600e62268017807e23941fe801680533ffc00a9005087e0fec28881910346069c7758f711b8e00fc1f68017a7d21a0200ac0a7002a005c014925128b2402496f90071c764e246734029a00e005c2778507014200e496f40179ffe005400980a7013a12dc26e90071c76141c22f84531b8e1024805900107f6089c7da810d23624a0400b805b00ae13bc00980a70b723bac27f90091f4a3ff41cb86531f7248e40148344821b401c71d8dc700263ffc00a80a7096e137422f900b08a640041fd82271f6a015c204925a8143004c298942d201100e60d59290802b005480381a300723dc202dc997036a266201cce3b1b8e3ffc01c844f0c32402a01cc0f9007200fc00980750d021c845b4841120020fe492c4039807e004c21e845300ea400408a8680802b13546e28dc700263ffc30c861f2016253422789188027401c0098f7102fe08dc08b805b1cb204346e3803901e201740478015200a004c7b8817f024e183c30e900d1fe60c4c09780a10d16473c14c81f91cae4022097c2e505da296c7da4127821a371c8058127089e3ffa093c11700263dc400a900500b6049c097868d23d504be806900b021a005480280131ee205fc2d684cf159e253478e8ffd0cba0a64804412780b639640868dc7007203c400a90050c2e3fcc93f835a822f016c72c810d1b8e00e400a900500263dc4053843d08be114c805815509a6045c30b87391fe625347fe83110dee0b9417482ed1fe2297c7da41179ffe4004805805b1cb204346e3803901e2403474d93c30e51043600a900502fe1ec4803410782a6054409784f080b7004c7b8805b03da3a540838dc703063bac80380151f9a4012083c015200a05fc9da80e188c2401a02dc0131ee205fc05382352356371c0098f7102fe08447758183252e3a5200ac0131ee205fc11b801500263dc40bf80a703da3a5402d8dc703061dbc775405ba3560052022cdaf0c41005600a8ffe80871cbc775401b81ee376c051401582fe029c00a843d089a022c6e340159cb2004c7b8817f002a006c06d841c8037004c7b8807701ee376c5d34015802a371c72c8ff300861c8c00a8dc71fe6396400d80438d1e1cdc39f87692476497c17282e91f6a40347f8824d212a0cb416e90030bae128a00dcff31b8e011404780131ee21a0c070835b1112006c74a8b692002062c02e8eeb200e116402181d914b24032021c1610ddd006e0098f710306401c775801b200211640998859006204d42c7843680370fec20985631ab2216200ace59008a041c00d801d00a23ed4086900b0ace010c08b8ff3108a48ec138868f002a016a08bc1172002116c803404382fe010a08bc04500263dc420c83fb095e104c80384cf0e3e227439390091f8a13fc087c8591dd504360bf80a701161194803410782fe041a03bc4a9094e403444e9008802705fc05380131b8e01dc77581810f163a52083c0a7234101de0098dc702fe) (ReplayFast.packedGroup 6 0x3962a9912b04e609d45af8489006903861e7857e81a7138c0e889a525c61f62067c053025607ac0a840c38512004a060c81100d617741e38ee51271029e94e8393014e48341d489111276251413c85c5032a0b2c49c83cf25b238343049076814f0ea4488863d07260b042ff893b0f664a3c4a285c50caa429c7ed877d0ef61e1c2d9870b22121c6c0ca82cb12720f3c465940b23e652c49a6835d21fa41dc0fd84b506860c4c1f48e5f043a3c0a050ca4f084628b204bc0b90b5e38e203cc63f04ce162a01ec0fb264e00f48c8407781660c1203acd6b06ae3dd47108dc3079e17d42fd86fd03f60d0c122406b879e0c5202ec1750f6a500c28f40459262251413189208083196c7a7403980fa0e8c00bc8cf268a005a012c4c7097a119a00dc281060d005e43b9076802b4d147c24013a00e005421e80411b8e006c01290030026114c80280171ffd005600d80390866101400a8079200d00e67ff80411b8e006c0129003002612e401c90048083401c00d80411ee2029c099401b80823dc40bc80411ee2011480381ad249601047b88e590356006a024c3b9038101167759001004a400c00a8e950026371c01d80492712011406940499b8e3bac80080411ee213fc804821500924a442174049802a3a5401d80252006400425580130092401407e8fb28093010484c8f70808b1cb439885970d121ea44554041808a033c0228201004a400c00a8e9500263ffc0248041200e017421e846108a6371c80080f900ea1a0c1f5405d802a3a547ff80490026017479a811f00d604fa02ec0151d2a004c02e82171dd604740ae8e59012e017c020802520063ffc1fe8045095a080404a822c80bb401c02e80770a11025e07c843a80ef0054036c5a709ed017604c9007008a0894012801500ba01b497284f70c6607dc3cd8613102a17a403e945080bb010400a8e951ffe01240129003008a12b410080950026029c6e380f90482017422793892016494430e92591d021c1c444406da00e004c03684d11b3a39640b0819b130101b601280a709ba367424e406b845201aa020c0a7008201b46e380e100ee20c48004077808a13fc09a8077200d01b606180151d2a3ffc024802520060114256801300da10f403a867f021a40047fa84b1200e3bac22f80c101ee402c7f981551e4a133a036cfff00da113c04b406d80da401c18580151ffe011411280a70142400425c9259005a03b407b81b30bc6142a050c013002a3a5402480c300ea19fc0129003095a10647fa84b11dd603047f98617099e025a020c0c3002a3a547ff8049004a400c00980a11dd603946e380ef01e240049c4804081e30c2c05384b924b210e4377802d089e4a0c8058ffd0b260c7c80640ef802a3a547ff8049004a400c02284ad002610f403a867f0e4e49bc086900081cb028477580c11fe603947f883190c2e4032072c0a11dd603047f9830b1ffe005474a809b0c2e403418f8ffd043a1db480090070f36066c72c828b20161f1c95b8e9a8183029c188830d06263ff47f8900d01364922050cfff002a3a540228e550142371c0a98e591b3a005474a811d004a400c2568013087a115c0c590008143165c34280c31ffe004c3438097a0161874307811480bb00948018045095a005474a8013014e017401d80f900ea19fc393871d206e0c2c07684bd0972403480083ff0faa17dc23a4045a00e402402280a1012e039400d80c1085d039604b9009014200948018045200212ac0318095002a3a547ff938908820cec805861d0c1e3fcc80680ff06261a648e387c70183367472c4097a012028404b80f301f210ec72c409781ca12ec0129003008a400425583ff1ffe030436386ad0d02005474a804900c6025400980a700ea371c19d8699061603bc775811d02ca03c404b84fd1ffa0f4411740f1814e039425d80250142106a077c21f033648aa072c0252006011480084ab07fe030439e900502021a82060c735004a11cc80140a1887a00948018045200212ac03180950026029c7ff80c10976118422f8dc7201603e47fa868702aa133c33f81ff0e660c2c076821f01423baa060c0451ffe0094801900502024004525873d0e6a1b12022c025200600540098fff008a401408080c1087a116c6e388e50d121d0435040c1898a10cc202801500f313dc2844045898a114c2198043a4ca1422012d007008a396400d8fb7008a39640128f71002a3a5400d8fff0092401c00981170086371c9c480f0808b011424a9005004a3dc414a80c1200200947b89007002a3a5489980e5087a01e2072c21b024d03060128f71008a12548028fff01de3cd404881fb021e048c07280c1013a029c18580ed04423ff418f8317062240347f985e505f6193416e4123802a009407781f0821f10fc2528063024503be06080e504365042072c045092a401401281908183011424a9005004a3dc4260829480f3116c79a80e51b8d01160229005004a150c7b8407781de3baa022c0251ee2401c7db8116804b005474a8fff0092401c00981b51cb2011425b849523d61e24800843d08c2117c0318dc7201601dc1858613201a380c2678e9b09661fbc7fa80c11b8e004c39587310d361a2407d80791fe600946af4077a00e011425b81b51cb212543c4843d23d640047ff809d002a3a5400980a71f3a08f491a9009144e))))) (q (q (q (ReplayFast.packedGroup 6 0x13c74489690be6258c487895c808b25944b5804f12d223fc022896304922572022c0f5018225ac47f804f12d2047c3be8755125a011405e8967053e2572022cd5d0089047e07a80c10ef644244b0894b1442256a07ac96112d600141a2809e8183195c4b5404f81821d8c08f85d70eaa000402780f5085a02f4128812701ea03043b185d70002047c32b877b221201f41af8ecb029e074c1a083c707c2182c8f0898e829f2674128899081eb175c000811f0cae1dec060875526da097c2a5892f0c7a029c07a81aa809f03042eb8001023e152c32b877b009e23e431e802b125a03d4053411f8182013c08f87af1262053c0fec8010179053e060804f11f2047e08f814f120a175c0528985051e49cc7d7414f930e047e2eb814f017a029c000869d023d053e0a78277035707fc47f414f92ca006c4cd40f59e3602f2060c63d0bae000470a404f8bae01f40a783ab05ca175c00081910ef6442402780f523ba242c94e80c11211013e2eb814f017a0eac3b1870b009e358c0fe8801035625ca0fec5d7000203020a7c7630bae00040fe81910ef6442410287b711fe013c4af84e3010620044b3814f12c9081617285d7005624140ffc01b120d07f62eb807c809f0004a1689630e1644f405e86c90f8a25442fa899d10021944027899a81eb241c31e80011c2a149c3b180f5017a23e447f890b25be0b0c238929d2586242207ac527090611c407a4107820e13e20fdc0a7120602944bf81831146011207bc481070a4bca022c91d03fa249c976877d0ec61d5405381fb124204bc0cd85c30c46011407b8925123610b447b40f783f6029c490892703fa04bc0cd85c30c4601143d680f712463e5448a891b11ba23da0fec91d11e2247a07bc92703f6248448e80f7000a021c3b340f7923a249c05381fb1242188c12f80f703f62484493891d006e194402788f683f724743d6880111ed047e27c811f0a2107ce321837881cb2d7407241338266140201ec2b5007907c6316880483d70d8c75a41d78982223a0e8cd810bb507365988490838f2cc41c741c5a10e4cd20e0c323017906d604d87c283574a4c1e782c318d2149c7e381bf0bbe14820cdcac514fa2b4c0d58ac7036a4a74567863f0caa1df43bd86fb1dba066c551801b159506d60d589af0cae1df43b187551566060c05f8a6b10060fdc55188dd085a2b420d5c005152200dc0c18b630ee1066e8ef867104be151c2ba4197830602944f94191800a195a0c5cd5903bd060e0c18c6719ae006c676418397860eac65083cf19ee1c2431e80051ede3dcc33b825f05820cdc173830116a505ee6ea87c082f301a4773417593be006c4f2416789c64b949c991cd03d621320b0c34d101d039607289d482bb3b24223408ba76a0c84045415b8bfe4cc2071c6fb01c5054e1d4826a827f322c4b58163180d04d605586e6825f047c283890d0a0e047c053812f026a25ac4bb83cf110a263209ac507023e1f343f889a3014e25dc09a8269124d04d64cc8529285e256438c899e825f141c08f899f0a0e047c3e687f112ee029c46b84e311fa450c3ca899923c625ac6b4936903a600ac26084891f4a3bba08fc11f0d820014283812f04fe19643bd9109026a16dc043899712aa28844ba4135932a254c5108972825f047c36080050a0e1d9c484411f823e0ab412f92fb0c66195c3be86fb0a0e13dc6b680a6823f141c08f8995025e195c3bd910912e6242404f91e3078e25943ce899a825f047c283807d0cae4bf43bd899512a60aec4b9411f8a0e047c01b86570ef64424091c98312da28844a7411f8a0e047c091923d025e029c3bf8133120e4b9409e937f11fd04ce00d8166825f048c26a811f0cae1df42838087281e00ac0538a4d12663e544964123823e195c2838123010e049c4c5835f0ef644243be87631d962622093c0a713123e544ae41238cae1df43aa892f04be4db44c5411f8cae141c08f84d51d1a26a4a168841078e048c1c689068247264c3bd910912c6478c4b8411f8cae1dec8848507120a047c2838983013e0f1c3ce8984823f260c4b691e312b9030652680a7927a25240538945253a1b044a386570ef64424053894512821e5ca36865f0be6250c48789ea814f029c060411da726138c97280cf109903064a480c1128e24fc04388fa818327ac2a5894900fa24ec959877d0ef61d8c88485f50181029e08e85b50b6e029c4a3411d9292195c3c3871b0ef6442449d811d1272502c29f94b0823b24f400d8942822f01a403e411586be1e42087cb3b1fb104364de80a1055103de043892e803702f427184f125ca006c029814d21a5006e6b184e30ae6006c26f80f721c503ee267931881ef009c6b1848108f211f48608fa51de20efa079c80b14ee29941368a98808b16cc022401b8036358c07980f7021a02e405b80fb0a2e0e12086d3d501ed03ee291863711523f5200dc47901ee1464240809d01f618541a68edf0c36088443593bd0782056c1d1832900fa1b64009801b119d03ee07d847d01ee146404e810d229e14d401a80b726f6317424f82c909aa186426c832b0c2613f443593bd02b614241d184da821b0c2418080b7059a00d207dc0f708fa11e4017801d1f4a073207bd383135a009c07ad2df017903ce0eb849b2152203c19540f18a7a290c85684491c1103be07980f51f05) (ReplayFast.packedGroup 6 0xe447958f4b07de3d0a0d3c00b012204247668f371b163ce47938185034d043e2c28d8f1e5a3b443698f44820b02340f482d9006a04ac7d88091011e0a1472385e50bce0e9c7268325267a1fbc1c3810e80f30d5431381e9011a089c11481050e4a04ac3ec80350aea01e410e422983d20234048809501263d042f7812b0fb104160f4808d08f6275410e8079006a051c09580bb231a0f1406b8104843b087407e422786aa189c07e808d1d6e3c8c03c821d806e218203cc0fd000a07a4046802f0d4a15842ae889b05061fbc2f9807883e703f40f2877b22121e0c3af870b0df607a4046836d027a3adc10e863309ce3b1c44d82d90d4a17cc1418227000a15743f7863f0b9607ca113c12301fa00dc7f08860843b079437d8dea83fb18dc1a98dea8317048c3c3871b0df607a404682d103fa145448b81e9011a26b40918d2505a2097c1b8836b027a0d4c97c92d11aa20f1c1f98225261e062a0fec1e90df6079407e877b2212023445c81b9125e097c9bd836b06a64be496881db078e3b0c2f9881083cb1c2c0f4808d03fa22dc0f28873135a23120fbc70b0246024404981f683fb20943748123011e024c4219489100d07de465883483d307f445f81e901fa00040fb41fd83d203f400081fd03ef379496441e983ee07a40fec0910126048c07e807d03221df438588cb1106006c47041f781fa048c03e81e90122024c0c8877d0e16232c441835f11d6000404685b111c21fcc30381d30f3a0a3c0158f5507061d6a0f4c0fd000237940f487ef03ee4a7445e41f38246024c9a681f283ef03f403e81e90fde4a740fb877d032107de091809101261c2c46581f390f6006c46c41e9812a024c2f041e781fa190c320885e83cb35ec42141c3909635ec43d41ad9afa04ca0c4c81b0dd2023c049825f05e9050643781cd10e5048e0a081891132048c41d418984be1f7407e82770b61050607e8189113e00040d68141113106b69b69303259106263ee80fd0122024c0a088990076207c41d8e8b10d206e444b41418fba02340fe412384d21ffa07ec7f711ce0504417808d01fa221c0dc88f502461c5c3b192c9017a200447641238246219c07e88870f3a0f1c452818922de1f2c0a580bc81fb22944288141105e02440498d7b01fa3a2c385813d04be1c5c82088c08283239c048809310a205044438e8b04c6205a0a0c2e509be2302091c851011a048c4178141110e02f446088e701721d220bac28f0769050645288f31181048e4528123110e0f2433e881682470b9401588c10272239a084cf631e7616147ac4105811a03b41b9809101261c9479f8ed9020a04241c0837f1b19043e72185850db2392207ec70d1af5028e01d876700fa028c2eb803701fa2c6c35e86430caa1df43bd870b0e06043c09185271ad22d6a091c03b006e03f458d86bd0c8619543bd91091b3e2cfa087c643167e2cb43e88efb1e7a41740e182c681fb1d9c0518029006e01f437a933501c718cc27384e309ca083424582c50069028e01b8c2722061df46138bc901c62b52014c0bd0052303c3bd910901fa00dc01d8b3f1816028c9428c4e81471d9c03e80a30ef600a48438c1112e21d9c03e80a30e0603f40148163176207cc1e389ef1d4903f60148037194d00a601b807d0ece02f401480a318561d9c05e80371452421c60f898281471bd410d40298ece02f401b80290a9216dc959877d0df603f40518bfb20b62e62051d2b30ef644248f14029817a00dc3b38029014603f66148c71210e0f249ce8982814700a432086550ef6442405e80370ece021c63b8c2f210e193c0914029817a00dc3b38563210e028c0438c77185e193c01440a3810e3412041d33107121c441d240738ac609e201dc0bd00e6020c01d80050cce06443be877b0ec64424051883d1762034c27189eb0cf2021c5da40a38076199c0418baa8077020c01d8037189e020c01b8bab04da055a041c03b0106001401b92ed24021dec63891090af24782041c63d0caa1dec884877d0ec602fc039803b017a021c900883717322e7c5d180d309c6020c4f5407380761d9c333804d93b648044ec403b80761d9c3338174807702f43f282e50056086c01d80050b6e02f404380371a1900ee05e87e505ca00ac10d80bf263621041e3803b009a0efc31b835f25c600dc1d3814b2801013617280bd017e1f94015821b263621041e381cf03962f3401b838d03ca010612d832a80770b9405e80bf0fca00ac10d931b10820f1c298821d21460d7c1df83bd03ce0b640a5817f0d9217cc42083c705ca427401d8dfd035a013402081f680773aac42083c70d9202fc31e82e50ac600ec0a086a70d521a3c34280a303ee3e448b9807304ca043a051c22503d2091c73580fd0145079e053872f213a42d4288846509ee079c3dc421d817e02f43f282e50056086c01b8bcc8437138c274913525c63bc205ac497093e02d41044217841a09f210acc1904562562109d20f061100561f2801484230e8c4678adf018630c2106c0330ac20b3c102420b81f203fc6f840759a4609f2030c061143a28444f6864500e9082604e89f8840b17ac96085ee83f70c7455481fa83ff162448641aba1b6213c874414f909e3aba093c5d50bfe006208fc5d1114103d63bf85f0818323e411589c4809f27ac000936c808b25844b580f5008a)) (q (ReplayFast.packedGroup 6 0x149428481db0a6a33540a7855a81bb075c45d802681af48b499988de81a3031c00c85cd001a09cc30382930b9a07a2021c5cd001a031c1398607052600640f4804301b2035406b80d10c0e0034063856d04ea174c2e6835f087203e406e82fd081e367408581930786347478a9105006220fc0d940dd81f2010c06c85cd0ba6031c0688439001a0064247834f0c0e0c141dc8109017a031c2b6827504e61734006829305ca286c0f28fcf24d620fc11b80dc82130d7c13985090a22286c0f282ab03b103e606382730c0e4ef402180d5204209d40688f230179010e2e6800d018e09cc30382930032174c02180db01d2123c0f483e10cda04542fe85348087003406386070b9a09cc149801900860e8c03e8122808700340638607257a058430680190ba617346c380ed0a62009c02182f90c3a34742658031086d010e30c80c7003215b46c3827306be14c4013800d0c0e4af40b080ed06e608e42e9922d0c1a1734149825f09963efc21b862f0c7600c40ef93bd224e49aca2a8d1119ce4c6c8658eaf027a010a00ccd25001a031c12f85d30b9a03e4467810918f632c43228d6b1eea17cc16080188213181c4f680f98c0e031c006825f0b6a02860508b990cae1dec8848bab23c6278a050c65700c31df437d91df140d00360638edb001a031c2b694a8801b031c006827704e6174c0308c5b0103079c05e406180c2173406385d30b6a02f4298827304be158c59881cd143613c41be89f7027a14443cf817f03463ec40d4931b07f237f47c89081211a03e4671400d810201840c8877d0df609dc063825f0ba617342b1801b06be05bc0f0922d021a003428481090a21003629880a126360dc409e800d07520fd4a16400d86be511c006945f1e19028671a909d21ce43347d680f907520ff40bf93fb089a110c0d54061810209dc06382730ba61734030801b06be04ec0a087eb02de14240f0853128a248b471a9023137a0abc832834d23da1262030c27713da173446785d30b6a01846368c9b0a06322a030c0c704be09dc2e688cf0ba616d403091df0dfe1d7c5318a4f0142153c325858c80c317344678277018e097c17280611379020613b80c70b9a35541d180130102174c063827504ee2d7405e81bb0a22041a040c07d0101078626c849682df006c099802708ee21ac29941418036042446980268277291c3bf81331bd9048e0098081810226f2086d0af057219cc11c833f1479031e51585d30b9a15d45fa80c70ba636742e68123092a186c0788e23033604341d741239bda031a086d361060103c628883470a11031e2e985cd0c360c04052830926c236742d887f5021a233a040c8cf05122802007c6151d9209cc13a9375001e13d47638ef30a6a3ec4995816f02760cc40f08396801f17cc1b9827305ca4dd430680c707560d7c05e8ec9143614c429a932b0752046c0b781450cda0cc4718817f0692071c09d84a10c020ae425e922d09ea4af40f0888b0852066c56f844501e2153400289bb024634d400780811dea05047fd40c78be6097c52b80050c7a031c5d8806b173d05d613b817481973f846cf84b507a60d5438d87010cf60fc41f98d9322a203fc10080ca83ef073c1da40c38746030a0f9d22d0ae907a603e821083cf1dd442a41e589ca4912082c1051c4506ce0d981fa83ab006c0ea41d9a46214d20eac279125d070e5958c6d0306199c5cb41a795622aac01d8a668007000c111418b800607620c4c00304a9032e00180ca8283000c737412380060f72087c0030d35040e841839b211d03060ff80c10076040a061c0c3119d042624b8619038d04160d4831c81fb056497240ef8c9615a2063c6550efa1bec8ef8a0a818730fc0618af081770b442ec92f8812325dc048899e814f09dc4684095827a025a048c091008a006c4c64093a49a00aa048c927014e0f3c1ab8ebb126a2634442890c811f04bc27c408d98da378c6514079a8a240ac467403399ce14c4878800119b9003e10580ef1ca1002e29585fb0d91000e07e80030efa064407e80030efa002a001c00301fa064400180fd0017079c32c40038016000c0f2881901fa023401d87d71002212a005c00b000607a43eb81b91091002e0fb80038e161ba40f4808f012635ec001800b103635bc0e18553031215d2005c0030e1607a4007825f001627540e1400b8006003c3858d7b0015003e3858d7b01fa1bec1b8836b1b2604f4313862510a6050400291170385002e13487fa80071ba404780930316000c005825f05ea208a005c003031603f4374808f012616c445e8d6f1045000e0f286fb0246000c12f8371027a062c374808f01264b9441582ef1019000e0f281e90316000c4ea800f09021ba404780930015003e374808f0126127402992e5001723646b7882a8007023437d81e503fa07a40018033006213941ca865b08fe157c20689d3092e168422989f68007023437d81e503fa062c3c1875f03d207cc03c82d91e4602340f481fd00f20b6401a8ec706aa002c0638091012a04f40a3812b02520dc44268105235e435c05d86cf198a463406c80031e5e22cc6c88f47030a090a001c129025607a407e800f000602442f285e70aea4cf410e86510a76001436c87ef044e04240d3810f1eba3b547ad8d971e9213fc15a81d4834f189431381a70b19089e0918091070e) (q (ReplayFast.packedGroup 6 0x187c268832b271e072c12c8c4d03ea3c2499a9016818f31148c18355061d030e862802a81670d7c03483bd077e0b5c0e580ec815b1a7c64640a18f0e1c6c3be870b296247cc3c6934c80af36cc773403394ae02cc0198057141602b40c8877b2212294401d89cd1dce4c2452440578066154c4f292fd0aea004412f92ed0efa1dec37d874306d618a494e8a53149225ec8bc403381660284505800f035a02f451981b721c6015c01940a181422792059c9e50166097c0ab8a5681670d5c05991df0e021e1c52b8191015a1dc478740b394ae4b3405580bc815b02343b38c4081571dc434e8eb68143294445189b4811b0dcc3b38a1906e60f4c3b38c1c8103131c92a407989c644d2012cdc11ed606147744017815a02cc773835f00d24be499d81cf0fb1004600881830b2a00440c180a500f2005c0008011030602f40408a1f036e2cc4588813d14361e7c01284f08103005c0088183017a01e404681910efa1bec05080ab143e271c0db813d01020dc2055c0bd000200ac05585b125fe317a055cb3108da15d412f91df00123192050c0bd13ba0dbc5e0408d80f2005c03e402584be03c2008c0bd00f200ec00b807d0ac6000400889c7005609440634011802201e400b807d03221dec3be80010dde190401280a113d5009605e87630eaa10b42a589dd1e360232008c079002e01f40c8877b22121df43b186fb0002336c05e8a1f17763b741288cd91f2a004462f83531d95005e00b818300f2028c00b802500f2060c4ee80a19146066a012c079002e009405080ab0179029e16880a6815701e40c180ab000a094406380b90d26035c9bc80d10185035e1a689fc818702e428880c30dae187c10940c38a22508424080c281a3052c38240c7830601e44108b0916aa070c59e863d000502ae1af81390fca01041f083df0656285c9e381b5014e2d42020c3bf077a0e340e58040814301e400b8025014202ac5a781b90a22030e1d4840a8157028403c8005002e060c05e8251004a02ac288937901c613c2055c183018601e2050c079000a005c0c180bd04a2009405080ab01872c245aa8f95038502ae0a5937901c613da050c0bd00f2001400b818304a200942eb87e5043614c4673948f16a208cc1688ee7041a3d5c0348127091a410c19a90f7094240a481584f2804b00ec0c14017802e009405289dd143e01e40c8877d0df6066ca4280a5011b289400d8a04802f005c012c0a50aa600944e3401780f2158c0cb85530aea097c00b856f0b6a46545d440178aea097c2b18197253a15bc2da91950336005c5e2408184c6066a009c01924f6004a03cccf3178e01e400d8cdc80f301e45ab8081030609b463691df0df61c5c046819a81030294516407999ba328c00d8c6d145a230c5e34067a2b236540af404986ca170201cc50f10ad00ce2ba834701ea3ada00bcdd323ee4322009c0190cd2004c94e82a28027019c12f800f074601f401c801907ca4d1483a907728a205540ba80171d924e142a880190746004c0f982b31379004e1d19077002603641a793b1208a17cc019401787ca005c32983690091019e00783a300fa0064334928f0ae20a8c2aa80498026233c1f29345002e41dc718804880670ac401940498afa41e201cc0190cd200e40738221043e012403c807d253a0a840334079a53a00e407480db00f210e493480311f5d01e600c80390462233c33480e70542088410f804901f60e8c033c3a10c5a15ba01cc049001e006433491770a62355c29c929101d613142648d8502ea0a8401286330c5a143495283a10071016e0ff8014809318d4012400f8032003c298801b0092037c00785310036006446a804903ae148c0ed805b0c6a18b43ad857680b7076c00c85711d9214d2024c8d520260e12007c019001e15ba019ca9f1516459c5614025803215ba007c62d0aaa003c01285510c6618d41de82c90066414402483bf0eae3ebc0ed8115026251441d18375140100ce0128635001e0ef416485510aaa18b431990510066012603e8115003618142d840338eae00643348033003a0572019c8cf086e019c0de83a128a20e8c0618fd31459009631a800f077e1d5c0fb400f80f233bc07480d9078e18d43ab8633004e006428e8033097a131c01280a50472003ca288a2d0a9a173c284805b09ed003e00c85f30092001404085091252071c007408180324f3a024c511062a51440ff8fac804b33bc00c8577098e12f406c80eb0aa21554316935508d6009490c81b1115d00ce31980270a3a01e467780e9078e18d43ab85510c5a0064334803311c612e424b8faf0c420cdc02487a3026204ac0a99061017901262a885b128a232c41f887152212107a019c6330a3a33bc06c80190cd2132c30f84d309a2029427a80490aee18d43ab8019245a00ca03cc6350eae15443168633004e00643349197281214740408edf0c4201e41ef80690d2e02ac085811106120c1402480338212229c019407980fa01e2040d1970eae03541f0811700f30a9c03c40198032181c00680c70b6a28ec12f80a080874c6c3cf945080330064063856d04e609d42e985cd008603446c3835f203e03740408383037a27fc2ad4081818e006402180d106be15b46c3827504e603742e685d31faa035c80f80f924ce156c04040f9818e09d41398fd5003200342e985cd2646) (ReplayFast.packedGroup 6 0x492c2c1403d804611ac8a3923c8047008c24b847f01fe127c9258b31007a13c427b8053122600fc235860d080217ac09483a903e101561798278807b008c24b847f01fe127c92586330bd600f42778080807b03fc24f8b31007a0154791824b0ef100f624f8633004617ac598849708fe03ec23d85d70aea019c07f843d0bae127c9258023046e03041d486150079019e3198575011e18bc07f849f24962cc421e84d7278e3c8c93b825d07520a5c51b803d05c63a3c0c38db6807b3dec7b38da1007a3df2011c02309ee139c3178497166211ec07f81011e4639cc0348067075205a2033c2db0fd2019a034c06922b1040612987788047125c2f385e51662127c23f80fb08f603fc9258053020213c44898639007e11ac08480ff231a0394029812f235e492c21e920d02a215d408d83a9018237d40118f88821316d4298863b26c246bc09e80ff24962cc421e84d7016648342ba861b075222240d3800728a21bc498d4101893e03fc92584ef0232174423740ff8a0e421c830814509e2053431786330c6e04046c089d309aa127c24b80ff05aa179416786cf231a331409a811881ff040426a849f20c20534283839509e20514843840101fe1b3c040c469010211ba07fc10109aa141c1c9831b0b6a03fa082c9b514ae27944518a508203135408090870a0e160c08f859c8203141c84384f10c6e0e5483092dd0556040426a84970232124c0d2818d01d603a40a141018a0e4b74598843109e218dc319862f0536138491e40ffa10e41840a292dd0a0e0e5427886370556078c0a6817f06e603fc0d2818d033e427c7a8907f1dfe3e3c892845d040604840b2909721161ad408082fe81ff135408c40fb8c6e2f74779403f88a6168a011cda1007e3b5c1b98b690e3e1aac01185310f7103e62719177015e1bcc43e81dc81eb04cc91e40e58f0205dc27384f6818f361c77382d102f23b4c289408d8022125c8998104802702f40238011002602342e6807d0aa615d438384ed018e03949cf875d2416093c3d0820481cb1c1c2a992e5040a482c02880cb07460c72065c60f23624bda063c04700fa029487f8002811b011c93d807c8027004c0234019803249ea023c0a30083010465e80411826023405e804712e602160a58083a5ca000a023c17f074e1444042404180820f4c072835525da411c2c393650ef61e1c0c091090e06011a020c083017a2e3c59180c7187a441c3bd91090efa1bec431807d23c20f1c4fd8c2d03fa0102063cb8f053a3002041c083011a30f4883877b2212031a041d2ed0ef644240418c3d018f01f48f0946d078e22c45fc408380fa020c0dc80c68107004404185bd0b924bb41bb877b0f0e2e8488480ca810709fc03e86550ef61e1c884871b07a6346c11283f1066e45c41f385270be6020c00140ef8372000a076c08d13f50396881877b221210aa023c58722fa011c1aa86430cde1c6c823910b07a603349b280cb05a6454425a83130402160414680ff021e06243b940df9342427a06ecb5d135a0392057cfa50432147a04bc0171b79000e04b8033015e000c03e924d0f1d031e1e9809f1a65030e12f88b4812f02bc0518003815e025c01d8033000602b630380bd100207240e04003812e000c05682c3015e00146618f7317c902b6001809705ca175c019802b0159025e01980c3018e025c056cc8d04ee31ca04bc0c7006602b400185d7015e06443be86fb01ba477c8f2825f027a33e42d8809681bb031c0198be504ee2f32063c003015e06443be87630eaa00140568033085a030c6398003015e06443be87630eaa00140568033085a32a490080ae818702b400185d7001e0d7c05781910ef644243be87630066000c7658755000a030c6a1842d1a19030e019835f1b0e000c2eb80af018634cc298809f078e0ef49de82c90396342c05c802713e1030e0578033010e02f2056c0030bae00cc056802b166502b65a280af03221dec8848b6d2815000e05e80ad0186000c06380af006600ec5a2835f1b0e00145ad92cf078e0102063c02b0065000e06180ad015e000c5a286671761000e05780330186021c056863d018e209c5998b7500062c32063c0af0076030e06e80ad015e064406180c681bb00cc3f08800818f1df437d8b73198632345f2948523be0d5c05040c38066361c1af88011a8a00cc40080af1a66027c1e380411a1502b605781910ef6442406180c71986351469991e3015a027a063c033017a030c0578087018e037406880df198d034605c858301ae1a4c06885110172035c34980d10b064de400886d72662084c2ea817b0c2e0f3206fc033191e230c4f540dda6f2029c06dc35f02de3a02063c0c31952036c0638d0e81b732a405781910ef6442463991e31a05031e10680af000a0b44773886518b9030e01980a50fc21fc405e406b8cae1e1c38d877b22121df43858a871ee64b64a0591f300d6081c18c80ff096a1b7a04bc0af0066000432b937f1ede1df409e825f0e16025c68540af9a2202bc6488cc9079e00cc0618b79110a2faa061cbeb015e324466483cf0cfa2bda057cd27006623a413b8d470186029c5bc8beb04da031c1af804107c20f7c1958a17278e06740da8561072617ac0e888cf0be634e405780ef0b060042063cbeb018e3322061c03311d2030c015930d005602e40b08021281e)))) (q (q (ReplayFast.packedGroup 6 0x4dec497403b800a028a01bd1e3179500c601b803d005200c401d80050c46097c01f80430fce006c52a4043817a00dc014803d00624ba41af8d871d7e02dc05882fb0786354402a85a7092e13dc0268192807f02f401b81910efa1d8c2a5802900760014311825f02fa00f41af8d870062010c008803f009e127405b8055059a3b1c79184f11c7614440a281a9024a213c30c810280ab0d7c8ce8d510655013e23884951cce4b0a01fc029092e127c23880b701624b0c02682c103260f0c6a8806c807b010c008803b006e06443bd87430efa1d8c37d8755000a00a41728003025a188c12f826f007a152c0be803f017a4b9407e8edd027a11c41b6862506b20dec02f80630a0a21d201fc03703221df401d80030df6479409e92e5017900f601d88a300622b9c01b81910efa1bec01d803d23ca04f4041403d805200dc00281910efa1bec385803b0062188c5078023007900c601480370ac600ec0188d5903221df4002825f0f7a04f401f804f12fa010c00880030f7e0df402e85090739013e1af801b05a2233201fc0d71c9500c6014803f0eb200c201fc04f0752010c008803f0efe022c02a806500ce187428880de80cf0044288845480cb10dc899887880ab144411b87a50d45013e01480bd009e0c040148037000a010c05e803f009e0e7c0328089059e019c43c849b016e01540014067811211fc1848fb1016e3c8a032c0530112158c03282cf10f217544fb8011093a02dc6ce8ec7137e040a032c089002214541818393024e1d3c05b8d9d092a3e8c08184e7137d013e01f8029006e010c1a7804f1b0e06541688179018e14543a7847b0c021344265404f8006120402785a510f2015405b90a880bb010c2b185d500b721e4029c4810005013660281bd08f2045a018c0370052284c01883c7079e3b9c504403d84d22aba01dc04d007a00dc014803b00a6120400d804f10f226e402ac1af1faa2134979866501ee4a948bb862d01d641441d04053809a2792027c2cf1ef1013601e80bd007f00a42b1808701a100f601b81910efa1d54027825f0ec627ac014854b02fa000c00d804c807706443bd91090132026c6c38837107a4814436403183221dec884831522fe17cc01840358de6000a014c029006a00ec90089c4806b00a401d8035138500a605e803b010e00f405181910ef644240028029006a00fc5829201160d00fe00184e3006a1d8c972813d26fe2ce433c8b36807b00fc01d8035165a00fc900803c8087001c05e403f8076028c0028035007e207459780d3000500fe01d80a3000a00fc58380e1000500fe2b185d70146064401486fb06ae477c46480a105c100f601d8b3e806b00d401d803d017a000c3ba821b023a272201ec02b00e624bc00d803b139900d600180350ac6075201ac085017900c64eb8002804b000c52e8d3d199e2fbc01a803123c214a4625879306aa20cc37d870b044a4dc409e93d9192e00941d84031806a34f48f087990e361e4c3858bef07e608940188c97004a2a1a018c00300620f840e9860b1a5900d61e38e7907a6312c018c79d000500be00d8002804b325c37d90d523c9005650a801500623304653802f0efa1d8c38586fb0eaa00540088baf1126170c05f8025168500c60528cbc805f0054660802d8322004a014c77d0322028a00ac01512de285484380bc804b10b465f8023014e314a011d1df23ca097c04a40158046005465e4023817a28544498800802b2ebc6608a1502fe224c01d80a3168606443be86fb004632fc00a87bd23be04f462982d1002e083c18240239982028c0c8877d0eaa00149b68baf002b09a455c4007800626a496e8007002a006c01186e31071005686288f109be04bc97289a9000e4b7402e8583019e07b4305807d074e4d141f2801501ce3bdc10a8137027e058c8178d4105862dc2011c07d074e016a006caf100522bb2003c4d5000e2cc424f80ff281e492c0118119007e11ac05b8497001a0094791816d019e04a41d4810508f2006c30580f901ce1c4a012c0ff000e127c9258023023200fc235812f092e503c22892e508a200bc3bf80b724960ea411b8aa902ee03a424982090c1a4cc2011c023000e127c05b84971662503c07f877f01f600942ac815b06490096083924b228e124c23580e90986039401284f7217e3c8a012c4ef07524bbc2c88f208047001c24f80b1016e2cc424b940f01fe4b942718c0508f23b8401a866d075203e403f402189c61b641eb92de800f015415680070eea3014972858300a63bcc91e8479235e03fc925801b11e204bc8aa84e3087a033c81385272426182c057933301ce07e48c682df06a2051c09283a900ca00fc1188a311e0a389c2da80210f92510c79883ad1f8100860c887850f0e1d3438d802105c239dc0c58890804300247b38ea12551001e07f843d004600f403380210b0648f48a384930ea611ac71680d9025e174413c802500a613bc4f48147000d009607f8023247a008424980e901ca13dc07a83a9065d00862f18583072a04bc2728021006200b4033803d004603fc21e923d0d9a451c13d846b0ba2001e1d485b5228e11c48d7813d02a200ac30d8531004a0f8c4448007034e51449bf931a804b14c401287b91a6a418c0218e1f0fbd0096298827928a21f24012403d8c1a00f2033c0ff00cd00f607f803d00cf) (ReplayFast.packedGroup 6 0x340028019005100160c880050026003c006401983221e1c38d877d0df6001400085d7001a002c6f18b0f105a00b200bc02100270004009924d0011004e00c801700260054006801d04f20e8c00f93611112211423292d6803f004c00c801d002e000400483a304f20054006801f0c6e18c431a81a10bd61834422401f877a15ec1e182a519de0ccc0e781d30d4a222442285f908c602d200ec00100121f9400b80190daa007416b8be31eee297c6a9800d0746186c6b9401d802e006436a84cd17c600046a98009001a0ef41e082790c6a074c2f585ef03a214dc3088617207e044c6bb4019802e002400082d100320d341a7857b0c6a4b540e885f3039603241e0401985a24e3c1cf80770372085a00bc0091b0e0d7c0008015001a03bc00b936105b20b5c00181d306821d441e383e11026149c1d285210ec219d424392891db201649018888802f0d7c00e80088027002400a8001001a002c00885c900261754023819106be361c3c186db00320b940dc82d1012e005c773825f26520cdc15e82bf00e201bc2eb880920c6410c8e28e828033004c023835f000200542ea800d0022172413c80190c5a15843f5801f21760e8442d834b03323a1200fc013008e0d7c00a8009000200642b087eb0abe18cc13c8d870baa003400885c9003e4c7401b87d9033a07ac01c401f8012004c023835f003b01341e140198012000400980471b0e0d7c00a8019003e00743f580310be6180c300831501660f1c06a80a91c82052438240318026011c1af80150012006400f87eb000209e42ea800d0bd600c401bc01f263a466c33a92890841006600480010026011c1af80190bd217ac0188037036a02f201bc013008e0d7c00a85d5001a00442e480090002002c27484851b121eac8318383214500c61a0800280330024009804706be003400885c9001617cc18a83c70682418c3644013814a00260048013001600c450c8019032100b68ef826100d500663bd9109001625e2009c00b01d9002600080190026002400589e6802700042a98575002600bc00080531c7d004e4ef8009817a002400589cf001209e44978007005a1df437d80150baa05cc0058001001a098ca4283710026006c83185311fdd004e09e85e3000e00440258c931fc6108c64440098002002401b85530a36000a004c037001a0024131800125fa004c0308190806f02f4004800d04c6008c0c8877d0df60dc409e92e5005e28ca011c0010aa64bec00940098012000487f89cc8013005400680090b7e2742004c92f1396097c00a80010e0e4bf4276800925fa00443838553040a2db4298920b0ade01440658286802b008c94e800b006e0104000800d017a005449783a3072629a42e8832911fa2e943b54015802a4a7413c40158002065400085ff253a002c01b8bf9000215642f582c100764bb43be870b013e005487e8c888077002c4ab4037804600dc1af929d004100de00080bd0ab2194403d80028047016c000c023015a008c00080370b62097c05e8a330012277a01bc0bd0006008c00384e309e213dc078851106fa071c30c808c8047002c0118031141a002c9008a188063002c51a801b14a100a60058b47290a2eca011c07d0052008c01b800b06be00c201bc0db00f900c605e80791a15008e0188047002200a40058001006e008405e8003004632242718c950a0601d47708c92806f0084018804703221e1c38d8029001600043f38cf9066e008c62b80c51cee25940a58c028047011c0c8877b22121df438586fb0016008c5d991e317bd00c6014800b000200840038cb507663202014c07d005606440058001001a003c9008bb305c23dba007c00b166a003c5d04021801631d49008caa801f1df437d800b0b3e521462b400d80420034014800301ba003a014c00d005e008400680931361008600589b7001605c455e800325da1dec884800d001603346cf83c70f3a2a62006c00b00422aac006877b22122bb48f18abc801b002c0c89107001a0102010c021005200c401b801303221df437d89ab23be097c0554037805226ca018c021005226ac01881ef0ee100c632b877d0df6063c8ef4029817a008401485b104be1b0432b877d0df6477c3fe880080532cc44004021950200843fc8801134d0086542800b806200a40058021006e1d9c49780050322097c3be875526da329c02b8cae806f02f401080a3004f0d7c03c80028043002c05e80310052009c043803b111a329c65686570ef64424294946d0cbe17cc6579331000600842a240278ece00c4005892f04be00146278f6f1755002e01d80310cae1dec884803d0bae002c01b865711920d5c0508f6e801700c40138b99004e00ec01880bd005231c432b87850e9a14a4503825118ee002c01e887101c6027c1ea87870e360b940e284f7266a011409e843d1cee224464f816a807b009c01d86570ef644243be8755006202f401e936d04be24bc128920118e2487ca36403d9a0e478c63c4027807a00ec03e86570ef644243be8763006202f40138043102600fc29386b725be28cc1288d34808700c405e807d004e195c3be8755078e4ef4021936d04be24bc026c1d30005010e00193691471009e01383c70b524ef2013c8130a4e009a01fc09f1a0d00f601d8031017a00a40518ee7078e0f9c2f9933100060d7c6c3821b0176)) (q (ReplayFast.packedGroup 4 0x262448002800f001c0198031017a43fc00484e309ee04f400d929d0076056401f847109061d948ad91e50015001e01880330036000401880bd006600ec01e800b000e00442e38ecf02ce002200bc0bd0027004c00ac00706de000a009c013002a00e4011801d001e00840168529285e10d40618e74802b004c00e8023004200b429483d306aa20cc3588037044a01040e991688027008c0108027003a003c1e791e309d61d2a004c01f005e006400b8013079e009400c8015002e00ac00983cf002e27ac33e8008804b22144f5400180020092020c001012100fe00088ce807b00044de403b8002284201cc001268900de0008d108063000451d402d800230c2014c00116c1008e0008bce80430004684401f8002345a00ec001196100660008a62802f0004669401580022e02009c0011935003e0008c7a801b0004578400b800227b2004c00116010016271800280030014004924d0001001600480050002004c00b80b90492503c30f830923b2356417540058032003c0098015001a002c002801d19262fb41ab83db1d76332a00ec0050032003c009800d0016432444a877d0e8e2e82002c00f000a004c00a800d00162e3c60080f3188e16fc7b74019801e00140098015001a002c4568b7a801f008c002c009000249340c8877d0df6) (q (ReplayFast.packedGroup 2 0x1400188010001000e04c80028003001c05e8013001a00a40038001001a008a000c00900220034000826d0016003a008c01d001b001c00a80bc801702f48ef86f922120d5c1e78e211d7606fc00686470cc6149c01a4003813a000a004c017005602f437a804d000a000c02492e300120672001c5230005) (ReplayFast.packedGroup 0 0x7017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34242 : (runProg 6 (evenMask 217) (s34242,get4 s34242 0) p34242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h63 h64 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s34242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4142 u84 84),(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),(R (R Z4964 u14 14) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z5425,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2854 120),(R Z6847 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z185,Z4406,(R (R Z7745 u28 28) u98 98),Z185⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5078 u42 42) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1905,(R Z5545 u42 42),Z1905,Z1905⟩,⟨Z3352,(R Z7033 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4738 u14 14) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5188 u84 84) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2210 u44 44),(R (R (R Z5715 u38 38) u42 42) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3570,(R Z7254 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z547,(R (R Z4849 u38 38) u42 42),Z547,Z547⟩,⟨Z1373,(R Z5308 u124 124),Z1373,Z1373⟩,⟨Z2626,Z6757,Z2626,Z2626⟩,⟨Z3861,Z7437,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4205,Z7625,(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R (R Z4992 u14 14) u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z5448,Z1771,Z1771⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6864,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4456 u96 96),(R (R Z7765 u28 28) u44 44),(R Z268 u14 14)⟩,⟨(R Z966 u84 84),(R (R Z5102 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5592 u96 96),Z1977,Z1977⟩,⟨Z3390,Z7126,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z4762 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5214 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5762 u42 42) u45 45),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3633,(R Z7288 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z584,Z4889,Z584,Z584⟩,⟨Z1393,(R Z5334 u90 90),Z1393,Z1393⟩,⟨Z2656,(R Z6783 u28 28),Z2656,Z2656⟩,⟨Z3915,Z7469,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4274 u42 42) u90 90),(R Z7684 u44 44),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R Z5015 u14 14) u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5482 u45 45),Z1821,Z1821⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4547 u38 38) u124 124),(R (R Z7799 u44 44) u98 98),(R u7 Z304 7)⟩,⟨Z1023,(R (R Z5123 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3446,Z7157,Z3446,Z3446⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4790 u90 90) u107 107),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1196,(R (R Z5237 u42 42) u96 96),Z1196,Z1196⟩,⟨(R u48 Z2463 48),(R (R Z5812 u107 107) u124 124),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3696,Z7337,Z3696,Z3696⟩⟩,⟨⟨(R Z620 u14 14),(R Z4922 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5355 u45 45) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2676,Z6803,Z2676,Z2676⟩,⟨(R Z4015 u107 107),(R Z7502 u28 28),(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4347,(R Z7723 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z866,(R (R Z5049 u14 14) u124 124),Z866,Z866⟩,⟨Z1862,(R Z5522 u42 42),Z1862,Z1862⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6988 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4635 u45 45),Z7830,(R u71 Z327 71)⟩,⟨Z1074,(R (R (R Z5149 u42 42) u45 45) u84 84),Z1074,Z1074⟩,⟨(R u57 Z2097 57),(R Z5666 u42 42),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3521,Z7200,Z3521,Z3521⟩⟩,⟨⟨Z500,(R Z4817 u107 107),Z500,Z500⟩,⟨(R u121 Z1276 121),(R (R Z5266 u38 38) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),Z6730,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3800,(R Z7394 u44 44),Z3800,Z3800⟩⟩,⟨⟨Z649,(R (R (R Z4942 u14 14) u42 42) u90 90),Z649,Z649⟩,⟨Z1591,(R (R Z5386 u90 90) u107 107),Z1591,Z1591⟩,⟨(R Z2745 u61 61),Z6824,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4076 u14 14),Z7549,(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4154 u84 84) u107 107),(R Z7594 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R (R Z4969 u14 14) u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5431 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2863,Z6851,Z2863,Z2863⟩⟩,⟨⟨(R Z191 u84 84),(R Z4422 u96 96),(R Z7749 u28 28),(R Z191 u84 84)⟩,⟨Z926,(R (R Z5084 u84 84) u90 90),Z926,Z926⟩,⟨Z1914,(R Z5553 u107 107),Z1914,Z1914⟩,⟨Z3359,(R Z7072 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4745 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5196 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z5723 u38 38) u107 107) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3589,Z7262,Z3589,Z3589⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4854 u38 38),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1378,(R (R Z5317 u42 42) u90 90),Z1378,Z1378⟩,⟨Z2634,Z6762,Z2634,Z2634⟩,⟨Z3866,(R Z7446 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4222 u45 45),Z7630,(R u65 Z28 65)⟩,⟨(R u48 Z776 48),(R Z4997 u14 14),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1790,(R (R Z5455 u38 38) u107 107),Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z284,(R Z4478 u107 107),(R Z7771 u98 98),Z284⟩,⟨Z971,(R (R Z5107 u45 45) u84 84),Z971,Z971⟩,⟨(R u7 Z1987 7),(R (R (R Z5600 u38 38) u45 45) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3417,(R (R Z7133 u28 28) u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R Z4768 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5222 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z5774 u42 42),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩,⟨⟨Z588,(R (R Z4906 u14 14) u84 84),Z588,Z588⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5340 u90 90) u96 96),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2660,Z6787,Z2660,Z2660⟩,⟨(R Z3974 u14 14),(R Z7479 u44 44),(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4283 u45 45) u90 90),(R Z7690 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6925,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4570 u42 42),(R Z7809 u98 98),(R u7 Z310 7)⟩,⟨Z1051,(R (R Z5129 u84 84) u107 107),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R (R (R Z5630 u45 45) u96 96) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3471,(R Z7169 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z477,(R (R Z4797 u90 90) u124 124),Z477,Z477⟩,⟨(R Z1206 u56 56),(R Z5242 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2509 57),(R (R Z5830 u45 45) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7352,Z3756,Z3756⟩⟩,⟨⟨Z626,(R (R Z4926 u14 14) u38 38),Z626,Z626⟩,⟨Z1554,(R (R (R Z5363 u38 38) u42 42) u90 90),Z1554,Z1554⟩,⟨Z2686,Z6809,Z2686,Z2686⟩,⟨(R Z4042 u124 124),Z7517,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4371 u96 96),(R Z7729 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,(R (R Z5060 u84 84) u96 96),Z879,Z879⟩,⟨(R Z1866 u98 98),Z5527,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z3318,(R (R Z6997 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4644 u45 45) u124 124),(R Z7843 u44 44),(R u71 Z331 71)⟩,⟨Z1079,(R (R (R Z5155 u42 42) u84 84) u124 124),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5674 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3528,Z7212,Z3528,Z3528⟩⟩,⟨⟨Z518,Z4822,Z518,Z518⟩,⟨(R Z1282 u90 90),(R Z5273 u42 42),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6737,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3823,(R Z7407 u44 44),Z3823,Z3823⟩⟩,⟨⟨Z680,(R (R Z4947 u14 14) u90 90),Z680,Z680⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5393 u45 45) u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6832,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R (R Z4092 u14 14) u45 45),(R Z7561 u44 44),(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4167 u84 84),(R Z7605 u98 98),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R (R Z4977 u14 14) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5435 u45 45) u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2911 120),(R Z6856 u98 98),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4434 u96 96) u107 107),(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R Z5090 u84 84),Z940,Z940⟩,⟨Z1922,(R (R Z5564 u45 45) u124 124),Z1922,Z1922⟩,⟨Z3376,(R Z7091 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4752 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5203 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z5730 u38 38) u45 45) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3611,(R Z7269 u98 98),Z3611,Z3611⟩⟩,⟨⟨Z576,(R (R Z4860 u42 42) u45 45),Z576,Z576⟩,⟨Z1385,(R Z5322 u90 90),Z1385,Z1385⟩,⟨Z2643,Z6773,Z2643,Z2643⟩,⟨Z3881,(R Z7450 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u90 90),(R (R Z7648 u28 28) u44 44),(R u65 Z32 65)⟩,⟨Z785,(R (R (R Z5003 u14 14) u38 38) u107 107),Z785,Z785⟩,⟨Z1803,(R (R Z5462 u38 38) u124 124),Z1803,Z1803⟩,⟨(R u121 Z2957 121),Z6875,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4494,Z7780,Z289⟩,⟨Z977,(R (R Z5113 u84 84) u124 124),Z977,Z977⟩,⟨(R u7 Z1995 7),(R (R (R Z5606 u38 38) u96 96) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,(R Z7147 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5226 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z5784 u42 42) u124 124),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3651,(R Z7310 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z592,(R (R (R Z4910 u14 14) u38 38) u84 84),Z592,Z592⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5344 u45 45) u90 90) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2664,Z6791,Z2664,Z2664⟩,⟨(R Z3986 u90 90),(R Z7485 u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4307 u90 90) u124 124),(R Z7701 u44 44),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z5030 u14 14) u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R Z5511 u42 42) u96 96),Z1837,Z1837⟩,⟨(R u121 Z3059 121),Z6944,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4590 u45 45) u107 107),(R (R Z7814 u44 44) u98 98),(R u71 Z318 71)⟩,⟨Z1058,(R Z5134 u84 84),Z1058,Z1058⟩,⟨(R u120 Z2059 120),(R (R Z5645 u96 96) u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩,⟨⟨(R Z487 u90 90),(R Z4805 u45 45),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5250 u45 45),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2535 121),Z6718,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3764,(R (R Z7358 u28 28) u44 44),Z3764,Z3764⟩⟩,⟨⟨Z632,(R Z4932 u14 14),Z632,Z632⟩,⟨Z1558,(R (R (R Z5373 u42 42) u90 90) u107 107),Z1558,Z1558⟩,⟨(R u120 Z2698 120),Z6813,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨(R (R Z4052 u14 14) u84 84),(R Z7522 u28 28),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4380 u38 38),(R Z7736 u28 28),Z160⟩,⟨Z887,(R Z5068 u84 84),Z887,Z887⟩,⟨Z1871,(R (R Z5533 u38 38) u107 107),Z1871,Z1871⟩,⟨Z3323,(R Z7009 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R Z4703 u124 124),(R Z7849 u44 44),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5163 u84 84) u107 107) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z5683 u45 45),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3546,Z7235,Z3546,Z3546⟩⟩,⟨⟨Z525,(R (R Z4830 u45 45) u96 96),Z525,Z525⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5283 u107 107) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6743,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3833,(R Z7413 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4953 u14 14) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5408 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),Z6837,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4106 u14 14),(R Z7568 u28 28),(R Z4106 u14 14),(R Z4106 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4191 u90 90),Z7613,(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R (R Z4985 u14 14) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5441 u96 96) u124 124),Z1765,Z1765⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z6860 u98 98),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4447 u96 96),(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z956,(R Z5096 u84 84),Z956,Z956⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5579 u124 124),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3384,Z7104,Z3384,Z3384⟩⟩,⟨⟨Z386,(R Z4756 u84 84),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5209 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R (R (R Z5753 u42 42) u45 45) u107 107),Z2336,Z2336⟩,⟨Z3616,Z7275,Z3616,Z3616⟩⟩,⟨⟨Z580,(R (R Z4874 u107 107) u124 124),Z580,Z580⟩,⟨Z1389,(R (R Z5329 u38 38) u90 90),Z1389,Z1389⟩,⟨Z2649,Z6779,Z2649,Z2649⟩,⟨Z3886,(R Z7461 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4262 u90 90) u96 96),(R Z7656 u44 44),(R u1 Z36 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5008 u14 14) u38 38),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1816 u107 107),(R (R Z5471 u42 42) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6880 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4523 u38 38) u45 45),(R Z7791 u44 44),Z293⟩,⟨Z986,(R (R (R Z5118 u84 84) u96 96) u107 107),Z986,Z986⟩,⟨(R u71 Z2010 71),(R (R (R Z5615 u42 42) u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3437,Z7153,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z431 65),(R Z4785 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,Z5231,Z1183,Z1183⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z5794 u45 45) u107 107) u124 124),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3670,Z7327,Z3670,Z3670⟩⟩,⟨⟨Z596,(R (R Z4916 u14 14) u84 84),Z596,Z596⟩,⟨Z1487,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1487,Z1487⟩,⟨Z2669,Z6799,Z2669,Z2669⟩,⟨(R Z3998 u96 96),Z7496,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4322,Z7713,(R Z87 u98 98)⟩,⟨(R u65 Z854 65),(R Z5042 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1852,(R Z5516 u96 96),Z1852,Z1852⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6961 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4627 u45 45),Z7825,(R u71 Z322 71)⟩,⟨Z1067,(R (R Z5142 u38 38) u84 84),Z1067,Z1067⟩,⟨(R u120 Z2072 120),(R Z5658 u38 38),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3506,Z7193,Z3506,Z3506⟩⟩,⟨⟨(R Z492 u90 90),(R Z4811 u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u57 Z1245 57),(R (R Z5258 u38 38) u42 42),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2544 121),Z6725,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3780,Z7380,Z3780,Z3780⟩⟩,⟨⟨Z641,(R (R Z4938 u14 14) u90 90),Z641,Z641⟩,⟨Z1564,(R (R Z5378 u42 42) u90 90),Z1564,Z1564⟩,⟨Z2735,Z6817,Z2735,Z2735⟩,⟨(R Z4062 u14 14),(R Z7528 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨Z165,(R Z4390 u45 45),(R Z7740 u28 28),Z165⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,(R Z5538 u38 38),Z1899,Z1899⟩,⟨Z3337,Z7020,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),(R Z4734 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R Z5178 u84 84),Z1103,Z1103⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z5700 u124 124),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3563,(R (R Z7249 u28 28) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R Z543 u107 107),(R Z4838 u38 38),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1364 u28 28),(R (R Z5290 u45 45) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,⟨Z3854,Z7421,Z3854,Z3854⟩⟩,⟨⟨Z705,(R (R Z4958 u14 14) u45 45),Z705,Z705⟩,⟨Z1659,Z5419,Z1659,Z1659⟩,⟨(R u63 Z2839 63),(R Z6843 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7584 u44 44),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4144 u84 84),(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R (R Z4966 u14 14) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2855 120),(R Z6848 u98 98),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4407,(R (R Z7746 u28 28) u98 98),(R Z188 u84 84)⟩,⟨Z917,(R (R (R Z5080 u45 45) u84 84) u90 90),Z917,Z917⟩,⟨Z1908,(R Z5547 u42 42),Z1908,Z1908⟩,⟨Z3353,Z7034,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R Z4739 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R Z5193 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2212 u44 44),(R (R (R Z5717 u38 38) u45 45) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3572,(R Z7255 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z548,(R (R Z4850 u38 38) u107 107),Z548,Z548⟩,⟨Z1374,(R Z5313 u90 90),Z1374,Z1374⟩,⟨Z2629,Z6759,Z2629,Z2629⟩,⟨Z3862,Z7442,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4211 u38 38),(R Z7627 u44 44),(R u65 Z25 65)⟩,⟨Z754,(R (R Z4993 u14 14) u107 107),Z754,Z754⟩,⟨Z1773,Z5449,Z1773,Z1773⟩,⟨(R u57 Z2939 57),(R Z6865 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4462 u96 96) u124 124),(R Z7766 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z967 u84 84),(R Z5103 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5596 u96 96) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z401 1),(R Z4763 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5763 u42 42) u45 45),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3635,(R Z7289 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z585,(R Z4892 u124 124),Z585,Z585⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5335 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2657,Z6784,Z2657,Z2657⟩,⟨(R Z3923 u96 96),(R Z7470 u44 44),(R Z3923 u96 96),(R Z3923 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4275 u42 42) u90 90),Z7685,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R Z5016 u14 14) u42 42),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5484 u45 45),Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4554 u42 42) u107 107),(R Z7800 u98 98),(R u7 Z305 7)⟩,⟨Z1032,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R Z5626 u45 45) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3449,(R Z7163 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z467,(R (R Z4791 u45 45) u90 90),Z467,Z467⟩,⟨Z1199,(R (R Z5238 u96 96) u107 107),Z1199,Z1199⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z5823 u45 45),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3716,(R Z7343 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4923 u14 14),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5357 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2680,Z6804,Z2680,Z2680⟩,⟨(R Z4018 u45 45),(R Z7508 u44 44),(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4348,Z7725,(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,(R (R Z5052 u14 14) u124 124),Z875,Z875⟩,⟨Z1863,(R Z5523 u107 107),Z1863,Z1863⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6990,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u45 45),Z7831,(R u71 Z328 71)⟩,⟨Z1075,(R (R Z5151 u42 42) u84 84),Z1075,Z1075⟩,⟨(R u121 Z2115 121),(R Z5667 u42 42),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3522,Z7201,Z3522,Z3522⟩⟩,⟨⟨Z503,(R Z4818 u45 45),Z503,Z503⟩,⟨(R u121 Z1277 121),(R (R Z5268 u42 42) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3803,Z7396,Z3803,Z3803⟩⟩,⟨⟨Z650,(R (R (R Z4943 u14 14) u90 90) u107 107),Z650,Z650⟩,⟨(R Z1600 u96 96),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2757,(R Z6829 u28 28),Z2757,Z2757⟩,⟨(R (R Z4082 u14 14) u42 42),Z7550,(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4158 u45 45) u84 84),(R Z7595 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R Z4971 u14 14) u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z5432 u38 38) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2877 u127 127),(R Z6852 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4426 u38 38) u96 96),(R (R Z7750 u28 28) u44 44),(R Z192 u84 84)⟩,⟨Z928,(R (R (R Z5086 u84 84) u90 90) u124 124),Z928,Z928⟩,⟨Z1919,(R (R Z5557 u107 107) u124 124),Z1919,Z1919⟩,⟨Z3372,Z7075,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R Z4746 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R Z5199 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R Z2290 u107 107) u112 112),(R (R Z5726 u38 38) u45 45),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3591,(R Z7265 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z573,(R Z4855 u38 38),Z573,Z573⟩,⟨Z1379,(R (R Z5318 u90 90) u107 107),Z1379,Z1379⟩,⟨Z2635,Z6766,Z2635,Z2635⟩,⟨Z3868,(R Z7447 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4223 u45 45),Z7631,(R u65 Z29 65)⟩,⟨(R u48 Z777 48),(R Z4998 u14 14),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1791,(R (R Z5456 u38 38) u45 45),Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6872,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z286,(R Z4482 u45 45),(R (R Z7772 u44 44) u98 98),Z286⟩,⟨Z973,(R Z5109 u84 84),Z973,Z973⟩,⟨(R u7 Z1990 7),(R (R Z5602 u38 38) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),Z4769,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5223,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z5775 u42 42),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3645,(R Z7297 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z589,(R (R Z4907 u14 14) u84 84),Z589,Z589⟩,⟨Z1447,(R (R (R Z5341 u38 38) u90 90) u96 96),Z1447,Z1447⟩,⟨Z2661,Z6788,Z2661,Z2661⟩,⟨(R Z3978 u84 84),Z7481,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4291 u90 90),(R (R Z7693 u28 28) u44 44),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R (R Z5023 u14 14) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R Z5497 u124 124),Z1830,Z1830⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4571 u42 42),(R Z7810 u98 98),(R u7 Z314 7)⟩,⟨Z1053,(R (R Z5130 u45 45) u84 84),Z1053,Z1053⟩,⟨Z2024,(R Z5638 u96 96),Z2024,Z2024⟩,⟨Z3472,Z7170,Z3472,Z3472⟩⟩,⟨⟨Z479,Z4799,Z479,Z479⟩,⟨(R Z1207 u56 56),(R Z5243 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2512 57),(R (R Z5833 u45 45) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z7353 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z628,(R (R Z4927 u14 14) u42 42),Z628,Z628⟩,⟨Z1555,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1555,Z1555⟩,⟨(R Z2689 u56 56),(R Z6810 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R Z4043 u124 124),(R Z7518 u44 44),(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4374,(R (R Z7733 u28 28) u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z881,(R Z5061 u84 84),Z881,Z881⟩,⟨(R Z1867 u98 98),Z5528,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z3319,(R Z6998 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),Z4679,(R Z7844 u44 44),(R u71 Z332 71)⟩,⟨Z1082,(R (R (R Z5157 u45 45) u84 84) u107 107),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R (R Z5678 u107 107) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3530,(R Z7217 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z519,(R Z4824 u124 124),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5275 u42 42) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3824,Z7408,Z3824,Z3824⟩⟩,⟨⟨Z683,(R (R Z4948 u14 14) u90 90),Z683,Z683⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5395 u45 45) u90 90) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6833,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4098 u14 14),(R Z7562 u44 44),(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),(R Z7607 u98 98),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R (R (R Z4981 u14 14) u42 42) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u38 38),(R Z5437 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6857 u98 98),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4436 u96 96) u107 107),(R (R Z7755 u28 28) u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R (R Z5091 u38 38) u84 84),Z942,Z942⟩,⟨Z1923,Z5572,Z1923,Z1923⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R Z4753 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5204 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5738 u38 38),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3613,(R Z7270 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z577,(R (R Z4868 u45 45) u107 107),Z577,Z577⟩,⟨Z1386,(R Z5323 u90 90),Z1386,Z1386⟩,⟨Z2645,Z6774,Z2645,Z2645⟩,⟨Z3882,(R Z7451 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4258 u90 90),(R Z7649 u28 28),(R u65 Z33 65)⟩,⟨Z795,(R (R (R Z5004 u14 14) u38 38) u45 45),Z795,Z795⟩,⟨(R Z1813 u107 107),(R (R Z5465 u42 42) u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,Z4498,(R Z7783 u44 44),Z290⟩,⟨Z980,(R (R Z5115 u84 84) u96 96),Z980,Z980⟩,⟨(R u7 Z1996 7),(R (R (R Z5609 u42 42) u45 45) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,(R (R Z7148 u44 44) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5227 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5790 u45 45) u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3661,Z7320,Z3661,Z3661⟩⟩,⟨⟨Z593,(R (R (R Z4911 u14 14) u42 42) u84 84),Z593,Z593⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5346 u90 90) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2665,Z6793,Z2665,Z2665⟩,⟨(R Z3987 u90 90),Z7490,(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4315,(R Z7707 u98 98),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z5031 u14 14) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,(R (R Z5512 u96 96) u107 107),Z1849,Z1849⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z6954,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4602 u107 107),Z7821,(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5136 u84 84) u124 124),Z1060,Z1060⟩,⟨(R u120 Z2062 120),(R (R Z5648 u96 96) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3501,Z7182,Z3501,Z3501⟩⟩,⟨⟨(R Z489 u90 90),Z4807,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1235,Z5252,Z1235,Z1235⟩,⟨(R u121 Z2538 121),Z6720,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3775,(R Z7359 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z635,(R Z4933 u14 14),Z635,Z635⟩,⟨(R u63 Z1560 63),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u120 Z2704 120),(R Z6814 u44 44),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨(R Z4054 u14 14),(R Z7525 u28 28),(R Z4054 u14 14),(R Z4054 u14 14)⟩⟩⟩,⟨⟨⟨Z162,(R Z4383 u42 42),(R (R Z7737 u28 28) u44 44),Z162⟩,⟨Z897,(R Z5069 u84 84),Z897,Z897⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5534 u38 38) u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3326,(R Z7011 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4704 u124 124),(R Z7850 u44 44),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5166 u45 45) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5685 u45 45) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3547,Z7245,Z3547,Z3547⟩⟩,⟨⟨Z531,(R Z4832 u96 96),Z531,Z531⟩,⟨Z1341,(R Z5286 u45 45),Z1341,Z1341⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6744 u44 44),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3835,(R Z7415 u98 98),Z3835,Z3835⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4954 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5410 u90 90) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z6839 u28 28),Z2825,Z2825⟩,⟨(R Z4107 u14 14),(R Z7578 u28 28),(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,Z7615,(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R (R Z4986 u14 14) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,(R Z5444 u42 42),Z1767,Z1767⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z6861 u98 98),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4450 u96 96),(R Z7761 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R Z5097 u84 84),Z958,Z958⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5582 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3385,Z7105,Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R Z4757 u38 38) u84 84),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5211 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,(R (R Z5755 u42 42) u107 107),Z2339,Z2339⟩,⟨Z3619,Z7276,Z3619,Z3619⟩⟩,⟨⟨Z581,(R Z4877 u45 45),Z581,Z581⟩,⟨Z1390,(R (R Z5330 u42 42) u90 90),Z1390,Z1390⟩,⟨Z2651,Z6780,Z2651,Z2651⟩,⟨Z3895,(R Z7463 u98 98),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4263 u90 90) u96 96),(R Z7674 u44 44),(R u1 Z37 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5010 u14 14) u38 38) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1817 u107 107),(R (R Z5473 u45 45) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨Z294,(R (R Z4524 u38 38) u45 45),(R Z7792 u44 44),Z294⟩,⟨Z989,(R (R (R Z5119 u45 45) u84 84) u96 96),Z989,Z989⟩,⟨(R u71 Z2012 71),(R (R (R Z5617 u45 45) u96 96) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3441,(R Z7154 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z436,(R (R Z4786 u90 90) u96 96),Z436,Z436⟩,⟨Z1184,(R Z5233 u124 124),Z1184,Z1184⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5802 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3689,Z7329,Z3689,Z3689⟩⟩,⟨⟨Z597,(R (R Z4917 u14 14) u84 84),Z597,Z597⟩,⟨Z1490,(R (R Z5352 u38 38) u90 90),Z1490,Z1490⟩,⟨Z2670,Z6800,Z2670,Z2670⟩,⟨Z4002,(R Z7497 u44 44),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z88,(R Z4330 u42 42),(R Z7714 u44 44),Z88⟩,⟨(R u65 Z856 65),(R Z5043 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z5517 u96 96),Z1853,Z1853⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6966,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4630 u45 45),(R Z7827 u44 44),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5143 u38 38) u84 84),Z1070,Z1070⟩,⟨(R u120 Z2075 120),(R Z5659 u38 38),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3512,Z7195,Z3512,Z3512⟩⟩,⟨⟨Z493,(R Z4813 u96 96),Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z5260 u38 38) u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2547 121),Z6726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z7382,Z3784,Z3784⟩⟩,⟨⟨Z644,(R (R (R Z4939 u14 14) u90 90) u96 96),Z644,Z644⟩,⟨(R u63 Z1566 63),(R (R (R Z5380 u42 42) u90 90) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6818,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4066 u14 14),(R Z7529 u28 28),(R Z4066 u14 14),(R Z4066 u14 14)⟩⟩⟩,⟨⟨⟨Z178,Z4399,(R (R Z7741 u28 28) u98 98),Z178⟩,⟨(R Z913 u84 84),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1900,(R (R Z5540 u38 38) u124 124),Z1900,Z1900⟩,⟨Z3339,Z7028,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4735 u14 14) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R Z5179 u84 84),Z1105,Z1105⟩,⟨Z2200,(R (R (R Z5709 u38 38) u42 42) u45 45),Z2200,Z2200⟩,⟨Z3564,(R Z7250 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z544 u107 107),(R Z4840 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1365 u28 28),Z5298,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2619,Z6749,Z2619,Z2619⟩,⟨Z3858,(R Z7424 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z707 7),(R Z4960 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5420 u38 38),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2842 63),(R (R Z6844 u28 28) u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4135 u84 84),Z7586,(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4150 u42 42) u84 84),(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z4967 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5427,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2857 120),Z6849,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z189,(R Z4414 u124 124),(R (R Z7747 u28 28) u98 98),Z189⟩,⟨Z919,(R (R Z5082 u84 84) u90 90),Z919,Z919⟩,⟨Z1909,(R (R Z5549 u42 42) u124 124),Z1909,Z1909⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4740 u14 14) u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5194 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2213 u44 44),(R (R Z5720 u38 38) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z551,(R (R Z4851 u38 38) u45 45),Z551,Z551⟩,⟨Z1375,(R (R Z5314 u90 90) u96 96),Z1375,Z1375⟩,⟨Z2632,(R Z6760 u44 44),Z2632,Z2632⟩,⟨Z3863,(R Z7444 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4215 u42 42),(R Z7628 u44 44),(R u65 Z26 65)⟩,⟨Z758,(R (R Z4994 u14 14) u45 45),Z758,Z758⟩,⟨Z1787,(R Z5452 u124 124),Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4463 u96 96) u124 124),(R Z7767 u28 28),(R Z270 u38 38)⟩,⟨(R Z968 u84 84),(R (R Z5105 u42 42) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z5598 u38 38) u42 42) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3413,(R Z7130 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z402 1),(R Z4764 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),Z5217,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2347 u125 125),(R (R Z5764 u42 42) u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3641,Z7290,Z3641,Z3641⟩⟩,⟨⟨Z586,(R (R Z4904 u14 14) u84 84),Z586,Z586⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5336 u90 90),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2658,(R Z6785 u98 98),Z2658,Z2658⟩,⟨(R Z3939 u107 107),Z7471,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4278 u90 90) u107 107),(R Z7688 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z5017 u14 14) u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R (R Z5486 u45 45) u124 124),Z1824,Z1824⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4559 u42 42) u45 45),(R Z7802 u98 98),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z5127 u38 38) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R (R Z5627 u45 45) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3469,(R Z7167 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z470,(R Z4793 u90 90),Z470,Z470⟩,⟨Z1203,(R (R Z5239 u45 45) u96 96),Z1203,Z1203⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z5824 u45 45),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3719,Z7346,Z3719,Z3719⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z4924 u14 14) u96 96),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R Z1499 u125 125),(R Z5358 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2681,Z6807,Z2681,Z2681⟩,⟨(R Z4020 u45 45),(R Z7512 u28 28),(R Z4020 u45 45),(R Z4020 u45 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4356,(R Z7727 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨Z1864,(R Z5524 u45 45),Z1864,Z1864⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6992 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4642 u45 45) u124 124),Z7832,(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5152 u42 42) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R (R Z5670 u42 42) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,(R Z7205 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z514,Z4820,Z514,Z514⟩,⟨(R u121 Z1279 121),(R (R Z5269 u42 42) u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2570,Z6733,Z2570,Z2570⟩,⟨Z3805,Z7398,Z3805,Z3805⟩⟩,⟨⟨Z651,(R (R (R Z4944 u14 14) u45 45) u90 90),Z651,Z651⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5391 u45 45) u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2761,Z6830,Z2761,Z2761⟩,⟨(R (R Z4084 u14 14) u42 42),(R Z7557 u44 44),(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4159 u45 45) u84 84),(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),(R Z4973 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u98 98),(R (R Z5433 u42 42) u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6853,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z194,(R (R Z4428 u38 38) u96 96),(R Z7751 u28 28),Z194⟩,⟨Z932,(R Z5088 u84 84),Z932,Z932⟩,⟨Z1920,(R Z5560 u45 45),Z1920,Z1920⟩,⟨Z3373,Z7079,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4749 u14 14) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5200 u45 45) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5727 u38 38) u45 45),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3593,(R Z7267 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z574,(R (R Z4857 u38 38) u124 124),Z574,Z574⟩,⟨Z1381,(R (R Z5319 u45 45) u90 90),Z1381,Z1381⟩,⟨Z2637,Z6767,Z2637,Z2637⟩,⟨Z3875,(R Z7448 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4229,(R Z7639 u44 44),(R u65 Z30 65)⟩,⟨(R u48 Z778 48),(R (R Z5000 u14 14) u124 124),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1794,(R Z5458 u38 38),Z1794,Z1794⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4484 u45 45),Z7777,Z287⟩,⟨Z974,(R Z5110 u84 84),Z974,Z974⟩,⟨(R u7 Z1992 7),(R (R Z5603 u38 38) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3424,(R Z7135 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),Z4770,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5224 u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z5777 u42 42) u124 124),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3647,Z7300,Z3647,Z3647⟩⟩,⟨⟨Z590,(R (R (R Z4908 u14 14) u84 84) u96 96),Z590,Z590⟩,⟨Z1461,(R (R (R Z5342 u42 42) u90 90) u96 96),Z1461,Z1461⟩,⟨Z2662,(R Z6789 u44 44),Z2662,Z2662⟩,⟨(R Z3980 u84 84),(R Z7483 u44 44),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4295 u90 90),(R Z7694 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R Z5025 u14 14) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5509 u96 96),Z1831,Z1831⟩,⟨(R u57 Z3033 57),Z6931,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4582 u42 42) u124 124),(R (R Z7812 u44 44) u98 98),(R u7 Z316 7)⟩,⟨Z1054,(R Z5132 u84 84),Z1054,Z1054⟩,⟨(R u48 Z2048 48),(R Z5639 u96 96),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3491,Z7175,Z3491,Z3491⟩⟩,⟨⟨Z481,(R Z4800 u96 96),Z481,Z481⟩,⟨(R u120 Z1212 120),(R (R Z5245 u96 96) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2515 57),(R Z5855 u124 124),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,(R (R Z7354 u28 28) u98 98),Z3762,Z3762⟩⟩,⟨⟨Z629,(R (R Z4929 u14 14) u45 45),Z629,Z629⟩,⟨Z1556,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1556,Z1556⟩,⟨(R u120 Z2693 120),Z6811,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨(R Z4044 u124 124),Z7519,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨Z141,(R Z4378 u38 38),(R Z7734 u28 28),Z141⟩,⟨Z882,(R (R Z5062 u38 38) u84 84),Z882,Z882⟩,⟨Z1869,(R Z5530 u124 124),Z1869,Z1869⟩,⟨Z3320,(R Z6999 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z333 71),(R Z4687 u124 124),(R Z7845 u44 44),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5159 u84 84) u107 107),Z1088,Z1088⟩,⟨(R Z2131 u107 107),(R Z5681 u45 45),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩,⟨⟨Z520,(R (R Z4827 u38 38) u96 96),Z520,Z520⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5277 u45 45) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2590,(R Z6740 u98 98),Z2590,Z2590⟩,⟨Z3825,Z7409,Z3825,Z3825⟩⟩,⟨⟨Z689,(R (R (R Z4950 u14 14) u90 90) u124 124),Z689,Z689⟩,⟨(R Z1605 u127 127),(R Z5403 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6834,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4102 u14 14),(R Z7563 u44 44),(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4182 u84 84) u124 124),(R (R Z7608 u44 44) u98 98),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R (R (R Z4982 u14 14) u96 96) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1736 u42 42),(R Z5438 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z6858 u98 98),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4438 u45 45) u96 96),(R Z7756 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R Z5092 u42 42) u84 84),Z943,Z943⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z369 71),(R Z4754 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,(R (R Z5745 u38 38) u124 124),Z2332,Z2332⟩,⟨Z3614,Z7273,Z3614,Z3614⟩⟩,⟨⟨Z578,(R Z4870 u107 107),Z578,Z578⟩,⟨Z1387,(R (R Z5327 u90 90) u96 96),Z1387,Z1387⟩,⟨Z2646,(R Z6775 u44 44),Z2646,Z2646⟩,⟨Z3883,(R Z7452 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4259 u90 90),(R Z7650 u28 28),(R u65 Z34 65)⟩,⟨(R Z806 u112 112),(R (R Z5006 u14 14) u38 38),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1814,(R Z5467 u42 42),Z1814,Z1814⟩,⟨(R u121 Z2962 121),(R Z6878 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,(R Z4506 u124 124),(R Z7787 u44 44),Z291⟩,⟨Z982,(R (R (R Z5116 u38 38) u84 84) u96 96),Z982,Z982⟩,⟨(R u7 Z1997 7),(R (R Z5611 u42 42) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3430,(R Z7150 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R Z4782 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,Z5229,Z1177,Z1177⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z5791 u45 45) u107 107),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z594,(R (R (R Z4913 u14 14) u45 45) u84 84),Z594,Z594⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5347 u90 90) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2666,Z6795,Z2666,Z2666⟩,⟨Z3994,(R Z7491 u28 28),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4318 u96 96),(R (R Z7708 u44 44) u98 98),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R (R Z5032 u14 14) u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,(R (R Z5513 u45 45) u96 96),Z1850,Z1850⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6955 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4603 u107 107),(R Z7823 u44 44),(R u71 Z320 71)⟩,⟨Z1062,(R (R (R Z5138 u38 38) u42 42) u84 84),Z1062,Z1062⟩,⟨(R u120 Z2068 120),(R (R Z5653 u38 38) u42 42),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3503,Z7187,Z3503,Z3503⟩⟩,⟨⟨(R Z490 u90 90),Z4808,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1239 57),Z5253,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2541 121),(R Z6723 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z7360 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z637,(R (R Z4935 u14 14) u124 124),Z637,Z637⟩,⟨(R u63 Z1562 63),(R (R Z5376 u42 42) u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6815,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨(R (R Z4058 u14 14) u90 90),(R Z7526 u28 28),(R (R Z4058 u14 14) u90 90),(R (R Z4058 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4385 u107 107),(R Z7738 u28 28),Z163⟩,⟨Z909,(R (R Z5071 u84 84) u124 124),Z909,Z909⟩,⟨(R Z1897 u45 45),(R Z5536 u38 38),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3328,(R (R Z7012 u44 44) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R Z4715 u124 124),(R Z7851 u44 44),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5167 u45 45) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2186 u98 98) u122 122),Z5693,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3550,Z7246,Z3550,Z3550⟩⟩,⟨⟨Z540,(R Z4833 u96 96),Z540,Z540⟩,⟨Z1358,(R Z5287 u45 45),Z1358,Z1358⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6745,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3837,Z7416,Z3837,Z3837⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4955 u14 14) u38 38),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5413 u90 90) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2836 63),(R (R Z6840 u28 28) u98 98),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4114 u14 14) u124 124),Z7581,(R (R Z4114 u14 14) u124 124),(R (R Z4114 u14 14) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,Z7616,(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R (R Z4989 u14 14) u96 96) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z5445 u107 107),Z1768,Z1768⟩,⟨(R u120 Z2923 120),(R Z6862 u98 98),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4454 u96 96),(R (R Z7763 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R Z5098 u84 84),Z961,Z961⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5589 u96 96) u107 107),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z3386,Z7106,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4758 u42 42) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5212 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5757 u42 42) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3620,(R Z7283 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z582,(R Z4878 u45 45),Z582,Z582⟩,⟨Z1391,(R (R Z5331 u90 90) u107 107),Z1391,Z1391⟩,⟨Z2652,Z6781,Z2652,Z2652⟩,⟨(R Z3899 u14 14),(R (R Z7464 u44 44) u98 98),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4264 u90 90) u96 96),(R Z7682 u44 44),(R u1 Z38 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R (R Z5012 u14 14) u42 42) u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1818,(R Z5475 u107 107),Z1818,Z1818⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6882,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z295,(R Z4531 u38 38),(R Z7793 u44 44),Z295⟩,⟨(R Z992 u28 28),(R (R Z5121 u84 84) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2013 71),(R (R Z5619 u96 96) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3443,Z7155,Z3443,Z3443⟩⟩,⟨⟨Z440,(R (R Z4788 u38 38) u90 90),Z440,Z440⟩,⟨Z1193,(R Z5235 u96 96),Z1193,Z1193⟩,⟨(R u48 (R u46 Z2456 46) 48),(R (R Z5805 u107 107) u124 124),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3690,Z7332,Z3690,Z3690⟩⟩,⟨⟨Z598,(R (R (R Z4919 u14 14) u84 84) u124 124),Z598,Z598⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5353 u42 42) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2674,Z6801,Z2674,Z2674⟩,⟨(R Z4010 u42 42),Z7498,(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4334 u107 107),Z7715,(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R (R Z5045 u14 14) u124 124),Z859,Z859⟩,⟨Z1854,(R (R Z5519 u96 96) u124 124),Z1854,Z1854⟩,⟨(R u63 Z3231 63),Z6969,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4631 u45 45),(R Z7828 u44 44),(R u71 Z325 71)⟩,⟨Z1072,(R (R Z5144 u38 38) u84 84),Z1072,Z1072⟩,⟨(R Z2078 u112 112),(R (R Z5661 u38 38) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3515,Z7197,Z3515,Z3515⟩⟩,⟨⟨Z496,(R Z4815 u38 38),Z496,Z496⟩,⟨(R u57 Z1254 57),(R Z5262 u38 38),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2548 121),(R Z6727 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,Z7391,Z3787,Z3787⟩⟩,⟨⟨Z646,(R (R Z4940 u14 14) u90 90),Z646,Z646⟩,⟨Z1574,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1574,Z1574⟩,⟨(R (R Z2741 u54 54) u61 61),Z6822,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4071 u14 14) u96 96),(R Z7530 u28 28),(R (R Z4071 u14 14) u96 96),(R (R Z4071 u14 14) u96 96)⟩⟩⟩,⟨⟨⟨Z180,Z4402,(R (R Z7743 u28 28) u98 98),Z180⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R (R Z5542 u42 42) u107 107),Z1902,Z1902⟩,⟨Z3341,(R Z7031 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R Z4736 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R (R Z5181 u84 84) u124 124),Z1108,Z1108⟩,⟨Z2204,(R (R Z5711 u38 38) u42 42),Z2204,Z2204⟩,⟨Z3566,(R Z7252 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z545 u107 107),Z4843,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5301 u124 124),Z1369,Z1369⟩,⟨Z2620,(R Z6754 u28 28),Z2620,Z2620⟩,⟨Z3859,(R Z7434 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z710 7),(R Z4961 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5421 u42 42),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2848 u56 56),(R Z6845 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4136 u84 84),(R Z7588 u28 28),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4151 u42 42) u84 84),(R (R Z7593 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R (R Z4968 u14 14) u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5429 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2858 120),Z6850,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4415 u124 124),(R Z7748 u28 28),(R Z190 u84 84)⟩,⟨Z922,(R (R Z5083 u84 84) u90 90),Z922,Z922⟩,⟨Z1911,(R (R Z5551 u45 45) u107 107),Z1911,Z1911⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4743 u14 14) u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5195 u90 90) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2283,(R (R Z5721 u38 38) u107 107),Z2283,Z2283⟩,⟨Z3579,(R Z7261 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z557,(R Z4853 u38 38),Z557,Z557⟩,⟨Z1376,(R (R Z5316 u38 38) u90 90),Z1376,Z1376⟩,⟨Z2633,Z6761,Z2633,Z2633⟩,⟨Z3864,(R (R Z7445 u28 28) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4221 u45 45),(R Z7629 u44 44),(R u65 Z27 65)⟩,⟨(R u48 Z768 48),(R Z4996 u14 14),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1788,(R (R Z5454 u38 38) u42 42),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6867,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4474 u42 42),(R Z7768 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨Z969,(R (R Z5106 u84 84) u107 107),Z969,Z969⟩,⟨(R u7 Z1986 7),(R (R (R Z5599 u38 38) u96 96) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3415,(R Z7132 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4766 u84 84) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1165 71),Z5218,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,(R (R (R Z5766 u42 42) u45 45) u124 124),Z2401,Z2401⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩,⟨⟨Z587,(R (R (R Z4905 u14 14) u84 84) u90 90),Z587,Z587⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5338 u90 90) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2659,Z6786,Z2659,Z2659⟩,⟨Z3955,Z7472,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4282 u45 45) u90 90),(R (R Z7689 u28 28) u98 98),(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5019 u14 14) u42 42) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5494,Z1825,Z1825⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6922 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4560 u42 42) u45 45),(R (R Z7808 u44 44) u98 98),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5128 u42 42) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z5628 u45 45) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3470,(R Z7168 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z473,(R Z4794 u90 90),Z473,Z473⟩,⟨(R Z1205 u56 56),(R Z5241 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2507,(R (R Z5826 u45 45) u124 124),Z2507,Z2507⟩,⟨Z3722,Z7347,Z3722,Z3722⟩⟩,⟨⟨(R Z625 u45 45),(R Z4925 u14 14),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,(R (R Z5361 u90 90) u124 124),Z1553,Z1553⟩,⟨Z2682,(R Z6808 u28 28),Z2682,Z2682⟩,⟨Z4030,Z7515,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4363 u124 124),(R Z7728 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,(R Z5059 u84 84),Z878,Z878⟩,⟨(R Z1865 u98 98),Z5526,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z3317,(R Z6994 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4643 u45 45) u124 124),(R Z7837 u44 44),(R u71 Z330 71)⟩,⟨Z1077,(R (R Z5153 u42 42) u84 84),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R (R Z5672 u45 45) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3525,(R Z7211 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z515,Z4821,Z515,Z515⟩,⟨(R u121 Z1280 121),(R Z5271 u42 42),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2576,Z6735,Z2576,Z2576⟩,⟨Z3806,(R Z7401 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z679,(R (R Z4946 u14 14) u90 90),Z679,Z679⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5392 u45 45) u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2764,(R Z6831 u98 98),Z2764,Z2764⟩,⟨(R (R Z4086 u14 14) u107 107),Z7559,(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4166 u84 84),(R Z7601 u44 44),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4975 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1715,(R (R Z5434 u96 96) u107 107),Z1715,Z1715⟩,⟨(R u120 Z2910 120),Z6854,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4430 u42 42) u96 96),(R Z7752 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,(R (R Z5089 u84 84) u96 96),Z938,Z938⟩,⟨Z1921,(R Z5562 u45 45),Z1921,Z1921⟩,⟨Z3375,(R Z7085 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R Z4751 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5202 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5728 u38 38) u45 45),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3596,(R (R Z7268 u44 44) u98 98),Z3596,Z3596⟩⟩,⟨⟨Z575,(R (R Z4859 u42 42) u107 107),Z575,Z575⟩,⟨Z1384,(R Z5321 u90 90),Z1384,Z1384⟩,⟨Z2642,Z6772,Z2642,Z2642⟩,⟨Z3880,(R (R Z7449 u28 28) u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u124 124),(R Z7643 u28 28),(R u65 Z31 65)⟩,⟨(R Z779 u14 14),(R (R (R Z5002 u14 14) u38 38) u42 42),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1797,(R Z5459 u38 38),Z1797,Z1797⟩,⟨(R u121 Z2956 121),(R Z6874 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,Z4490,(R Z7778 u44 44),Z288⟩,⟨Z976,(R Z5111 u84 84),Z976,Z976⟩,⟨(R u7 Z1993 7),(R (R Z5604 u38 38) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,(R Z7145 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z4771 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5225 u42 42),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2418 63),(R (R Z5781 u42 42) u124 124),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3649,Z7301,Z3649,Z3649⟩⟩,⟨⟨Z591,(R (R Z4909 u14 14) u84 84),Z591,Z591⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5343 u90 90) u96 96) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2663,Z6790,Z2663,Z2663⟩,⟨Z3984,(R Z7484 u44 44),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4306 u90 90) u124 124),(R Z7695 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5027 u14 14) u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R Z5510 u38 38) u96 96),Z1834,Z1834⟩,⟨(R u57 Z3034 57),(R Z6936 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4584 u42 42) u124 124),(R (R Z7813 u44 44) u98 98),(R u7 Z317 7)⟩,⟨Z1056,(R Z5133 u84 84),Z1056,Z1056⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5641 u96 96) u124 124),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨Z484,(R Z4802 u38 38),Z484,Z484⟩,⟨(R u120 Z1224 120),(R Z5247 u38 38),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R Z7357 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z631,(R Z4931 u14 14),Z631,Z631⟩,⟨(R u63 Z1557 63),(R (R (R Z5371 u38 38) u90 90) u124 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2695,Z6812,Z2695,Z2695⟩,⟨(R (R Z4050 u14 14) u84 84),Z7520,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R Z4379 u38 38),(R Z7735 u28 28),Z157⟩,⟨Z884,(R (R Z5065 u45 45) u84 84),Z884,Z884⟩,⟨(R Z1870 u98 98),(R (R Z5532 u38 38) u42 42),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z3321,(R Z7005 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4702 u124 124),Z7846,Z334⟩,⟨(R Z1097 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2166,(R Z5682 u45 45),Z2166,Z2166⟩,⟨Z3545,Z7229,Z3545,Z3545⟩⟩,⟨⟨Z522,(R (R Z4829 u96 96) u107 107),Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5279 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6741,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3830,Z7412,Z3830,Z3830⟩⟩,⟨⟨(R Z700 u110 110),(R Z4952 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,(R (R Z5406 u90 90) u124 124),Z1614,Z1614⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6835 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4103 u14 14),Z7564,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4183 u84 84) u124 124),(R Z7610 u98 98),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R (R (R Z4983 u14 14) u45 45) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5439 u96 96),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u120 Z2914 120),(R (R Z6859 u44 44) u98 98),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4439 u45 45) u96 96),(R (R Z7759 u28 28) u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R (R Z5094 u45 45) u84 84),Z954,Z954⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5575 u124 124),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4755 u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,(R (R Z5748 u38 38) u124 124),Z2334,Z2334⟩,⟨Z3615,(R Z7274 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z579,(R Z4871 u107 107),Z579,Z579⟩,⟨Z1388,(R Z5328 u90 90),Z1388,Z1388⟩,⟨Z2647,Z6778,Z2647,Z2647⟩,⟨Z3884,(R Z7457 u44 44),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R Z4260 u90 90),(R Z7651 u28 28),Z35⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5007 u14 14) u38 38),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1815 u107 107),(R Z5469 u42 42),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2963 121),(R Z6879 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,(R (R Z4515 u38 38) u42 42),Z7789,Z292⟩,⟨Z983,(R (R (R Z5117 u42 42) u84 84) u96 96),Z983,Z983⟩,⟨(R u71 Z2007 71),(R (R Z5613 u42 42) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3434,Z7152,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z430 65),(R Z4784 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5230,Z1182,Z1182⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z5792 u45 45) u107 107),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3665,(R Z7324 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z595,(R (R Z4915 u14 14) u84 84),Z595,Z595⟩,⟨Z1485,(R (R Z5348 u90 90) u96 96),Z1485,Z1485⟩,⟨Z2668,(R Z6796 u28 28),Z2668,Z2668⟩,⟨Z3996,Z7494,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4320 u96 96),(R Z7710 u98 98),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5034 u14 14) u45 45) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5515 u96 96),Z1851,Z1851⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6960,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4614 u107 107) u124 124),Z7824,(R u71 Z321 71)⟩,⟨Z1064,(R (R (R Z5140 u38 38) u45 45) u84 84),Z1064,Z1064⟩,⟨Z2069,(R Z5657 u38 38),Z2069,Z2069⟩,⟨Z3505,(R Z7192 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z491 u90 90),Z4809,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1242 57),(R Z5256 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R Z7361 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z638,(R (R Z4937 u14 14) u90 90),Z638,Z638⟩,⟨(R u63 Z1563 63),(R (R Z5377 u42 42) u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2719,Z6816,Z2719,Z2719⟩,⟨(R (R Z4059 u14 14) u90 90),(R (R Z7527 u28 28) u44 44),(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨Z164,(R Z4386 u107 107),(R Z7739 u28 28),Z164⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,(R Z5537 u38 38),Z1898,Z1898⟩,⟨Z3333,Z7019,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4733 u14 14) u84 84),Z7852,(R u7 Z338 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5170 u45 45) u84 84) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5696 u124 124),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3551,(R Z7248 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4836 u96 96) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5288 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6746,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3839,Z7420,Z3839,Z3839⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4956 u14 14) u42 42),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5418 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2838,(R Z6841 u28 28),Z2838,Z2838⟩,⟨(R (R Z4115 u14 14) u124 124),Z7583,(R (R Z4115 u14 14) u124 124),(R (R Z4115 u14 14) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4203 u96 96),(R Z7623 u44 44),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R (R Z4991 u14 14) u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z5446 u45 45),Z1770,Z1770⟩,⟨(R u128 (R u120 Z2924 120) 128),Z6863,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨Z247,(R Z4455 u96 96),(R (R Z7764 u28 28) u44 44),Z247⟩,⟨(R Z964 u84 84),(R (R Z5100 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5590 u45 45) u96 96),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z3388,Z7121,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4760 u45 45) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5213 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5759 u42 42) u107 107) u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3632,(R Z7287 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z583,(R (R Z4881 u45 45) u124 124),Z583,Z583⟩,⟨Z1392,(R (R Z5332 u45 45) u90 90),Z1392,Z1392⟩,⟨Z2655,Z6782,Z2655,Z2655⟩,⟨(R Z3903 u84 84),(R Z7466 u98 98),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u90 90),(R Z7683 u44 44),(R u1 Z39 1)⟩,⟨Z811,(R (R (R Z5013 u14 14) u42 42) u45 45),Z811,Z811⟩,⟨Z1819,(R (R Z5479 u107 107) u124 124),Z1819,Z1819⟩,⟨(R u57 Z3020 57),Z6883,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R Z4539 u38 38),(R Z7797 u98 98),Z296⟩,⟨(R Z996 u28 28),(R (R Z5122 u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z5621 u96 96) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3445,Z7156,Z3445,Z3445⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4789 u42 42) u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1194,(R (R Z5236 u38 38) u96 96),Z1194,Z1194⟩,⟨(R u48 (R u46 Z2458 46) 48),(R (R Z5809 u107 107) u124 124),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3691,(R Z7333 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z599,(R (R Z4921 u14 14) u90 90),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5354 u90 90) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2675,(R Z6802 u44 44),Z2675,Z2675⟩,⟨(R Z4014 u107 107),Z7499,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4335 u107 107),Z7716,(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z5047 u14 14),Z864,Z864⟩,⟨Z1861,(R Z5521 u38 38),Z1861,Z1861⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6978 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4634 u45 45),(R Z7829 u44 44),(R u71 Z326 71)⟩,⟨Z1073,(R (R (R Z5146 u38 38) u84 84) u124 124),Z1073,Z1073⟩,⟨Z2083,(R (R Z5664 u42 42) u45 45),Z2083,Z2083⟩,⟨Z3519,Z7199,Z3519,Z3519⟩⟩,⟨⟨Z499,(R Z4816 u42 42),Z499,Z499⟩,⟨(R u121 Z1274 121),(R Z5263 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2550 121),Z6729,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3789,(R Z7392 u44 44),Z3789,Z3789⟩⟩,⟨⟨Z647,(R (R (R Z4941 u14 14) u38 38) u90 90),Z647,Z647⟩,⟨Z1590,(R (R Z5384 u90 90) u107 107),Z1590,Z1590⟩,⟨(R (R Z2744 u54 54) u61 61),Z6823,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4074 u14 14),(R Z7535 u44 44),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨Z182,Z4403,(R (R (R Z7744 u28 28) u44 44) u98 98),Z182⟩,⟨(R Z915 u90 90),(R (R (R Z5077 u38 38) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1903,(R (R Z5543 u42 42) u45 45),Z1903,Z1903⟩,⟨Z3351,(R Z7032 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R Z4737 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R (R Z5185 u84 84) u124 124),Z1114,Z1114⟩,⟨Z2207,(R (R Z5712 u38 38) u42 42),Z2207,Z2207⟩,⟨Z3568,(R (R Z7253 u28 28) u44 44),Z3568,Z3568⟩⟩,⟨⟨Z546,(R Z4847 u124 124),Z546,Z546⟩,⟨Z1372,(R Z5305 u124 124),Z1372,Z1372⟩,⟨Z2623,(R Z6756 u98 98),Z2623,Z2623⟩,⟨Z3860,(R Z7436 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z713 7),(R Z4962 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5423 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2852 120),(R Z6846 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R Z4139 u84 84) u96 96),(R (R Z7589 u28 28) u98 98),(R (R Z4139 u84 84) u96 96),(R (R Z4139 u84 84) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34242 ok34242)
