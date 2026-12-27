import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s23681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412670144302153367576) (lf 90117) (lf 90117)) (node (lf 1351106279510458404) (lf 8265123229802647207990) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 117112149942421) (lf 3162391)) (node (node (lf 253963) (lf 9371846795140289593372) (lf 253963) (lf 253963)) (node (lf 9076653869361651925142) (lf 9150503904843137646664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12913288357382577569822) (lf 3244369)) (node (node (lf 10268876937) (lf 1144019866924613672) (lf 10268876937) (lf 10268876937)) (node (lf 106115691389089) (lf 9372063008604333998182) (lf 106115691389089) (lf 106115691389089)) (lf 8120999977) (lf 864785690750451723)) (node (node (lf 15101075617) (lf 9371954890327439704108) (lf 15101075617) (lf 15101075617)) (node (lf 5436416071) (lf 7453205263087864905748) (lf 5436416071) (lf 5436416071)) (lf 16712130743) (lf 1035953265466703883))) (node (node (node (lf 106663500726404) (lf 954848888546983964) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449485359) (lf 9150485882748046737466) (lf 7449485359) (lf 7449485359)) (lf 16577716375) (lf 3227943)) (node (node (lf 1204243) (lf 9150566931048665137180) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 9372062992111659581512) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17248821457) (lf 3252619)) (node (node (lf 119859250954395) (lf 1035944469373550632) (lf 119859250954395) (lf 119859250954395)) (node (lf 5033746499) (lf 5460866824533992112136) (lf 5033746499) (lf 5033746499)) (lf 130857723052202) (lf 126450682724363)) (node (node (lf 29140078370853) (lf 1026926274868150324) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 1071957876451164182) (lf 120410282221763) (lf 120410282221763)) (lf 140753864851644) (lf 774702701744554008))) (node (node (node (lf 11074183301) (lf 6863008536317934354460) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 9371954898024021098554) (lf 12953460909) (lf 12953460909)) (lf 16711852233) (lf 3391797)) (node (node (lf 46731190542357) (lf 102258474123304) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 9371972922318135263308) (lf 12685107373) (lf 12685107373)) (lf 130307497435301) (lf 774702701744422923)) (node (node (lf 103914386186381) (lf 1144050653250650152) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571876035) (lf 882806691161735176) (lf 125907571876035) (lf 125907571876035)) (lf 909361) (lf 1035930175722176523)) (node (node (lf 88859811120685952352403462) (lf 1117012562409111604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027648652) (lf 828755800930730020) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153061708313116862) (lf 9150359763266782461976))) (node (node (node (lf 614411) (lf 8486340029205837201436) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (lf 122060489244826) (lf 3408193)) (node (node (lf 10256632915856673923078) (lf 1035927976698888232) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117047) (lf 8412724223781565628506) (lf 140200686117047) (lf 140200686117047)) (lf 135805189808295) (lf 1144000075715018763)) (node (node (lf 1318945) (lf 9150449846254446313516) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 7010429357724455305228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1859763) (lf 1035940071326973963)) (node (node (lf 3288670217) (lf 8265006136212335362102) (lf 3288670217) (lf 3288670217)) (node (lf 14027432137) (lf 936857586492899398) (lf 14027432137) (lf 14027432137)) (lf 3178761) (lf 7379562404179991855128)))) (node (node (node (node (lf 155659) (lf 8412724187497681911832) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 8486511180285328752694) (lf 97318390292645) (lf 97318390292645)) (lf 1728711) (lf 3326231)) (node (node (lf 9961593105864873558022) (lf 8412634117704157593628) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 106115288719513) (lf 8486457146985404858440) (lf 106115288719513) (lf 106115288719513)) (lf 17114587355) (lf 3211615)) (node (node (lf 6789122479188201341064) (lf 1008916274136809512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557171361) (lf 1103472078591655956) (lf 106115557171361) (lf 106115557171361)) (lf 598057) (lf 1008900880973791243)) (node (node (lf 2885984291) (lf 954863182198259764) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 855785094202769428) (lf 44535120437257) (lf 44535120437257)) (lf 2023655) (lf 1144040757645852683))) (node (node (node (lf 2483101701) (lf 1144000075715117084) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 9150503897146556252218) (lf 4228243495) (lf 4228243495)) (lf 1745097) (lf 3162411)) (node (node (lf 10403094675) (lf 9371954881531346681884) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 8486457149184428113996) (lf 105016045559979) (lf 105016045559979)) (lf 15504023779) (lf 3449251)) (node (node (lf 18143888236557) (lf 1026940568519524392) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 7305586267904576503816) (lf 15235326147) (lf 15235326147)) (lf 1941709) (lf 864791188308672523)) (node (node (lf 125905692565667) (lf 1035937872303685684) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 828759098794573850) (lf 119860459299010) (lf 119860459299010)) (lf 1720444884563640382) (lf 864774695634141208))) (node (node (node (lf 188423) (lf 8043600157037493141532) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 9150620990736868098106) (lf 3959857203) (lf 3959857203)) (lf 15101141145) (lf 3359031)) (node (node (lf 86321931657363) (lf 123151745187880) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 8412697198885266473044) (lf 12684992669) (lf 12684992669)) (lf 9003074083391570215076) (lf 85765396856839)) (node (node (lf 846763051944411276) (lf 1116987273641361452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747322053) (lf 1071957875511640072) (lf 117111747322053) (lf 117111747322053)) (lf 974947) (lf 918839882200645643)) (node (node (lf 126456052375714) (lf 1144037459110920244) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 855785095410728998) (lf 7449747535) (lf 7449747535)) (lf 17249067201) (lf 981868287690702872))) (node (node (node (lf 9887797112474035109892) (lf 7822284264148849655836) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957911) (lf 9150566950839874437184) (lf 101717107957911) (lf 101717107957911)) (lf 745557) (lf 3522881)) (node (node (lf 12282175639) (lf 918836583665713192) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194298) (lf 8486529214475047567450) (lf 139650863194298) (lf 139650863194298)) (lf 9076870067985174806694) (lf 100059182333963)) (node (node (lf 53330676293661) (lf 9150503889449974857772) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 7674512144379207122956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007269) (lf 1026937269984591883)) (node (node (lf 10994466657705893576714) (lf 9150485880549023481910) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1728595) (lf 3293449) (lf 9150449835259330035736)))) (node (node (node (node (lf 548883) (lf 9371972893730832941080) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 9371972910223507357750) (lf 103915460010125) (lf 103915460010125)) (lf 1826967) (lf 3326235)) (node (node (lf 1712269) (lf 8265096193911231774748) (lf 1712269) (lf 1712269)) (node (lf 136352328261814) (lf 8486484168583169130568) (lf 136352328261814) (lf 136352328261814)) (lf 53332689952801) (lf 3342687)) (node (node (lf 85232590831888008332066826) (lf 954875276826345512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7121298999747529801888) (lf 1103496267847827476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040960171) (lf 100059182432267)) (node (node (lf 12013838499) (lf 954865381221548084) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 828752501456273430) (lf 13490512069) (lf 13490512069)) (lf 25233924214) (lf 6862891440528599253016))) (node (node (node (lf 4630618117) (lf 864776894657495068) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 8412670162993851039802) (lf 26941189365801) (lf 26941189365801)) (lf 2040033) (lf 3375405)) (node (node (lf 12013723795) (lf 9150620974244193681436) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 8412697194487219961932) (lf 105015911276699) (lf 105015911276699)) (lf 1892579) (lf 3416479)) (node (node (lf 2214830101) (lf 1026943867054456872) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 7674566185375712411656) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 1035927976698888203)) (node (node (lf 125355399856260) (lf 1117004865827602484) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 855785095008075808) (lf 42336231399437) (lf 42336231399437)) (lf 141304358887615) (lf 981868287690604568))) (node (node (node (lf 9740061028098481635332) (lf 9371765730346996776988) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 7822338327135587500096) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3359035)) (node (node (lf 117108525670533) (lf 139646432870440) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 8412724220483030745172) (lf 35738356244527) (lf 35738356244527)) (lf 6912794663) (lf 900805692213133323)) (node (node (lf 4228128799) (lf 9150404810258172526636) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 5534689831825006821388) (lf 125907571875973) (lf 125907571875973)) (lf 2023669) (lf 1026926274868150283)) (node (node (lf 22542605918217) (lf 1117019159478976564) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 936849888703545382) (lf 6375989319) (lf 6375989319)) (lf 1157564758855778496) (lf 7379517368183718068248))) (node (node (node (lf 11611119757) (lf 8486367050803601473564) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669479) (lf 9371954901322555981888) (lf 135802102669479) (lf 135802102669479)) (lf 794701) (lf 3227975)) (node (node (lf 18143619768341) (lf 1116994970222805032) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 8486529217773582450784) (lf 35738356162593) (lf 35738356162593)) (lf 843849) (lf 123151745089547)) (node (node (lf 10625756967207516225560) (lf 8486457131592242069548) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127007083520195) (lf 828752500785184780) (lf 127007083520195) (lf 127007083520195)) (lf 8121147495) (lf 1008926169741606923)) (node (node (lf 12550758563) (lf 8412634131997808754742) (lf 12550758563) (lf 12550758563)) (lf 14295916691) (lf 3326221) (lf 8043681219631762702360)))) (node (node (node (node (lf 1597573) (lf 85765396955164) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 8265006138411358617658) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14967005383) (lf 3244321)) (node (node (lf 1450145) (lf 9371900838335818137628) (lf 1450145) (lf 1450145)) (node (lf 136352328261784) (lf 9371954905720602493000) (lf 136352328261784) (lf 136352328261784)) (lf 17248821471) (lf 3285391)) (node (node (lf 120409073885339) (lf 1144026463994478632) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602263833815416992) (lf 1103472079396962336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040681643) (lf 116553870114827)) (node (node (lf 15235080355) (lf 1116994970222805044) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 882806692101259286) (lf 13490495625) (lf 13490495625)) (lf 2105533) (lf 8043483061248158040088))) (node (node (node (lf 13221568645) (lf 1008892084880834588) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 8412697184591615311930) (lf 3288703017) (lf 3288703017)) (lf 2039961) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 1026915279751708712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844155546) (lf 8486511192379956658252) (lf 855787295844155546) (lf 855787295844155546)) (lf 1859747) (lf 3441023)) (node (node (lf 88521223397525) (lf 1035953265466703912) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 6494001586253917896712) (lf 55530505183301) (lf 55530505183301)) (lf 13503584176538181550126) (lf 918836583665713163)) (node (node (lf 56628540153895) (lf 1117009263874179124) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 999900283084193824) (lf 112713566560397) (lf 112713566560397)) (lf 140203773386943) (lf 1143997876691861528))) (node (node (node (lf 109961364447364) (lf 7822257242551085383708) (lf 109961364447364) (lf 109961364447364)) (node (lf 169328347856932) (lf 8043735284817523802176) (lf 169328347856932) (lf 169328347856932)) (lf 122610245066907) (lf 3522875)) (node (node (lf 954848892909928580) (lf 954863182198259752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 9150611997831264501844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 127008828350631) (lf 1008892084880637963)) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 6124985642184786214924) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 954875276826345483)) (node (node (lf 2751782921) (lf 8264979114614571089974) (lf 2751782921) (lf 2751782921)) (node (lf 6510223437) (lf 855785096081817648) (lf 6510223437) (lf 6510223437)) (lf 3449251) (lf 7822257240352062128152))) (node (node (node (lf 112710479093893) (lf 7822320292945868685340) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322663) (lf 9372062987713613070400) (lf 135802505322663) (lf 135802505322663)) (lf 630813) (lf 3195211)) (node (node (lf 101715094462613) (lf 1008911876090232872) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 9371981940512506298464) (lf 106115691421881) (lf 106115691421881)) (lf 991333) (lf 139646432772107)) (node (node (lf 12953329821) (lf 9150566939844758159404) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 828744804740546580) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 1026943867054456843)) (node (node (lf 26941055131661) (lf 8412670160794827784246) (lf 26941055131661) (lf 26941055131661)) (lf 14698569923) (lf 3260687) (lf 9371846792941266337816))))) (node (node (node (node (node (lf 155653) (lf 9150539907251877609496) (lf 155653) (lf 155653)) (node (lf 1351106279510458380) (lf 8412697182392592056374) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14295802005) (lf 3227927)) (node (node (lf 385055) (lf 7822338307344378200092) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 8043735289215570313288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321435) (lf 3342673)) (node (node (lf 12416393365) (lf 918844280247222312) (lf 12416393365) (lf 12416393365)) (node (lf 141300197744825) (lf 1103463281693196296) (lf 141300197744825) (lf 141300197744825)) (lf 6778593321) (lf 918828887084204043)) (node (node (lf 1008911880453062808) (lf 9150611975841031946284) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453641) (lf 7674566191972782178324) (lf 44535120453641) (lf 44535120453641)) (lf 17114783975) (lf 1117018059967332363))) (node (node (node (lf 1089541) (lf 981870486713860124) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 7822338323837052616762) (lf 3154468903) (lf 3154468903)) (lf 16577519767) (lf 3260711)) (node (node (lf 1543675923) (lf 8412724189696705167388) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 8043735291414593568844) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 17248821409) (lf 3375481)) (node (node (lf 119859250946194) (lf 1117009263874179112) (lf 119859250946194) (lf 119859250946194)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (lf 129757540335786) (lf 136347495333899)) (node (node (lf 55528357437477) (lf 1116998268757737524) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980291) (lf 7674737329858134196246) (lf 13758980291) (lf 13758980291)) (lf 2089087) (lf 83566373699608))) (node (node (node (lf 13221666949) (lf 7084369465202851627036) (lf 13221666949) (lf 13221666949)) (node (lf 12886352044) (lf 8486529196882861523002) (lf 12886352044) (lf 12886352044)) (lf 14295834777) (lf 3424565)) (node (node (lf 46732801155093) (lf 109955995041832) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 9150621000632472748108) (lf 12685107357) (lf 12685107357)) (lf 1099008066820260036) (lf 1008889885857349643)) (node (node (lf 720662262378037388) (lf 954857684640104492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 891813890416492552) (lf 117111747289283) (lf 117111747289283)) (lf 7449747505) (lf 1116994970222804999)) (node (node (lf 127005875298467) (lf 1026943867054456884) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 828759099465662500) (lf 5436465227) (lf 5436465227)) (lf 1148553160883421374) (lf 900803493190074392))) (node (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 9371900858127027437632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122060489179290) (lf 3440961)) (node (node (lf 10256632915856606773254) (lf 1116992771199516712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551866551) (lf 8486511200076538052698) (lf 140200551866551) (lf 140200551866551)) (lf 1108016365720846534) (lf 94560953106439)) (node (node (lf 35736342749209) (lf 9150485875051465343020) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172895966150788) (lf 7231790286609372577804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1728691) (lf 1117004865827602443)) (node (node (lf 1400875) (lf 8412580088802280210486) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 7674737355146901635140) (lf 15101206733) (lf 15101206733)) (lf 3211529) (lf 7822284261949826400280)))) (node (node (node (node (lf 286731) (lf 9150593950447406153752) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 9150593966940080570422) (lf 97318390292621) (lf 97318390292621)) (lf 1728663) (lf 3195163)) (node (node (lf 1155209) (lf 9150503880653881835548) (lf 1155209) (lf 1155209)) (node (lf 136902151184567) (lf 9150539933640156676168) (lf 136902151184567) (lf 136902151184567)) (lf 139653010940122) (lf 3244383)) (node (node (lf 1269787) (lf 1026930672914726952) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 1103478675661520916) (lf 106115557105825) (lf 106115557105825)) (lf 8120770601) (lf 1026915279751708683)) (node (node (lf 2886000675) (lf 1008906378532012084) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 936849887495585812) (lf 4899512329) (lf 4899512329)) (lf 16577781943) (lf 1144050653250650123))) (node (node (node (lf 4630585349) (lf 7822194192156302082076) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 9371864826031473524794) (lf 7449468967) (lf 7449468967)) (lf 2040021) (lf 3195179)) (node (node (lf 12013707411) (lf 8486529180390187106332) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 9150539935839179931724) (lf 105016045559963) (lf 105016045559963)) (lf 1876195) (lf 3539321)) (node (node (lf 2214830107) (lf 1035947767908483112) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 7674521149379438624776) (lf 13624729795) (lf 13624729795)) (lf 1941677) (lf 954863182198259723)) (node (node (lf 125905692565637) (lf 1117002666804314164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 936849887898239002) (lf 1679437) (lf 1679437)) (lf 1720444884563509310) (lf 900803493189976088))) (node (node (node (lf 319495) (lf 8264961085922410414108) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 9372062984415078187066) (lf 3959873587) (lf 3959873587)) (lf 16711950489) (lf 3408183)) (node (node (lf 117108525670547) (lf 125351036878888) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 8486484175180238897236) (lf 864795044787617948) (lf 864795044787617948)) (lf 1099008066820014244) (lf 85765396856843)) (node (node (lf 846764701413179532) (lf 1144008871808237612) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907840344261) (lf 7305793433487435923464) (lf 125907840344261) (lf 125907840344261)) (lf 974899) (lf 954868679756480523)) (node (node (lf 15436529831) (lf 1035953265466703924) (lf 15436529831) (lf 15436529831)) (node (lf 5302214727) (lf 882806693175001126) (lf 5302214727) (lf 5302214727)) (lf 17249018081) (lf 1026904284635496472))) (node (node (node (lf 9887797121270128132100) (lf 8043645193033766928412) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 8412724209487914467392) (lf 105015777091751) (lf 105015777091751)) (lf 745549) (lf 3547567)) (node (node (lf 12282159251) (lf 954865381221548072) (lf 12282159251) (lf 12282159251)) (node (lf 139650863194294) (lf 9150612001129799385178) (lf 139650863194294) (lf 139650863194294)) (lf 843877) (lf 102258474024971)) (node (node (lf 53330676293657) (lf 8043735273822407524396) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 8191020978444014092300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007253) (lf 1035944469373550603)) (node (node (lf 10994520702000933650442) (lf 7822338321638029361206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1745107) (lf 3326217) (lf 9371810764144247308312)))) (node (node (node (node (lf 548899) (lf 9150620972045170425880) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 9150620988537844842550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2023623) (lf 3490077)) (node (node (lf 1319049) (lf 8412670146501176623132) (lf 1319049) (lf 1319049)) (node (lf 1116998273120780440) (lf 9150566955237920948296) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6510223393) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 1008918473160097832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595545760) (lf 1103503964429336596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15906463915) (lf 102258474123275)) (node (node (lf 15235063971) (lf 981886979388424244) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 828753600967917590) (lf 110514274869385) (lf 110514274869385)) (lf 1153058410315284664) (lf 7084252369413516525592))) (node (node (node (lf 2483200005) (lf 918820090991247388) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 9150539925943575281722) (lf 3288719401) (lf 3288719401)) (lf 1843353) (lf 3391789)) (node (node (lf 14161207443) (lf 9372062967922403770396) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 8486484170782192386124) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 3359103)) (node (node (lf 2214830093) (lf 1035951066443415592) (lf 2214830093) (lf 2214830093)) (node (lf 8338874188302428700867) (lf 6125057697579801018376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 1116992771199516683)) (node (node (lf 1026915284114751620) (lf 981901273039798324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 882806692772347936) (lf 44535388872717) (lf 44535388872717)) (lf 141304358756543) (lf 1008889885857480728))) (node (node (node (lf 9740205143286557491204) (lf 7084387479601361141788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824099) (lf 8265060184905422045248) (lf 12550824099) (lf 12550824099)) (lf 6376087579) (lf 3391803)) (node (node (lf 702645114753925252) (lf 837769590141796392) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823350956091) (lf 8486511196778003169364) (lf 69823350956091) (lf 69823350956091)) (lf 61029808136231) (lf 918820090991050763)) (node (node (lf 6375612447) (lf 7822257251347178405932) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 5682263784414951669772) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 1035933474257109003)) (node (node (lf 2751782949) (lf 1144050653250650164) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 999900283486847014) (lf 7449731143) (lf 7449731143)) (lf 3187075) (lf 8412535036313332006936))) (node (node (node (lf 13758603405) (lf 9150449837458353291292) (lf 13758603405) (lf 13758603405)) (node (lf 105015642841255) (lf 9150611986836148224064) (lf 105015642841255) (lf 105015642841255)) (lf 794653) (lf 3260743)) (node (node (lf 13745439023113) (lf 1144016568389681192) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 9150612004428334268512) (lf 175926223028272) (lf 175926223028272)) (lf 843817) (lf 125351036780555)) (node (node (lf 10805813401) (lf 9150539918246993887276) (lf 10805813401) (lf 10805813401)) (node (lf 15503794375) (lf 828753600296828940) (lf 15503794375) (lf 15503794375)) (lf 8121147447) (lf 1026940568519524363)) (node (node (lf 102266125508770) (lf 9150503894947532996662) (lf 102266125508770) (lf 102266125508770)) (lf 1794259) (lf 3162383) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335443) (lf 819740897712603164) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 8412580091001303466042) (lf 3288719403) (lf 3288719403)) (lf 14161600663) (lf 3277089)) (node (node (lf 1712289) (lf 8265123215508996046876) (lf 1712289) (lf 1712289)) (node (lf 1531963) (lf 8486529204579442917448) (lf 1531963) (lf 1531963)) (lf 15101321377) (lf 3309935)) (node (node (lf 120409073868947) (lf 981901273039798312) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 134702523777060) (lf 1597507) (lf 1597507)) (lf 15235375275) (lf 119852807651339)) (node (node (lf 12013887651) (lf 954868679756480564) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 891813891356016662) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007277) (lf 8412417942723020161048))) (node (node (node (lf 10000375941) (lf 1026906483658752028) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 8412724206189379584058) (lf 4362477613) (lf 4362477613)) (lf 15101239497) (lf 3244337)) (node (node (lf 1220629) (lf 1116987273641295912) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 9150593979034708475980) (lf 846779546229620890) (lf 846779546229620890)) (lf 1876069) (lf 3539327)) (node (node (lf 88521223397517) (lf 1117018059967332392) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 828753600028393480) (lf 55531042054213) (lf 55531042054213)) (lf 17114718439) (lf 954865381221548043)) (node (node (lf 88858040197222780681601030) (lf 1144030862041055284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697860) (lf 1071957877122252832) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153061708850118878) (lf 774702702281457688))) (node (node (node (lf 106507) (lf 8043618171436002656284) (lf 106507) (lf 106507)) (node (lf 169328347856916) (lf 8265096213702441074752) (lf 169328347856916) (lf 169328347856916)) (lf 122610245001371) (lf 3309887)) (node (node (lf 954848893111279748) (lf 981884780365135912) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 96114251527134608588390430) (lf 9371972926716181774420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 135805726941383) (lf 1026906483658555403)) (node (node (lf 4228112407) (lf 7822284272944942678060) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 6272559594774731063308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023635) (lf 981896874993221643)) (node (node (lf 26940786647049) (lf 8412553067204515938358) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 891820490707484740) (lf 6510223433) (lf 6510223433)) (lf 3482023) (lf 8264979098121896673304))) (node (node (node (lf 112711552835717) (lf 8043681221830785957916) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322647) (lf 7822338331533634011208) (lf 135802505322647) (lf 135802505322647)) (lf 1826911) (lf 3342667)) (node (node (lf 10268893333) (lf 1026926274868150312) (lf 10268893333) (lf 10268893333)) (node (lf 106115691421873) (lf 9372063005305799114848) (lf 106115691421873) (lf 106115691421873)) (lf 827465) (lf 94561490010123)) (node (node (lf 15100813469) (lf 8412724198492798189612) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 7674521155976508391444) (lf 44535120453701) (lf 44535120453701)) (lf 17114800375) (lf 1035951066443415563)) (node (node (lf 24741897609229) (lf 8486457137089800208438) (lf 24741897609229) (lf 24741897609229)) (lf 14698569875) (lf 3293455) (lf 8412634115505134338072))))) (node (node (node (node (node (lf 286725) (lf 9371900836136794882072) (lf 286725) (lf 286725)) (node (lf 1351104630041640972) (lf 9150566945342316298294) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1098995421161226388) (lf 3277079)) (node (node (lf 647199) (lf 8043699236229295472668) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 8265096218100487585864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202833862875) (lf 3391829)) (node (node (lf 12416458905) (lf 954873077803057192) (lf 12416458905) (lf 12416458905)) (node (lf 141300197744817) (lf 1103472077786349576) (lf 141300197744817) (lf 141300197744817)) (lf 991305) (lf 954857684640038923)) (node (node (lf 1335331) (lf 9150620983040286703660) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 828752501322055700) (lf 4899528713) (lf 4899528713)) (lf 2089207) (lf 1144039658134208523))) (node (node (node (lf 872488965) (lf 1008892084880736284) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 8265060181606887161914) (lf 4228243499) (lf 4228243499)) (lf 1108007568218308758) (lf 3309863)) (node (node (lf 1812127763) (lf 8486511165991677591580) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 8265096220299510841420) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1153045214564843680) (lf 3408249)) (node (node (lf 1286173) (lf 1144030862041055272) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7674512142180183867400) (lf 13624713411) (lf 13624713411)) (lf 130857051963562) (lf 139646432870411)) (node (node (lf 55528894308389) (lf 954873077803057204) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698520779) (lf 8781587010278994346006) (lf 14698520779) (lf 14698520779)) (lf 69826438225983) (lf 819738698689347608))) (node (node (node (lf 13221798021) (lf 7527091322972686172188) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (lf 16711852185) (lf 3473717)) (node (node (lf 46732801187861) (lf 116553870114856) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 9372062994310682837068) (lf 12953559213) (lf 12953559213)) (lf 1099008066820260004) (lf 85764591550475)) (node (node (lf 846764701413228692) (lf 1008900880973856812) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125907840311491) (lf 936849886690279432) (lf 125907840311491) (lf 125907840311491)) (lf 663601) (lf 1116994970222805003)) (node (node (lf 12215181474) (lf 1035951066443415604) (lf 12215181474) (lf 12215181474)) (node (lf 5436465223) (lf 828755801064947750) (lf 5436465223) (lf 5436465223)) (lf 17249067257) (lf 918817891967991832))) (node (node (node (lf 42334217805837) (lf 9371783744745506291740) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 8265123235300205346880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 120410617757850) (lf 3473729)) (node (node (lf 100615582834835) (lf 1144014369366392872) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565935583414) (lf 9150593986731289870426) (lf 105565935583414) (lf 105565935583414)) (lf 1108016365720846502) (lf 94560953106443)) (node (node (lf 35736342732825) (lf 7822338316140471222316) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167501956) (lf 7305577262904345001996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108019663920054450) (lf 1144026463994478603)) (node (node (lf 32438747504683) (lf 9150449851752004452406) (lf 32438747504683) (lf 32438747504683)) (lf 15101206729) (lf 3227913) (lf 8265006119719660945432)))) (node (node (node (node (lf 548875) (lf 9371954879332323426328) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 9371954895824997842998) (lf 95119232770189) (lf 95119232770189)) (lf 1827015) (lf 3244315)) (node (node (lf 1319053) (lf 9371864809538799108124) (lf 1319053) (lf 1319053)) (node (lf 136901614297241) (lf 8265123239698251857992) (lf 136901614297241) (lf 136901614297241)) (lf 1843297) (lf 3277151)) (node (node (lf 50031738724379) (lf 1035937872303685672) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 1103486372243030036) (lf 141300197695649) (lf 141300197695649)) (lf 16040960227) (lf 1035922479140667403)) (node (node (lf 11208532131) (lf 1026920777309929524) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 828750302432985110) (lf 5436416009) (lf 5436416009)) (lf 2023607) (lf 702645107438092312))) (node (node (node (lf 1409392645) (lf 8264916049926136627228) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 8043735281518988918842) (lf 7449600047) (lf 7449600047)) (lf 1745049) (lf 3244331)) (node (node (lf 14161191059) (lf 9150611967044938924060) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 9371900864724097204300) (lf 103916399648939) (lf 103916399648939)) (lf 15369789635) (lf 3187075)) (node (node (lf 1946378261) (lf 1117012562409111592) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 828750301493461000) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 981884780365135883)) (node (node (lf 94569074278532) (lf 954875276826345524) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 828752502127362080) (lf 44535388921925) (lf 44535388921925)) (lf 141304358953151) (lf 918817891967893528))) (node (node (node (lf 581639) (lf 8412535038512355262492) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 7822320312737077985344) (lf 12550856883) (lf 12550856883)) (lf 16711753881) (lf 3424567)) (node (node (lf 86321931657349) (lf 126450682724392) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 9150566961834990714964) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 837755296490422283)) (node (node (lf 2214846491) (lf 7822239236948668891180) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 7674728314962298044424) (lf 112713432342661) (lf 112713432342661)) (lf 811059) (lf 981890277923356683)) (node (node (lf 126456052375714) (lf 1117018059967332404) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989323) (lf 891813892429758502) (lf 6375989323) (lf 6375989323)) (lf 17249018049) (lf 1116976278525083672))) (node (node (node (lf 10537246853) (lf 8265006121918684200988) (lf 10537246853) (lf 10537246853)) (node (lf 105015777091735) (lf 8486511185782886891584) (lf 105015777091735) (lf 105015777091735)) (lf 745501) (lf 3162439)) (node (node (lf 100065759912082) (lf 1008908577555300392) (lf 100065759912082) (lf 100065759912082)) (node (lf 139650796044470) (lf 9150621008329054142554) (lf 139650796044470) (lf 139650796044470)) (lf 8121016421) (lf 116553870016523)) (node (node (lf 10625612834976808796184) (lf 8265096202707324796972) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027736546106338197510) (lf 8781316788803793485836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 1117009263874179083)) (node (node (lf 11611234467) (lf 8043699250522946633782) (lf 11611234467) (lf 11611234467)) (lf 14698586323) (lf 3178765) (lf 7527172385566955733016)))) (node (node (node (node (lf 1204357) (lf 9372062965723380514840) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 9372062982216054931510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1630359) (lf 3178785)) (node (node (lf 1450121) (lf 8486457122796149047324) (lf 1450121) (lf 1450121)) (node (lf 136351858475160) (lf 8412724213885960978504) (lf 136351858475160) (lf 136351858475160)) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 102814874558611) (lf 1026932871938015272) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595480224) (lf 1103512760522489876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040878283) (lf 105557411659787)) (node (node (lf 11476983971) (lf 1008908577555300404) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 7674593214670058078230) (lf 14027399367) (lf 14027399367)) (lf 2105589) (lf 7379400274593406222360))) (node (node (node (lf 10000343173) (lf 954848888547082268) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 9371900854828492554298) (lf 4362477615) (lf 4362477615)) (lf 2040009) (lf 3440941)) (node (node (lf 12013756563) (lf 954857684640038952) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221098) (lf 9150566957436944203852) (lf 855787295844221098) (lf 855787295844221098)) (lf 15504007331) (lf 3383707)) (node (node (lf 1946329101) (lf 1117015860944044072) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (lf 8523735143) (lf 1144014369366392843)) (node (node (lf 125355869642884) (lf 1008922871206674484) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082885) (lf 891813892027105312) (lf 114912724082885) (lf 114912724082885)) (lf 140204310388959) (lf 1026904284635398168))) (node (node (node (lf 9740205152082650513412) (lf 7379535384781250838556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12550824083) (lf 8412634137495366893632) (lf 12550824083) (lf 12550824083)) (lf 52232909840411) (lf 3440955)) (node (node (lf 954848893111279762) (lf 864791188308672552) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 69823350956087) (lf 9150593983432754987092) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526599) (lf 954848888546885643)) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 5903624713299868942348) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 1116998268757737483)) (node (node (lf 26940786663433) (lf 7822257256844736544822) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1071957877524906022) (lf 7449862223) (lf 7449862223)) (lf 3252619) (lf 7379535382582227583000))) (node (node (node (lf 13758734477) (lf 9371810766343270563868) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841239) (lf 9371972915721065496640) (lf 105015642841239) (lf 105015642841239)) (lf 696397) (lf 3293511)) (node (node (lf 18143619768329) (lf 954868679756480552) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 9371972933313251541088) (lf 175926223028256) (lf 175926223028256)) (lf 8121016393) (lf 126450682626059)) (node (node (lf 106113677893785) (lf 9371900847131911159852) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503777987) (lf 828755799320117260) (lf 15503777987) (lf 15503777987)) (lf 8523800679) (lf 1035947767908483083)) (node (node (lf 1417261) (lf 8043735279319965663286) (lf 1417261) (lf 1417261)) (lf 1728707) (lf 3211535) (lf 8486403077401597247512)))) (node (node (node (node (lf 1597587) (lf 864776894657396764) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (lf 16577716423) (lf 3162407)) (node (node (lf 1712305) (lf 8412697168098940895260) (lf 1712305) (lf 1712305)) (node (lf 34638576050203) (lf 9150611991234194735176) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490641) (lf 3457393)) (node (node (lf 102265051635858) (lf 1008922871206674472) (lf 102265051635858) (lf 102265051635858)) (node (lf 4765294659) (lf 1103489671851704356) (lf 4765294659) (lf 4765294659)) (lf 130857723248842) (lf 125351036878855)) (node (node (lf 15235113123) (lf 981890277923356724) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 936849887629803542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007229) (lf 9150287705672744402968))) (node (node (node (lf 11074117765) (lf 1116978477548339228) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 8486511182484352008250) (lf 4362477609) (lf 4362477609)) (lf 16711950549) (lf 3309873)) (node (node (lf 46732801122323) (lf 1144008871808172072) (lf 46732801122323) (lf 46732801122323)) (node (lf 855786745484361882) (lf 9371954907919625748556) (lf 855786745484361882) (lf 855786745484361882)) (lf 1603336999258325028) (lf 702645106632753163)) (node (node (lf 86322065875085) (lf 1144039658134208552) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 828759097586614280) (lf 55531042086981) (lf 55531042086981)) (lf 17047609574) (lf 981886979388424203)) (node (node (lf 88859811084653856798556166) (lf 1008926169741606964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027697804) (lf 6494001601647080685604) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153061708850118846) (lf 7379472332187444281368))) (node (node (node (lf 221195) (lf 8264979100320919928860) (lf 221195) (lf 221195)) (node (lf 169328347742228) (lf 8412670166292385923136) (lf 169328347742228) (lf 169328347742228)) (lf 120410684874907) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 1008906378532012072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 9150621005030519259220) (lf 106115691405495) (lf 106115691405495)) (lf 135805726941351) (lf 1035913683047514123)) (node (node (lf 6375596055) (lf 8265006130714777223212) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 6493920523659648335884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023603) (lf 1008918473160097803)) (node (node (lf 3288670245) (lf 9150422830154240180278) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502292552) (lf 936856486981271620) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3547567) (lf 8412553050711841521688))) (node (node (node (lf 112711552966797) (lf 8265042150715703230492) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 8043699260418551283784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825498701915) (lf 3178833)) (node (node (lf 12416393367) (lf 1035933474257109032) (lf 12416393367) (lf 12416393367)) (node (lf 106115691421857) (lf 9150621013826612281444) (lf 106115691421857) (lf 106115691421857)) (lf 827433) (lf 819749693805658123)) (node (node (lf 123708011454621) (lf 8486511174787770613804) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528773) (lf 828750302298767380) (lf 4899528773) (lf 4899528773)) (lf 16712130791) (lf 1117015860944044043)) (node (node (lf 26941055082509) (lf 9150539923744552026166) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3326223) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 548869) (lf 9150566928849641881624) (lf 548869) (lf 548869)) (node (lf 1351106279510409228) (lf 8412724203990356328502) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1827027) (lf 3293463)) (node (node (lf 647215) (lf 8265060165114212745244) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 8412670170690432434248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114603743) (lf 3162463)) (node (node (lf 12416393353) (lf 981894675969933352) (lf 12416393353) (lf 12416393353)) (node (lf 141300197744801) (lf 1103463281961631756) (lf 141300197744801) (lf 141300197744801)) (lf 991273) (lf 981879282806915083)) (node (node (lf 2617548835) (lf 9372062976718496792620) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 828753600833699860) (lf 5436416069) (lf 5436416069)) (lf 17114783927) (lf 1117019159478976523))) (node (node (node (lf 1409359877) (lf 1116978477548240924) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 8412634134196832010298) (lf 7449468971) (lf 7449468971)) (lf 1843413) (lf 3326247)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 11584834533905444192282) (lf 8412670172889455689804) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1859683) (lf 3424633)) (node (node (lf 18143888236565) (lf 1008926169741606952) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 828744803935240200) (lf 14161584323) (lf 14161584323)) (lf 1941733) (lf 837769590141796363)) (node (node (lf 55528894341157) (lf 1008916274136809524) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 828753601236353050) (lf 14698504387) (lf 14698504387)) (lf 1720444884563640414) (lf 837753097467265048))) (node (node (node (lf 73735) (lf 7822239228152575868956) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 9371972912422530613306) (lf 3691421747) (lf 3691421747)) (lf 16711950537) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 119852807651368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 8265123246295321624660) (lf 12953559197) (lf 12953559197)) (lf 1099004218327990436) (lf 774704900767711243)) (node (node (lf 846764701413228684) (lf 1026915279751774252) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125908377182403) (lf 999900281473581064) (lf 125908377182403) (lf 125908377182403)) (lf 202317522141232) (lf 1144016568389681163)) (node (node (lf 15436406946) (lf 1117015860944044084) (lf 15436406946) (lf 15436406946)) (node (lf 6376005711) (lf 828759099599880230) (lf 6376005711) (lf 6376005711)) (lf 17249067233) (lf 954846689523826712))) (node (node (node (lf 9887652997285959254020) (lf 7527136358968959959068) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 8412697187890150195264) (lf 101717107957927) (lf 101717107957927)) (lf 794715) (lf 3506497)) (node (node (lf 10268893331) (lf 864793387331960872) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287689398) (lf 9371954915616207143002) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1108012517094375590) (lf 3489988619)) (node (node (lf 53328528777241) (lf 8265060173910305767468) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027628456416746422278) (lf 7453151215494289850380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2040053) (lf 981901273039798283)) (node (node (lf 90067113590792198824411146) (lf 8486403093894271664182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123159329734856) (lf 3260681) (lf 8412580072309605793816)))) (node (node (node (node (lf 286739) (lf 9150611964845915668504) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 9150611981338590085174) (lf 97318390243469) (lf 97318390243469)) (lf 2023647) (lf 3277083)) (node (node (lf 1450125) (lf 8043735265026314502172) (lf 1450125) (lf 1450125)) (node (lf 105565532897432) (lf 8412697192288196706376) (lf 105565532897432) (lf 105565532897432)) (lf 6510338081) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 1117002666804314152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 1103492969312894996) (lf 141300197630113) (lf 141300197630113)) (lf 16040960203) (lf 1116987273641295883)) (node (node (lf 11476967587) (lf 1116992771199516724) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 7674566193072293806102) (lf 114912455614661) (lf 114912455614661)) (lf 2039929) (lf 702645108243398680))) (node (node (node (lf 2483134469) (lf 837755296490618908) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (lf 1843401) (lf 3309867)) (node (node (lf 10403111059) (lf 9371972895929856196636) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 8265123241897275113548) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3219847)) (node (node (lf 18143888187405) (lf 1144034160575987752) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 7305631303900850290696) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 1026920777309929483)) (node (node (lf 125355869642914) (lf 1008918473160097844) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 828753601639006240) (lf 44535388921869) (lf 44535388921869)) (lf 141304358887647) (lf 954846689523728408))) (node (node (node (lf 1122313) (lf 9150404801462079504412) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 9150485886046581620800) (lf 12282388643) (lf 12282388643)) (lf 1117015867118911640) (lf 3522871)) (node (node (lf 117108525703317) (lf 136347495333928) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738356244535) (lf 9371927890719907987540) (lf 35738356244535) (lf 35738356244535)) (lf 7449927719) (lf 864776894657298443)) (node (node (lf 2214846487) (lf 8264961094718503436332) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 7674737322161552801800) (lf 125908377215173) (lf 125908377215173)) (lf 679987) (lf 1008911876090232843)) (node (node (lf 26940786663461) (lf 1144039658134208564) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 909828290939273254) (lf 7449731147) (lf 7449731147)) (lf 17248821441) (lf 1143997876691959832))) (node (node (node (lf 13758472325) (lf 8412580074508629049372) (lf 13758472325) (lf 13758472325)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (lf 794709) (lf 3211591)) (node (node (lf 1253401) (lf 1026922976333217832) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9372063002007264231514) (lf 1581121) (lf 1581121)) (lf 991335) (lf 119852807553035)) (node (node (lf 10625756950164884652056) (lf 8412670155297269645356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13490512067) (lf 6272586616372495335436) (lf 13490512067) (lf 13490512067)) (lf 8523817079) (lf 1144030862041055243)) (node (node (lf 12550774955) (lf 8265060179407863906358) (lf 12550774955) (lf 12550774955)) (lf 14295916739) (lf 3195149) (lf 7822320290746845429784)))) (node (node (node (node (lf 1335429) (lf 774704900767809564) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 7822284280641524072506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2023575) (lf 3211553)) (node (node (lf 1712265) (lf 9150539909450900865052) (lf 1712265) (lf 1712265)) (node (lf 1116998273120780440) (lf 9150593976835685220424) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101321425) (lf 3457381)) (node (node (lf 120407060603027) (lf 1117004865827602472) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933327044768) (lf 1103472078725873686) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040878251) (lf 112155286732811)) (node (node (lf 12013854883) (lf 1026922976333217844) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 855785094336987158) (lf 13490512009) (lf 13490512009)) (lf 2105581) (lf 7822122132363240767512))) (node (node (node (lf 11074084997) (lf 981870486713958428) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 8265123232001670463546) (lf 35737416605737) (lf 35737416605737)) (lf 1646745) (lf 3457325)) (node (node (lf 14161240211) (lf 1008900880973791272) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 8412724216084984234060) (lf 855787295844221082) (lf 855787295844221082)) (lf 1859779) (lf 3408255)) (node (node (lf 10477894764999764770828) (lf 1144037459110920232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734412161093) (lf 828752500516749320) (lf 46734412161093) (lf 46734412161093)) (lf 8523735119) (lf 864793387331960843)) (node (node (lf 1368103) (lf 1026937269984591924) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 936849888300892192) (lf 130306155323595) (lf 130306155323595)) (lf 140204310388927) (lf 1116976278524985368))) (node (node (node (lf 9740205152083657170950) (lf 7527109337371195686940) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 837769598262853778) (lf 9150503900445091135552) (lf 837769598262853778) (lf 837769598262853778)) (lf 122610245066955) (lf 3473723)) (node (node (lf 954846693886673028) (lf 900819985864507432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 9371954912317672259668) (lf 69823216705591) (lf 69823216705591)) (lf 131407143526567) (lf 981870486713761803)) (node (node (lf 4228112411) (lf 8412553061706957799468) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 6051198665889813790732) (lf 125907840311429) (lf 125907840311429)) (lf 2007219) (lf 1035937872303685643)) (node (node (lf 3288670247) (lf 8043618185729653817398) (lf 3288670247) (lf 3288670247)) (node (lf 5436448841) (lf 828759099868315690) (lf 5436448841) (lf 5436448841)) (lf 3318163) (lf 7527109335172172431384))) (node (node (node (lf 95118293049477) (lf 7527172387765978988572) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 9150620994035402981440) (lf 100617327796375) (lf 100617327796375)) (lf 696349) (lf 3342663)) (node (node (lf 18143619751945) (lf 981890277923356712) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 9150621011627589025888) (lf 175926222913568) (lf 175926222913568)) (lf 8121016361) (lf 136347495235595)) (node (node (lf 123705863938201) (lf 8265123224305089069100) (lf 123705863938201) (lf 123705863938201)) (node (lf 126457260597442) (lf 7453340366678639755276) (lf 126457260597442) (lf 126457260597442)) (lf 8523800631) (lf 1117012562409111563)) (node (node (lf 26941055131685) (lf 8265096208204882935862) (lf 26941055131685) (lf 26941055131685)) (lf 1728659) (lf 3244303) (lf 9150485864056349065240)))) (node (node (node (node (lf 1597603) (lf 918820090991149084) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 8265042167208377647162) (lf 4228259887) (lf 4228259887)) (lf 14966907031) (lf 3211559)) (node (node (lf 936845490254872712) (lf 8486484144393913319452) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1414164371814629418) (lf 9150620998433449492552) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 141302345490593) (lf 3482023)) (node (node (lf 119857237680274) (lf 1026937269984591912) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 134702523793446) (lf 5033730115) (lf 5033730115)) (lf 130857723248810) (lf 125351036878859)) (node (node (lf 1351717) (lf 1008911876090232884) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 999900282413105174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1941693) (lf 9371648634557661675544))) (node (node (node (lf 13221601413) (lf 1144000075715215388) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681343016) (lf 9150593969139103825978) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15101239449) (lf 3375413)) (node (node (lf 29139004497941) (lf 100059182432296) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559227) (lf 9150611993433217990732) (lf 12953559227) (lf 12953559227)) (lf 125909316706469) (lf 83565568262155)) (node (node (lf 103914386186389) (lf 1117019159478976552) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342723) (lf 855785093397463048) (lf 112713432342723) (lf 112713432342723)) (lf 909393) (lf 1026922976333217803)) (node (node (lf 88859811120685952419553286) (lf 1026940568519524404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062962225558880396) (lf 828753601907441700) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153061708849987774) (lf 8412490000317058220056))) (node (node (node (lf 352267) (lf 8412553052910864777244) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (lf 122060489244874) (lf 3375425)) (node (node (lf 10256524826167014998022) (lf 1026920777309929512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117051) (lf 9372062998708729348180) (lf 140200686117051) (lf 140200686117051)) (lf 131407143297191) (lf 1116978477548142603)) (node (node (lf 6375858207) (lf 8412580083304722071596) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 828743704692031500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859795) (lf 1026932871938015243)) (node (node (lf 2751766537) (lf 7822284278442500816950) (lf 2751766537) (lf 2751766537)) (node (lf 123709085556937) (lf 1071964475802632260) (lf 123709085556937) (lf 123709085556937)) (lf 3383707) (lf 9150422813661565763608))) (node (node (node (lf 918828892453707908) (lf 9150485866255372320796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925158) (lf 8265060189303468556360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12913153249393756454942) (lf 3211601)) (node (node (lf 10805780629) (lf 1116998268757737512) (lf 10805780629) (lf 10805780629)) (node (lf 106115691389105) (lf 9372063007504822370404) (lf 106115691389105) (lf 106115691389105)) (lf 8121000009) (lf 837764092583575563)) (node (node (lf 12953329817) (lf 9150593961442522431532) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 7305631310497920057364) (lf 40136939708425) (lf 40136939708425)) (lf 2040055) (lf 1144037459110920203)) (node (node (lf 11068262641749675245580) (lf 9371900852629469298742) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1531270608053633044) (lf 3195157) (lf 8043735262827291246616))))))
set_option maxRecDepth 524288 in
private def p23681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93415d4cfd8a7a12c42914cfb863a0d9a67cccaf06c109d613d82750ac933de255852299eb16e429e4cf388e205ba678c249053d33be1d9806899db097c1724ceb84b2310c33082f299d330240d84ce786061682672c1b3003e0d7a671c66b0bfa178433b8055000e0d9a62cc66b18b1338663e8c9f0221337e2f2805499bb134466dc31d06d13366180828e99af16142dd4cd58a56084a669c0a701d933460aa80a518f9333e3028c7c999b14a42d04ccb8b720baa664c01b036531863008c60998f0a6c17782e4998b14ac10a4cc38c0631f2657c329064e1592656c1590cd532ae0288c5118c132962d882ea98df171c2c284870b753196321863e98a7188c30280e28d6303d463042858b1a0a1a13ec27d0aba0a12356c0a501c5175e02d85d6836b012c0da41bf809606fa2e9c04d0ba51aa60a78c648d3f08a465740df829e037a34dc14f18a51a661e28caa8d2f016c6564695844631ba02ac04700a90146023805080a7011c0294057808e015a087c05d021d06ee02581ba80d7016c03541e980be07a2088c05d0221044e02e811286d301341b4406780b6019a1b3c04d06cd0db6026836c86d701341b541c1809607020dec04b0379038e02480e281c3012407040dd809203721cec061073901a602d806883d7017c0f5439f80c20e7a326c6a90c9918ce35886328cd71ab465246698cd619a232cc66b0cb1191e33586468d271a5434946138d2a184a348c69f0d2d197632e86908d071974341468f8d1e1a6a346c6990d19186e34c861a99830a740ab822505b13186052804918c130560208c14898b15a426244c38ad2130a265c5690995131e2b484c6899315a426444058ad610122c9c5670b2532fe2e385a0997b14b42d04cbb896e008265cc6450c6f1a7c31b4cb7843e0bc411f4cb58916319e1f984648cb7319c18bc68f0cb50c4618b8599062119ee32e867a8bf3016c0fe802f00cd022604485f90d321a3423f462b8c5607aa659c5f90111175e2eb806a8d5f0bc40b646a18122052a33cc66d0bc106fe0df80888ce319bc2fbc6af0cf117ce04485f30bee1ab435085e10ce2014c0038366995f055c02e8cae996309843124caf814a09842ea4cad804a01aa655c04707060da2653cca7011132a6023838306d5329e2fb85e500a917f62fe808881bf011c07a80de8c3303d430c4ca58be602220dac1b50379328e16988d298db011c0e8802900a118ee2f2863a98a703d40ea821d0c4b011c633868f0c4a06ec007800518a5319e02385e90c0e31b20dfcc67037d328602380f501c1327e301860c8c5f1a3c3174c9d8362326e0c782148cef197433b45d78bae022264cc03d041a325e0c781ac8beb17d40444c95991a0bda631c18d18c5079e02f81e68c831ac43204c93846e0bda648c2d305e5323e35b86538d62194a30cc047029e05b406e86030c3117c6341865d0be132363538662991708f417946a78d521a9a2fdc5fb0111322612d8c878c8e19ac35585908d0b1ac43424c858492096a641c249054130ee179865198761942640c24904b11ad612582d705411ace35a86b30b5531e613680ec98b7092463c462b8112316c31546298d5a18a2310c6a10c4131fe30c85e58d42179263ec04901bd31ee07a816c8bab01242ea4c7984b231de61782a098eb1ad432846418c8209622f7c6af0bdd31be02f804b031631bc0f4861f18d71abc3154c6798d6188230ec17d063117b60258c6e8baf17cc35685ec8ba7187431285d30bae178433a8c6698e717dc0444c6798ce0152638c6a10ce131be0c581bc98db014400180dc98d331a404446038d42180a635c6a10bed31a62fc860501b9175604485f70baa180c071463d8bae18f2633c00706d11806356860098af012462b4c65809200a407a8c4b80a2022462585e098c709ac0e2460f8d32183a30bc6170c3931860aa80dc98bf1ab430e460b8d5e182a336c6ad0cd9317604485f70baa19c41b34c5b8d5e17d262cc61502dd315e0528c55811217dc2ea860301bd314e06e805118a3180430bc6ad0bc117fe30b86af0bfd313e2eb8624836b189404485d70bf506be0d7801703693136057812298971ab42f9469d831a07122edc5db0d39193e00c801f035917762ee864e985f30bc3284c49832e06642b24c23858e308a623cc370bbf177c3594c4580e60f022d5c56f0b55310e35886409883198c17945df8bbe1a8c2c84c3f8ade164261ecc09004130ee2ef865e987311bc4b74c378aee16aa61ac16b05e930ce17a82650c93197c321c6b50c91176632182f50bb2198a618c6b3185f1ad431f4c2d848e096a615c57b0b7930a62ec864d04c9309e3548642984b01cc0bd8146984705e403981469843154c5fc4c1f8a520e941dd4c1d8aee0b541314c1b802a00741ae4c198322063c15d4c17883e106405c4c158156034a609c32b0751304616082ba981f1724606c2c50b41302e2c483768c0b1a643024c098322064c2b240ff81fe113a343c6ad0d0d127624e85a0980f173c2d04c01864a3002602c38f18070c8c1bb4c01876a0ea25ffc5310aaa2ff616485a097f715545fcc2c70b412fde0ca81f297eb137c5f34bf3815a02dc0a24bf18b521a8c5f7c6b50d652fb605b811e97d715cc2c843f187de0fc40104be984960b3c14f4be7832a07325f2c23b04010f5e1eb83db1575) (q (ReplayFast.packedGroup 6 0x10c0104db188b6304a670c15b01c5049e0aa80a5024e03c46704daf86b201042644dad83020f8c2524dab8592051c0a580a902451d4e15f8752907720ec6d5879b0186224a6d5c0bf018a200241dc7cb107603044db4da9857e16826d3c5830b7536961f58da38b1a1592606c5cf1819368601a80589af3161c1708d789b3f0fcc22f8365084936761d283be9b3712a42614d99859214c403e821486830d041a880209b2f068c11b82069b2b0b5417a4d93807e01fa6c8cb3b17960dfc5e64d8f89520dcc2734d8d8b9a164a5bac1fd16e9362e6438c84997b172465e4d898a6616a26c3c0c3191136161668d049b070b146c0c5690a5e16826bfc247017e096a6bec3ed08c935ee01280509af317242df4d1f8796347a6bbc4a90ac935d62b98d74985330a435c4d7584ca16442ee86aa99fb33f42904d73832a071a6b8cc5101b935be0cd819d0ac935b60c681c68ce30f2c190836d0ce20e7a6b5c4d306d535a603083cd0cd5359e159811c9acb15d42d44d5b831e07ca359c6b30d45345668a83669ab3149429483a89a97026c0468b688cf30f141c1867906d50416180825f020a0a3a6a4c04101ad34c626f81cc9a5714a428f4cc3814602945a94c55816a048a306c04918a9043e0aa8cc30c1a043a623c045004130662e385ba96df12cc2c585648f0f0904162853100ea08523bdc21b031207dc0f4477585660b923b5c2b303e51d8661386628ea70b7412682b48e830b5c623470d80fa052a37ac6f5119e13f44e646f58a0e13e446543e98b9a168206dc0a90239035606d801501a90aae155878707d21dec237842b0ed50fa61558787087a0fa43b5436586560dda1adc35b00320d9236ec03f07720c941ae43e988ee11d436e87610a520aac3c385cb0ace016c02f85a105921d04163870d0cae1d4c31b8203046e1bd2155cd4907d2352c35286330ca635643bd8d5b0ec2149c2b482ab0b421d0436e846d08ee1dd460c876a8f130fb420247419a5634c2155c2ab0f12017402f85cf0ea6358c3868b6f0e8234d616982a296df017402d805f16de07bc36e8cf708da34d26b1c05b00be34fa6adcd4b0d4a149c6ac877b0ca615a41f4846b08f21dd436e8d2b0e820b0c08c85a1094605126acc3e91ab211bc3b547318ade12ac1d2845f0e6214726acc46708e21dd43b08c1987da1e061a984048eaf163421247318a6611ec2d34721848e0b5413243e99ab61dd4390876b08ea11dc3b086dd0e620fa42af83fb07f21d5c3c0852d18321a946a54c198176194c3428d2b07fe1d0419a82c3023213240208c1900411d5e39883e90e421dac23a876108de1dec6ad87750176352c352868507fe0cd419d875707be307a398cd490e421dac23b86dd08ea1d84237877b1ab61dd415587890a5a352c35286a30ca62fbc695874102321cc4230847b0b551c863908d590db935861a984c89ab311e43b084730ef6356c3ba8d0d874a3432390cd5b0eea0fb405d87211ac21d84238877b1ab21d0408c848308c135863908d5b0eea0fb405d8d4b0d4a310c64287411abf04646aec3a508c9356e23384690ef6109c3b54d599a56355e32a8c27190935562c680e90501354e0f78c108e630b3415587890586046415b8557049a168439885cf05aa1d4a695c05d00be34aa6a8c3a508bd353e08c84609a9b12bc0104d4b855630fc3c44d2d8ad232f25b7c4ab00fa16642cb81ef0a46085c5b783a3035606a408a802085570aac2e287870b8e1dec238846f0ec21dac69683531a9313e43c04d2d8556171c3bd84670eea11bc3b583ed1a5a19543538c270b8a1e1c20280bb0e4235166a2825a9a8f03442024d43895e12b40104d2d9a5a350c24487749a5b34b46a187749a8b152c2c84d438556171c233877a9a830fb422f4d2d8556171c3bd805d00be11cc23786dd0ed60fb423081191a5934f608c8d3987e61182699c2c10b41349e64682f48557349c3bd848700ba017c699877505561d8423a84790ed61b741f6846102321d0469e8d270ef6121c699877505561d8423a876b0ad60fb422f84790dba195c31b8d411a72168428785ba9a7315ec69c87869a83016c02f82c705921d4c3868d3f8476080a155c3a508c60aac22f4d3380ba016c02f846d08d611a436e87610ed614a46994d3d85460a94166824b0b7e161c39842ab8ab616fc2aa85290b420aac1f18d0b1a7705ec2524d398a0a10ec3ab4d3783de147a69ac3a50ee9349e693805d00b6017c239846f0dba1dac699c56b0b420b2416187210e1a1d0412482a50cae18dc10281a10de934c616187409a5f07bc15a4d2d8e8234ae3908d2984920a92693c4710a521d82692c6a70b210a9e12582d7054d348e15982ec8ceb012c33a8c71189e31cc00581bc9a4300540d64d1f86420e141b4c3690cf319e402a4d1d825e019a16cc21f05e20b6268dc02b03c20e2c02a4d198962147268bc21f05e217ec18b82d88baf0ec401885d69a2b19e40294d1387e6117a688c0af0239343e29883be81f303e40764d0d87e6120c22f4cf78a4e33da685c11d024202dc22f4d0980fa051a65dc4b91975341e26a84db0ac918ae33b8366861f017c112829d0c550c2e187830b0b41185e0c38c6d0c2e06ea682c5850b8e121c2df4d038a52148a324c64905e5340625584c299ff0ba417582c319fd0c1618285a099ff) (ReplayFast.packedGroup 6 0x2ad225ac58b096a159278ccaeb08ce2bca78bc1a7034a22ea78acf1515ca11b44534f1588ce11cc4504f13940e119c5014f11956e11ac5704f0f88ce208a786c86b08ce21b2785c56105693c261268d6a9e0f29bc782c47310e52ece2c8819f17653c0e0b5879c9e0306844984eff938e3bf6239883c9df73bec4458471114d3bee23c847315753be616a8beb1d4a1a8c2478bef186d3bce779847108e6222277bc47108e6219a77ac47910493bce55b847911453bc67788abd08f222a2778c47108e62232560caf508e22b02419c833135e11e441c483388e211cc4194eef87da3bb60228eeb80821012774c567049a16042b24ee7984e3b1a772c9f508ce27da4b5c96b08ce25b2771c1a104012246771846708da2242771cac708e6223a770c2d518a53b2e1178eca9dbb11dc76e4edf88d211d45584edd88d211bc44d4edb88d211d42378aae9db311a4573c46f15cd1f3e06087ce9daf068448f4ed585be394a769c1a511793b46237884a9a9b132c26283571a993b3e126858b05053b3622e85649aef16346bb46418c822faa765c16105ed16ee2bd85ba9d9314cc74a4ec7848e0962762c2bf07d13b0e2aa85a09d830afc12682dd056d220e7608ec3110611c44484ec388e611e45524ec188ea11bc23b88869d7f225c23c8aaa9d070b547414ebd859a0bca75dc19f04b13ae617185870b7d394e72985be9d6f047c6084641848e190275ac4a91d6716242b24eb18afa13a2757cbb30b213ab62c285649d570d546a34ea98caa34962b78d249d4f0b141f44e638b8a398a752c2d516293a8e0858d289d43007400c80d69d3f006c0914e9d88ce296a74dc0c304b53a662b385cb0b413a5e1fa8020992b32542c84e958aee0b542d44e938b9216ea617cc2f19e13a462c184e89d1f0c942614e8d833a063c2624e8b986216a2744c34b1b353a1e1408e85815e047a741c5d91859399616f8e649d030314061879e97672ecc3524e77818a39da73fc02104aa39f61fb85649cf70fdc05c4e79808a06c273bc169185a39d63b082f69ce700640d845518aa21682738c241043139962e48e6487d3159c1f44e6f9a5230bc64046b38d661642736c2d3148939ae02283c09be30f841a683c09a4f37c45f54b159a4e2faa589c357161b06ac26445a596262c342d28b149acb14d46b24e6986ae0f02733c57f0ac9399628c85c09cc715ec2df4e618952367a704c2d70d6a36fe64785a88e8315dc3a047318a521cc2187c157061d36e602d8dbe993f14ac64f402f805e38226d2c1591b7135ae2b58da49a3b0f4c6b5410f814a043a016c02d1a390c7e1e1831e9c2300b47084e5f85aa30da721c5c91c8530ae2e28c2a9cbb11e43ae4e5b89a60da272cc11908c5395e23085630575395602e805f1a51394e2ae82b49ca3069c1024e4f8a56149c3854e4d81760972725c1190759392620684e29c8f093413f4e4585be16f2721c2e11b81390600d8015036117ce2f98001001a345271fc66b001a0d9a71ec3a919ed38ee2558527098935666ac851e996f158c14145d383ee32da1b4c3690ba538e62dc848a9c6f122469c4e358b8e16fa719c04101b138c62348e30948713e42778a429c6311dc23a88849c5313ec7144e2f89f613c42828afc9c5b162c25484e2921b13bc283890c9c5738a454e8507121538a628485051275389e27584fb09f22a7a54dca9d09de2a6a22cc0b708b10eb61f68460873b12d4010431f863e0eb41ce4e2585da0bac15f82ba9c4702dc22e81229c43116c2454e1f815e31e270ec529096e0e8c28e40f9814e09a407c4dcb8b12138a64fc1ef0425044e64f81129b8f31c41b345df89a6371a2d3c5df0b4d061e0c38dca9c3710b41ae4e1988b6047a70bc14f0c19385612f87749c2708ec17b4be387162f8a250c4a10b41384609780689c1f157c2024b4f889e2d2e1f5840486fb0df45a58387169d0df61c0837c81c3097c0704e0d84c21a6a705c589084938260fe806a97c70e345f14e078cba11fa702c53505aa3592701c2c3023d38062b1855d084937fe0ea821d1bfb19ac30685e1000601426fdc18b036917b611185ec8c2f074430b4dcb839e372a6fcc53b0b7937de08c824d056d37d61c28be09be70e345a14df18d4a310c6164b4d895213121bec37d169932c61148cb09767310c12e4b99973203d45d94def86fe2f726f6c60101b91e061f587809bd70e9428e4de98a6201f41e045ab85a616aa62bc15518ad190632086a49bcf10b414c4de5834a32026f1cbdb168537862ec8c8486d3004c00283689bb30b0c6ec4bdb87060e245ed4d8d8a5e303a675c58105163632629c24719d52e3611e82f6964f03c45934b79971a03d407b8b78971b2df40798b8c9657314c0e04b25965603c45924bb981ea2ee26efc2d5186e37761798ddb8cd21aea386c2c90e19376608c814496f703d407b8b7a966b075c59a4bb581ea2ed26ebc1d503a22f0a6eac1b51ba7004c1b64dd18952139a6e7c5e70ce60e0c1b3800700a50b660a882d89b9b31440704dcb843a06d22e9c5d3037930ce0aa81571865372605a80ab0289371e11581bc99bf0f7466f86809b8b0ee46e1c325075137062c385bc9b7f0884639445988b2048a6decc49038936ee16185a09b73115408946ad82aa1ab26dbc04902ba17ea198c3f5066215926dac3251b67))) (q (ReplayFast.packedGroup 6 0x14a7fcc10b0d693fde329829e96872cec2698b429feb092c16782629a5f0b046974ff38a56303a79ccd3703de3c2a69bc52b1a6d3b762e48f389a1f01f468748919dba2242589c531162535862968d60993f0b0464f4d9d8a5236727edc52f1fb531a60248c68986705346194d1782a2345a724c57d1c91373e31185e700a200140de4d1581ea373c1c1860501be00440018d149fe3017462b4e759cea32127f4c5c71fd13fbe0628c849fdb010c1ae4feb817e32227f4c48509493ce615f8f389ef33de46eb4e7180e239c201cc03900b13f9e28f8bf709d13f961698f2c9fc73f347e84fe18ab6157405c4fdf895a0d1c26144dd89ba15927abc2c702fa052a53fcf5708de11d453f4fdd8b16139a480c90100413f6e25781a9098935260a58147015235227b7c2510245285650a8a789d17008408a8f3e96f316347b74b2d85a63a2c6404b27890634e2591cb79165a2c9c5914fd984922572651c1a119453f5e1a383ef08093f1e1f58eaa9cfb162473e4e9f85a6328a5e0c59902952dd65eb8b7517812af674f81f294a33f1c55e495d85a60a82474c8e908ea23aa4adc95b08de2572142c47114a109fe13f828505313f567e68da29f73045c7dc4da387e6368a7e7c4ab098a3f3c677c045098500c60188cee9eeb15840c88f749f9702bc0764d21803634827ddc32500413d0619783a88bff12ac2ff45d98bb20962390c5770e41285652582cf1429375e16982f499473d243b08c8098cb3b1c63287209203032c08a8f4091e7162c7e6856491cf3eec7e548e591ca23cc167890091ab239c65188d4839f073c59b8dd7177d3f4e11b81fe9ed306846404ed99ed23b626f9c3811be53f462c68e7c9f9f12ac2918c9709893f361278fcc84d309a42b24b3d882e102c2b241cf839e2cf22ffc5ff0a3d3f36128802091cf0b5416b88e697e315bc5f845a78ade169a6ffc04b1bfd3f2e50e82d713c93f2608b84649f8f11bc2388aac839f076c0e78b3a9f8b16341fb82510ac936fe03e83bc85470b4c6df82a29f870b4c14f4b3d978e375c59e4fc184ae32ba2f9c04d0be53efe02180d69f770b5416989dc9caf02ac0568564889b11342c94cff99fe2f1c0ec8b3c86670fd41994dc999020b4c6174dab8492091c4ec4c3198623a522ffc52b095613140d484c3008a148c1928dab059215a47dd8e570b42174429e84ab0ad215f42b280210156372405a85fe9f7b08f46ef4fbb864a0b241d48dc51b320264010870d0152051a187c18b061d3ed61698d649b5712ac2958523042a3ed40d481ab1b56130c19283a9059205ec010811700e2051a7dcc3fb08c136ae03e83a502f636aa7dac2c900e2085a747c2cf18a5395e1fd802099ff075c0f08b3a842b0b24255852b03de147c10a8e8f0232395c15c85b919fd3a3e255852b03de148c7da8e8e9f6f109c7d04fb5895614ac0f78523059201f45898d990746085c0d48099004204540a34fb38b6e159210ac52b03de0852747ce8f07513ec62958c0c842b0b24038824104293ebe08c84649f5b26140d389d09f4f3e9c4b44fab85aa0bca7d4c1a317c93e7e19e8f9e9f4f068c48b4fa5890634f27d0cfa108d23e8e2358aaa9f432b3423a8ab49f3f0cec5404f9d88960a3a7cdc471157d12ce2c48565073b12cc1ce4f9986861012672c04519c91ace2b786b29f2f11bc48d4f9589fa24b27c9c0ef052d3e4631986609f1f0fd42598eb29f1b2bcc7c5c46f15b1372e2b08dca9f13078c1004f8788d22b824bbc97708d225b276cced915ad3e1603c814a9d37091c74d4ed3834e3b4a773c1a71dcd3e0e08581449da73b4c4a54f5b84763d6a4b5c46f12d53e0672f8c3198623b1a7bfc46f08ce2b227bec46f08ce2a0a3d1c1a30f453dee049814a9ef31d8412d4d7d823235f27bbc145028e00ec06b4f75898601140d64bf197e21642724c4a91c913dce2c185bc9ee30fd4756436f87ea0dbc1994f6f87ea15924dec9bd08de119c4d9444d889a0a3a7b6c03f02913dae1a084c29ed3119c2378ace9ec70bac15b4abd95ae11d455e49ad88de11c44d649af936a11d44d74f619ec63d827b3c6a717d53d8e2378f629ecb0fcc2b24f6388e22aaa7b0cad508ea2aea7afc4a9098d3d761448d549eb705ac17b4f598b0a3cd24dec9bd13690a1607482849c8f0b747234edb802e007c1ae4aa59db62a942388467154535de2b48d769eaf29ec2388a8495132a2427a84f712093d562448d3c9ea7243c0d089629ea311a42378a0095132a2428589209cd314b403c8e689e9715dc2d44f439e963d0a771c2391dc53d3e11c82009e9b091c2b98262937b11a44de4f4b88de11a45724f439e862b527a4c23705e53d1e237846914c93d1679d82b49e87119c5664f4185863cda4d3c505134d3cfe79d82b69e7b0fac7564f3b84a609540104f3985be0c4a79bc1450bff02340a4416f84760bca063c0c70bfe05ba79ac5c905be16fa799c56f19113cc60bc83149c8f16347234f2f848a0962796cddd0b513cae0d082589d1314b47444f298ad214b46dd4ac79d2a0b546ee4aa5958e11ac5524f27981206b2792c24d05c60ada791c24d05c60ad276ac1a11d8d16ee2e285ba9ccb0afc73285c91da93c8611d81a718a52ac6238846715613c7e0d381a5116d3c7605f81651d053c6e78d846b08ce2aea78dcae508e2) (q (ReplayFast.packedGroup 6 0x42e45b643c987921a6604e8b6885b7168c5aa814f04be2d7402780f5013e2d7c1358b61214a0b6a008c15b0bca01248548b5b0bc219b400480110cd608a410f8b5916ba02545908d73099a137c34c8b64a16f056c07a90d5216e435e1c68052a1ab056c0248001000e000c01480dd16ae18243018d6d0cee133434c8b6509be2db41e4822d18e5434e0ea8054a1a30f741d58c1308ff114423f50cf8a822db2866c40d16c9432e02f8061218a2d6a864c37b19f533761bc839919ba2d8a863c60501bd431628c8b66a18742545b050c183be2d5a85fc3d307aa2d9485ec40d16d5347e20a8b648cf300345ad836d099a35ca31dcb2103c22d84178821f0d3a2d5c014863b03ee2d6c5fa8be716ca133428c8d1f16cd196e6ee805f16b50b6e17881e10cb60b6a113c25f038906661138b6d04362d7433c8198a14b087c85250bb9bba2d6a85cc51916b542d62a08b5c8383056c0248261165631cc2ea8621001e0702595c00900162caa846ccc702e119e633c8b210d53025c04a909d16d119e626f8b6500520e140ef80550bc218a433c877b16b919e604e8b690cf20f141e48b6509be2db233cc09d16d200a426686a90cf22d92354c09916aa011c02f84df16da089c354866b16a2054c8464617813a2da41e283c7211a2d920ccc095164202645aa809d16d2185c5ac8199216a071a85bcc511941066604a8b21013a2da404c8b550c2e2d6485b8b650332071a85bc09916aa0254590809d1a2a2da20ccc095164202745b4809916aa185c0cc8b58a16b2c1c1e283c716ca41fc5b5461780be03d40a7822303a2185c3548cb104be0f1c1e48b5f16c22dac5b690b385fe332a663c0ef01ea03b45a841e7843607dc31d8cc703cd42c6583801b016a42c42b28fd10b120732858c01b09ae42540e650af872a2da2631cb5f18c62d5a0dec00f037942b614d8125023942ae0a8821f0cd542a602f822518e5429e10e90a5813a2d72851cb5f04de2d62850ccaf188d427e5af826f16a1041e08380588a87150c5ae4199960e06640cb9080a13b15145ae509b8706024c590509984de2d7a84bc69d16ad42561358b5e9bf7017c6fd509396b61dd45a94107820e2d7a848c22b03aa0e0c72d508f878a025c5b4508d883e2daa845c1db16ad422607e8b5e977b16e45de431d89a60c741e9836c85530aa416481f2a10f0b24038814aa10b3d243b08f2a9cdb39b45395083942229d41678a4693c7420c4f182d71435420e16a82d313b5420620984090ac941fe20c841d189128564738a14a0fb2fac50847cf8f9e20127cec4230ac92e665cc8b4081b3010c06c4e819f3a164a3e7ce810f9e20fa83dcf75035d2ef62b085171c492ce616982d513b12cce23784731041077605a811c83a7074c5de8b3283a707740ef81d3167141e61f58eb2a0ef0e3c26150759ff60bca816c23b205d3de68168e5e85c30b846824bfd8a622ff2606c2491ef12f8e1c28be2977b07640f081df17792cd62b4852f18192cce59a8b32a08b160c25890449a9b14b46a65073803e007412b50718a5a130a274c4a909d1383e1a98e0f1ac141be837885d08de2162837c47308ee28ba836c01d07f241ae08e8464a0d3296c2398868a0cf225c23788a6a0cb11cc2378892a0b30b2482c4f0d9e1a11b423488589e1b216c23b8a2c94cb3c34239846d14c9033e0ba80cf0e19418e238847910b9304600e81ef04aa33dc608811b07512c3629783591619327e0f782c1193e41860478216a0bf12bc0d48d6099af122466b505d85a63fec6eb4f1f88f635424e5c4f909de272a464c8c91386068c4a24f019e3e3c044bd505b82323b0282cc2411e61415e0f78752a0ab026410c5053914e031456a5051912e030c41e41738b3a05cc827c08f02954136295904b8962147a824c4b10a76147a823c56b17f913a66ee84e8a08b14ec271504386e6138a820c52f0c9d390e29d8e42a07f14bc2624e499c9216ea7f1cfe3004139661d28e58a07b160c29d84e4a0770fcc7a0463ba03e076c31d40c78ad61682051c0a3029e031a81cc2d704960a7a766cecd057540de29581ef05720ad42b080b51c32148a81ac52d099540ce05480ad08c1396e1e98e5aa06315e40dc8ff4a05f2fa41678c3aa05b376c6ca5029927240a449d84eb127d233e49d88cf034e22ea815c1a10346273249cc50709f213bc49c502989fa13cc57e501f8052407a813c1e100ad40960ea8dce80cf009403350239cae034a810c2c7028d35be6b781f29a170acc6854c7f829e03d463f463b8c7608fa80fc1db00a140760128052a033005480c42a184960a8280dc4bf2021406600e835e9f83007c00e8fc0a02f00dc0d881ad202b14bc2614ddd832a071201ac03501ad06d6006801303691fae6b2823d1bb9059e80a8a710fd6059c43a5015a02a22a40b2880ca02b05ac0b4879ea003149c8005013890a1182808c04503651a260e181ac822311fc088860b0d11403e29483e8a01b0e9c22f500b98ea0a82804c0451f75344e2448d1298cb15dc6324369843a0da2614c577185230da803c5291b75329e0238ca6a00b0f2c1908366860f02bc70c42fd860e0bf42d0500382ba038a800c4ab0a3d3fee7fd866085a30b441794fff8bce014a7fec4b11a6d2ee61248f32973f0b3c6414b47973e2ee45a34ffb8ca6320a63fc16d18fe) (ReplayFast.packedGroup 6 0x9ec5b5832116b6055c0718b59031600e45a8804b16da05541128b070b4616c4240845516ce143c0f5829b05ca0be42d0432180722d44583810b1fc2012c5b6810704be038c5ac826116c209ec5b58155044a017402481bf0bfa19742fa860b01420c842d1848108aa4312190c2ed0a320a6c63c427b803a005400d85b9177a39fc17641bf80722d440718b59020e09845b0825f00962db4085800516ca007400a83d107962dac5b385b90a32055e1768f3b1c49041e5ae80e316b200145b2803916a2041c1e2908f1a962c8434d8b54809700145b283d301c62d64269803916a2055402e8049044a17ec2fe8c4f0cee055c5ae81d70095055e01c8b5101c62d640df8b5f04c22d840028b6507a60554112805d009217ec347815709a60bfc13d82ea837f00140df8b6482af00145b283d300722d440aa805d044a028412f85d481c7042c07180390036055c0e640e38036038c84a81c4837f0f4c083c03916a201740aa80a1044a1752071c10b000a2d9401c8b5101c6041c1e28b691a96387c04e809716aa17845ae8b210c021ac407a825f0c75041e01c8b5102aa01740248225196618140df86ac81c73f846e584e30abe02e2002c03916a2108429c8b59020e2c840ec801d002a00e45a8800504c22d8411280e3099a0c8412f8b5f083e2d7417f82e51e7637ec5ad87751cf5107e01c8b51000a2d7c1308b61020e2c8407184cd044a02840ea841f06022d5407a8ccf1b9d107e07190cf09aa136c01c8b51000a09845b0825f003a005400d8b07083d14e60df8004820f038c1b98015020d0fde0e28b5886430c845908097081a2da41e38b6a8643038c002825f00722d4400e801500362c1c1fb832101ea42fc5af8b5516da34c426d84d516b209845b08301083f39fc17243f7800a097c00d81c503b22d62190c08501c6133401c8b51044a028463e86051b9e2d64082c4df217e2db2071c01d06ee42bc85e801d06ee00e45a8815d078e038c1cb8b2081c700741bb837900722d4411280a101c631f4306860500023ffa071c00504be00e45a880f516be2d540718b5904c204145b040e380360722002c32116d2001404b8b20800b107c5ae8321003a00141fb837700722d44050840d16d6057407186050a7203d46a58b548a73133401c8b51044a2c1c8128b5909c2137c05a8b6d16a60f547f8441f8d320c8685e801d000a0ddc26683f700722d4411280a1160e05741e385d500ba2cac5a98b59016a1382002c41f0c0a179c1cb8b21000a2d641908b5d07220e7e68d8b628643006c190839e800b0e5c590841f0c0a179c3038c4f06f208940ec800500a9108e0ea90d3000b00140dd441f80722d4420f842182ba42f220fc03916a20284071439f80722d4411280a1013a025404c8b6916422d5407a814f01ba31a430280010bce435a190c3c916da137c0e341bf8036089a0abc2511cf5012e6e985de8073347c01c8b6d0642381c5ac80af16a6017411284d307a6012c5aa814d0cea3752025c0931a96426c72d8b2080730e7c29e8b07015e02c4059803916c2055c5b3839f099a341c0258b6482af145428c81570ac9012e190803916c2381c5ac80af16a6089405083cb01ce012c02e8159037e32cc12f860f05da0a6c6d2439f80722d847038b59009602bc5a9805d016602c41128b070b4616dc2dc856516d6056428a8b67079a1154659868d09010c86703831d16b109ee2d1853882af16dc13d8e2481cf10445b54039807202bc5a98e0716b202cc0588b0701ce133418e832102ae2d6a190c22503160a742f6861f18d607aa18ec1d703b22d74187c0951641055e28b8eb281cf00e407380af16a6381c5ac80b101660c740258b070842159428b830e81cf00e40578b5300ba08940ab8e0716b2012c05880b3063a17f433d80e70c1e02845838b6b083e2d9c22a8da5053a2d6c28b8565073e0c842118b64883f2d4c0258519061f0c3c5ad431d960e0c745b583d1079a2d945b385151f390c76583841f16ca43641e58b6681cf00e40578b5302ae381c5ac804b00ba02cc0588225003a32cc18e8b6b01ce0f1420f8b6481cf007405880b3007202bc5a9815700ba08947038b59009632cc18e8b6b0c462c1c5b4809d012e2d7459081d501ce2d941e58b6721b213342f690b8a1b314f428a8c178b6a1592073cb0701cd0c7658383c707a22d94073cd07215e0dda01ccb6d015e2d4c0ab8e0716b2012c02e8225182e31cc63880e7082a2d9418e8d1d16c60de401c83851641305e05880af07aa0f4c5b58c1716c9381e84c8e0689c3136427085649c3f2da46a5809d012e2d545ae8b2101ea0e1481346118036071a112c6111c3e430c1288b07045a08945b68b5b0a2e3f4270fc6111c0f006c0e24c799b4a2d9a26ec4d709b918465ac822316b608a45b08c790566007400a8f3b04562db400d8b070a2e18445b583f71cfe108405c461196b2088c5ad822b16da14645b3822916c231e41598b53053608745ae809916aa429c5b480870106028424884551b4a381c3084c7996b208745ae822916c2088c5ad822b16da006c58381f30a2e09047e282e48cdf0f1c23d8b071c3e09b463c8b53014202c41fb8415082e2d942b2838321b22d9c22a90050cde19cc305868d1b4a120414d85a305d9436613690d916ba0bfc17585150b760a5a86cc2210436)))) (q (q (ReplayFast.packedGroup 6 0x2d8c8048b57020e2da46a5809d16aa2d7407a81d8820f001402f8b5b032a01845b3900916ae0024000825f000e2d440838b5d044a17843008ce0844b1aa459081db071a01520ecc0dd18a2407a0e0c18b0012000412f800716a2056c3548b2103822d7404e809916d22d541c480f51ae2014a0e0c18b00ba2d4c004825f000e2d440ad86a9164200142a28d4b16aa03d417880dd0c32181c0928317044d062e12f800716a2056c3548b21008e19ac63985e10c2a180c0e0810703160e7c5ae41c1800e2d440ad86a91642011c0028b691a9602745aa8b5d0d620bc468b8b53215a31ea0c5c00716a2056c3548b21000a2c1c0838b5d16be099c138815116ae00a40ed838d194d05460c690a0820f1aa45908099061d00360038b5116c2056c3548b21001a039e0ec8cb0801b1aa4590800716a203d45aa80ef036e09f45b0815b000a163434f81c1050e2d4c2668563049a04740918179001a10346cf8435053100363548b2101322d740ea8d4b000e2d943ab83830642116c0c540078d522c840238005000e027404c8b6916aa0034336826901ce331c1128b5f16b209b420a8b6116ca054411483831c7d039e08380e716b109a630b8006837f08241214107a132001c3548b2101ce2d640df8589020d039e68f800d0cda001c04c8b55013a2da43548b2107060f1468e900516da2d9c28c8b5b044617cc0a980e6820f00343368007013a2da43548b21160e06fc2668dbd08362d9430b8ca8801b001c3548b21160e00345ac81bf0b12102c62481c5214600362f086a916420764003809916aa02745b486a9164210542088b6516d60e0c1e2815300ae041c077822916be19bc5b040079a3e001c2f08b5d04d22d6410e84d1082200345b54007800a001c84480ec800f2d741348b5904be039c10e86a9164207541e8810702a62d546a5909b0606108c003862b0c4d09a60029089213203b2006c3d10cda1aa4590804706d60db41c1800d1a9609a433543b780560e2402a437f829e2d521b4c415081a2d440ae8b6a8643011c671430f836a2d52181c38300a90b6e6638b5485b331240e34227844e047213dc3c506f6336a134c15316a9089e14d82d8844b03d484f41bf839602645aa809d16d206d65af825f04de09ac5a890b716c1062e0308b6681fb03f4076840b082e09a20abc52b0431044e0a98d6881c7027485a404b80722dac1e88b65079a2d9c1958b55164203d41ca83e706ee0edc1da84d516c6130c1c5890b0f5613e421c890e807302745aa8b2116ba00e45ac804b16c2044c16d849704be2d541788b21010a2c1c24580e316a63284303831719822d6c28b8da304ce2d7a089cb2101ea18ea071cb0701c5012e5aa8b2100722d6458385b9092e012c071ce2116ce0f2c5b284df20fe071a025c5b919862d4c025829b212a0bb201cc0f5010a021c002869b1c1a2d7c12f8b610b72332c17682ef06060a6c01c8cc316a6012c246908d19ea186c26690248097021471c84510226037a01cc5b9000a2c1c158803916ce0f2c5b28419083a15942868da8807338847ab8e18800b2c1c0028b6500962d4c05a80b700720f4c1e883cb078a2db45b58b6716d214542b285b5092e388201cc03916a2089405080e316da432c0ab8b691a96025c5aa8b2101ea385a0abc157036a2d520abc00516ca062c5ac909b01c62db40ab8b6b01322d740df809316420da4266803916a2089402490cb19c6056c67a8b60837f062c5ac81b516aa024c04c8b2103aa2d720dac0e316da432c0c58b59000a2d9401c8b51009208940508015029e34543068c73164203bc63881b481c700145b2803916a2038c5ae809d16d206fc5aa8d15061d06fe0df80e3800a2d940c58b5909a600e45a8822503ae038c0a78b550126026c590909116d1062e0258b53016e02d401c8b51044a028400d8b0703162db426e90cb039a097c2ea815b21622d820c5c18b000a2d9401c8b510142006c1138b2107061844266836b0ce618140e2825f19c2430a113c0950a85062e01c8b5116d2026c5aa814f012e2c8407a815716d6012c5a9800516ca00e45a88225014218342f9806106fe2d9c5b1845b1801055e00d815716b2089c0ab8b59031600e45a8815d000a2d940258b53016e02d411280a100362c1c80186090cee175402f8061001a2d6c5b3836d099a073428d82790ac907ae26681c683172d840028b65014200e45a8818b2006182433b860302ae2d640ae8049044a175485486788317055c5ac825f0072001423d804b16a602dc00d8e0b0391055e01c8b51031609840ab8b60831700145b2818b16da134c01c8b5102ba08940508b2b0ba9055e0ab8b5d031611ec0258b5300722d4411280a104be2d7c17f877505d62d6c2dd805f02ba3e4c30641bf81322d720c5c15716ba432c0c5809916a9062e0ab8b5d00722d440ae82250142183407a830e82af00e45a8815d000a2d940248225014200540ab8b2103162db4865860d0bfa03bc33b81b599ba01620c5c03916a205740028b65044a134c0eb80e282af00e45a8815d000a2d9411281d5020f1344071c675036a0db2025c04b00722d4402e800516ca089404a8099013a2c845aa8b6901ea0f1462b404b80722d440aa822500ba01240df85fd0cba17d463580e316b2041c5af826116c2097c0258b6d02163f8400e8015160e) (q (ReplayFast.packedGroup 6 0x3672130c06303f22dd2116c5cf1b5108ae0a3803b028908a6020803d0291089e0568e96844b07bc60882151d6d088e2958ea6843b02a408f41eb8a46371410b40059c5e00120f3c5291bd5076600f81f283ab12e402541d1806e01620e0c52b03de0b0410b41bf9d821d4c16e80af1ae60a1a0dec355080906660c48507124d06260cc818918dd06ee1648144831306240cc41b584ce070c7e890a0833315bc0cac507125d062e70182b4831315c429d8ae3090e171c2138acb031211dc252817b113d06262b883e308ea2aca0b8c01d0032034a0afc15b111e02fc4d9415b8182030c41b415587be0f02083cb9d171603cc5a24105857e0c4a073c24d1edd038e25b8b7881c3091c7f540df9972096206ec52f0991021e2999000810b0b547a4408181921c3202bc52b03de148a025c3a51a0500e60488c1e8057419c23b847315a9004601083f11f31003e03c8355077d003616180c6801714c46df4009878e057c335400781de035459140059c4e2a6a001c5291a310006001825f00162d640038b5100021a745ab81992175000e0058b59000e2d443548b21020e2d5407a8001000a00245ae821b043e000c5ad8b6116ca06541c29027001a17846308b528013002c5ac8001000e2d440078b6100122d6c0cc8c628013003c5b0800b16b200240038b510d522c840838b5501ea00140ca800d16a632ac011802916ae08240d6400f813a2da40058b590012001c5a886a91642041c5aa80f50002021c041822d21aa2db402885e1002237b2006cd67210e1daa005cb5f0d522c840838b55000208745ae822916c20bfc004822b16da429c5b4838d001642cc1758ca505222dac2db844d1d021244484400b800e2d443548b21020e2d5407a800b16ae31b42f086010002020c070400b800208a45b0821d16ba0bfc11181bf16b5002600086a9164200245ac821d0452088c0e88b5d16c22d6c5ab8b5f05fe06fa004c10716aa000404386a9164200245b0821f214a2d745b481b5001d000e000821f16c2086c5ad822116da08745ac909517e90006000803916ca002c00180dd1a95002e0428b5d0d522c840ea800b16b1000e00086a9010a027c0068b6716aa00e45b2800716a22c840408b59000617843008c5f00560f94071804b16d900ae1b284cd037a037a006c00716a21aa41e783cd0019000e5aa808116b2001c5a886a9164203d4042809f16ba015c000803916ca0144015800316c6301426690c72049020602b9097000e2d443548b2101ea02145ae8057203e17842f486290c7a039c5ad85d301022d82073c08516ba015c000803916ca2fd4867400b810a2d7400086a91642002c8454085800202740738b6880af000412f805716b2039c0038b510d522c845b48d4b013a2d5434d8b5c80af097c042800716a21aa4590805716ae039c5b48d4b013a2d545ae80f51b9a407a073c03916ca03761e390bc80af00e45b2818d020a071a01cc00716a21aa41e283d307a22da46a5800d96da00e45b5400b831a1aa459081c7001607845ae400b813a0f245b48b6d078a137c5b240018016039c5ac8001001342543548b210d3a4302000c0e716b2002c0038b510d522c8400080ef01ea2d7c5aa826b19b100060038b5100120dfc00480570bc219b4314800716a205545a9800b01ce2d64000800d16ba001406e827304f20da45b2815b16ae1dec5ad81951ace1dac154815682b7352c0028b07031a05445b181eb04f5037600480570bc218a40038b5102aa2d4c00580e716b200040068b5d0d522c8400280dd16b6020463140dd9ace05e43ba40818312079a004c00b01ce2d64000800716a21aa459080471896000c0148c6916ae097c34e4001800e2d443548b21000a2c1c02f805d010200040048b5b16a601440ca82b31ace17843b586010a56037484382fd19d9039e0038b510d522c8407380f516aa041e6a580992139039e005800716a21aa459080e705de056c2f381070c362d540a78c7b08e605c20adc31d0d522c8402880570002056a083c30116bd039e0738b5d063a002c083815b000e2d440a78b550a8a352a02bc00716a2053c5aa8d4b02ba2dac3548b2100ae426c866415b81ce2d740038b510d5237fc5904107800e2d443548b2100be01740408b5b16a6385431240e7863a002c0038b510d522c8404c8b55029e18945af825f05fe003402f805d212500360038b5101322d540a786a91642011c6fe400b800e2d443548b2116c2056c0058b5d01322d5407a800d01ce2d62006c00b16ba00345b0800f8d522c8434e8b570052001c5a8809916aa03d404e8b6902b6011c6ee8b5b2152179486b400b801a1aa4590800b03b607540e08b57031a2d62005c6a91642011c0038b5116c2056c0058c730c42180c0838b5904c206ec0078ce0820f00343548b21020e00a484b4107801a001c5a88b6102b61aa45908047001619ac2f080051896331c5aa8d4b0d3a08945ab402b8d522c84015818a801700345b0800716a2001402f80610002002c5ad8b67020e2d5c0c7900916c607040c585e118be06ec34e8b58837709840dd41c18d522c840ea83f683171aa45908005076e01446a582da820f00340038b5116c21aa459081db020e2d6413086e8820f196c006c00716a22d840ad86a91642001412f800d16b2062c02f806100122d6c5b381950382) (ReplayFast.packedGroup 6 0x26ea0c1c1650846182a0b3c165084e120c1f9847708f2059c61f84231d063ccc35589d5048a19a42c6875705ea367c16684e082cf3434556412b8592187c1608007084e10cc2178b271a22120c16285df07e60e5c095858d0eae367c14c8166825b04b482880c1017e26e20b3cd1103ba0a0a095c0d505ce0a4c4738b89025604b6401879d018a1f32095cb891a222e5c2fd80f301262cfa003c2c505820b2430f80070b1216340c1827904f604ac09684730552218427a842910a904b6095827b058a0b04164861f000e16340c1827902ce180c2398842825709ec16282c10592187c003858d030609e42c4812d025613bc536412d858a0b04164861f000e16340c182790b121522095c4f71b562ce409589d91e3a10b43ed412b825a3214606863f0256402a096c131025a417213dc2c505820b2430f80070b1a060c13c85890bbe09ec57c842909ea2a6213dc2c505820b242ef8617058a0b0416484510c3e177c003856d0b1a060c13c827b08e61894432427b8c32185c239886510a209246c5862b162a049c6ba42798bbe19bc13c89c7114e29bc5058f1d0c7509e677e8f0508a211cc13c827b10c5060e30f82c505820b240c185df0c22169c239802b08de216416d88688b4f11cc313454989de27120c1c0070c3e0b242c4818308ee229c27bc8a509ee20920c1c0070c3e162456a8ad309ee247206dc46f14c5001e06d800718ce0b0416485df074a3bc206dc00701b6060a13cc863107a09e442741838592187c63383a51df5059e239885281b7059c06d8007058a0b2463383a51ded059e06d856f058a0b04164886d1432267c1248feb0fca10b430440db8592036c0b38623136a10a44d3416781b60b0416482a908e620ba06dc00718ce0b0416480db08e611c416d83a510ad036e1f9800708c211ec2f482c1000e0b246339063074a2892003c2c10592042c003847b01b6116c32e81670ade0b1416082c90bbe167c0c1847308ee11e42d385491432296c124842d1fd61f922d3c2c505820b242ef85d51a4a1ae22a4c54920de28943c0863d0b4e13b42998d191479060e0c1883910ba21b42a4c5ab191e3f620c1c4710306219c304878110de169c27685331a3221c20c1c46f030620bc41a8549085a1e3a0c1c47105b641bc42b878110be169c27685331a3221820b3c65d05820b24003845b01b60b142ef8ef102ce22a4237889908521e0444084ff115d059e778845108e611dc4e48ad7085a1e04206818302ce203457a80bf09da2dfc3388b808cbb0b24160861f0bbe1974337c8b308e62bea32ec2c10592042c30f82c5005610b43378f071dfe0b4c641905d0caa309c64281311e06229a003c2c90c3e1974214800700550e5e459847715bd001e1f982c905823444212865d086e0e5c21482c50306042c30f85df0ce6059c14c80d5000e1f3c5be4673a0de182415486050c4626d2337ca3f08e6218a32ec2c1059216741f98d11084a367c25881dd2101196e492846f126d189e41e8627107d0a0e2ce82828c7b28ec535860515e918ee216880a8c5711cc31585730b221a94329863b10ca2e7c43a463b88e61ad477c88528c5721044288605108518a616782a08c4f11cc41782a91061189616982cf10a1187e21882c90c3e10ac441461f886a187a311c47708de20e2310c83508e626d230fc42b0afe0fcc16482c10b3a35740ee811d0aca00542558cf900ea367230cc473107d185e23988748c23184444c847315ad184623b846f1151183e23b88c48c1711dc4c84609a0d211dc237886c8c0f0b4c3f546059d523f62270c59d09c20a1a2f6c8a308ee2b422efc3f30b3a16642448cd70bda177a301c57705ae1acc2c8847b0d4a34e43298ff88bfb17f442c80c30f2117f606280bf0fb109e6167824b04f2397a141c4e1050517ee5c48bb101e22e5a2f9c2c90b3a2c3481145ed8a2a117a2f4c2d30d65177e1f98e3703ba3ab22e9c5d31b3d17564ca899f0b5627222e9c4111a2234e22dbc9e3210516c62448cd71c6e1614688853b1b3d15f616b8c36870712c41c1454982d6108a0dfc251037d150e2b590788a730e84836450d858240da271c2c71e61137e1638e7083bf0e340ef43c5878a43220c4c48d03111376258903c8327064c80d44d1804a015210ec139043913362938d00896b0b0c74544a7849e12d21dcc5cf1b5901be0378df0865b0c8c1968404860b010461e406783f2019a071c18f014e010401081f3055e038c669403f807e0c941dc835e83bf00a40ef805485f70bec18244818ab632da226cde317c10eee29683df06960eea211cdd7191a30fa131c64d04c510862be8dd10d3a2d3220fc637040d107605d8f8287ef12a46b043cd8a6234ca1e4c10b164d0ede5dd8ba101ea2d221cfc52d07420d141df4389874a165c29185210abe16bc22f43838a763464292852b17ed0dfe29e851c86db100c7df4369975e2e4c07a8b3a86ab11cc415432188e2259218ec48d12d50c5e29384ca861f12241f98d5085ff129c2a48d890a3d0bc6025855f1ab90aa61698c3f0d661aac24782a885b70b4c13d86b2855319a46eb427998521adc35d8c430ca619a413c8c8484f711ec2478d390216417213ccdd7024e2572139c45b077909c651a846f148109b6519846f147d09ae1e083a884d30f1468a4267817e030c43440398072))) (q (ReplayFast.packedGroup 6 0x21fc440c473110121f616b8bef18ea30dc23d887d054122062138a9690fb042c1d6474188a61d0243cc56b17f121de2c18df890eb0fac259487388d621da2e9c4890ba521962c1886490e3048c0a4486f874a35f2436cfc106bd20be0b1842b105d20fe1d2883e90d31c34765867290cf119c5494835859220d2431d07310c5219629d85c28d4334ec0bd86a08eaf12143ab4863896e3dc2430c4851aa1174e2c285d290bb11dc23a887690b30b94682483982ca02fc6f0482f905e0c3c41c843114fd215e17981e3045e366241cc82f061e20e242acbe90c5221460f1810b05e120e6428883910a213e422b48538206052a428ca8710a211bc54a4851905e171c24286b10009106620c8d6e906312c47f3482f905e20c42188f7d1509210e163900e908311a4483483188d22a3c2758830907f14a416d482f905e2a1c41cca8b0a02241241ac53100fa085a417c82f08d22a4c2768831952214ec2378c6f15190a7e2a5829e905f11a4547482b896214ec292480d88f211b453e462b858218aa402c1ef1e16015a3ffc35300711f961ac8daf0809127e1f6856b058604646be849f0a260ae203fc07f1b2600f418b449f858604647d78dbb074e127c1158f3e8fc71f8c1598d5c8fc714a41d2804b0a4212c467a47db9aa239642af879e8f9f0b0c08c82b8855b12ac66682ad00711e7e1d2804b1a16118a156c04b06ae07c415684d68f332a2c7cf8a9c8f2f0e6480680208f2712142af855908be14543b54791997615923c7c53b1ff91dae2428c18810f078c04347579e6a156c732845e8d93161469c8fcb1b3d1ac629d8da68d5b0e942948d5108c62fec1fd811c8d5314ac2d046a7896214ec28f85971b4d048615981208c3b173c163861c8d3f030c6c5469d852a0c4234dc52b0a3d1a662e485a08d1f15ac65f468d8a4e168233dc10b0c5119e61618df68cef11441d446758906367a339c2c900fa14c410c46718b8e3dca337c49b1bb119760f3855f1aa119262b183990c7b07c415d463b80863db2315c52b03de354c15c85570ac209342d08ca51a6d189e2b0855d0ac636f427346259ade148a30fc53b1c9118661a59070899312b43278347099112be257818d0989185e78088c882c7058c7148e2b09fa243a305c36106ba17c62968b4c85db0b9474982ec88af11d454040e78152116c073418b88ae3d02073c0e70316048a1e1c3c3075e0f742f8806a8c0b0fc420244d996f23f8a26bc56507330fec1cc41bb82ee06ea1ccc3f9004100de6b68399031a00dc26b9016806f136434e80370c0a35b226ccd6d0732063426c901682ab14c40aa4605831a38b40d84603917608ec47f45fd815a38ca06cce3301b213222fdc4711de90e461c883648bd314ac25c81ed0a3d0af616081ef1989062e0c582bc8173046c1fd80b88bbf017465641dd856207722eac8b708de22d22d5ced311a2068c0d2894a8b4f11e423a88788adb3afc23b8475111501462589080804f009c07b80508a93017c10d8c7289ef07bc80044f58b0e121471a4397874a000a060c10b04f5001e164800701820a0c78a80c1000e0b241cb44e1859e1924818439788562242141c505000e0b241cb828308e610a4233887a8847228c2368ae0872f030400382c9112210a443e846d15190b9e1a584cc85b714ec68c429382d22e3206ec4a901b90a0e00380c10592224213dcffb05e909e64fc826788ee21320c1c5411921059e23488a082c713e4715415f9fb63daa060c433018104ae60d80d88183001c16482c10862109c060812b02c6056c0b3815f0f3211a43cb4167914211a444b415f9e1a15bc2c886a51886321430285e908a6057a0b1c12b018210c4213800705920b040b181670f9211a43e3416782ca059c0c184691325060e0b2846d084627020b3c9b9084626420b1c16302ca02fc6068f0c82c7058c09680c50bfa181408687fe82c711dc4018bb90fb104ae0608427085e10c4003812b02c611dc0b382cd1a0a11b4567416782ce200c28287ee82cf059405f816708da2b320b3c2f50cc2198c62186a71a89058e23b89a50a0a26e2095c427000e0b24095815b906e11a441a412b88620b242178427000e0b0409588970a0a21e2095c48d08d222843cc885b0332056c6c540c1884e10c400382c905820b1409580c1084e16640b1847714b21f8c5318a17017e161424385bf0492043464282cd18ed058e213816282570b1416482c10255058e4ce8469133504ae0b380c190d611a4434400785920b04162861f0bbe001c21380c10256058c43a887310a620c43c9824904ce3cca0b1c4270bbe058c0b3c4770fc6266c50b8a61017e2ee20b1c47714c504ae21980068183001c21982c1084e2c9c085848d0592177c228812b02ce058c06082790f9e18142fe40c1818202fc0c189ba82c709ec0b185fd0186181444c41678256001c219842f05820b245938d11021612342ef845102ce09ec1418163907e20bc36586c9187e0b4c2f484230d562fc41ea81630cd202241108c9085070b0416485df000e2c9c085843302563444213842f02ce120c2ce8283113211d4686888c850730fc79986050d4a153c122824710b2215434283ff10820cec2c68da31cc2217a13dc79f0f1e18143c84167884e2c9c085816704f211dc40286050fb109e623b87c682cf109c0b3818308ee) (q (ReplayFast.packedGroup 6 0x25364a6846f129d212e425846d1401275e64089d694b70b5c6b246059c1e0d4c82f81ab0c09294e4db846f13850a16142846f08ea294a142c28514b526564ca8f7f1f0d25161678c8a9287250c2378944944711c45114a7f83c640e253dc1a51d8d29c646e846f11b123e647c846f11e9235e04c8672910f022c6d08f7a910b156c71a484591ae21142358848900b04c47094401910e22120eec55d03b902b620080ac895b0b044024281895a0a021f7c3ef1f3129ae0238c4a8223056408840e18ae60382130c22f04c1298e2958c9e94bb149c7e745ff8a5617fa51ec7d3017e2132516cab11e2107762b181dd20250d8e657804306c5289e2b28caf08023fb2501cadb08de2bd24fbc46708e62272423c84708ee11a4424484793ea11b442349ef93f211bc50349ed987225ea4f5c9f108e2281a4f3c23b1921278e5168467145d26ee7a88ee4932b3dfc568479b901211cc3cd4907920e24c2488c995123a11c448848b582323d8a452c8b5047623d244ac89508de11dc452489595a611cc44a488788ce221a4daca07135f11cc42649ad99023b1c4ed46278aae189a4cfcedf154e11ac564449b893627e2473ca3108ea289a444ca6b08de297240fc889103d20ce473899f156d207e4da88928c83207c32088328173095405c4991935a26ba489c91313de11d44fb491388e211bc4f540db81b629c240fc99108e611e44f745a78b4e27dc23988468bf717ec4898473103d222623b8475111126464228471109525de2c48d8e8bdb41942f646218c422ccc48e432786a60c9a4aec03709de279a499c58f02c5242629880c683bb12140ee8e34920712a420d48758ad621d21becbe306f923f66f98df51689235e23c846d13d923267fb86b690e728ec2388a2690b315bc2d448418c82235a344c5690a5a32fa311c10b00c64082243c4870771188623b846f1049169e23b8ed089973d5442c44c78ae6091c6c344a7985a1c840788ea4893711a450143518592360218ec31d12ed0a061a29070842314bc2b4834b197e08440aa40b381660a0201ec03d0082052a072c6230c4100de072842901ca10bc01b835088b3141c47e403781ca232401b42838912367a0afc52d0995039607280370b0e21cc2b484a91f8a0a0c1f584a708b20d1c0af445989523d7c26190410d11106e1a99070850714142838905050611bc48442838a0a141c482803710e6171c17084871d72131c24385c70ad214b465f83e3050634ec16543278a5a1e0481a80cb147909de2e78bf881d326ec55c847515a500de01b84270a0e03a4072842f006d03a601b842f12ba21cc25480370ad2163c4c882770532173c074859f0a5a14bc2d3864f1a4205f46a48f770122326401e84a50ea6116447940e9806e26442c782770532173c4ae88730952130c02280e91db6360c0d640e992ba21cc25484c3008a162c2b483451f9a210407484d684ef21cc254827720e2240a13bc991126625740e888730952162c01b856908360c9c19283231d4232bc6e8827710822c8c24d845e90831414420890481d312a42c5856901d1106e0228fcd11e6106c0e184d88837106c2404991886600da056c0ad1f7d257671d88728b4f14142d349338a0a1eaa490c921122211e4410492188ee11d440f49038a0a2414263c47512050ed600f84c6806f00dc0728429076923f627788fc921b12fc26c44c7803a0064327852f13c50ed601b83518a0e13bc084c93308de2482072c505121900de43980e5021212a42c583731ba2070c01b8a37068100de01b84c68213042443983510ad212a481f81ab0a5e3f7c1f588f286a321cc2548109207e06ac29784c31fb615a47e28021068a0d42084c8730952162c2b483b51a42193c08483eb0d12011447946898ad22572084c1090b1e113a17cc2f919cd0ed643984a91ebe0ed41a38543049e057a1dac87309520ed42624109885a042443983b58a5a0d462828a7e82bf12a41ac8990821321cc5a684a90986042432780451c3504264398b4d1a4221cc2b484a909862d3402283451f9a162c01080e9895e42046e840e590e612a42c783510a5e025c0728a3702bd0396254903f035614bc2618fdb0ad20f9c1a9834501363f34010844f0b1603942e883cd05d203a2072c0e50512395c084435190e6149c1da84a90b162d34261907706a21a246e843b587ce14b42549071076a3f3a520c477105128f67ef85690986157c2ac895c946f15a42558fc493c70d046a184c293933f346b541b58ac206d2265c4cb068a35320dacf75098903a6074858b1aaa06d414349c588ce11bc56549bb88de11c455449b588f22a9a4d2c3eb0849267e23a8ad093370b1c0a5499588de11d448949938ad60fb42b249918ad60fc44794037806e0e6a10bc007042d25ae234846f146d259623a89188837157c20d8fdc92bb0c14202487389f221ca4a5c24d05ba3a1c76048738b1e058c2178872820b0b74082492f88ee11a444e48ff99021d84648487391fe21ca485ceab01960082483c46f0886247a47fc5070b1e058c2378429123d239e238846f154d23462a082f291930dcc82248738a0e24c242ec2c11e7112ce1fa84b2901b2034439887a8b4f21742d38a7a916f01dc1af464984561922051c0f1014522ce0cf8c309153190c7a6466f8cde392a44fc3a70a3922661648d08911b) (ReplayFast.packedGroup 6 0x312e25581e6989321bc11d831c836706cc8088eea987b0d141ab8fcc94db2b7406288b094bf24d4239882692db24d42378922923b24742338f96905b297c2378a6c86ab0d544b6847710591eee2998396834712ec30b846f187a068c3dd4c3d8baa06944a147bb834e23123d1c7a30f7509d620582748f771e840d287ba8c47191431f863718ea081c3118c82987304346414c2981a218ec2024c2588d22bb21a6c34d00f236721b0c339058e14a41d280791b3a0ef404d8360950f2bdc2388ac293032b5c6ae811719750e8e1d18d0e85c709341718d2e88032a1c20047a3834e1e8a1aac46f06a925d64c0846f12e921be7a3886e82ab07b42a8407b80f60d340aa4c239976079a1b0c361089a3e1220ecc430ca6107260fc0791cd516fe03e82c90e1a16fc0a34c1b83da20d25ffc52900e60ef25fcc3f50671246e1d18020913f01f4164852911ae20d4339870d028e07b404e80a9077a36d41e04389874a14a4823800f1a82174448d83890b5e045c0f6889e8f2f1e5c5fc4a59874a344c2e8486f9d3a29622dac56b0a520fb443783a51d5635746a881171976079c2da86248f2f14a416187971d86357a3cbc119123515467dc879682e714a45b1817902e5032608a80c9028905ce29482c70b923b746668313063230845fd85511846306c064817295af14a456b4bf581a23e121f8c3f10f2109ce29882c70b922fd46108bff00fa1c3481080a9183609cc18a4c1b8246079c2dc8d5097eb172416f905890a701cc42945bf81523efa2a8c2df00e60b1c5fa814a84e715442df809d04e6048a60cca2f0609305e12082bc9647387469581f1004103360668f8493370e9429480731336367459183bc97f30e9472c811919692fd681080a91f7e36740914be382fa01f4810853108b62caa517c01f1ce51076642841d1905192608c86491a9d12d651784b497bb06bc5be4bdba092377426e407580ea07025dec1311b292b4674a8ad11cbd28be0f88f44909714ec51747db85be14322afc4b10a7641241b98ddd1d2112b61d28057095a157c3ed478783de1e1a424c84b08e62122500ca0108e63c3a424c46710912b2e0f78aca977710140208cc901a5207e28389288bf717ec71d881f1de52ee60f18fa8976314cc8264b3f896223ca2fdc5010bf5228e0f18fc28bf717ec4904809938620244518d7f140d127e24f8e4a87b3159c1ec4ab987da2ae255bc56b19991f8e25b8ab6855b15a415642838b0a0a0a3edc7e30fb51a9e2c7803720522cfc2c1853b09623774353851f0b3636f240fc81f084e248240fc5011c76109c40f450d83de14347294ba18ad63cf25cfc53b18dd19c629d8670972f11dc49242898752015a082c28902092e062b58fb089bf14ac26f4b7d806e38ec5c08b7c971313e4283893c970313e42c7816316fe20cc2c7842f02c52dfe1b98627155125964b28924814b0f540524b7d9c7624e25bdc22b1e752de6839833096db0fb44794b6b85863c8a564c099178128de18b8a3713911006564840096d3070c14349c986b20d1c4e44b67802a03444384b659cae0362212c4b30042158c1ba842496c7172443c4b6183e2240234cc2c70ad2149c34c491d923a11a44934b5f84960a924b3c08720710c86190847508de259a5aec4891eb12d6e29d858305b61dac6e14b59812a086220fc41f0c8917ee21385fa96af14bc10c4b55874a079c02581ed00420e642328d51016a305a5a9c4270ba1180e2c48e7e87370df41cd882e83d707b40f54495892a180a415cd4309ad1a9e353818b10552d4629d90009683209c48b80651175125611e8494967f137449c4b3984023e447a44b33868a40d2190c32112d927de49184fd15b1125611c896086e30dc424a491b874a3574231855f0b5e079a410c82108da11dc48d442393ee108a56ac23d19290cf656a833d15752cae1f183bc964b0fcc7564b2387c21132590c8ad08e62bca3ccc8fd105d0cde19b8798960f39b457f4ae38abe12dc1af840495a7356c291430396f62c92014c0290605076665d81d90041227e65d889f0041120e2c68483164e34442178d9e910b078c17848618852174a3cfc4850f2621843cf8884945f160c2724a1988de28ea50bca1908de285a4e2c475145d04464e28ae308d22b4a052c0a502212bee65d899295f31e74239880a95af0e941bf4ad188f614cc32e44e5896234ac5fb84e495970bac15a4abd8a5201cc61283bd074a2af244bcfcb08220eb21fac11907f20e9c23243d987ea399a19cc4b703b3076455b42638aee16a413186b8866f0ce419b8ad882cf059c566846d112d07ce0f98d02866f0cdc19d8abe86730ce419d8aaa87af0f5c1ec4a9b8a0a2a6a564c46d08e62aba55cc01d074e41aa55bc3a31a0512562588d5887b70f6c24a4ab3874633da07dc0fb08492ac61ba8626955b12c425944e7a102139a259ce7d09660082554c4b10a852a9e00e836087b32a041ec8a96953713ec4074a99808a0d7a548c53d0a3d2a3e65d851e889b010c1b04387951e0e341c38b4086f711341bd8def1689031e29680c682cf11dc0b3437b97b60dec5a04a8f968a0e2c5ee49c99a862722543c47108d611e444d49b382f608aa0adc15b08ee11b44d94821904611a44104a8585c613d2497c5870ed5224e4978ac908da224a500c82508da249a4a7c19f0409))))) (q (q (q (ReplayFast.packedGroup 6 0x46e4588473043a2bda080c11b1162047c080411b820a2c0408d810d15b9047e08281be821b039c2958105160203f4164868f15ee2a1c1c4811e81cf041458089d101fa29dc4c2810d15fa3eb46408645188618dc2ed866104762f9470982071d1e0bcc0f181610266018c50982cd1162046c56e80e70a66151c002849308762bda073c5871b82170c2cb8599178214840738146821b26140828b0113a203f453b823b021a2b0c543847508d62b74576848507da11840859075020a2c0407e8a77059a0b3c27a8a12821b03f453b898504760414580829b0a5a043416682cf1426046c56e81c711620b2c239868f15ed071e0828b0101fa29dc11d810d059a0b3c509811b064e2b7208dc46f08d22bdc27a8aec821b274407e8a7705e619846218653190a320467880bb033e078c7078add0956012c612410593a203f453b82d3050e08bc08d8c811b92316c62181e3021619840e38af7020a2b0c0868d9903ed046e14380fd14ee043408d81f78476261208dc0fd14ee0b4c0fb8cf10ca619840e38af7050e067c117867302362b0a0fbc19f050e078c0fb8985021a20d416e428781fa29dc16982f311fe19846218653190a33c464180bb0216078c0cf810d05ba20d47d68afd1c1e0bc414342dd95862a1c08dc4750235071e07e8a7705a630d40e38812820b11ac082410d81fa29dc16989d1116220e440982dd190a303431f816918ea043457b42dd885a29b20dfcd0516010436641810b021a04165938aec81fb03f4814852f0ad20b1408280fd205206fc56e826b150e2bdc1cf811e837f03f4814852f0ad20b1460381be850f309456e426f84723b540d0841e81fb03f4458810101fa22c410ec42708ee2b7206bcaed084e035a07ec21d04de03f40398f5684df2b0c6308427043909ae2b48c50843b2a1c57b846708de2bb456e83ed1d5616d44c041db8492068479582390c45071e0e3844308de2b720e3c93f0a122a7a0dfc46f15ed047e2338aec8237109c56e41059162301c080c47315ed03f60be85cf058e14a46968c2113a22bf407e807d04e61e1c8108a49021624fc0d28e6f03c62a4207ec42f058e173c6968afd1f5a03f419c8ab715ba333454f844d067606bc58e40fd858e173c55b8add093a309206bc46915b902b65f38a9080df245c4d881a112d101b6080836c804733ec1b58bdf09a62f2a00ec01d19d6008c2b49028806b01bc46740238ea607c4126801d038e391c16e858d050e06fc07e801d19d612ac814401d849a0b747ae905705ba0afc675801d004600d42cd856b0b2a15a40d78b7d00da0c5427181da80db023c04e83bc806b415c2588023003a04143a981f1057e00d40d78b7d0a523334116858b035e2df41268565057e150c25980ad129605e403640ad835e2df4186889100db3e1403c80ad077d00d682b8a5c804733ac082801d0962162c1268ec10046165c2ca85cf0aca00d4056806d027a0efc78d406d9ad6035201ac0230b9e33ac0828f15049a12c42ca875303e20afc0bc814b00da1362011c01d0962162c3a9905719d629740b180231b521444821402399d6415c00e8a5d0dea046c0b18379035e0afc16e8ec1020a12c4177856b1636047c05480d5006a087406b8373024a2c1458c802304de31fc58b411f8ad62c2409684e302f2413a08dcf1718d901be636902b1e2e252200ec7531c86144c08284b10b16093476082dd057e33ac00e85950b9e15941988f4117da12d4037817917ea113a00ecec105ba0afc2d0856b0ad209ac08f811b003a122c1d4842f03020f8c5538315011e0f02135c2bf022a138c0bc808f013a052c7508fbf04d5046e2b5811f003a0ea41dc8890820b390c258858b0ea6093482b8ec105ba33ac82d899302362c0c1d285191c3211746bb8565035e16542fd8105025a035458485a50b5631b2581c3f30b160934258899320b6415c16e82bf19d635dc2b2859b0b2a06bc08280d503b60c54047809d077a17ec0968b09161e2c440008c6d075e3e9a0edc0d50b36026404d808d01260ef42fd812d16122c2c581800103b62d02082c17f02090dce1b98fdc98db24ec815898295632ac42594c2f858e15a465e4acb985e3212559c4ab162615a416084ad03de34dc5598f3b0a7a354c3c38acb17da2cfa286c2150a190b8e1718b8e98d3067c71d4bff834a15324afc23d1dc122e645c895e96d3158c2ad8b6892bf23ec11c895e93d32a8452782d3144125be0d581a9004108fe7ea80ec83fb07f42fc8165047d23964b78ed7136d228e2b58eab167d213e04d803c869334344278a0b08de0d244fe484f9146213c0398d9c914711cc47289e91415153611e88fe85ff153445182fe893b0b0c29483a51abe39642aa849d17fd319e6ad8cf6921712ac744852d06fd0e7e03e839f07da181482f890a971f0b042b484ad095613dc0f78b130fc63d1479d8d5315962fb47d94a0f8b9e34b24f4cd0d140923962338a0b08d2109c4fe434986920d4c4f484fb141d235646a88e4967308dc59c4b838132052a553c015154d2cc63c684770f5d03ce5c18b3101e62e3a1e8cbcd07a22f4a45cc23d047622e2040c28101023f6c01081ab02bd318e1ab831698c311d456e445788ae2a2a62fc56718bd02ce05985648b7f16fc6f44c5f8b8a2ff262bc3a514b9232646485a898a3149c13b4c4f8a66) (q (ReplayFast.packedGroup 6 0x159c2e2900710950a1641f80e8828333346ce80630282221472840e9810224440748f611322068415c8037122503a6040891101d206844c840e9932202040728285122208dc552802b0572244c18a82cb11fe328c52882cd185614ec07443158586093408c867905760b340f18b38857302040728285122208dc552802b1daa3a3c629864505960b3431b82c302323e2415c426d8af20b5429a8f2c81cb03941a0826c834702040fa81a30c2e11bc47240e58056039404081f5064230bc5fc8314864309b4198803706410cc601580e5010207d43cb8104864309b427c89ef14060cc401580e5010207d43cb8320866300ac0728797037e0762190c533022e0c846114287931611bc4c4426d81ca00ac1638287068a0cc40158f610f2e09b21a2c02b01ca0a1c04081f505360d147b083a5022e319c0af434580560b1c198c52707d10a1e1438f8d0056210c419428780560b1c14383e906610c861a68360862b05e44cd42878a520a1a0abc8ed08de23aa080c9d508de2762072c91d01ca141c7a140e586a22a92040c34502ae3d0c072802b06420404040831482af00ac0728321020201f404082c7022e36740ab836b06aa0d721b5c07d1b3a02042a9835d8096137c0f68e7886ab15842ac84b90a2e428441a415780fa367408b83a503ce17a42b085530ab203fc850815684e705e413941d9943228c2080c345020107560ea81d886a3210c015434580560c8442180e48643039419082231ec20d062838910843b05240f18ea283ef046431540e581ca07dc015821d1ec202dc7c6821d066313f44b642a5990a18fc63a8249059220d433981e3045e0a9473a810b02c23422194c2cf01810c761cc8fc900410876015821d050a02dc27c8888843b00ac10e8aa5016e0c5627c8994843b00dc015821d12260c544198e3b042a26440cf82cb1d8e3a3c48882cf0c7e075c4544315843a1404488421d806e00ac05b821d09f200ac3cb89ef14063be45688a3b0d6e194c42a421d80561e5c05b8037107e290c4e584f901820b3c4f741f781ca0406015831d06421e5c08089ed020b14b471d83a509562b4a080c1010a021752080c97308de25fa072c21d005607dc190879701ca256c2ea823d0202253416784e1191604143308c43128629ec76389ed033e17c2080c21d12b607dc4a185d500560c843cb80e50202067c0d189ed0a5a2d3408283150c0e25d218ac30f064104062c0823d00560c843cb80e5190215343228c4312ea176c33085c5171a322c16685bd0a66151c24984fd09e625ec0808104822f045c1fd8d5c843b00ac0fb821d113e02dc7208a2f062a008429882c9007a026c60f43158056087444f81d5831e0752178c9df08de278216ec9ff08de283210ec02b0592159c10e85c50d5108764888287106614bc10e8d9b01d313cc074421d85ba244c14388331fb600ac1a88a5112220c5410e834105e20ca41ec421d843a00aa18aca5105ba244c488802b062a08767dc847b04390c5616e828710663f6c015835106820c54178c2f106b90c562ae85630ace0c947d78fc085bb0a1c419802b06a2085416582dd0ac6158412882f1202a26447ed8fbb08ca042c81f819f1cde078c67b42f18a5e0b2403b81ab06290b762b385811fb60d4429782c905ba045c178882b00ee0c5618b821900862b22178c1a9035620aa16ec5810592159c71d81a9045212ac26b42cb8596271451242cb88de288a143c4fd122108767de828482ab14ac164821919aa01dc0aa41f7863a00ac552891d016e071e27e899482eb25ac4f1410592fa11bc4b8407980f20d5c1df40e592a611bc4aa402b805614cc0ba86111106224429a8397112900ae08280e50bda13e401581750c2222442d388830a5206fc83784ad06aa3b143048e950d7619a40ba8611020a169c0428620837f15dc16b81f681cb04142d381750c2215dc44888830ad214b407281bf005617346d4906f05ae071c0fbc5a90d6e194c81c88510d69071e4418c4f112106fe283862081cb18240728620823f08ec77040e5820a169c07281750c220b54441852d12be1fac08f4175910622440ba85ed09d620fc44a41758c42224444184f3112a14ec625411f833e2d3444a411b807212ac02581ed0e620d5c1cc41059122220c31081050bda15a4255811f068a046a08fc8830072224208dc3571fa9041608285010055041608285ed09fa1882082c6211122220c08084f31129040629685810ace366c2548c3d1ec902de16480b70e1a3424054810081ff027400540b7899a15a405b84ab0202395c0bd80cb069615fc07f4101820212ac589896f18360082080c345074502de14082c900fa05240bd84ab162615a46668215010204042e88b5510e2315405b8eac82030b2403e81490ad212ac08080b7016a399a080c96f11ad0206255807d0592106c81f808102f23522040c175010103f610a8ab281af035c08d40e799762b5a06bc0d715ee039c5248a8708ce1e5c57640d781ae039c7d28a4881cf03f453b810516022744073810114260b3c08d811f15ee0304561846b09962bb208fc0e7023603f453b810114260b3c4e8848d01822a1a086c597059201c482a90868203046c08082cd01ce274407e8a7701822b0c0868c608183030405d8c850c7e310c63a866110ae33c2060c07d05921c340a481610181) (ReplayFast.packedGroup 6 0x1060118bd117a60f1c040805b082a2e4c024815d0081002659d8025008e2f1c02d802317a20f1c04083af07860f7466f81f503f219f40e78bc50bbe00246ad8ba705662f22020c66b011219f422883dd07560ebc020408180462f441c6806b96760254021c545178d01066098bce805b3cec7e682ec804702740488097178e2dcc59d8041004607846bd40238082008c5ea80971676026c5d7809116e62c7c016837901ca01ac5c3808100860e2c5e5404388063014191804309b61354305840901d5020659d83851799019e28c8bc4805b026c5d780e500ce02145e780810059021604e8bc701222dcc04d8baf012e008c5ea804101ca01ac5c38067072a178c2f78b1f06560d9460584091a0e33fc05587ab060a10b45df890508ee17e2040c09b175e039404e8bc701222dcc04b8b3b008201ac5c385e70c3617840238113043e086c5e48bc5010205b40928129174e02a46b34081813a08d45e3406b8bce186c2f185ef025e33cc7084067979a179c30d85e10c0201040118bd5012e2cec023809b175e02745e3806707960f445e7849708222e4c6688c7d174e02847108e190b7204943578bc880cf178433685e50a922f1402ad00500a714645e74041812e2cec023809116e6009402d809b175e02745e38b1f01de0da407b8081170e029c20a84110816105c5e683d117a6054c02980410bc2179433690ab0a9233ec1b38bc9178a2f2c18d8275033a36ca029c0971676026c5d7836901de03dc5c38415014e0db46c84041808e025c04e8055039e0c1418d823318b9008e04b8b3b01222dcc012809b010a008c5e980411b22019c029841106d1019e0208bcd07a6008c5e9809d178e088404b8b3b008e02445b9805b01362ebc2f080670cd605345d34041804600b62068bd28047021404e8bc7044214cc04b8b3b008e02445b9802500b6026c5d783d502a636e42fa866b18e217942f78615004636440358a6b00822e1c097802d046e05b2020c09b175e054c0488b7300b6025c59d83d5013a2f1c11080851796011c6dc85e50a6631c40118d9100d603a458f8041082a2e4c20484131c2e3024050802106562f3c2eb81f50c9d01ae04b809b00d310541b44023967640741b4841500462f32033c5e30bde17840428bcb013a2f1c11080971676011c0488b73004a016c04d8baf020242ac3358bc9029e2e4c057806907622f3c22d8307189a049403382b3178901a6035806903f204946b38bc482030f4c1e78bcd179e36c422d83e307c2122c26e836481d7395c18240e980b62cec023866b0c7217d42f78025178e073c5df81fd14d5021604d8baf010a03960a9814f17a610445c94085810a2f341e9809d178e088404b8b3b008e02445b9802500b6026c5d78db90bca0394535802701de0da40408b8701d60db2072c097167602740f08bc681b738445c34085813a2f1c1108097167602445b9802500b6026c5d78b1f071e0c8c605840d082a10245e98b9306d20f540a98a6b1c2e073c0508c09188d02065d78b3b06d203dc6698b8680f312bc0e2402b81d200ac187807880570404072808110de00ac0ba82cf01b626f2015c0e500f2040412f80e9005602147a184f9132a04440829000822300ac03c80e9010a3d0c29d84ef022104160f88f29095615a41618e1d020a12d401087750b5a395c79b410598c6213c73440858ace1714803407981d214a408080e5010207d401580790f2e21bc76c82d50aee02144ca8c4904da0bcc79681110cc214cc258891d0c662ee428f4085820200ac074808103ea01e43cb8ed90aee039443782d50a5215a42558c4904da3cb408885331b3638748008e8d06ae180a03cc0e90a52040404081f5005602140ab83a5022e04140848a0300f207540af4105820a055e042810101ca02044378ed902ea26541678577123a08dc81780871e59036e651891c810b0394080808101b621bc76c8175059e15dc1258085207218a402f81e5186626f40d385d91f023194618848f07aa114c0248088810b039443781010102194c3308085123904261d2852905ae06fc299865d0a4211ec0f18c37191e40e206dc0db020b040407480e50102285c0ab8271010a376c56840db820203a40728081020a036c11d82cf18762152082c10101d206fc29985350cba0e5c0d1847b1f7a0422080c105050e041401580e9010226ec3cb8101049207645388ca303423cac169864505ba0e9431b883f1e9e071c0f184eb19ee27ba0ecc10501ca0bc20e3c10513f611bc50441a381ca20b2082c285020a3b640d180371e85068e48e808103ea039412181a302ea071c48e8081137a068401580e905860394437823703ea12ac17381d9051a0a042668a5d1c761b740228d211a922c8c25a81610a660b3418a85d883b3247404089bd03420394437823703ea2f0c69084ab1dd216042b3824d09e61334088840b02a23b3a0d1c0e510de02041698ca31379041601580e9010207d43cb81a302ae041427e81d8834700ac074808103ea1e5c07281a30cb623e4169823b05e6198432f865317de3ed4084858b05a61394258853300963cb40f1829e83470b2c040823701d207d462b81a309fa280c47f8a52862b152c79642cb8102039407481f518ae13f444442b983423a7a142c0e9061e0a1408884f312390a1601b80e9010207d401582851e86))) (q (ReplayFast.packedGroup 6 0xac2e58b310f5e11d43d6856708d21ec45fe804d0f4201a43da90070f4e092412c86450c7e1a4431b8bef18ea14a442181410f520cd416982ff097907160e381c50f5d071e0dc87b50f6e10a427f813e837f1ebc0df802a838b0ff423a846900561eb468687b0837306e421387af038a11d43d641bf811a06fa0e2c1b90f5e34340dfc4690f6106e6015842b0f6638ec0cf81b908e21eb20dcc7b7005601a40df86a5188606e20dfc5910ae600dc3d241b99c9a0d4c2148b4e8227172408940c9858603220d1c3b5145d067624e8796830b1624212417587c62af20b6c52b03d5057e2558ae282b315ac5b64157895215a42978fdb01a6180c259824d15610536216802a827f04fc0748132827f10c4099c90f0266067c71d8932826704cc4614135849a02141124133921e00dc420412f8f1e325c5a8412b98d23b82094c7bd0fc20ae43d54121949e08ec4b1411d82422a54499811c82431234015893308562a7208ec4311539044e16282df0a19031e22280c6822302dc171406780ce03a44e341058a66013a009c42120f6004a033c10509f2270a018c53b0b0600c40334105805603d44d341038a722d52080c101034e08ec1038103026a0972081cc430cc204cc7094101834e18d431b8c270cca201412e40d98ad2363206ac08514c502760158429005610ac51f8a1f0a1623b2046c4850b8e1ac421980d5011a3fa42c383e50f2613d424285c71d7202742e986750d42167413a40d5890a10bc364409d890a40cc088809d0202035422580d8820304741d640d982221e7c2429033087e11240958e33062e001204ec111011a3fa43cf809102061e4c0ee809d07ca0af406c85550ab60fb451380d5089617f408240d98f2604440ee80d90ace15ec2b240d98226121422f850f022202347f48091013a0af41f28a8502061e4c8198101087e03640244113890a040c3c985c70b7624bc3b585c10ab6404c3ba90010d360122088c585011a3fa4242876b07e6117c809813f07ca143c65f8e990ad20012082c3170091023624285c7011a3ae40bd8482811b3414082809902060234172843102060af402441058ad205ec0ee84ab1649040e0c084850b8e1ac408187571fd20f942e94103858e171c24286a11fd2027430e810307ca35e4080c485173e1b2207bc0bf114d03d61a784cc818f031c2f9860481d710ac01240e3851e072c0dc800880d301a407187cc80d310ac03440e381c601a63e3806908ea1f12034c069005503a6215802a81cb36741f6878900763572071c50508521f0a034c7c71a1a01a206dcb2f01e22ca2069ccef098902be3278c971c7902ae2c6827e815315a475a404d8f460132050c5a10aae0ad204bc5271b51019e2e485690a761ac42c18066810b12ac02b81a9035630441d380208107173c43c408187c63112035c52716b6133201dc03b015204f4069406988d21f22033c52716a2106441840559a1a00aa029c2c900fa087441a405196862d22027c2d51e5901363df87cb03421ed2024c0472052058c37a8037052200dc0d782430a0e13e446f88b9178601243da84c716fe2392024c4f90a0e241c0d78bc3085a239423484751252343448a4047892a06bc01a824302c62f0c14c8449048606bc24a803517860a640b18443005501160e585831b7901065c88b3701ea2eb2018c5c91c8900be214802a8053001c5ab402788820096218802a804710a421581628013002404a802e8013009c5e68009004a2cec0118bd1082209a45c94027881a00260118bd117a600242488025975e0264017401380a20e42004c02317a22f4c1e38081004e2f340188b73008e2ebc049809916762f1c0128013179e0ebc00483c30462337a009c093167602645e3804100462f441e3808100260f7433f85ef0d2e07e4033401381322f1c0498b3b00b601340118bd1078e020458f83ab0766146428a8bcb178a0c946e1821b002618b4635862f0bca17d46db901d005205645c980ef008a2e9c057823e802707e410d804d03d21dec0c28013177e40246e3854902b205745d380af1725011e02d804d00462f441e38153009231cc023806a809301040118bd1078e02040248b3b012a2f1c10d8bc5009e1a046388054809f02040118bd107ba0ebc029404982a6008c5e883c70102011c340868b07ba0eac1d783b3179e2f2c23f8dc2808f013c0b0808100462f4463885e5203a03bc1b480f7170e029c1e2836d1795010e2288dc280832f54011853f17a100a659d81cf00522efa018c08f005f2f1c011854517a1009e5e98041004e2f3c0178b73011e00c2017cbd30082009c5e7802f16760254018c031178d00be0138bcf00622f1c04c802e8063088410d806717a900be0138bcf0106008c5e883c7010200bc2f085eb0d0e1a0c868402f809e0204017402780462f441e3808100861a0433f85e50bee17bc0138bc7011e026404a8b73167600be034901c804f02040118bd1163e087c110821b17922f545e2802716e60ebc0178bbf031e00c45e58045008e2cec049804901b62eba018c31f0062114422a812502422e9a024c323072600841bb8c0b09aa395a023c1e109a1009e5e2822f0102008c5e88b1f0116023459d8baf19fe409c0ef802701de0da45df8b87041a038a021c08100462f441ee83af008501060118bd10082010e5b9808f0085) (q (ReplayFast.packedGroup 6 0x16c02f81a104de1ccc82d8e6f0e8903b6239877c816b016c02f8e510f0611e41a98762816311c43b140ad81d21df203bcbe91fea251434a40598592055401e8550807f157c2958048805b10a449940298b1e012200fc4bb0091006623986ca802f11c43fe4011802e00440038019029201f40b8801f1fae12a42a184a90a5e38ec1068627081a34e4086401f8022001c00c8429002e16240a4807d085a0fac2028427002a05c40f09019007e0cb4076848b1349005e0038427085600542b586a90ba210a400c84270022001c0a4807d07ce05142b586a9061a14ac18583eb080a30a40af8c03002e00540b880ad00b100660088403000e10a41f58c29019610ac2958cbb0986058a008c42b085a05c421382950022032c0688cbb0ad614ac09e842d02e23f2c00a83eb0032148c10b8a8f1c4214f42c48c090309006600a856b000e1aa42e88011027210a40b88d230622082471d816280230fac202801106460d1c1f780190852109c21681711f9600542b5801f0b12269443681190915007e214801107d610141a3842b0009005e049808b02950046214801f07d610142158427085a05c400a80070ad6005c016801106be0f9c01481a912de12fc05a8887052a150c84081c900b323f467f813e805314bc0038029042604ec691869c80770c0c0794011802201da016c42b0852001c2b581630a5e0c2c0a5820f1c75005e00f856b0a621c3418583eb1d5601f405b8531000e32743394011803e001c1f5856b022a005c2988eab00fa1c34008830b03d1005e10a8016803f10ac2138015000e15ac2e886a8802f0fac202842906be078403b8eed038100562148171000e15ac29581fd10c600542168017003e3f2c0168b8300ee01f4105815f20920a0c086402d803e0054216852b0ad605c40fe88630b0a0fac06880cb0076008418281ed042d007e00380150ad605c40fe88630b0a0fac6148e371e6e032c01083051836079200bc007002a15ac0b881fd10c60fac00b802d185238dc00f802101963cda016c52b002a10b42b5817103fa218c00383eb00b200b4202405981a2032c01d81e9004100b600b8007002a15ac0b881fd10c61614214807702be21b45d080b504ae25bc0f68cd4802f00542b5858507d619cc05b8eab19d1005600b8aa9002a05c42b581fd10c614ec8228585081a00b44324017885a07f44308007002a05c42b5820710c607e4295858508520a5c0ef8ba12046005c01080b100b22d2c60185a11c0216bc28e8c0107520d4c3cc40178ad6161400383eb1696302425c816c802b07f40fc842902e20fac2b58017002a095c7568aa903bd081e2b58ff283fb14ac00381fd0b922d8c3ed41fd83de1e3c0fc84270b0a10a40b8800707d615ac0fe8ab714b201d43f18c091dda3d141bb842d120216cc10389a483fb07f421481f90f1e085400241fd8f1e07e4214817114c610b40fe8219044a001210cc56b0b0a0fac604856104aa305402b90090809081e7428d5304aa03b20fec42d112e0a0a0fcc0070b8a15ac35441e99936086200fc01f03cb14ac25c81ed0219078645b840482e30784127825103ca07e40b881e90042109c1d3842b006e3c6a0f4c1e5080610b40fc81e1049e0944295856100420ccc1ba836f084e14740f281710b1a001c1f5856b08560f9c29e8c0f040e20bc0fe81e905320e1a103c561202907f6128856b183105c648d8021085a05c41a18d0e83f307940f0852b0ac236bc01141e583c215840f28b0d004507ae2148162821b0ea429140778a56001c823807716ce3bbc08641e58a5607940f5810d208d07ae0f0824f04a200841268ab907de109c20041e981162d620f2c3eb080a07841278251139206c20f0cd6b155210a421581df895600120eeca9b002507662b48c3d12190756135802a839f11c44f8403f87da1e2401f8464838f16742cf82c904ee01220dfcb9509a62e8a063c04d018e04a6218809c82270b2435440c7809a1234074404d809a1f5c238809d084e11d43ec404d818e1f743ef84ab0c32004c285804c818f031c3ef4111984e03f66348ec681c703f40898110818f14040264013809a004c28387f68027031c0098ceb0fa1004e12f80690ace013407187bd09e6068476a82390fea191431b820103c613f408e8527169a366c0098cf681c7088c063c7e100d2031c12380e30ff20b54026823d210a1ef429582d50aee09b402782f30fea14cc33084b11ffa147c3298a7f0fa9038e063882f0c3e1fd412f80e30099031e063882f0c3e073c02640c7837e166406387d10b0201a409487d5058601343ca84fd08f204743f682ad08da1fc20dfc0c70fa2160403481bf02521f54126804d09fa04740e381cf89e61fd20e3c5270956159c5a680d314ba325c76687f11d32119c3f9412982521fe20dfc567105e171434640c78fa206fc41785c51b020b243ca85c5105e12ac2c0847308ee1fcc3f7808d018e20320dfc7d1009a1fe429580690fc2071c08e8bff037e0b043ea41c78ff2071c0cf854d0faa03f409a41c78a562d3453187f50c0e1f520dfc7e100d22ffc3ea8e990fe611c423384730fda1fc43cb879483730b5c7a54141891a00aa026c1c5009a1ee40df8141038a10c402687b9037e07143d9847308ce1e343d88c5f0b6905063d68471087a1eca026c04d08560712026c1b9038a) (ReplayFast.packedGroup 6 0x46c39240ed89761c5c3ad8e5503c100e605b81a9035612ac2b480e3014203b429c8b55073200e461e8d7715ad057e0e48e3b033e077c0af81a283cb358c04241df8c66021402d805f0e0a07fc11b86ec839318cc042805b026a07243828d970dd9072609a8633010a016c02f81a31ca2365c37341a38e061bec23487070ca6395423b86ff033a1b1a0afc05b02be021209ac633010a016c02f8134815b02c405641359a7e1c2a056c4750756194c62186330ed238ec0cf81550e0a1c647638e550e5604d439d408580c213e428386f300c2141c28284ef05561b9c042805d00be149c71d819f1cde12c40698e3b027e068c3758e89021a0a2464b4085815a018409b80850ae615bc2b88735055612242e486b0810b018404285908293395438c41318ca639540e441298e5e3b1c38f40fd8e3e395439f40a18ca604ec07e8e55014103f6329873b1caa04ea050c4690e7902163528653015a018409b84f90292021406c80a081db194c02e805f01fa1c445af8712814317240fa8e4f058a1c7c72a873f05be07bc05040858d4a052403084f90d462fbc32980850e5e1e142b981df0e7e07bc0988129059a305c076807d0ef211c43af41298b52359409441df80ba017c15341318db61a9462180610e3e11dc7638769033e2e042fd8779095a119c3b941298a664134155408582921a8c5f781290a660214388872503721c4c10a80e3026102160a486a501fa310c0718a63010a067c797822481fb194c72a8c4301fa1c9a094c4ab00c213e40a481f50d4a393c32981df166a04a20efc05d00be1c4439284f7054e1c4a094c6a50ca639540ef812908e60792094cd370251079627b86cc83bf13dc04e41c988ee1b320aac05b00be08120a4c06109f2052438586fd1c761a94621819f1d8e1bea0a4c06109f21a94319805b00be080c1028239033e38ec379413d8a0e018209dc71908d21c6a09bc03700c104c638b84790d9504a62b480b704ee1ce4079c471013902b603080370e2a1ca402d805f01e61c040568751022218d4634820481e71ca4058875101e6044432a8149171e1d2406a846b0e9903ce02e805f042a1cdc0e48e3a816313e403040ad80b6017c0aa406181e602b4094874b0162018421e874e80c311cc030412988ee0182079c12901e61bec030812901e604c42398708826303cc030812900ba016c09886c102ca02fc09b86130cce2e343724131889602c2079c0610162016c02f823b1a7e18dc332847305ee059409d813d026203ca09ec0b1034203ca09dc6f108961afa098c23b00b6017c69f86370cca0bdc31a8c2702620972079c067089601a2030c1290162018402d805f0d8e03cc36a86cb02761b140d081ff0c6a309c12e80c30d7a112c015413b80c202b436781290d8e08dc36240f3816210f405880610db203cc22086d109f613c436d8903055504a609e812903be04ec23687708277077c23680b10a56172c09481e50ece04a405885671a661cf438d80c50275079621e80b083bf02c409480610dae11a421586d4827b04a4030847308ce1b5a094c1df08e602c409485c5011a077c09e809d058200ac4848e5c8253077c09480b108e61dfc2e5813d02521d1c0ef80b10ace0f3423c876483bf04f409480b100c21b84366808d0b8a0b0436c802b121203ca09ec0b100c204f4365813b03ca1b5406181de83cb0184094813d0dc21b2c09d80bb1caa1954613808d0db203cc30286db1bca1b1209ec129016211cc09e81e5087a1dfa0f2c08d00ce04ec0468067017e1114361413d827a05b6046802a827b04a423b876e825301840568129027a04a4239816c83c31ce406a875e82db04a4030816d095a03ca0b6c06102521b340b680b10ca619841698c3503bf10e435e41298162018405681290d9e1d3c23b843d0e9504a629580b100c204a416084ad1d321d7423c86d8825302c4094805d00be34d4329866105a602c42188c8b0de107260cf8e6e82db0184056805d00be1b3469a86ce827b11cc36740b180c21b7c2398477027a1df2030c0eb02da072431b86650c6231d405680eb0eaa018438780b100ba017c046878b1a6a1d1411d849d0ec611d43b68ebd093d072607580610e1e02b46b1875480c302b403081f701d605b60b6877680c303ac05880ad0eaa018402d874502da1ddc046878b05a607243b1807d074a0ba45bb41c981d602c421384750ed905b605880eb08d204f6213876c816303ac3be813d015a03ac0b6870f016207dc3a240b1815a03ac3aa872302da1c3c3be805d00be395409d8e6f0ca602ec0cf866110d202c20b6c0eb0efa04f4075805d00be1c8c0b687451cde068437b416d81d61df43cb80b082bf017c3198d3e82931cdc72a8714816b18a438840ad815a10c439181490dbe05b4387805b00be07240af82bf0e8a395432b86371ca211dc3c1876d016a253c18b41c98a5211e43b1415f82be301c056415f8ad6057a0b6c0ad1702057e3b6814908ee1b7a0a4c1490ded05567288ee70c690526056826b09fa1e0a076cfb10aae34ba056c0ad01da03a409ec4670eed04ee6ab8e5481db03a407640f388e611c436940ed81da1b7c3be80f3033a02c2079c0f30f061c8c07686df00b6017c3a28e550cae18dc728870f0273004401540f381da1b7c3be80f3016e02c2079c0ed0dbe1c8c38786f700ba)))) (q (q (ReplayFast.packedGroup 6 0x14ac07280150056059c7d081c700f60f7c03e8449036207a404c85be81fb10a40b3889f1f41014e029865110d10396297856901ca0b2465f80b71e3503960b3843b1e2900c6075803101ca2a4c07e84ab099a18641a78fa081bf037c5f240fd81d60122072c03101d60394076c5070265039602484cd14ba0d2c6e140c7831200ba018c08301d600c441780c710f611dc541880d01bb0d4c26640c78d3220ba056c5690b92025a018c083006202b205ac477159900c605a850709de00c449540b5809600c406b40ad810602b449684fd15d502b627c84ef15d2160c2e4853b09ba41142de837105be2fda050c0eb1382141c463408594fa11c45464083832a2bbc215843115ce2b3a034cb7504c207ec5e14061882a2f8202fc13f01360df202ec4f3104d012e279892c807f15dc704401795fe02345794013807e017440780130fd2005c3fe8c2f0095005e02e880f0a4e005a02ec05f00ba035c27987b680bb020c3e08061018e004c3f4805d102a172429d85830b7a0b34034817903b60712041c0130fd2017440a85c90a56411c401847504e61ff2030c05d102a004c3f485c905be13ac43b80d680bb017402fc79d097611dc401842903b9017602e87fd0b46012a007c529001d012e29480130fd2017c2b582771016119c403800f874a039408b800f068632ec56b8875063a066c025405f80261fa41638529100600ac23485cf100e2fec610849d1aa2012c5f1817480bb11c440584fb08ea1fdc21d8802802f004c3f4847908e211d43ce880b0106200a009c013100e005c2348802802f004c4038467084e202a009c013102a0234405801700ba0fb46a880130912205202ec01302da205202dc0bb00a5004e030879d00b601742d18013009a01a402f880f00c21e7408087c105820bbc5a9890880bb0174030c013009a3e944058013009a1e5c00b405f802601342d182ef0ad200fc02f85d10a4e36ea02fc03f00263e94026405d8f3a11e43fe405b88ee200a01fc79d15f211dc213880280271edc1698069049242143e080130ffa03043ce854d0fd6322c5ff819f01ae19844078c4307ee3fbc401401380d20b4c12490850f8215343f58bff033e035c407847501ba200c1a78509002500e6258804a805b26c441e806512910066030803700c200b427c84ef055612c401f8e4f00b638ec069812f003204f437c4019810a00e400c805b007e04f401686b71d2a14cc27b86e480b700fc03080850072006427782ab09f200b435b870b0f1e3ff47648784807f01840428039003213bc155850509f21984177858f04763eac02d8785007e047202dc0850072016c02f8d3f0c6a04f408886e6807304f4374402d80321a94030802d007200643258061010a017c02e85731fea40bc0db81d70df2137427782aa80bb1c4402f805d1cde067c0308e3b02bd00b6016805d00be0214030856f0546006403ac661030500b600c80850e4e1adc74a86610a823eaa00cc02d033e03f45318653010a017409b8019016a1c4a00cc1370032194c0308e5500732fac393402d80c201d401c80fd188604dc050802d0e2202c4056402d988600e409b80a1005a03f429580611d8e13e438f84ab01aa3f7c14440a18e323b1c395402d81da028409b80fd188602141778061171e00b2076c0a1026e03f46218215015902860308075806e194c621808500ba03b43148e550e2100e603a80fd010a0bbc050803901fe07dc23a84770da503fe03a80390ca611d4081403987fa03f401c81a2814311a41fe8c4300c204ec76380370e5901d61fe80fd00ea11a407e8653010a0bbc03085fb08ea046a03ac07501fe028207ec0fd0c6601840f284f90e1503f6319808500b6017c71d819f1a7e310c03086fb1d8e00dc37e40ed8e263b1c39340ad80c200b627c8128803303b401680ad084e019c008801881db00b4319808500b6017c69f86fa805b00b43298e55015a310c07686ff01fa3b1c0b8872681fb194c72a802d033e38ec07e81a50dd503b6329863300b6017c728815518d203f2016c0ad188618cc02d805f005a052409a80ed033e097405d8789040a064a076c135029200b403080ad0c66016c02f8e3b0bf605640768e5103271c0c235870682b30b0c3c4811907ea03440658f3b0c7a008209ac149005a021403080ad0c660bbc02d805f032638ec2fd82c3026a394438184ed08d60aac3838471096204641fa87090c763cec0ac808d1169064e6218633033e064c7638f0902aa1bf20a4c02d015a05240d48353035d06a60568c43010a05240cf825d017600b4319805b00be1e240d481ab0e0e3f4c37741ab8c66016c02f846d040a1b1a0d4c327035d05260a482471c7604dc030815f89f21cba0a4c02d010a01840568c4305de163c12d80bb1c1e0122098c563048a096c05d83ef037a3cea016cc43015a0184058802c81db1d7c23587728163298c0cf825d04b202ec122860501aa0892056c653015a057c076875902921cec05880e30ed103b63518bef015a057c030846901da04c40d184f90ee5068e256865300c213e407e413188d2194c04282ef0eb61c5c72a84770e7207dc369411b8eb607dc081c7391caa1c5a07fc3a5095a040c09880ff0ce5040e329808500ba017c3898d3502da1c92076c46902be194c0308569095603b405b8b130072298c05081310206) (q (ReplayFast.packedGroup 6 0x4a025c0830a0e2082013c0150162011c21d804b0142057405a8015091a0664013815b1139009e013804b8096005424680b5033220dc0b280e882bb13e405a404b816a012c0ae8a670a0223da0aec04b10d6267405f80b5002a12340cc815b976638ea05ac0b1008e005422388a10162011c21480b48163020c05840e995aa231a058c15b0162009e01380e108ee00dc4fa4027804e059a058c027002a123441b88a1033216443528685010602844478eaf1912067c0ae854f07fe0cd419d90351139020e2138014804f10c400ac04b14ca020c23980e9004e020c239885b0552020c23980150a12208a041c0b115c203ac0418ae48163226c23c802b01ba2aba013c0eb02ea21240c085070302012c0bf8a6913822b940b4823d0526009c73b866112f22b3462184fd01622baa0c0c17f08e6249a0bfc0eb1142141c41140e981d222820bac03701d23c520b9c02b02db03f47d840838a022802025c04b01d600dc04140a1817e030c447408382ce109c78a404b8096011c21480a08097020c075804b15d6140c49640a1810603ac0b3404b81d6020c4e08a05114202844bc892d009609bc06b8065156a058e744815f8a12011a050c0eb01062cd478a408381fa057c04b808302c600ac0ad884702ba14b4088822d0caa1ae40508f0c82c7057c07ac50501e9057e27c881e81eb03d4023415d9c622a8c23c888e82b313e409f850711f5055621481498a0a011a09fc13f171224e406c84dd029214a429585fb031a0fac0d9414984be2f6c49c413f827e0b542a08bf0827f3eac7b38662827b096c09dc63f18862fbc33088d10b5104de47f8541165903fe28384ef01fe1a547a682630c9a150462040ff99e240bc32c85410d762162000c0ff000104ce27c8af0824310cc01540fd8ad600ac21785670ad2058a076c53100fa0e8419f83be80a702ec02940cf84763f92023c04701d210c402340c79c0a03b2023c1330a0e011a050c9670371011e4d58047014204fc43f801108ad02860238a81027e21fc0678a4f12c6028405d80fd02c2384c3308c4308e211ac22b8a97152619bc51080c7190103f605080bb019e04844b180fd008e2a0409f887f019e293c238846b152e2a4c6ec808d144223fc55040a1819e04844b18047150204fc43f8f5304ba11c4235864518862a5c54986370cc2023410080a113d2078c16687ce81fb06840994047827e21fc09b8a21019e011c0fb8047027e21fc549846900222a2a023c0fd019e011a07ec13f10fe04dc51080fd019e3ca42e88fa5019e04fc43f8137144203f479485d1152611a409d40fd858620bc34480fc826f04fc43f8137154220bc193802b151611a409e4137827e21fc0678a4f05a6030409b8962827f11dc4408a8a827b023454940cf819e21fc09e80cf111904f623b8a8a819f04f454b8155019e288409e80fd952e067443340cf827e26ac09e814901fa033a0aac4711501033e09e8a9708ce11c40158a931502033c0074149952e258c7b4864508ce11c4015863715262a041f68ee3022e16d475581e30072039a09ec26b02c504ee2138a8a826f328c099413584a618f2094c3f51e76135a07bc9570476286a06cc02b173e10cc28284ef085e25743fa89a9098e2a22057cb9f085e0012056c5050029026e4db8469137d011612380de805f3b742e4802f0b0612c43588e430a7616f416f809b0ace01142068eb0808b0e0c0c580448137060404b81791df5017e0df8ba4806303dc033402f806200bc81440318af61724018828b0b2500c601781cb0132026c04980310602398c05681d3086a103402f842b06b502b621a8134806315ec2e48592805f12ac29380d9005e0b7c71d80d3192e00c2017c02f015a15ec0bc80d90a4e15a42e485a105fa0c2473184ab0a4e15a42d8840708220b646b7862504fa04da056c181005e05fc0568207089d02b6255852701a638ec2b481b5164a02ba017c181005d025e09480d9012e04a4255841b012e121c01540978b0a04a42b480971c7602b409d852709562b4c5bc83a882770b8404b8401012e04a471d80ad1a420b1c2c28569024600ac11483eb1e4d04de5bc8e3c815b02b4094c03702520b1c2c786a702e60a540bc8852825f28e42348a30825313e404b812f025210ec4494135812628bc1bb8a99073504be097858f000904be29d8c6f0253025c27c84228237276c6bf885e812f12245ae85c90d5a025c08d8bdd02f20b1c295824100e207a402c411b89f2025c2e48b5d011a1ab4779409782da38ec2b485c9012e172408e8789098221e408d411d8806133208dc34f0b6103960ae80e481db3a5472f83d505aa091c33486470bba0bcc17a8ec7183a054c07640279daa1d846494025804e2934012850514c1009e08d802714c1046e28388f48207030c00c410180562e7c06b84f3124503fe2b48b648033006462c408980320222076c019030d039600c860c818f04fc0d089aa81430bcc527408597522f5c14e8bd880f707345f381971c4901ae82580d680630afc83d82b4802b020c018807b01ca01ac00a802f01090056071806b014202dc017887b08ee005454140a1814201ac0428e3b033e031c01b8c871d8e275a035c0eb01da38ec108850709de01ac49540e5810600c4417842f01c903f606c882e81cb0054015407b810603ac549803101fa) (ReplayFast.packedGroup 6 0x2c07440ed8a564184109409b81360562070c34d01da07b408b802081030b1c0704075846a0b42014c5290101002e015802900160f2403a40558a8240ba027c5730d6e1ae435d86530c9a19a40b7807680170364015802900aa15cc082804f09f208f4282804711d2045c1d2834d07be0eec65d800b01ed041629985411bbe11ec32e850711d103de47380f7020a079a03ac03f0d6a194c03a405584be0b0c08c83f500aa11ec7bc88b502c22dea02ac2c302f61922014c02b1f4a015412f8029005604f41e48628827b03643298661027900a606c8a3508ea28ac27c83a5148e02dc4858c67005104f609e847512322514515413d924a251451a40178ade04f2002c16b000a005c590416b802a3c64234816a811b0bbc0244017884e00140ba88ac800b05fc0c28a7308a2060c2d1808d002e00ac008842d1306004c0028f5a830727340c28a7315fe060c5228b070182061a0c1cfa50305061e4c1818514e627341698249210a24ea0c2c185058e173c070817e830b2bcc0f58f8a82ff3e6c0bf8af283072bcc7cd819d1e3106060f780570a4212c429e417f957e11d40b5c42715b1001611d8af3002a19942ed817f02d6203c01584710926110c55f85470f7600120bfc6670d262bcc015847107da2afc21480471e3e0f6a0bac47715b105ce1648d4880b73204642819f00b505a6046801481fb03f4273416581fa2de20adc0fd07e1044e07e8112816703f4059415981fa2cfa0a8c0fd0d5104ce07e8184826303f43c8412f81fa0d8a094c0fd1559048607e8b3c823703f47c7410d81fa0be2077c0fd04ed038607e8ccc81bb03f431240d581fa0bea068c0fd02a1032e07e88f2818f03f465f40b981fa3b32058c0fd1cad02b607e84a0813703f45b7406b81fa302202cc0fd0b41013607e8564803713dc4604019884e006400d8029033e190200cc0dd0031006e21680fd00320134014858f008e004400d826b07ce01ac02c818f0322074414a8a5d200223f41b2903b1a0d01ae07e804d0032006c13583e7012e149c25580290b1e011c5a5829501a2032c6d0837b082a103484084130322095c094818518260dfa00dc01100320134014858f084e13341f382970a4e12ac023834706b2016400d818f032207440868afb181623f202cc359035901361938018805338ec00cc4f9001f006400780288033003c00c804d02b221342138473140d01360088019801e016400c815904f1006606c8019004a29d403585b70d662fc423d804c80d711d452a819d01d101362998469002a197423a8a548033049407780d9009a1c744c689cf05aa2fac58a86b317e21a94355847b02a60f5432986691f56088400c847d002a34f469c867b132d013601480d90a560b2403585b7009a1a9435186ab1886194c5f78669135a0bcc0cf822f0426078c67889db018e291a035c0d9009a1a8c3558bef00d627e40638ada80d707dc074405981b2003c03589cf001e01ac4c6800f00d6036402686ab0cd2016404d8fab0476251a04dc00f00d6268202cc00f00d62684007815900d6036402686ab0cd21a8c5f78fab1d2a3a9472f822f0a66058423d85e900b2026a035c0d9009a1a8c32186a5188602b4035856f017202c44fc84a7004902e602686ab0d462fbc3e980c70fcd02c606c804d0d4a310c34f8e9b13b611d424d819d13e101ae06c80b8801f02c4090800f09f2025c03580b9942220442638ada80d703f427c8097009a1a9462180ad058e01ac40084750ff600ac2e78ccc80d713e404b804d0d4a310c056806b002a11a44fc8d27017600ac07e84f913f20b1c04b804d0d4a194c2e7817d028a042c35a812f1b5214a44cf406b89f2025c02686a5188602b409286a30c862fbc3298451005612340be80b913f2091c693806b0176376451840b98ade025c27c804d0d4a310c34f8e9b08ea276c24e89f0815b20ec0568c2d04cd003e21384f9001e3c4c27c800f002a025c02686a50172119c3298af5013a1d0435a40b989f202c40078015012e01343528c4308ce28b40988aa909de04ca007c4f90162025c213804d0d4a310c0078c851a4e281c4ed89af09f2281c3cb81ce801f025c27c8121084e013435180d50176003c0ad82c71e6e046456084f910e621f44f5400f82420fb405d8897084e025c27c804d0d4a310c1f781bd001e1e5c05c8f3b101221d423984ef1155013661f907c801f02c427c8121012e310c00780e1009a1a8c61f404d8b1e013451e887d01c1013608d804c82b70fb42fd8ce517750486216812081ab05b406a815b09f23bca0adc0d5012e13e40b680b102b6038461f81650d4a310c40440e1942222bc070881082cb13e40158c3f0d4a1a8c6218467002a26d43cd887d095a046a0aec467002903560b680d502b710b40b940e988d2005206ac58f0022113a058c4f91196142c02340ad936e30b44fc40a1895a0352044c97700f3149c03c408389e2011a00ac0eb0029014e1ea8088802b005402980b10142020c46d88f7118e044435c80ad016b04ac2a08e948143014c27c80a0816300dc029401580a613e4050801504d6014c052c0f50055028649480838a0e014a035c57705ae15f435a85a9014a0992029c0531f6e3c6a029cf9515d612ac30c80470a1224b2025c5330a6a01aa013c0530549005601384330029009e013804b01d6))) (q (ReplayFast.packedGroup 6 0x12dc195803d056e0aec0868519053604a409080d700f6002400984370326017c0878baa80130edc004805109a62ed45cd403d858600640bc814700360054039867706560cbc0ce81451d82157470080fb19a5006e00c8015033a0b0c0bc81450456051c76081350116006c0868227003233f415782c30456051409a803d014e0324009812901ae14f403d83b7099e002201ec131197616241bf401b858600640bc8147028a08ac0478135056e0c442b0825501f202cc1bf40158586016401e81350036005407089b30041005624c8014807b0b0c02c801900360b0c09a803d028a08ac79d80210576015407081890a36103c058403d82f2174200dc1090266062200cc01b003100a600b8048803700a416180c716c6011c01e90490b060b6c29d801b09d20cac5b08fc70ced006e023801b000a078c0238057034e119c0c1804501ed015e00b804708ce040a023c2c30232013c0c48135185204cc480403d81ae10a404140298586031c5b5801903e23c9408a8587049a056c08c83eb1d5606e200cc2c3018e00aa00bc017042a1e3c8144017858604e40b68047022a068402b82b10a56060409682eb00e20af404c803d19762a442c5809b003200a448d80d1002d068609c84271a5e04e4023824d023205b40d086b910ba14cc23480e7004a3a5409541a1984e00441228ebb025b01c40e04047827205b4315403b8076011c2258166808f109c01d8431025900ee05d803b0b9e05f47ab8091094900ee2188433017605f47ab808b0822125c009803b085e10340234155827604140d08078817f05ac05f815481b7023c18c40478366011c06d41b988ce11ac0ab41b7816a14cc29a80d7036b0574001419982ba06620b2c1650ced011e1c0804683670e3402341b1870a011a0cec4510915048e2288122802b118400a419988c600520c4c465002905761d2801482670e9c00a411982320052084c3f9002903861fd801480d30fcc00a406380c601a2059c39d026500e612880b28023059c01c816b08ea004201cc16702ba042400284eb01ae00e407081b082bb05740338427002a11a409d4109821205ac0c4818d88ea04ea0c4c42700ce0424238816a821302dc0b340378a5204fc03381670056119c5b18015016a00dc0844011802204ea0c3c1a1022d059e0c48166821304240ce4167831a061c68681668313109c0c3c1990312061c3ff802a8333001401581990852140c02341b189f6011a0d5c249048e034a0d4c16b034e05ba0d2c0ed08ea039a02dcc430ca6016a005c00b20a5068e0058fa2800b002c002404b8016012a080c00b020100c60058030805b002c016405d80160172009c00b0025035e00580d6806b002c01a406f801601ba0cec00b069106660058a5e832f002c4fb419580160cf20c9c00b07ad0646005833682cf002c0b3418f801612520c6c00b0ad904b6005812c8317002c50a418980163c520c3c00b1df506160058a1c8307002c537417f80162aaa0bac00b13e505be005896882d7002c4d841598016295a0abc00b15750556005888a82a7002c45341498016268a09fc00b133104f6005898e8277002c4dc413780162792095c00b13f9045e00589348223002c4a04105801625ca081c00b12fd03fe005896081fb002c4c340f78016282a07ac00b14f103b60058ac481d3002c52540e780162b7a071c00b14510366005895881a7002c4ee40c5801628ca05cc00b0e8502d600589d2814b002c4a840a1801623c204ec00b122d025e00589488113002c45d40878016238a03cc00b1245015e15982e880ab3ee400a404f87da005201bc3ed0672045c75588a301cd006e23380668033013402b8f410582015c0f780b88017141c0054017886604842408b69021a0a62007c58b0a4e12c471d84cd01a6076461e81c301f9002e005848d02aa00aa005c03709f2002c04b8019001e005c033893111ba027449b82d70222195435c9039010e2162007c01b001e05241738054801f13e42c7800e8033002c27c858f009e006c03c800f801e00644654079857e283c02ac0f51241006e27c801a809f002c27c801700370294498401789f2163c00b826b001e006646f843b0892247c26381c4802f13e413588ca801703a4044800b01d2149c00b82c9016e085471d819f018a006406385ff11aa078c4b2801b117e3724469401b89de0154460801b009e06e202ac56f02763b1a00bc0e9002e2064412881b0222006435c80d9016a20a200bc00b01d2163c14880c50032036400b80f5172d005e2b78017117e01544698c69026d015607180a11089005e0fa82d509de005c466807900121a5400d8e95009e055c460401b8a66015400d401785aa091c08880170cc62ef2062c0a501d1002e076800b01d2031446e881b08ee006446c40c5818a206407a860e818b03d406c80c5114a04ac49240c5848e03dc45e881705aa031400b40f7847604ac52040ed801603a440e80f508ee0092005c0e9001602260a4808908b1002e074800b09de238403c89770291006621d8018801703b407a800b118903b609280f501b203b4005892481db044435c8663048e03d416a812b1cbe3a5400b816f05ea229411a83d502a61b8c08140e989f2163c465893111be012412384f911f604fc2b981f50592044c2e3893d05aa04ec07f825911de067c0f780ec8017) (q (ReplayFast.packedGroup 6 0xb2408985d1001a058420e866119160272006c2d304f6303408580bb018606ec0094007800e002e01280030041001e0018007002e00241698ca300390026062847501c5001e01480038012001c00685290006005409d801b0016001200ac019000614a400680070012008c6408c430cc20054005c4690015008e00c84ab0a52067c26240198006012200ac003001a001c073802513ce0412001c0070a520034004800300220b2405b807d022600142e88015033e3204275863f01ae31d4258817b113205cc066810b1a52078c3f185231c46032a00ac07d0a52009c012846902ba2caa006c00d002a035c2758005095618640414015801202840b18048801b02dc002800909fa0282004c5290011000e00b800d024a06ac01780150006039c012812b0056123401182c9003200b4117803303c600c2019cfc31b92195432980330c9a198439080a31bad00c62958cd5009622ca016d02f04da2b1c0f18bb101ad008e0828155023d000e00681ab005e00540c58031006e000c0529085010d000e0d5818b006e000c011857708ea05bc028902d019e00140f185270095000e0d5818b006e000c07e902d1e4211a40f1800502ba33da001c57708d200b46eb80390006035a01cc46914b614d435b86b9007e310c3268c2d024e1c8201bc13701ea15dc23a81590a5211a4001815d01ae13ac00284ab06fd00c600a818b005e00340d58031026e03d4010857700b61adc52d80d708d2000a018c015031600bc006803108ea03040ba403185920ca4015847501da006405d80c3017a004c0bb81bb083a042c32586610d6e00fc39080751cbe14dc07240198aee07d4642863f18862fbc3218c750cc23ed403b4015800200bc0068019004a04ac1678329020a08ec7908015000900be00680c5005e006600c802a805f061406980b90356062c074846908de11d4071802f01b200c411782350ce6067c2ec8f8118ca30c40a78052806309b456380d70a6606d2017d08501410036006813f001214a401440038a52057425880030a4614cc0f188c8805b198432f865317de0a842be810b08f6066200ec07908ea0272006c149027604f4234802b08ea05a40b58011016a06dc04b8577019d002e255815d19ee07cc1bf819b0061001e01580190201000600f81410002007c01540018b8e000400381508003003400e802d000200bc0024001801a007401685c90a4e00dc00f810302ae054c032800b000100de1638058805b00dc01d8c850c7e00b406b902904d631d46c28169006e30e402e402d807605a414d85830a7619c42588e43059a2b2c0f181650a49007603380af007609ac016801f0001003601b829b001a019c0a4801d007a0012006c03903060124081823b008206e418b85270956040c01b829b001a0424099858501b9003611d8187006e3a3c01580f706b2013c00640418a4e12ac0ab80370536067c5698e8f08d600ac07b804f02661f94006403d8a4e12ac0b48e3b099a010c569403982d200e423581588073012401e84ab048608ec0b4803704920a6c235846900de02740bf8e8f01be328c6f3817503c60b342c380850072048a01ec16908d605ba000c5850956149c03f8000806f005c071805501e500d62e7802a806301a40544017802e059a014c18d02d5008e23a80ec804311d40ac401f885607ac216842b00420a54215801308520474213878103260f9c00f8107168a06c4030401f812610a4045842b00260474213878103260f9c5c58021176e03c45ce8fcb0286007a010c42b0042008c2c6817107d628dc03581ac8043008c1f583591a8e059a00fc0bf08e200c200ec4bb0119006e00f829b0a52059c0778036803311a40b44017803a149c004401598d2314a006c5871f9a0132004c009003611a400a4009803a0c9c00e8017001a03bc0048015095604541f587e509920082006c00d00322d4a00ec01d005100be27e8116803b01140a68045002e0074017852900123f2c009800f02f201cc0d78035052a01045b880d50566018a017c01d052a00bc01e800509fa044201ed029002e01142588013003a015c00a80091f9605e402082b10566046c01e4041862202540d780350081015e161859700ae05e4189405782f2165c2c4802f0026011400e800505860c6406d8095028e052c08c82b11f960674554812f168e2e6423e8194808b005c0228529005200ec0be801d035e00d42198013052a18742178b85084e0254669835b03222e62028c15902d606a408f8174808b03bc0144021804207c401ec6770a45003e00b80510092005c02b816f0586011429680ad1cd234b4251868900a2090c01e805f1e76003c0388d7717e601cc622814b00da027a038c05105d5003e00b805702de0b0c022805100921a2407e8243031e03fc00780a505220b545ec400f802e015c0b780510092003c01e405f8c9e2cca01ec01700ae05bc161804500a2012434480fd01fe063c04480d70fd609b4166803d0149015e00b80510092149c235801480ab11ac0b44051802e0114077852902de109c023c4750209011602b802a803701e400c80e7002e041416182390036035c2ba8535005603bc0128f2d04da0b34095803d849a0ad46b980aa803701e40af801503463a240cb401582320052004c0191d820b0c09a8015024a05e40a3822b00360244039808b0cee) (ReplayFast.packedGroup 2 0x3ac00f81670002000c01a8080800700040ea800509fa0072000c167000600040d28007001a011c003800f00060024001800102261744006800b08ea0b4c00880150cc2004a00ac2c902f61072009c2d3191601e2006c00b000e003c001800102fe05ac071816f05a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23681 : (runProg 6 (evenMask 217) (s23681,get4 s23681 0) p23681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h72 h84 h90 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5481,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2171,Z3422⟩,⟨⟨(R u7 Z308 7),Z5001,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,(R Z2427 u43 43),Z3691⟩,⟨⟨(R u108 Z587 108),(R Z5126 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1638,Z5868,Z1638,Z1638⟩,(R u52 Z2681 52),Z4203⟩,⟨⟨(R u72 Z804 72),Z5297,(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R u52 Z1824 52),Z7076,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z3048 121),Z4675⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4911 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1139 7),Z5530,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2234 107),Z3501⟩,⟨⟨Z387,Z5034,Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z5707,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u108 Z2497 108),Z3854⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5152 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z6713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u117 Z2769 117) u125 125),(R Z4295 u90 90)⟩,⟨⟨Z875,(R Z5346 u90 90),Z875,Z875⟩,⟨Z1902,(R Z7256 u28 28),Z1902,Z1902⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4952,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1222 72),Z5571,(R u72 Z1222 72),(R u72 Z1222 72)⟩,(R u108 Z2282 108),Z3564⟩,⟨⟨Z453,(R (R Z5074 u84 84) u90 90),Z453,Z453⟩,⟨(R u126 Z1535 126),Z5742,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2605,Z3983⟩,⟨⟨Z686,(R Z5192 u84 84),Z686,Z686⟩,⟨Z1741,(R Z6840 u28 28),Z1741,Z1741⟩,(R u56 (R u52 Z2885 52) 56),Z4403⟩,⟨⟨Z943,(R Z5395 u90 90),Z943,Z943⟩,⟨(R Z1976 u110 110),(R Z7502 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3261 u125 125),Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4974,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,(R (R Z2344 u110 110) u125 125),Z3615⟩,⟨⟨(R Z518 u43 43),(R Z5097 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1586,Z5817,Z1586,Z1586⟩,Z2659,Z4119⟩,⟨⟨Z758,Z5245,Z758,Z758⟩,⟨Z1762,Z6892,Z1762,Z1762⟩,(R u121 Z2962 121),Z4535⟩,⟨⟨(R u52 Z989 52),Z5436,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u72 Z2069 72),(R Z7749 u28 28),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3351,Z4826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z5489,Z1103,Z1103⟩,(R u108 (R u107 Z2217 107) 108),Z3430⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z5006,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1426,Z5667,Z1426,Z1426⟩,(R u107 Z2439 107),Z3752⟩,⟨⟨Z593,(R Z5131 u84 84),Z593,Z593⟩,⟨Z1644,Z6114,Z1644,Z1644⟩,(R u56 (R u52 Z2685 52) 56),Z4227⟩,⟨⟨(R u1 Z817 1),(R Z5317 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z7128 u28 28),Z1831,Z1831⟩,(R u121 (R u107 Z3058 107) 121),Z4707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4920 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5540,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2270 107) 108),Z3517⟩,⟨⟨(R u65 Z418 65),Z5041,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,Z5712,Z1475,Z1475⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨Z654,(R Z5166 u84 84),Z654,Z654⟩,⟨(R u65 Z1695 65),Z6757,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u117 Z2806 117) 126),Z4319⟩,⟨⟨Z897,(R Z5358 u90 90),Z897,Z897⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7343 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R Z3233 u61 61) u64 64),(R Z4755 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),Z5579,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2286 108),Z3572⟩,⟨⟨Z467,(R (R Z5081 u84 84) u90 90),Z467,Z467⟩,⟨(R u126 Z1546 126),Z5762,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2611,(R Z4057 u90 90)⟩,⟨⟨(R Z703 u110 110),(R Z5206 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1749,(R Z6847 u28 28),Z1749,Z1749⟩,(R u57 Z2939 57),Z4427⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5402 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R Z7588 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3294 126),(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4981,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1370,Z5630,Z1370,Z1370⟩,(R u62 (R u46 Z2354 46) 62),Z3619⟩,⟨⟨(R u107 Z529 107),(R Z5104 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1603 u79 79) u87 87),Z5823,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,Z2665,(R Z4131 u84 84)⟩,⟨⟨Z774,Z5266,Z774,Z774⟩,⟨Z1788,Z6896,Z1788,Z1788⟩,(R u126 (R u121 Z2996 121) 126),Z4567⟩,⟨⟨(R Z1046 u53 53),Z5452,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2083,Z3357,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,Z5498,Z1119,Z1119⟩,(R u108 (R u107 Z2222 107) 108),Z3449⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z5014,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5682,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2463,Z3757⟩,⟨⟨Z621,(R Z5138 u84 84),Z621,Z621⟩,⟨Z1653,Z6150,Z1653,Z1653⟩,(R u117 Z2749 117),(R Z4255 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5330 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1846 108),(R Z7205 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4939 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,Z5545,Z1183,Z1183⟩,(R u108 (R u107 Z2274 107) 108),Z3527⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z5726,Z1485,Z1485⟩,(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨(R u46 Z665 46),(R Z5172 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1704 65),Z6788,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),Z4351⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5371 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z7444 u28 28),Z1931,Z1931⟩,Z3246,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4965,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 Z1277 121),Z5598,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3589⟩,⟨⟨Z484,(R (R Z5087 u84 84) u90 90),Z484,Z484⟩,⟨Z1555,Z5768,Z1555,Z1555⟩,(R u52 Z2623 52),Z4075⟩,⟨⟨(R u7 Z713 7),Z5220,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z6884,Z1754,Z1754⟩,(R u121 Z2949 121),Z4447⟩,⟨⟨Z973,(R Z5410 u90 90),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z7592 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3315 u120 120),Z4801⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4986,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1376,Z5637,Z1376,Z1376⟩,(R u62 (R u46 Z2362 46) 62),Z3645⟩,⟨⟨Z547,(R Z5113 u84 84),Z547,Z547⟩,⟨Z1614,Z5838,Z1614,Z1614⟩,(R u56 (R u52 Z2672 52) 56),(R Z4163 u84 84)⟩,⟨⟨(R Z783 u8 8),Z5272,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1794,(R Z6949 u28 28),Z1794,Z1794⟩,(R u57 Z3020 57),Z4623⟩,⟨⟨(R u117 Z1067 117),Z5458,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2119 121),Z3380,Z4841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4905 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5514,Z1128,Z1128⟩,(R u107 Z2226 107),Z3471⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z5020,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5692,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u108 Z2486 108),Z3823⟩,⟨⟨Z635,(R Z5147 u84 84),Z635,Z635⟩,⟨Z1658,Z6294,Z1658,Z1658⟩,(R u117 Z2761 117),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5338 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),(R Z7249 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z3203 126),Z4743⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4945 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1195 56),Z5560,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u108 (R u107 Z2278 107) 108),Z3545⟩,⟨⟨Z436,(R Z5067 u84 84),Z436,Z436⟩,⟨(R Z1497 u125 125),Z5733,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3883⟩,⟨⟨Z679,(R Z5178 u84 84),Z679,Z679⟩,⟨Z1724,Z6807,Z1724,Z1724⟩,(R Z2851 u53 53),Z4379⟩,⟨⟨Z926,(R Z5380 u90 90),Z926,Z926⟩,⟨Z1957,(R Z7450 u28 28),Z1957,Z1957⟩,Z3257,(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4969,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5609,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2334,Z3596⟩,⟨⟨(R Z491 u90 90),(R Z5092 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1574,Z5777,Z1574,Z1574⟩,Z2655,Z4095⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6888,Z1758,Z1758⟩,(R u121 Z2955 121),Z4515⟩,⟨⟨(R u52 Z980 52),Z5424,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u56 Z2044 56),(R Z7688 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3333,Z4816⟩⟩,⟨⟨⟨Z291,Z4992,Z291,Z291⟩,⟨Z1385,Z5652,Z1385,Z1385⟩,(R u62 (R u46 Z2368 46) 62),Z3663⟩,⟨⟨Z575,(R Z5120 u84 84),Z575,Z575⟩,⟨Z1633,Z5846,Z1633,Z1633⟩,(R u56 (R u52 Z2677 52) 56),(R Z4187 u84 84)⟩,⟨⟨(R u72 Z798 72),Z5290,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1818,(R Z7043 u28 28),Z1818,Z1818⟩,(R u57 Z3033 57),Z4651⟩,⟨⟨Z1079,Z5467,Z1079,Z1079⟩,(R u121 Z2126 121),Z3386,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5482,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u108 Z2177 108),Z3425⟩,⟨⟨(R u7 Z314 7),Z5002,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,Z5664,Z1391,Z1391⟩,(R u107 Z2428 107),Z3696⟩,⟨⟨(R u108 Z588 108),(R Z5127 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1639,Z5958,Z1639,Z1639⟩,(R u52 Z2682 52),Z4211⟩,⟨⟨(R Z807 u79 79),Z5301,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1825,Z7077,Z1825,Z1825⟩,(R u121 Z3055 121),Z4687⟩⟩,⟨⟨⟨Z35,(R Z4913 u84 84),Z35,Z35⟩,⟨(R u7 Z1141 7),Z5532,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2235 107),Z3503⟩,⟨⟨(R u1 Z389 1),Z5036,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5709,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u108 Z2499 108),Z3858⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5155 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u117 Z2770 117) u125 125),(R Z4307 u90 90)⟩,⟨⟨Z877,(R Z5350 u90 90),Z877,Z877⟩,⟨(R u117 Z1903 117),Z7273,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3211,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4953,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5572,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R u108 Z2283 108),Z3566⟩,⟨⟨Z456,(R (R Z5076 u84 84) u90 90),Z456,Z456⟩,⟨(R u126 Z1536 126),Z5745,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2607 u116 116),Z4023⟩,⟨⟨(R Z700 u110 110),(R Z5198 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1743,(R Z6841 u28 28),Z1743,Z1743⟩,(R u56 Z2888 56),Z4413⟩,⟨⟨Z958,(R Z5397 u90 90),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z7512 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3263 u125 125),(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z247,Z4977,Z247,Z247⟩,⟨(R Z1363 u28 28),Z5616,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3616⟩,⟨⟨(R Z519 u43 43),(R Z5100 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1592,Z5818,Z1592,Z1592⟩,(R Z2660 u116 116),(R Z4121 u84 84)⟩,⟨⟨Z764,Z5256,Z764,Z764⟩,⟨Z1763,Z6893,Z1763,Z1763⟩,(R u121 Z2963 121),Z4547⟩,⟨⟨Z1023,Z5437,Z1023,Z1023⟩,⟨(R u72 Z2071 72),Z7798,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3352,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4887,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z5492,Z1105,Z1105⟩,(R u108 (R u107 Z2219 107) 108),Z3443⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z5010,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1427,Z5670,Z1427,Z1427⟩,(R (R Z2451 u79 79) u103 103),Z3753⟩,⟨⟨Z599,(R Z5132 u84 84),Z599,Z599⟩,⟨Z1646,Z6126,Z1646,Z1646⟩,(R u52 Z2686 52),Z4231⟩,⟨⟨(R u1 Z823 1),(R Z5320 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),(R Z7132 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z3059 121),Z4731⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5541,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u107 Z2271 107) 108),Z3519⟩,⟨⟨(R u65 Z421 65),Z5042,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,Z5715,Z1476,Z1476⟩,(R u121 (R u117 Z2538 117) 121),Z3864⟩,⟨⟨(R u46 Z656 46),(R Z5167 u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1698 65),Z6759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u117 Z2807 117) 126),Z4331⟩,⟨⟨Z909,(R Z5361 u90 90),Z909,Z909⟩,⟨Z1924,(R Z7357 u28 28),Z1924,Z1924⟩,(R (R Z3234 u61 61) u64 64),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z5586,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2287 108),Z3574⟩,⟨⟨Z473,(R (R Z5082 u84 84) u90 90),Z473,Z473⟩,⟨(R Z1547 u90 90),Z5763,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2612 u116 116),(R Z4059 u90 90)⟩,⟨⟨(R Z704 u110 110),(R Z5207 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1750,Z6856,Z1750,Z1750⟩,(R u57 Z2941 57),Z4431⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5403 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R Z7589 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3302 126),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4983,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1372,Z5632,Z1372,Z1372⟩,(R u62 (R u46 Z2356 46) 62),Z3620⟩,⟨⟨(R u107 Z535 107),(R Z5105 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1604 u79 79) u87 87),Z5826,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,(R u56 (R u52 Z2667 52) 56),(R Z4135 u84 84)⟩,⟨⟨Z777,Z5269,Z777,Z777⟩,⟨(R Z1790 u43 43),Z6898,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 (R u121 Z2997 121) 126),Z4571⟩,⟨⟨(R Z1049 u53 53),Z5454,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u121 (R u107 Z2112 107) 121),Z3359,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,Z5501,Z1124,Z1124⟩,(R u108 (R u107 Z2223 107) 108),Z3456⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z5015,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R Z1443 u90 90),Z5685,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u46 Z2469 46),Z3762⟩,⟨⟨Z625,(R Z5141 u84 84),Z625,Z625⟩,⟨Z1655,Z6158,Z1655,Z1655⟩,(R u117 Z2755 117),(R Z4259 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5332 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z7217 u28 28),Z1848,Z1848⟩,(R Z3119 u116 116),Z4738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4941 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u56 Z1189 56),Z5549,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u108 (R u107 Z2275 107) 108),Z3528⟩,⟨⟨(R u65 Z428 65),Z5056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5727,Z1487,Z1487⟩,(R u121 Z2547 121),Z3880⟩,⟨⟨(R u46 Z667 46),(R Z5173 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1706,Z6793,Z1706,Z1706⟩,Z2825,Z4363⟩,⟨⟨(R Z915 u90 90),(R Z5374 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z7445 u28 28),Z1937,Z1937⟩,Z3247,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4966,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 Z1279 121),Z5601,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u46 Z2299 46),Z3591⟩,⟨⟨(R Z487 u90 90),(R Z5088 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1557,Z5769,Z1557,Z1557⟩,Z2632,Z4079⟩,⟨⟨(R u7 Z714 7),Z5225,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z6885,Z1755,Z1755⟩,(R u121 Z2951 121),Z4451⟩,⟨⟨(R u52 Z974 52),(R Z5417 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1996 7),(R Z7594 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318,Z4807⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4989,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1378,Z5641,Z1378,Z1378⟩,(R u62 (R u46 Z2364 46) 62),Z3647⟩,⟨⟨Z548,(R Z5114 u84 84),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 (R u52 Z2673 52) 56),(R Z4167 u84 84)⟩,⟨⟨(R u72 Z795 72),Z5275,(R u72 Z795 72),(R u72 Z795 72)⟩,⟨(R u107 Z1799 107),(R Z6961 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z3022 57),Z4627⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5462,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u121 (R u107 Z2121 107) 121),Z3382,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4906 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5515,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2230 107),Z3472⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z5029,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1447,Z5693,Z1447,Z1447⟩,(R u108 Z2487 108),Z3824⟩,⟨⟨Z644,(R Z5149 u84 84),Z644,Z644⟩,⟨Z1659,(R Z6362 u28 28),Z1659,Z1659⟩,(R u117 Z2764 117),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5342 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),(R Z7250 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3204 126),Z4745⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4946 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1197 56),Z5566,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u108 Z2279 108),Z3547⟩,⟨⟨Z440,(R Z5071 u84 84),Z440,Z440⟩,⟨(R Z1498 u125 125),Z5736,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2560,Z3886⟩,⟨⟨Z680,(R Z5181 u84 84),Z680,Z680⟩,⟨Z1726,(R Z6808 u28 28),Z1726,Z1726⟩,(R u117 Z2862 117),Z4383⟩,⟨⟨Z938,(R Z5381 u90 90),Z938,Z938⟩,⟨(R Z1971 u110 110),(R Z7452 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3258 u125 125),(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4971,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5610,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2336,Z3611⟩,⟨⟨(R Z492 u90 90),(R Z5094 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1578,Z5778,Z1578,Z1578⟩,Z2656,Z4099⟩,⟨⟨(R u7 Z722 7),Z5237,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z6889,Z1759,Z1759⟩,(R u121 Z2956 121),Z4523⟩,⟨⟨Z982,Z5425,Z982,Z982⟩,⟨(R u56 Z2047 56),(R Z7741 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3335,Z4819⟩⟩,⟨⟨⟨Z292,Z4994,Z292,Z292⟩,⟨Z1386,Z5653,Z1386,Z1386⟩,Z2401,Z3670⟩,⟨⟨(R u108 Z576 108),(R Z5121 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1634,Z5852,Z1634,Z1634⟩,(R u56 (R u52 Z2678 52) 56),(R Z4191 u90 90)⟩,⟨⟨(R u72 Z799 72),Z5292,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1819,Z7048,Z1819,Z1819⟩,(R u121 Z3045 121),Z4655⟩,⟨⟨Z1082,Z5468,Z1082,Z1082⟩,(R u121 Z2128 121),Z3388,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4867,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5486,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2187 u110 110),Z3427⟩,⟨⟨(R u7 Z315 7),Z5004,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,Z5665,Z1392,Z1392⟩,Z2430,Z3708⟩,⟨⟨(R u108 Z591 108),(R Z5128 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1641,Z5974,Z1641,Z1641⟩,(R u56 (R u52 Z2683 52) 56),Z4215⟩,⟨⟨Z811,Z5305,Z811,Z811⟩,⟨(R u52 Z1828 52),(R Z7085 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 (R u107 Z3056 107) 121),Z4691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4914 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z5535,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2241 107),Z3505⟩,⟨⟨(R u1 Z398 1),Z5037,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5710,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2504 u110 110),Z3859⟩,⟨⟨Z652,(R Z5156 u84 84),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u117 Z2771 117) u125 125),(R Z4311 u90 90)⟩,⟨⟨Z879,(R Z5353 u90 90),Z879,Z879⟩,⟨(R u117 Z1905 117),Z7286,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3231,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4955,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z5575,Z1235,Z1235⟩,(R u108 Z2284 108),Z3568⟩,⟨⟨Z459,(R (R Z5078 u84 84) u90 90),Z459,Z459⟩,⟨(R u126 Z1541 126),Z5752,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2608 u116 116),(R Z4051 u84 84)⟩,⟨⟨(R Z701 u110 110),(R Z5201 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1744,(R Z6843 u28 28),Z1744,Z1744⟩,(R u56 (R u52 Z2897 52) 56),Z4415⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5398 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R Z7568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3291 126),(R Z4788 u90 90)⟩⟩,⟨⟨⟨Z267,Z4978,Z267,Z267⟩,⟨(R Z1364 u28 28),Z5625,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z3617⟩,⟨⟨Z522,(R Z5101 u84 84),Z522,Z522⟩,⟨(R (R Z1600 u79 79) u87 87),Z5821,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R Z2661 u116 116),(R Z4123 u84 84)⟩,⟨⟨Z770,Z5258,Z770,Z770⟩,⟨Z1764,Z6894,Z1764,Z1764⟩,(R (R u121 Z2964 121) u125 125),Z4551⟩,⟨⟨Z1025,Z5441,Z1025,Z1025⟩,(R u72 Z2074 72),Z3353,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4888,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5493,Z1108,Z1108⟩,(R u108 (R u107 Z2220 107) 108),Z3445⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z5011,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1430,Z5680,Z1430,Z1430⟩,Z2454,Z3754⟩,⟨⟨Z609,(R Z5133 u84 84),Z609,Z609⟩,⟨Z1651,Z6134,Z1651,Z1651⟩,(R u117 Z2746 117),Z4235⟩,⟨⟨(R u65 Z840 65),(R Z5321 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1837 52),(R Z7192 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4733 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4930,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z5543,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R u107 Z2272 107) 108),Z3521⟩,⟨⟨(R u65 Z422 65),Z5045,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1478,Z5716,Z1478,Z1478⟩,(R u121 Z2541 121),Z3866⟩,⟨⟨(R u46 Z659 46),(R Z5170 u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1700 65),(R Z6783 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2815 126),Z4339⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5363 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z7401 u28 28),Z1925,Z1925⟩,Z3244,(R Z4757 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),Z5588,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2288 108),Z3575⟩,⟨⟨Z477,(R (R Z5083 u84 84) u90 90),Z477,Z477⟩,⟨Z1553,Z5766,Z1553,Z1553⟩,Z2613,Z4067⟩,⟨⟨(R u7 Z707 7),Z5212,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,Z6858,Z1751,Z1751⟩,(R u57 Z2946 57),Z4439⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5406 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1992 7),(R Z7590 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3303 126),(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u72 Z284 72),Z4984,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1373,Z5633,Z1373,Z1373⟩,(R u62 (R u46 Z2358 46) 62),Z3642⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5108 u84 84),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5830,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,(R u52 Z2668 52),(R Z4151 u84 84)⟩,⟨⟨(R Z779 u8 8),Z5270,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R Z1791 u43 43),Z6900,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3018,Z4583⟩,⟨⟨(R u117 Z1056 117),Z5456,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2115 121),Z3372,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z5508,Z1126,Z1126⟩,(R u108 (R u107 Z2224 107) 108),Z3469⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z5016,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5687,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R Z2479 u44 44) u64 64),Z3763⟩,⟨⟨Z631,(R Z5142 u84 84),Z631,Z631⟩,⟨Z1656,Z6166,Z1656,Z1656⟩,(R u117 Z2757 117),(R Z4263 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5333 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1849 108),Z7222,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3200 126),Z4739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4942 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1191 56),Z5550,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u108 (R u107 Z2276 107) 108),Z3530⟩,⟨⟨(R u65 Z430 65),(R Z5063 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u125 125),Z5730,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2548 121),Z3881⟩,⟨⟨(R u46 Z670 46),(R Z5176 u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,(R u56 Z2830 56),Z4367⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5375 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1951,(R Z7446 u28 28),Z1951,Z1951⟩,Z3254,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4967,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 Z1280 121),Z5602,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2310,Z3593⟩,⟨⟨(R Z489 u90 90),(R Z5089 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1560,Z5772,Z1560,Z1560⟩,Z2651,Z4083⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6886,Z1756,Z1756⟩,(R u121 Z2952 121),Z4463⟩,⟨⟨Z976,Z5421,Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z7596 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322,Z4814⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4990,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1379,Z5642,Z1379,Z1379⟩,(R u62 (R u46 Z2365 46) 62),Z3649⟩,⟨⟨Z551,(R Z5117 u84 84),Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5842,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u52 Z2674 52),(R Z4171 u84 84)⟩,⟨⟨Z796,Z5276,Z796,Z796⟩,⟨(R u107 Z1805 107),(R Z6972 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z3029 57),Z4631⟩,⟨⟨Z1076,Z5465,Z1076,Z1076⟩,(R u121 (R u107 Z2123 107) 121),Z3384,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4908 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2232 107),Z3498⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z5030,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1461,Z5696,Z1461,Z1461⟩,Z2488,Z3829⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5150 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u117 Z2766 117) u125 125),(R Z4289 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5344 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z7252 u28 28),Z1893,Z1893⟩,(R u126 Z3206 126),Z4749⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4950 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1200 56),Z5567,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u108 Z2280 108),Z3550⟩,⟨⟨Z450,(R Z5072 u84 84),Z450,Z450⟩,⟨(R Z1499 u125 125),Z5737,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2585 u54 54) u58 58),Z3975⟩,⟨⟨Z683,(R Z5182 u84 84),Z683,Z683⟩,⟨Z1729,(R Z6829 u28 28),Z1729,Z1729⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),Z4391⟩,⟨⟨Z940,(R Z5390 u90 90),Z940,Z940⟩,⟨(R Z1974 u110 110),Z7490,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3259 u125 125),Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4972,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5611,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2339,Z3613⟩,⟨⟨Z514,(R Z5095 u84 84),Z514,Z514⟩,⟨Z1580,Z5781,Z1580,Z1580⟩,Z2657,Z4103⟩,⟨⟨(R u7 Z723 7),Z5240,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z6890,Z1760,Z1760⟩,(R u121 Z2957 121),Z4527⟩,⟨⟨(R u52 Z983 52),Z5429,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2052 u8 8),(R Z7743 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3339,Z4820⟩⟩,⟨⟨⟨Z293,Z4995,Z293,Z293⟩,⟨Z1388,Z5655,Z1388,Z1388⟩,Z2404,Z3689⟩,⟨⟨(R u108 Z582 108),(R Z5122 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1635,Z5855,Z1635,Z1635⟩,(R u56 (R u52 Z2679 52) 56),Z4195⟩,⟨⟨Z800,Z5293,Z800,Z800⟩,⟨(R u52 Z1821 52),(R Z7072 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z3046 121),Z4667⟩,⟨⟨Z1088,Z5471,Z1088,Z1088⟩,Z2136,Z3390,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5488,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u108 (R u107 Z2216 107) 108),Z3428⟩,⟨⟨(R u7 Z316 7),Z5005,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,Z5666,Z1393,Z1393⟩,(R u107 Z2433 107),Z3750⟩,⟨⟨(R u108 Z592 108),(R Z5130 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1642,Z6030,Z1642,Z1642⟩,(R u56 (R u52 Z2684 52) 56),Z4223⟩,⟨⟨(R u1 Z814 1),Z5312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1830 52),(R Z7097 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z3057 121),Z4703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4919 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z5536,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 (R u107 Z2269 107) 108),Z3506⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u61 61),Z5711,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2507,Z3860⟩,⟨⟨Z653,(R Z5165 u84 84),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z6754 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u117 Z2803 117) 126),Z4315⟩,⟨⟨Z882,(R Z5356 u90 90),Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z7322 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z3232 u61 61) u64 64),(R Z4754 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4956,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),Z5576,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2285 108),Z3570⟩,⟨⟨Z462,(R (R Z5080 u84 84) u90 90),Z462,Z462⟩,⟨(R u126 Z1542 126),Z5761,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2610 u116 116),Z4055⟩,⟨⟨(R Z702 u110 110),(R Z5202 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1746,(R Z6845 u28 28),Z1746,Z1746⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),Z4419⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5401 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R Z7578 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3293 126),(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4980,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1369,Z5626,Z1369,Z1369⟩,(R u62 (R u46 Z2351 46) 62),Z3618⟩,⟨⟨(R u107 Z523 107),(R Z5102 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1602 u79 79),Z5822,(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R Z2663 u116 116),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z771,Z5261,Z771,Z771⟩,⟨(R Z1787 u43 43),Z6895,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 (R u121 Z2992 121) 126),Z4559⟩,⟨⟨Z1044,Z5449,Z1044,Z1044⟩,(R (R Z2077 u103 103) u120 120),Z3355,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4892,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5497,Z1114,Z1114⟩,(R u108 (R u107 Z2221 107) 108),Z3446⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z5013,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5681,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u46 Z2458 46),Z3756⟩,⟨⟨Z620,(R Z5136 u84 84),Z620,Z620⟩,⟨Z1652,Z6146,Z1652,Z1652⟩,(R u117 Z2748 117),Z4247⟩,⟨⟨(R u65 Z843 65),(R Z5325 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z7197,Z1845,Z1845⟩,Z3071,(R Z4735 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4938 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,(R u108 (R u107 Z2273 107) 108),Z3524⟩,⟨⟨(R u65 Z424 65),Z5046,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,Z5725,Z1484,Z1484⟩,(R u121 Z2542 121),Z3868⟩,⟨⟨Z663,(R Z5171 u84 84),Z663,Z663⟩,⟨(R u65 Z1703 65),Z6786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126),Z4347⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5366 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z7413 u28 28),Z1928,Z1928⟩,Z3245,(R Z4758 u84 84)⟩⟩,⟨⟨⟨Z141,Z4964,Z141,Z141⟩,⟨(R u121 Z1276 121),Z5596,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2294 108),Z3579⟩,⟨⟨Z479,(R (R Z5086 u84 84) u90 90),Z479,Z479⟩,⟨Z1554,Z5767,Z1554,Z1554⟩,(R u52 Z2620 52),Z4071⟩,⟨⟨(R u7 Z710 7),Z5215,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z6864,Z1752,Z1752⟩,(R u57 Z2947 57),Z4443⟩,⟨⟨Z971,(R Z5407 u90 90),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z7591 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126),(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u72 Z286 72),Z4985,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,(R u62 (R u46 Z2360 46) 62),Z3644⟩,⟨⟨Z546,(R Z5109 u84 84),Z546,Z546⟩,⟨Z1606,Z5837,Z1606,Z1606⟩,(R u56 (R u52 Z2671 52) 56),(R Z4159 u84 84)⟩,⟨⟨(R Z780 u8 8),Z5271,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u107 Z1793 107),Z6920,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z3019 57),Z4587⟩,⟨⟨(R u117 Z1058 117),Z5457,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2117 121),Z3373,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4904 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z5511,Z1127,Z1127⟩,(R u108 (R u107 Z2225 107) 108),Z3470⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z5019,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1445 u84 84),Z5691,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u108 Z2485 108),Z3780⟩,⟨⟨Z632,(R Z5146 u84 84),Z632,Z632⟩,⟨Z1657,Z6178,Z1657,Z1657⟩,(R u117 Z2758 117),(R Z4271 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5334 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1853 108),(R Z7248 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3201 126),Z4741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4944 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5559,Z1193,Z1193⟩,(R u108 (R u107 Z2277 107) 108),Z3531⟩,⟨⟨(R u65 Z431 65),(R Z5066 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u125 125),Z5732,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3882⟩,⟨⟨(R Z673 u30 30),(R Z5177 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1723,(R Z6796 u28 28),Z1723,Z1723⟩,(R u56 Z2833 56),Z4371⟩,⟨⟨Z917,(R Z5376 u90 90),Z917,Z917⟩,⟨Z1953,(R Z7448 u28 28),Z1953,Z1953⟩,Z3255,(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4968,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1282 u90 90),Z5606,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2332,Z3594⟩,⟨⟨(R Z490 u90 90),(R Z5090 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,Z5773,Z1566,Z1566⟩,Z2652,Z4091⟩,⟨⟨(R u7 Z719 7),Z5229,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6887,Z1757,Z1757⟩,(R u121 Z2953 121),Z4495⟩,⟨⟨(R u52 Z977 52),Z5423,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u56 Z2042 56),(R Z7633 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3326,Z4815⟩⟩,⟨⟨⟨Z290,Z4991,Z290,Z290⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,(R u62 (R u46 Z2367 46) 62),Z3651⟩,⟨⟨Z557,(R Z5119 u84 84),Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u52 Z2675 52),(R Z4183 u84 84)⟩,⟨⟨Z797,Z5285,Z797,Z797⟩,⟨(R (R Z1814 u67 67) u103 103),Z7003,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3031 57),Z4643⟩,⟨⟨Z1077,Z5466,Z1077,Z1077⟩,(R u121 (R u107 Z2125 107) 121),Z3385,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4910 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z5525,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2233 107),Z3500⟩,⟨⟨(R u72 Z386 72),Z5031,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5700,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2490,Z3830⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5151 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),(R Z6410 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u117 Z2767 117) u125 125),(R Z4291 u90 90)⟩,⟨⟨Z864,(R Z5345 u90 90),Z864,Z864⟩,⟨(R Z1897 u53 53),(R Z7254 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3208 126),Z4750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4951 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u8 8),Z5570,(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R u108 Z2281 108),Z3563⟩,⟨⟨Z452,(R (R Z5073 u84 84) u90 90),Z452,Z452⟩,⟨(R u126 Z1530 126),Z5741,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2596,(R Z3979 u84 84)⟩,⟨⟨Z684,(R Z5185 u84 84),Z684,Z684⟩,⟨Z1739,(R Z6839 u28 28),Z1739,Z1739⟩,(R u56 (R u52 Z2884 52) 56),Z4399⟩,⟨⟨Z942,(R Z5391 u90 90),Z942,Z942⟩,⟨(R Z1975 u110 110),(R Z7491 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3260 u125 125),Z4778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4973,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,(R (R Z2342 u110 110) u125 125),Z3614⟩,⟨⟨(R Z515 u43 43),(R Z5096 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1583,Z5788,Z1583,Z1583⟩,Z2658,Z4115⟩,⟨⟨(R u7 Z725 7),Z5241,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z6891 u28 28),Z1761,Z1761⟩,(R u121 Z2961 121),Z4531⟩,⟨⟨(R u52 Z986 52),Z5433,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2067,(R Z7747 u28 28),Z2067,Z2067⟩,Z3341,Z4824⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5000,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1389,Z5656,Z1389,Z1389⟩,(R Z2423 u43 43),Z3690⟩,⟨⟨(R u108 Z585 108),(R Z5125 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1637,Z5862,Z1637,Z1637⟩,(R u52 Z2680 52),Z4199⟩,⟨⟨(R u72 Z801 72),Z5296,(R u72 Z801 72),(R u72 Z801 72)⟩,⟨Z1822,Z7075,Z1822,Z1822⟩,(R u121 (R u107 Z3047 107) 121),Z4671⟩,⟨⟨(R Z1097 u30 30),Z5472,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R Z2160 u44 44) u58 58),Z3413,Z4860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23681 ok23681)
