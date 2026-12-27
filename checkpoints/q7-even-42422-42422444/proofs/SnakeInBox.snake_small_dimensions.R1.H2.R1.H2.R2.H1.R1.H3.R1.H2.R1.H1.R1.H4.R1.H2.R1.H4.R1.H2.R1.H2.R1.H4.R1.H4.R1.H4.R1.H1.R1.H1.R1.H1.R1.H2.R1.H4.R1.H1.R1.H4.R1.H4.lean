import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s26090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992771199516683) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 954863182198407222) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339946054) (lf 134703462809670) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 3162371) (lf 891802893152731172) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 1026940568519524359) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 8412697187890150195264) (lf 4228243495) (lf 4228243495)) (node (lf 6510321755) (lf 828753600028393480) (lf 6510321755) (lf 6510321755)) (node (lf 3244337) (lf 1071965575314260038) (lf 3244337) (lf 3244337))) (node (node (lf 1237139) (lf 126450682888232) (lf 1237139) (lf 1237139)) (node (lf 136352328261814) (lf 1103466580228128776) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108016365720846502) (lf 7231916387398939181068) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1103500666297057306) (lf 106115288670369) (lf 106115288670369)) (node (lf 991349) (lf 7453340372176197894166) (lf 991349) (lf 991349)) (lf 126452897726504))) (node (node (node (lf 1597575) (lf 1116994970222805003) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331913224) (lf 1026920777310273590) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51133264076821) (lf 8781280757807751200776) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217))) (node (node (lf 253963) (lf 1035953267949748324) (lf 253963) (lf 253963)) (node (lf 35737416572945) (lf 1144030862041055304) (lf 35737416572945) (lf 35737416572945)) (node (lf 1585320401457348696) (lf 7305703361494888349704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 8191327254005001420868) (lf 3506491) (lf 3506491))) (node (node (lf 12416458901) (lf 139646433230888) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 1103464381473275916) (lf 12685107373) (lf 12685107373)) (node (lf 15973761194) (lf 7453160227091591118868) (lf 15973761194) (lf 15973761194)) (lf 3408249)) (node (node (lf 1297089473536073758) (lf 954863182198259764) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15235375299) (lf 909817292937314340) (lf 15235375299) (lf 15235375299)) (node (lf 2040055) (lf 7305658335394219212826) (lf 2040055) (lf 2040055)) (lf 981879282806915079))) (node (node (node (lf 9463472261) (lf 1035933476740448320) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1116994970222919738) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054487) (lf 7969669054559328321544) (lf 14967054487) (lf 14967054487)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 94564442800168) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 9371927890719907987540) (lf 12550856883) (lf 12550856883)) (node (lf 1859779) (lf 7453367386077380771848) (lf 1859779) (lf 1859779)) (lf 3227975)) (node (node (lf 10404224882845061103626) (lf 7084369473998944649260) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117051) (lf 1103466581033435156) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114718439) (lf 101165002719252) (lf 17114718439) (lf 17114718439)) (lf 3383707)) (node (node (lf 11476983971) (lf 119852807815220) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 1103500667370799146) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1121531563521802424) (lf 7305658338692754096160) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 4832264203))) (node (node (node (lf 1237127) (lf 136348770959432) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 9371972912422530613306) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248486494280) (lf 7231844327605877866504) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3162407) (lf 7969885249331675054128) (lf 3162407) (lf 3162407))) (node (node (lf 1243039678052057092) (lf 1026920777309929512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512780695877238806) (lf 9371972930014716657754) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134155788124324) (lf 7453160222693544607756) (lf 134155788124324) (lf 134155788124324)) (lf 3391835)) (node (node (lf 12684894349) (lf 7822284272944942678060) (lf 12684894349) (lf 12684894349)) (node (lf 9371810785588483047582) (lf 134702523662358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 811091) (lf 8191048005539336503318) (lf 811091) (lf 811091)) (lf 102263641554984)) (node (node (lf 1026915284114751620) (lf 126450683084852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1486230763019452426) (lf 134704671424600) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 14093884496544902529086) (lf 972865487422292000) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 136348770959412)))) (node (node (node (node (lf 286731) (lf 102263641669690) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1035927976699035702) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107586627) (lf 134705073422430) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 9887652990688889487364) (lf 1117012562409111563) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 1035933474257371200) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034767) (lf 7453232278088559411208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 1071967774337515594) (lf 3424565) (lf 3424565))) (node (node (lf 12282224791) (lf 116554675683368) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 1103475376321282056) (lf 32439015923739) (lf 32439015923739)) (node (lf 66527500755045) (lf 891813890684928012) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 12819112095) (lf 8412697176895033917484) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 1103486373048336416) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2040053) (lf 882787997316579350) (lf 2040053) (lf 2040053)) (lf 136347495235595))) (node (node (node (lf 1597603) (lf 105562176553024) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 9371972910223507357750) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974708232082422267924) (lf 7231790284410349322248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 647199) (lf 1144039659006836836) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 1144034160575987784) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401323098144) (lf 882806691161735176) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3350935) (lf 909835983359918150) (lf 3350935) (lf 3350935))) (node (node (lf 14564139157) (lf 1117019159478976552) (lf 14564139157) (lf 14564139157)) (node (lf 1548461) (lf 134702523580428) (lf 1548461) (lf 1548461)) (node (lf 7315693613) (lf 720657311219318804) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 12953329823) (lf 954865381221548084) (lf 12953329823) (lf 12953329823)) (node (lf 11953868501719538221060) (lf 1103475378334548006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114783927) (lf 7453277323980437848090) (lf 17114783927) (lf 17114783927)) (lf 1035922479140667403))) (node (node (node (lf 10000375941) (lf 1144019866924613643) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 8412670162993851039802) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966907031) (lf 6125012661583527231496) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 101166479114282) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 100059182432296) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1144030862041153620) (lf 12550824083) (lf 12550824083)) (node (lf 59930430971973) (lf 8191246156226359771144) (lf 59930430971973) (lf 59930430971973)) (lf 3162443)) (node (node (lf 12550627475) (lf 8412535047308448284716) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 1103475377126588436) (lf 140200686117023) (lf 140200686117023)) (node (lf 1958065) (lf 882786897804951572) (lf 1958065) (lf 1958065)) (lf 3539327)) (node (node (lf 29139809902627) (lf 136347495497780) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 1103490772168654896) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007675) (lf 7453277327278972731424) (lf 1007675) (lf 1007675)) (lf 6442876935))) (node (node (node (lf 9740061023700435124228) (lf 116554675683335) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 846773498580123812) (lf 981890277923422272) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794139) (lf 720650714149552136) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 972874283515314224) (lf 3309863) (lf 3309863))) (node (node (lf 14295408787) (lf 102261024309288) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1117018059967332448) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731273252903) (lf 6493974566855176880140) (lf 57731273252903) (lf 57731273252903)) (lf 3539291)) (node (node (lf 103364831690892) (lf 9150449846254446313516) (lf 103364831690892) (lf 103364831690892)) (node (lf 175926223028272) (lf 1103492969447112726) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023669) (lf 738672809240461334) (lf 2023669) (lf 2023669)) (lf 105562444922920)) (node (node (lf 30239321546787) (lf 1144039658134208564) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698504387) (lf 1103489673596534846) (lf 14698504387) (lf 14698504387)) (node (lf 141304358756543) (lf 7453232293481722200100) (lf 141304358756543) (lf 141304358756543)) (lf 100064618414134)))) (node (node (node (node (lf 1106053) (lf 981886979388424203) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 954863183003811894) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 8191120071929467584550) (lf 3514795) (lf 3514795))) (node (node (lf 1206988890263601156) (lf 126452897726560) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819226795) (lf 9371972915721065496640) (lf 12819226795) (lf 12819226795)) (node (lf 17114587355) (lf 8781397851398063046664) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 7969876249829001691198) (lf 3359031) (lf 3359031))) (node (node (lf 14563860629) (lf 1144030862041055272) (lf 14563860629) (lf 14563860629)) (node (lf 11585104749883086422042) (lf 1103489669972656136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500754985) (lf 7453340366678639755276) (lf 66527500754985) (lf 66527500754985)) (lf 3342703)) (node (node (lf 14966579355) (lf 1035922479141093420) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1103500666699710496) (lf 5033730115) (lf 5033730115)) (node (lf 8523817079) (lf 909809595080851478) (lf 8523817079) (lf 8523817079)) (lf 94561490010123))) (node (node (node (lf 1409359877) (lf 981890281211904064) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 864793389479493690) (lf 11745468587) (lf 11745468587)) (node (lf 1098997070630109380) (lf 8191020976244990836744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244303) (lf 7305793449980110340134) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 1144040757645852683) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 139646433230920) (lf 1466419) (lf 1466419)) (node (lf 13060754226330580041762) (lf 999900281473581064) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3506497) (lf 972888577166475338) (lf 3506497) (lf 3506497))) (node (node (lf 14564139145) (lf 94562832252972) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956091) (lf 909804098395127820) (lf 69823350956091) (lf 69823350956091)) (node (lf 1648378493358686254) (lf 7453232284685629177876) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375485)) (node (node (lf 2885984291) (lf 1116994970222805044) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 909818392046288934) (lf 15369674949) (lf 15369674949)) (node (lf 2039929) (lf 7453340374375221149722) (lf 2039929) (lf 2039929)) (lf 1116987274916986924))) (node (node (node (lf 13221666949) (lf 119856096297032) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 8412697184591615311930) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1108004269683425430) (lf 7453178234893030866952) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3277083) (lf 891813893100847152) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 125351036878888) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 9150621005030519259220) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 107598678076773038304280644) (lf 8781559980984648679432) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408207)) (node (node (lf 8043618172539877081226) (lf 837764093523214380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 1103490770289606676) (lf 140200551866543) (lf 140200551866543)) (node (lf 958515) (lf 8781541973183208931348) (lf 958515) (lf 958515)) (lf 94567060045864)) (node (node (lf 55528894308389) (lf 1026937269984591924) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1103503966308384816) (lf 48933166964745) (lf 48933166964745)) (node (lf 1711434936395595868) (lf 101165808025632) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 125351036878855))) (node (node (node (lf 9740205152083120300038) (lf 1026937269984591879) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 1144019866924679232) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 6493992579054663139336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 104465953521726) (lf 3195179) (lf 3195179))) (node (node (lf 14295408773) (lf 954868679756480552) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1144050653250650208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798886) (lf 738667311682322444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408225)) (node (node (lf 2214846491) (lf 94564443029548) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 134700241584150) (lf 106115691421857) (lf 106115691421857)) (node (lf 2023651) (lf 747680008495218710) (lf 2023651) (lf 2023651)) (lf 116553870016523)) (node (node (lf 56628540203047) (lf 837769591081353270) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613965) (lf 134702925938750) (lf 1613965) (lf 1613965)) (node (lf 1153061708849987774) (lf 7231916400593078714404) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 981884780365135883)))) (node (node (node (node (lf 1597573) (lf 1026922976333217803) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 981884780768084022) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 7305541231908302716936) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 792724800862027814) (lf 3211529) (lf 3211529))) (node (node (lf 1417357) (lf 139647037456480) (lf 1417357) (lf 1417357)) (node (lf 16040583343) (lf 116554675683400) (lf 16040583343) (lf 16040583343)) (node (lf 53332690051161) (lf 7453250292487068925960) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359035) (lf 891820485338775620) (lf 3359035) (lf 3359035))) (node (node (lf 12416376969) (lf 1144034160575987752) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844155546) (lf 1103503963624030216) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731139051561) (lf 7969903243938975268876) (lf 57731139051561) (lf 57731139051561)) (lf 3424627)) (node (node (lf 1318945) (lf 9371972904725949218860) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 134702523777060) (lf 13624713411) (lf 13624713411)) (node (lf 8523800631) (lf 7305649328194964455450) (lf 8523800631) (lf 8523800631)) (lf 864785690750451723))) (node (node (node (lf 2483134469) (lf 1026926274868150279) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 981886979388538938) (lf 12550791339) (lf 12550791339)) (node (lf 1098997070629994644) (lf 828744803935240200) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195157) (lf 7969903258232626429990) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 819749693805658152) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1117019159478976584) (lf 3557187603) (lf 3557187603)) (node (lf 15369789603) (lf 7305766411889671651336) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 972878684649324680) (lf 1026915279751774252) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96114251522628260181950494) (lf 1103503963892465676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1958063) (lf 7453277320681902964756) (lf 1958063) (lf 1958063)) (lf 3473789)) (node (node (lf 11208532131) (lf 105559559241780) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 134701315325990) (lf 56629748359235) (lf 56629748359235)) (node (lf 1693419988130267224) (lf 972862188887408666) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 102263909990452))) (node (node (node (lf 188423) (lf 125353654517832) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1035930175722487866) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332425) (lf 6272613635771236352008) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 7305793455477668479024) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 864791188308672552) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1117012562409160794) (lf 65424633159703) (lf 65424633159703)) (node (lf 107598678076773038304034852) (lf 7305577262904345001996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490133)) (node (node (lf 10403094669) (lf 8412553061706957799468) (lf 10403094669) (lf 10403094669)) (node (lf 7084410014100092207262) (lf 1103469879702585366) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 974899) (lf 999880488116797460) (lf 974899) (lf 974899)) (lf 3489988619)) (node (node (lf 125905692565637) (lf 1026940568519524404) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 134703463465030) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181868220) (lf 882793494874718240) (lf 17181868220) (lf 17181868220)) (lf 126450682724363))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8486457142587358347328) (lf 7449485359) (lf 7449485359)) (node (lf 122060489244874) (lf 7453223270889304653832) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 909835988728627270) (lf 3391789) (lf 3391789))) (node (node (lf 1252030384766599174) (lf 116553870278696) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953526455) (lf 134701181263908) (lf 12953526455) (lf 12953526455)) (node (lf 127008828350631) (lf 747674510937079820) (lf 127008828350631) (lf 127008828350631)) (lf 3539297)) (node (node (lf 2080595991) (lf 1144008871808401452) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 134702523695130) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859763) (lf 792716004769005590) (lf 1859763) (lf 1859763)) (lf 9328918568)) (node (node (lf 88859811120685952352403462) (lf 864791188845625398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 134703328591940) (lf 7449731147) (lf 7449731147)) (node (lf 17249067201) (lf 101166076461092) (lf 17249067201) (lf 17249067201)) (lf 100064887046198))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 981884780365283382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1103512763877933126) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 1400971) (lf 1026940568519524363) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 9150566950839874437184) (lf 7449468967) (lf 7449468967)) (node (lf 6241869909) (lf 7010510420318724866056) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 972888582535184458) (lf 3309873) (lf 3309873))) (node (node (lf 12282224791) (lf 136347495497768) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 1103469878763061256) (lf 1531963) (lf 1531963)) (node (lf 1108012517094375590) (lf 7453277316283856453644) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 1103473178908606496) (lf 141300197695665) (lf 141300197695665)) (node (lf 958565) (lf 8191210135125922136086) (lf 958565) (lf 958565)) (lf 126450682626059))) (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1116992771199860790) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 5682263782215928414216) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 972878685722574886) (lf 3178765) (lf 3178765))) (node (node (lf 385035) (lf 1117018059967332363) (lf 385035) (lf 385035)) (node (lf 11215841098488869093392) (lf 119853210615880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12986944728738600517664) (lf 7453277314084833198088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 972885278631592004) (lf 3522875) (lf 3522875))) (node (node (lf 14563942549) (lf 1035953265466703912) (lf 14563942549) (lf 14563942549)) (node (lf 1548475) (lf 1103469879031496716) (lf 1548475) (lf 1548475)) (node (lf 15973564586) (lf 675621314945531924) (lf 15973564586) (lf 15973564586)) (lf 3424633)) (node (node (lf 1297089473536073744) (lf 100062001020980) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1613893) (lf 1103500666968145956) (lf 1613893) (lf 1613893)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743)) (lf 981879282806915083))) (node (node (node (lf 10000343173) (lf 1116998269764829248) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1144016568389795898) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577667271) (lf 675614717875765256) (lf 16577667271) (lf 16577667271)) (node (lf 3227927) (lf 855785095679164458) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 1026915279751708712) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1026937269984690260) (lf 12282388643) (lf 12282388643)) (node (lf 1859747) (lf 7969876220142187741192) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 10404368998033136959498) (lf 819749695013699628) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 1103469879568367636) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911023) (lf 7453340371076686266388) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 12013887651) (lf 6443040820) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 134701583761450) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153058410180837560) (lf 7453232291282698944544) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9328721972))) (node (node (node (lf 1368199) (lf 139647037456456) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9150620990736868098106) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 7305631303900850290696) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 891809490222497840) (lf 3211559) (lf 3211559))) (node (node (lf 10182981059645083369476) (lf 864793387331960872) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503480342) (lf 9150621008329054142554) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892455) (lf 675616916899020812) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 12684796045) (lf 8043645201829859950636) (lf 12684796045) (lf 12684796045)) (node (lf 9371806279240076607646) (lf 1103486372377247766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 811059) (lf 7453205264187376533526) (lf 811059) (lf 811059)) (lf 102258474024971)) (node (node (lf 125355869642884) (lf 136347495694388) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 118759604838488) (lf 14698504387) (lf 14698504387)) (node (lf 14093884496544902398014) (lf 6494001601647080685604) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139646432870411)))) (node (node (node (node (lf 548875) (lf 102263910105146) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 1116992771199664182) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 5534653800828964536328) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 7010528451209908797478) (lf 3260675) (lf 3260675))) (node (node (lf 1206973497100812292) (lf 1117012563684425818) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819243183) (lf 1116998268757999680) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701915) (lf 7969741112153366380552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 118759604682840) (lf 3473717) (lf 3473717))) (node (node (lf 10805764245) (lf 1026937269984591912) (lf 10805764245) (lf 10805764245)) (node (lf 11585104751532957909034) (lf 1103478674856214536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731273498697) (lf 909828289194442764) (lf 57731273498697) (lf 57731273498697)) (lf 3244399)) (node (node (lf 14966595743) (lf 9150566939844758159404) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 1103489671583268896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007269) (lf 891795196571336726) (lf 2007269) (lf 2007269)) (lf 136348770959400))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702001000833034) (lf 9150620988537844842550) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 102762974726246480931749908) (lf 7305577260705321746440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293453) (lf 7305766428382346068006) (lf 3293453) (lf 3293453))) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 125351037239368) (lf 12953460911) (lf 12953460911)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 8191327255104513048646) (lf 3375425) (lf 3375425))) (node (node (lf 12416458889) (lf 1144050653250650152) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 1103486371706159116) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 7453223277486374420500) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 1581217) (lf 981886979388424244) (lf 1581217) (lf 1581217)) (node (lf 97926681115941660810297348) (lf 134702523793446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023655) (lf 891813891624452122) (lf 2023655) (lf 2023655)) (lf 1035922481624170540))) (node (node (node (lf 11074117765) (lf 116557292929096) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 9150539925943575281722) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568621060294) (lf 828747002958528520) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3162395) (lf 7453340383171314171946) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 105557411659816) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 8486529211176512684116) (lf 29140480991253) (lf 29140480991253)) (node (lf 59930430971941) (lf 7969903241739952013320) (lf 59930430971941) (lf 59930430971941)) (lf 3195211)) (node (node (lf 14698111123) (lf 9150404810258172526636) (lf 14698111123) (lf 14698111123)) (node (lf 105015911309487) (lf 134702523645972) (lf 105015911309487) (lf 105015911309487)) (node (lf 2105521) (lf 7453376399873705295892) (lf 2105521) (lf 2105521)) (lf 9060024331)) (node (node (lf 29140078338083) (lf 139646433034292) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259987013) (lf 909823889604427824) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007725) (lf 792721502327144480) (lf 1007725) (lf 1007725)) (lf 9060483124))) (node (node (node (lf 9740205138888510980100) (lf 116557293027412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 105559559307328) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52233044189211) (lf 8781370829800298774536) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247))) (node (node (lf 1220741) (lf 1026922976333217832) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 1144039658134208608) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (lf 3211615)) (node (node (lf 103364428988556) (lf 9371810775139363586092) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926223028256) (lf 909809596355919894) (lf 175926223028256) (lf 175926223028256)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267)) (lf 9060286504)) (node (node (lf 30239724216359) (lf 1117019159478976564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663173) (lf 909831586185822270) (lf 1663173) (lf 1663173)) (node (lf 140203773386943) (lf 747687705076613156) (lf 140203773386943) (lf 140203773386943)) (lf 954863185621057590)))) (node (node (node (node (lf 1138821) (lf 981886982677020730) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 8412670160794827784246) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794259) (lf 828739306377019400) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 11610988677) (lf 126450683084811) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 9150620994035402981440) (lf 16040452267) (lf 16040452267)) (node (lf 14967070879) (lf 6494019600652427411464) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 972881980096708670) (lf 3408183) (lf 3408183))) (node (node (lf 10805764233) (lf 119853210615848) (lf 10805764233) (lf 10805764233)) (node (lf 105015911211163) (lf 1103490769484300296) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273269289) (lf 882782499758440460) (lf 57731273269289) (lf 57731273269289)) (lf 3482023)) (node (node (lf 12819095703) (lf 1116987273641721900) (lf 12819095703) (lf 12819095703)) (node (lf 6644342851) (lf 1103503965234642976) (lf 6644342851) (lf 6644342851)) (node (lf 8121147495) (lf 8781559988681230073878) (lf 8121147495) (lf 8121147495)) (lf 94567328546860))) (node (node (node (lf 2483101701) (lf 105562176749632) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 8412580091001303466042) (lf 102815948431523) (lf 102815948431523)) (node (lf 1098997070630109332) (lf 666607518621007880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260687) (lf 882796793409601574) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 1144040758518464614) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1035953265466703944) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 101164197412872) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 999917871512141912) (lf 3522881) (lf 3522881))) (node (node (lf 828750302433935496) (lf 954857684640104492) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956087) (lf 1103492968776024076) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503584176538181550126) (lf 747678908983590932) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391869)) (node (node (lf 2886000675) (lf 1144016568389681204) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1103492970520854566) (lf 14295801989) (lf 14295801989)) (node (lf 13872496543863466164312) (lf 8191210137324945391642) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1144008872681259052))) (node (node (node (lf 13221798021) (lf 9060483144) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 9150566947541339553850) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1108007568620961942) (lf 7969687068957837836296) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293467) (lf 909828291610361904) (lf 3293467) (lf 3293467))) (node (node (lf 12013756563) (lf 136347495333928) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9371981933915436531796) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280612) (lf 8191327221019652587528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445)) (node (node (lf 10805797013) (lf 7822257251347178405932) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866527) (lf 1103500665894404116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007735) (lf 7969903248337021779988) (lf 1007735) (lf 1007735)) (lf 94560953106443)) (node (node (lf 55528894341157) (lf 1117009263874179124) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 134701986414640) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105589) (lf 7453340377673756033056) (lf 2105589) (lf 2105589)) (lf 125353386082356))) (node (node (node (lf 9195012228) (lf 1026937269984591883) (lf 9195012228) (lf 9195012228)) (node (lf 3288719403) (lf 8043735284817523802176) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357895706) (lf 828752500516749320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244331) (lf 891820490707484740) (lf 3244331) (lf 3244331))) (node (node (lf 1237015) (lf 105559559241768) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9150621013826612281444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214755541699262988326) (lf 828753600296828940) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440993)) (node (node (lf 2214846487) (lf 1026915279751938092) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1103469879971020826) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023635) (lf 7453250300183650320406) (lf 2023635) (lf 2023635)) (lf 119855827861544)) (node (node (lf 88858040197222780681601030) (lf 7822257256844736544822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13557596300) (lf 1103490773510832196) (lf 13557596300) (lf 13557596300)) (node (lf 1153061708313116862) (lf 7305703376888051138596) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 981884783653765174)))) (node (node (node (node (lf 1138823) (lf 1026922978950807610) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 8412697182392592056374) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 855785095410728998) (lf 3227913) (lf 3227913))) (node (node (lf 253969) (lf 139646433230859) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1026937269984591944) (lf 1450033) (lf 1450033)) (node (lf 53332690051105) (lf 828759097586614280) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 8781541999571487998020) (lf 3391803) (lf 3391803))) (node (node (lf 14563860617) (lf 125351037239336) (lf 14563860617) (lf 14563860617)) (node (lf 846779546229620890) (lf 134699302060040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500509225) (lf 909804097522712588) (lf 66527500509225) (lf 66527500509225)) (lf 3506547)) (node (node (lf 53330676293649) (lf 9150620983040286703660) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (node (lf 7986798647) (lf 6272640667264605274138) (lf 7986798647) (lf 7986798647)) (lf 94567060275244))) (node (node (node (lf 4630618117) (lf 1026926274868150283) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 102261024423994) (lf 12550758563) (lf 12550758563)) (node (lf 14564352199) (lf 7231799291609604079624) (lf 14564352199) (lf 14564352199)) (node (lf 3227925) (lf 909818391173873702) (lf 3227925) (lf 3227925))) (node (node (lf 2214731789) (lf 864785690750451752) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1144050653250650184) (lf 3959873587) (lf 3959873587)) (node (lf 1892579) (lf 7453340364479616499720) (lf 1892579) (lf 1892579)) (lf 3342661)) (node (node (lf 972878685320429704) (lf 1116987273641361452) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691405495) (lf 134699570495500) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114718439) (lf 792714905257377812) (lf 17114718439) (lf 17114718439)) (lf 3506557)) (node (node (lf 11476967587) (lf 1026926274868150324) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1103512761730449446) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153058410315284696) (lf 7453223284083444187168) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 105557411659787))) (node (node (node (lf 319495) (lf 126452897726536) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1116994970223116346) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 6493974564656153624584) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 7453367408067613327408) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122323) (lf 100060390408232) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 1144034160576036954) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134155788370116) (lf 7453151215494289850380) (lf 134155788370116) (lf 134155788370116)) (lf 3539285)) (node (node (lf 12684845205) (lf 9150422824656682041388) (lf 12684845205) (lf 12684845205)) (node (lf 9371810785588751548590) (lf 1103472078725873686) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1007715) (lf 1071938082557460500) (lf 1007715) (lf 1007715)) (lf 9328558120)) (node (node (lf 94569074278532) (lf 1117012562409111604) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 111063023394890) (lf 57730333745161) (lf 57730333745161)) (node (lf 2089087) (lf 7969885240535582031904) (lf 2089087) (lf 2089087)) (lf 126453166161972))) (node (node (node (lf 352267) (lf 1117009263874179083) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 9150539929242110165056) (lf 3154468903) (lf 3154468903)) (node (lf 122060489244826) (lf 738665112659066888) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457325) (lf 972886383511928902) (lf 3457325) (lf 3457325))) (node (node (lf 1252030385236402182) (lf 119852807815208) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 136902151184567) (lf 1103458883646619656) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407143297191) (lf 7453250294686092181516) (lf 131407143297191) (lf 131407143297191)) (lf 3228003)) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 1103486372645683226) (lf 141300197744801) (lf 141300197744801)) (node (lf 1728691) (lf 891813891356016662) (lf 1728691) (lf 1728691)) (lf 125353386082344)) (node (node (lf 127005875298467) (lf 7822284278442500816950) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1103512763743715396) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 7453340379872779288612) (lf 2105593) (lf 2105593)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 155655) (lf 864793387331960843) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 100062001168438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 134703731245130) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 8191327236412815376420) (lf 3195139) (lf 3195139))) (node (node (lf 1663115) (lf 1026940571136852058) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 9371927879724791709760) (lf 7449600047) (lf 7449600047)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 999910180299456586) (lf 3375413) (lf 3375413))) (node (node (lf 1302679) (lf 139646433034280) (lf 1302679) (lf 1302679)) (node (lf 34638576115739) (lf 1103472077786349576) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108016365720617126) (lf 792710507210866700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539301)) (node (node (lf 10805829787) (lf 9371900847131911159852) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 1103475377931894816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 958549) (lf 7305793441184017317910) (lf 958549) (lf 958549)) (lf 126453166161960))) (node (node (node (lf 1597579) (lf 1144016568389681163) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 1144014369366736950) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632900) (lf 6124985639985762959368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 647179) (lf 1117018061242564708) (lf 647179) (lf 647179)) (node (lf 11215908654132681310224) (lf 1026940568519524424) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1585320401457348640) (lf 7969786148149640167432) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211583) (lf 8781623064364780814404) (lf 3211583) (lf 3211583))) (node (node (lf 12416360585) (lf 1117018059967332392) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 1103472078054785036) (lf 12953559213) (lf 12953559213)) (node (lf 15168258218) (lf 7453178241490100633620) (lf 15168258218) (lf 15168258218)) (lf 3449251)) (node (node (lf 1319071) (lf 1026920777309929524) (lf 1319071) (lf 1319071)) (node (lf 46734143692867) (lf 1103503965503078436) (lf 46734143692867) (lf 46734143692867)) (node (lf 17114783975) (lf 8191102050933888303130) (lf 17114783975) (lf 17114783975)) (lf 1026915279751708679))) (node (node (node (lf 11074084997) (lf 1116998268757737483) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 8043735281518988918842) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564253847) (lf 5903651732698609958920) (lf 14564253847) (lf 14564253847)) (node (lf 3277079) (lf 909828291207708714) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1116987273641295912) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1035944469373648980) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 7453376393276635529224) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 12550660251) (lf 7822239236948668891180) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 1103472078591655956) (lf 140200686117047) (lf 140200686117047)) (node (lf 2105583) (lf 7305793440084505690132) (lf 2105583) (lf 2105583)) (lf 3441023)) (node (node (lf 15235113123) (lf 125351037042740) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 134702523875376) (lf 15503777987) (lf 15503777987)) (node (lf 1040507) (lf 747685506053357600) (lf 1040507) (lf 1040507)) (lf 116553870114827))) (node (node (node (lf 1630343) (lf 139646433034251) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9372062984415078187066) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777877) (lf 7453205256490795139080) (lf 1777877) (lf 1777877)) (node (lf 3227943) (lf 909823888732012592) (lf 3227943) (lf 3227943))) (node (node (lf 1220755) (lf 102259413696552) (lf 1220755) (lf 1220755)) (node (lf 101717107957927) (lf 9372063002007264231514) (lf 101717107957927) (lf 101717107957927)) (node (lf 61029942616135) (lf 6125012663782550487052) (lf 61029942616135) (lf 61029942616135)) (lf 3473755)) (node (node (lf 87971266199692) (lf 864785692898099244) (lf 87971266199692) (lf 87971266199692)) (node (lf 1581121) (lf 1103489670912180246) (lf 1581121) (lf 1581121)) (node (lf 679987) (lf 720658410730946582) (lf 679987) (lf 679987)) (lf 102263909990440)) (node (node (lf 1368103) (lf 139646433230900) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 134705074077790) (lf 1663171) (lf 1663171)) (node (lf 14093884496544365527102) (lf 828753601907441700) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 837769590141796363)))) (node (node (node (node (lf 286739) (lf 954865381221548043) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 1144014369366540342) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698586323) (lf 5903588682303826657288) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7305676356389798494246) (lf 3318163) (lf 3318163))) (node (node (lf 9887652990688889487364) (lf 1144034160575987723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 1144019866924875840) (lf 16040468655) (lf 16040468655)) (node (lf 12913153249393756454942) (lf 8191102041038283653128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 130854232637544) (lf 3506485) (lf 3506485))) (node (node (lf 10134659209) (lf 1035944469373550632) (lf 10134659209) (lf 10134659209)) (node (lf 11585104751532957909018) (lf 134702523547656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273498665) (lf 972878683977744396) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 10671579287) (lf 9371927868729675431980) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 909815093511405600) (lf 1597507) (lf 1597507)) (node (lf 2007253) (lf 7969903249436533407766) (lf 2007253) (lf 2007253)) (lf 139646432772107))) (node (node (node (lf 1089541) (lf 954868683447631936) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 864793387868880954) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102762974726248130400518164) (lf 7453151213295266594824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 1117019159478976523) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 126450683084872) (lf 12953460909) (lf 12953460909)) (node (lf 6913040483) (lf 909828288926007304) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 972886378143219782) (lf 3408193) (lf 3408193))) (node (node (lf 14563942537) (lf 819749693805723692) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244535) (lf 1103489670241091596) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438291535) (lf 828753600833699860) (lf 69826438291535) (lf 69826438291535)) (lf 3187075)) (node (node (lf 1335331) (lf 102261024309300) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 1103489671985922086) (lf 14295802051) (lf 14295802051)) (node (lf 16577781943) (lf 909828290133966874) (lf 16577781943) (lf 16577781943)) (lf 1116987274648551468))) (node (node (node (lf 13221601413) (lf 116557561364552) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9371900854828492554298) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878626533526) (lf 7010456377123196321800) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3195163) (lf 7453367404769078444074) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 4832264232) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 9150611997831264501844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 57731139018789) (lf 8191264170624869285896) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)) (node (node (lf 14698373275) (lf 9371765739143089799212) (lf 14698373275) (lf 14698373275)) (node (lf 105015911309471) (lf 1103486372243030036) (lf 105015911309471) (lf 105015911309471)) (node (lf 17181819056) (lf 7969885233938512265236) (lf 17181819056) (lf 17181819056)) (lf 9060286475)) (node (node (lf 29140078370853) (lf 981901273039798324) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 909823890007081008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007709) (lf 891813892027105312) (lf 1007709) (lf 1007709)) (lf 6442876939))) (node (node (node (lf 79791760605864921497911300) (lf 116554675683339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 1026926274868215872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909840411) (lf 6125057697579801018376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 909831590682116158) (lf 3457321) (lf 3457321))) (node (node (lf 1745045) (lf 1116994970222805032) (lf 1745045) (lf 1745045)) (node (lf 100617327796375) (lf 1117019159478976608) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427854647335) (lf 7453205258689818394636) (lf 65427854647335) (lf 65427854647335)) (lf 3277151)) (node (node (lf 103364831641740) (lf 954857684640268332) (lf 103364831641740) (lf 103364831641740)) (node (lf 175926222913568) (lf 1103500666028621846) (lf 175926222913568) (lf 175926222913568)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251)) (lf 9328721960)) (node (node (lf 56628540153895) (lf 1144040757645852724) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663117) (lf 909831586588475454) (lf 1663117) (lf 1663117)) (node (lf 1153061708850118878) (lf 7305676355290286866468) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 954863182198259723)))) (node (node (node (node (lf 1204357) (lf 102263910301754) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 7010393326728413020168) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 7305703377987562766374) (lf 3383707) (lf 3383707))) (node (node (lf 1155205) (lf 136348502524000) (lf 1155205) (lf 1155205)) (node (lf 12819226791) (lf 9372062987713613070400) (lf 12819226791) (lf 12819226791)) (node (lf 17114587295) (lf 7010528434717234380808) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 7453376426261984362564) (lf 3424567) (lf 3424567))) (node (node (lf 12416458903) (lf 1026940568519524392) (lf 12416458903) (lf 12416458903)) (node (lf 855787295844221098) (lf 1103492968507588616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66527500738633) (lf 7969885229540465754124) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)) (node (node (lf 14966579351) (lf 1144008871808598060) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 134700912672800) (lf 5033746499) (lf 5033746499)) (node (lf 8121147447) (lf 972859989864153110) (lf 8121147447) (lf 8121147447)) (lf 837764092583575563))) (node (node (node (lf 4630585349) (lf 105559559241739) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 9150449853951027707962) (lf 11611234467) (lf 11611234467)) (node (lf 9002984002601856041108) (lf 5903633718300100444168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 7969885243834116915238) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 1144050653854679160) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 1117018059967332424) (lf 3959857203) (lf 3959857203)) (node (lf 1876195) (lf 1071957875511640072) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 1071975465952804952) (lf 3547567) (lf 3547567))) (node (node (lf 972865490509791368) (lf 981879282806980652) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705591) (lf 909804098797781004) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958119) (lf 7453250299084138692628) (lf 1958119) (lf 1958119)) (lf 3416479)) (node (node (lf 3422871587) (lf 954868679756480564) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 909818392448942118) (lf 15369543813) (lf 15369543813)) (node (lf 1693419988264583272) (lf 7453367395972985421850) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 100059182432267))) (node (node (node (lf 1105927) (lf 9328918600) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 9371927876426256826426) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1108007568218308758) (lf 6051252706886319079432) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178785) (lf 101166881767472) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 139646432870440) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9372062998708729348180) (lf 30239992635415) (lf 30239992635415)) (node (lf 107598678058756990325784612) (lf 972852293282758664) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391829)) (node (node (lf 10805797005) (lf 8043618180232095678508) (lf 10805797005) (lf 10805797005)) (node (lf 140200551833775) (lf 134700107366420) (lf 140200551833775) (lf 140200551833775)) (node (lf 974947) (lf 909808495569223700) (lf 974947) (lf 974947)) (lf 94567328481320)) (node (node (lf 88255274378863047984037892) (lf 1144030862041055284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 134702926594110) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105533) (lf 7305793446681575456800) (lf 2105533) (lf 2105533)) (lf 125351036878859))) (node (node (node (lf 1138699) (lf 1035944471588290644) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 954868680561950784) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 7010501413119470108680) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260715) (lf 909834889216999492) (lf 3260715) (lf 3260715))) (node (node (lf 10256632915856606773254) (lf 1026926274868150312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 9372063007504822370404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407143526599) (lf 7305658327697637818380) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)) (node (node (lf 4228128799) (lf 1035922479140896812) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1103473178505953306) (lf 106115691389089) (lf 106115691389089)) (node (lf 2023603) (lf 7305703369191469744150) (lf 2023603) (lf 2023603)) (lf 119852807553035)) (node (node (lf 88859811084653856798556166) (lf 837769592691966006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1103500669115629636) (lf 5302214727) (lf 5302214727)) (node (lf 17249067257) (lf 792723701350400036) (lf 17249067257) (lf 17249067257)) (lf 100064618610742)))) (node (node (node (node (lf 1204359) (lf 1035930175722176523) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929636) (lf 9150566945342316298294) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1744981) (lf 7969624018563054534664) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 882806693175001126) (lf 3260681) (lf 3260681))) (node (node (lf 385041) (lf 1035953267681312868) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1035944469373550664) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690018337) (lf 7010555456314998652936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 7969903274725300846660) (lf 3440955) (lf 3440955))) (node (node (lf 14564139159) (lf 126450683084840) (lf 14564139159) (lf 14564139159)) (node (lf 855786745484361882) (lf 1103512759717183496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040878251) (lf 972854492306014220) (lf 16040878251) (lf 16040878251)) (lf 3252619)) (node (node (lf 1297071879269629968) (lf 9372062976718496792620) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235326147) (lf 1103490771363348516) (lf 15235326147) (lf 15235326147)) (node (lf 17114800375) (lf 828753601236353050) (lf 17114800375) (lf 17114800375)) (lf 94567328710700))) (node (node (node (lf 2483200005) (lf 1026926277485690944) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 1026922976333332538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14967054535) (lf 7305586267904576503816) (lf 14967054535) (lf 14967054535)) (node (lf 3326229) (lf 8781559997477323096102) (lf 3326229) (lf 3326229))) (node (node (lf 3288473613) (lf 94562832187432) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 8412697198885266473044) (lf 3959840803) (lf 3959840803)) (node (lf 15504007363) (lf 7969849198544423469064) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 972878685320413320) (lf 1144008871808237612) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405487) (lf 1103512759985618956) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911023) (lf 891813891221798932) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 12013838499) (lf 1116998268757737524) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 134702523826218) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1153058410315284664) (lf 738678306798600224) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 105562444922932))) (node (node (node (lf 581639) (lf 126450682888203) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1144016568389992506) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426865737) (lf 828750301493461000) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 882802290967740464) (lf 3195173) (lf 3195173))) (node (node (lf 46732801122309) (lf 954863182198259752) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 8486529214475047567450) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134155788370084) (lf 666609717644263436) (lf 134155788370084) (lf 134155788370084)) (lf 3342681)) (node (node (lf 12684845197) (lf 9371783753541599313964) (lf 12684845197) (lf 12684845197)) (node (lf 9371810785588751548574) (lf 1103473178237517846) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1007699) (lf 7010456384819777716246) (lf 1007699) (lf 1007699)) (lf 100059182333963)) (node (node (lf 125355869642914) (lf 1144034160575987764) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 134703731900490) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 891800694129475616) (lf 69826438225983) (lf 69826438225983)) (lf 136348502523956))) (node (node (node (lf 614411) (lf 1144030862645379156) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 9371900858127027437632) (lf 4228243499) (lf 4228243499)) (node (lf 122060489179290) (lf 6272640657369000624136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 999907981276201030) (lf 3178801) (lf 3178801))) (node (node (lf 10256632915856606773254) (lf 6443040808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1103463281693196296) (lf 16711622839) (lf 16711622839)) (node (lf 135805189808295) (lf 8191120057635816423436) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 6375596059) (lf 954857685445673004) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 909811794976522266) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108019663920054450) (lf 909828289865531414) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 125351036780555)) (node (node (lf 127005875364007) (lf 864791190456238134) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 1103500669249847366) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 7969849213937586257956) (lf 17249018049) (lf 17249018049)) (lf 1035927979182309430))))) (node (node (node (node (node (lf 155659) (lf 864793392365174842) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1026920777310076982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 134704670769240) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 8781623046772594769956) (lf 3227907) (lf 3227907))) (node (node (lf 1155085) (lf 1035947767908483083) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1026926274868412480) (lf 11879702699) (lf 11879702699)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 111063023288394) (lf 3391797) (lf 3391797))) (node (node (lf 1499287) (lf 981901273039798312) (lf 1499287) (lf 1499287)) (node (lf 34638576050203) (lf 1103473177297993736) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870067985174806694) (lf 855785093665898508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615)) (node (node (lf 10805829783) (lf 981879283209945132) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 134702523744288) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958517) (lf 7453367393773962166294) (lf 958517) (lf 958517)) (lf 136348502523944))) (node (node (node (lf 1335443) (lf 1144016569262653498) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632852) (lf 828743704423596040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244301) (lf 101166210678822) (lf 3244301) (lf 3244301))) (node (node (lf 385055) (lf 1144039658134208523) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 1117012562409111624) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401457315872) (lf 792708308187611144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 1071964470836527172) (lf 3309887) (lf 3309887))) (node (node (lf 14563844233) (lf 1144039658134208552) (lf 14563844233) (lf 14563844233)) (node (lf 1581245) (lf 1103478675124649996) (lf 1581245) (lf 1581245)) (node (lf 130857051963562) (lf 7453205263087864905748) (lf 130857051963562) (lf 130857051963562)) (lf 3473785)) (node (node (lf 12953329823) (lf 102259413696564) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 134701181108260) (lf 55531042054213) (lf 55531042054213)) (node (lf 2089207) (lf 7453250302382673575962) (lf 2089207) (lf 2089207)) (lf 1026915282369413164))) (node (node (node (lf 13221568645) (lf 1116998270033264704) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 954865382027067450) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005383) (lf 6051225685288554807304) (lf 14967005383) (lf 14967005383)) (node (lf 3293463) (lf 972878685991010346) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 1144008871808172072) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1117009263874277460) (lf 12550824099) (lf 12550824099)) (node (lf 59930162520101) (lf 7969885227341442498568) (lf 59930162520101) (lf 59930162520101)) (lf 3342663)) (node (node (lf 14698143899) (lf 819749696624312364) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117039) (lf 1103473178103300116) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248936113) (lf 7453367392674450538516) (lf 17248936113) (lf 17248936113)) (lf 3506559)) (node (node (lf 1351717) (lf 126450682888244) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1103489672657010736) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007707) (lf 7453250305681208459296) (lf 1007707) (lf 1007707)) (lf 119852807651339))) (node (node (node (lf 1122313) (lf 981901273039798283) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 954868679756546112) (lf 103915460010125) (lf 103915460010125)) (node (lf 2040025) (lf 7969714090555602108424) (lf 2040025) (lf 2040025)) (node (lf 3260711) (lf 8781560002974881234992) (lf 3260711) (lf 3260711))) (node (node (lf 14295408787) (lf 954865381221548072) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1035953265466703968) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103)) (lf 3490139)) (node (node (lf 103364831690900) (lf 8412580083304722071596) (lf 103364831690900) (lf 103364831690900)) (node (lf 35738356162593) (lf 909809595953266710) (lf 35738356162593) (lf 35738356162593)) (node (lf 111830139851395718072385586) (lf 7453223278585886048278) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105557411561483)) (node (node (lf 25841275035683) (lf 1117018059967332404) (lf 25841275035683) (lf 25841275035683)) (node (lf 1794251) (lf 16443179112) (lf 1794251) (lf 1794251)) (node (lf 141304358887615) (lf 7305658340891777351716) (lf 141304358887615) (lf 141304358887615)) (lf 837769595577647158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865384912748602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 8043735279319965663286) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 6124949611188743929864) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7453250308979743342630) (lf 3449251) (lf 3449251))) (node (node (lf 1206988890464952330) (lf 125353386082400) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11745452199) (lf 9150611986836148224064) (lf 11745452199) (lf 11745452199)) (node (lf 12913288357382577569822) (lf 747672311913824264) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522869) (lf 7453367415764194721854) (lf 3522869) (lf 3522869))) (node (node (lf 12416376981) (lf 1117009263874179112) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957843482) (lf 1103486371437723656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66527500755017) (lf 101164465848332) (lf 66527500755017) (lf 66527500755017)) (lf 3309935)) (node (node (lf 12819095707) (lf 1026915279752134700) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 909815093914058784) (lf 4765294659) (lf 4765294659)) (node (lf 2023543) (lf 8191264178321450680342) (lf 2023543) (lf 2023543)) (lf 139647305891880))) (node (node (node (lf 872488965) (lf 981890277923356683) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 7822284280641524072506) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307415701) (lf 7969660047360073564168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 8191210143922015158310) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 105564995961004) (lf 136347495694408) (lf 105564995961004) (lf 105564995961004)) (node (lf 6913024067) (lf 972878683709308936) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 1071965570348154950) (lf 3440961) (lf 3440961))) (node (node (lf 14564139169) (lf 864785690750517292) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244527) (lf 1103490769752735756) (lf 35738356244527) (lf 35738356244527)) (node (lf 69826438291503) (lf 7305658332095684329492) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 2617548835) (lf 1026922976333217844) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1103490771497566246) (lf 15369543875) (lf 15369543875)) (node (lf 2023607) (lf 972878684917268506) (lf 2023607) (lf 2023607)) (lf 1116987273641295883))) (node (node (node (lf 11074183301) (lf 119855827861576) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 981886979791339578) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568621060246) (lf 7305604282303086018568) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3244315) (lf 909820590197129258) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 6442876968) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 9371972926716181774420) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 59930162274341) (lf 909801898499457032) (lf 59930162274341) (lf 59930162274341)) (lf 3293515)) (node (node (lf 120409073901723) (lf 7084387488397454164012) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 1103489670777962516) (lf 140200551866551) (lf 140200551866551)) (node (lf 958547) (lf 891794097059708948) (lf 958547) (lf 958547)) (lf 9060483083)) (node (node (lf 55528357437477) (lf 116554675683380) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 1103500667773452336) (lf 57730333745223) (lf 57730333745223)) (node (lf 893021) (lf 909828290536620064) (lf 893021) (lf 893021)) (lf 9328918580))) (node (node (node (lf 9740205152082650513412) (lf 116557561462868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846773498580074636) (lf 1116998268757803072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 104576584825608357357961290) (lf 6272631650169745866760) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162411) (lf 972881985465417790) (lf 3162411) (lf 3162411))) (node (node (lf 14295408773) (lf 105557948629032) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1144040757645852768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798918) (lf 720652913172807692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 1302559) (lf 981879282807144492) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 1103503964563554326) (lf 106115691421881) (lf 106115691421881)) (node (lf 2007219) (lf 7453232285785140805654) (lf 2007219) (lf 2007219)) (lf 116557292929064)) (node (node (lf 30239724199971) (lf 1144050653250650164) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713357) (lf 1103500668712976446) (lf 13624713357) (lf 13624713357)) (node (lf 1153061708850118846) (lf 828759099465662500) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 954863185889493046)))) (node (node (node (node (lf 1335429) (lf 1026922976333217799) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9371900852629469298742) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728659) (lf 7231754255613330292744) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 7453277330577507614758) (lf 3178761) (lf 3178761))) (node (node (lf 11610988677) (lf 136347495694347) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 981901273039798344) (lf 16040452263) (lf 16040452263)) (node (lf 139652943790238) (lf 7305676339897124077576) (lf 139652943790238) (lf 139652943790238)) (node (lf 3522871) (lf 7969885260326791331908) (lf 3522871) (lf 3522871))) (node (node (lf 14563942551) (lf 1117012562409111592) (lf 14563942551) (lf 14563942551)) (node (lf 855787295844221082) (lf 1103500665089097736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500738601) (lf 891789699013197836) (lf 66527500738601) (lf 66527500738601)) (lf 3391859)) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1103512761327796256) (lf 13356277955) (lf 13356277955)) (node (lf 8523800679) (lf 7453205266386399789082) (lf 8523800679) (lf 8523800679)) (lf 837764098019508268))) (node (node (node (lf 1409392645) (lf 105562445185088) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 954865381221662778) (lf 12550774955) (lf 12550774955)) (node (lf 1098995421161226388) (lf 6124994647185017716744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178773) (lf 891803992664358950) (lf 3178773) (lf 3178773))) (node (node (lf 95668115947654) (lf 1144050653250650123) (lf 95668115947654) (lf 95668115947654)) (node (lf 3557187619) (lf 1144039658134208584) (lf 3557187619) (lf 3557187619)) (node (lf 15369789635) (lf 7231979435594699227144) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 972878685320429716) (lf 94564442865708) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96111964126363120197550110) (lf 1103500665357533196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2089199) (lf 7305703368091958116372) (lf 2089199) (lf 2089199)) (lf 3441021)) (node (node (lf 3422904355) (lf 981890277923356724) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276495052932) (lf 1103500667102363686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1693419988264583256) (lf 7969903251635556663322) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 102258474123275))) (node (node (node (lf 73735) (lf 125353386082376) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1026922976333529146) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 6125039683181291503624) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 7453340386469849055280) (lf 3211553) (lf 3211553))) (node (node (lf 7748434236364146507923) (lf 837769590141796392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1026940568519573594) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678076771388835266596) (lf 8781623031379431981064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 12684894363) (lf 837764095133827116) (lf 12684894363) (lf 12684894363)) (node (lf 140200551833759) (lf 1103466581167652886) (lf 140200551833759) (lf 140200551833759)) (node (lf 974931) (lf 972858890352525332) (lf 974931) (lf 974931)) (lf 9060122664)) (node (node (lf 125905692565667) (lf 119853210615860) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007229) (lf 7453367399271520305184) (lf 2007229) (lf 2007229)) (lf 125353654517812))) (node (node (node (lf 106507) (lf 1035944469373550603) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 8412670166292385923136) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 7305649318299359805448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 107764488405060) (lf 3309867) (lf 3309867))) (node (node (lf 1252017190627065862) (lf 1116998268757737512) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653868811560468630) (lf 9372063008604333998182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526567) (lf 7453232280287582666764) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)) (node (node (lf 6375612447) (lf 1116987273641525292) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 1103475377529241626) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859795) (lf 7453277321781414592534) (lf 1859795) (lf 1859795)) (lf 6442778635)) (node (node (lf 88859811120685952419553286) (lf 8412553067204515938358) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1103503967650562116) (lf 6375989323) (lf 6375989323)) (node (lf 2105599) (lf 855785095276511268) (lf 2105599) (lf 2105599)) (lf 100062001020939)))) (node (node (node (node (lf 1335431) (lf 1035930178205564986) (lf 1335431) (lf 1335431)) (node (lf 10920940888539839889416) (lf 9371927874227233570870) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 46734814781461) (lf 630578721601978376) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449))) (node (node (lf 647185) (lf 1035953265466703883) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 1117009263874179144) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332555800609) (lf 7231916385199915925512) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473723) (lf 909834883848290372) (lf 3473723) (lf 3473723))) (node (node (lf 10805747849) (lf 136347495694376) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 1103463281961631756) (lf 12953559227) (lf 12953559227)) (node (lf 15973761226) (lf 7305586274501646270484) (lf 15973761226) (lf 15973761226)) (lf 3375481)) (node (node (lf 1297089471455674384) (lf 100060390408244) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624729795) (lf 909817292534661156) (lf 13624729795) (lf 13624729795)) (node (lf 16712130791) (lf 7010510430214329516058) (lf 16712130791) (lf 16712130791)) (lf 954857684640038923))) (node (node (node (lf 4630683653) (lf 1035933474257109003) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1035930175722291258) (lf 1417261) (lf 1417261)) (node (lf 16577716441) (lf 7453160220494521352200) (lf 16577716441) (lf 16577716441)) (node (lf 3162391) (lf 972868785957175334) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 954857684640038952) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 9150566961834990714964) (lf 3959840787) (lf 3959840787)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1103464382010146836) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114718383) (lf 909828289731313684) (lf 17114718383) (lf 17114718383)) (lf 3359103)) (node (node (lf 15235063971) (lf 116553870278708) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 1103489672254357546) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445854497302812229816) (lf 828753601639006240) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9060286516))) (node (node (node (lf 1122439) (lf 136348502523976) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 9150611983537613340730) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 7010483398720960593928) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 7453376415266868084784) (lf 3227941) (lf 3227941))) (node (node (lf 1243022085866012676) (lf 100062001020968) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11437512784544503578646) (lf 9150612001129799385178) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1099004218327990436) (lf 7305586270103599759372) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359067)) (node (node (lf 10805747853) (lf 864785691287486508) (lf 10805747853) (lf 10805747853)) (node (lf 9371810785588751483038) (lf 1103475377260806166) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1007667) (lf 7453178242589612261398) (lf 1007667) (lf 1007667)) (lf 100064886702120)) (node (node (lf 125355399856260) (lf 125351037239348) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 111063023444042) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 14093884496544902529118) (lf 909815092638990368) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347495333899))) (node (node (node (lf 1155211) (lf 1144030862041055243) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 981890278326222912) (lf 7449468971) (lf 7449468971)) (node (lf 120410617757850) (lf 6494001586253917896712) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 108864000032838) (lf 3211569) (lf 3211569))) (node (node (lf 12282159251) (lf 125351037042728) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1103464381204840456) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720846534) (lf 765688909446594572) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424613)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171361) (lf 909811795379175450) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007157) (lf 101165136936982) (lf 2007157) (lf 2007157)) (lf 125353654517800)) (node (node (lf 819750800901554310) (lf 8412580088802280210486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 1103503967784779846) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 7453367401470543560740) (lf 2105537) (lf 2105537)) (lf 1116992772206690358))))))
set_option maxRecDepth 524288 in
private def p26090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e40bd8fff1c2e383c6448d6f19ee09dc18380570192090c07e822a9fff05ec03c805b05023ffc7208d77060e06cc064822d01fb03f43394fff8502016c0bd80791ffe0c1c0d9822d0ce61c74321866502a2083c7df8c3e9fff0a040bd8d731932083c7ff4d119c5a395c6d88e4b1976344413a80790366083c06082431efe08a27bbcda318a236a46738da700b60a04107807704863dda801cfb50459400619083189fff03043344ffd892e3fee209847e8be714dc2fb85f29f6b3ed43284ff980f20a0416b8d77187e35cc670820f01820c1c0d982431efe08b27fbce53041e32b27face2105ae35f27f9c72d0c953fc606280f49fdf02040c880b68ddb061c05b46338372077a246c0ff01ad02ae05586330e1a1bb4246407380be01140394fed8c6602aa7e9c0c702813dbe02d8fd2811b3dbc0464feb86ce06727a3c3951e8d3fa635e861683ef07dc0554fe784f605427f2c6bf0d971cbc3654fe381060a1c05b4fe1816e01fc0b44fdf80c60a2405b4fdd805e0232318cf870ce501b605586311f0e01b207bc05701ed3f6e116800d028118b631680aa83c7078c0fa47178e6a1c5c2b348d78662235a7ecc057041600cc0344337860e0cda301c6030c2d3f5e05f820f04ea19a27b1c057006a0f640354f3981820a961b382a48a6717742994683813209b2334c0570d061bbc33481f3001a000c79c468380ae187c3238f6283ef1a0c0fb4fd580ae03ea7e9c0c902f201ec18382d702823efc7e8cf5b0c9d3f3e37786768d4f05ec03c86a69f9b07740ef8fcb837609aa363c6a90d8d1a9e19b81410d4e1bbc3294f6f9ede02aa7e4c04b04be3f1e0dd81da8c5f18bc0554fc59f5a0db27e1c65903393e267c4819c9f83015c05c808900d63e1c3134fbf819203d2113c307044d3e8e2c08fa29f7b0a741b64fbb86620da27dcc7430d371cd434d4fb79eb619627dac70d0ce93ece0448fb18cee1bbc3154faf84c60aba7d6c7230d5d3eae025816a9f530a240ff4fa78ba21c8439a87328cdb1c4c3364fa583560e1a308c6110db13e8e2c885b49f4308a479dcf3b0ce53e7e3a186e18e6a1b8278ec5950b6a0b7410883688d333c7434c47238e4a1c8a36ac7350da93e762c382b5059d3dde0d98f7702a13e6e1b48f219e421a627ccc2b505993e5e0c783629f2b14247654f9385760cd4186473f8e821cfc7944f838b0e0ad47c14f9180b618cc33380ab0a5a07e27a2c22901563d143384f8f8e5a19ba7c6c71d0cc93e2e0ce8f7d1f1319647c3c71d0c353df602d820f1ef93e1602c80f69f070b34788830c9f031d0434c4f5f8b0e0b3479385b48c4b3d7c3124f7f8ce23d7e7af82a29efb00c40344ecf8e5e189233ec67d054518562b385d11d9e1c522f1c6150bc53dee2c086151e513de603d805b03663d9c7bbc2290cc63dd639786708d071a0c3324f7380b63d9a7b8c1710156022c7b7c62d0e5a188a7b6c0bd049a0a8a7b5c041008605aa7b4c63101551b0638e86c09ecf06cc0fa4f65872a0f0a7b1c069000203d27b0c6251ebf1cbc33f4f5d810a02da7accf5901553d6e38e86429eb3190c341c71d0c611826055863101fb182432180fc8c1b18343414f578096076a7aac72d0c7d3cfe02c8f3e9ea7016401980bf1ea301a4798c0ab1e62185a7a7c70d0ca13cd679a86609e9b05e407a46038c0618fc07b4f4b8e5a19827a4c72f0c991af639686bc9e8f02ac31886090d820ef27a2c72f0c5d3d0e1bc835e9e8319540cf4f3f81923cf605586311e77182432180f69e7303d40348f378c7e3cd639686169e671cbc31c46358c1a19a20f1c6690156183431a41dd83ba005c0f140d1810203420a8c1b303e5034606881508cfb02ac33e8f318e5a18b2797c5910bc23b0c2d94f2d808e3b7a30ac73f0c2a1cc639885d09d8b02040a8435d8b223b121adc35d016a0d6a34bc5f70a7617ba309c6130d2d3c4678886988c2318443944f2b820e0bca794c5911e293c2678486989e4f1c84343c7350d0d183e391860f0d5e0da2792c29b06d116ee2c485fb0b753c8e2c482fd0bf616fa771cee300553c8630a86aa9e3f16642f14f1d8c2a1aac1b54f1b86d60b7c78cc6ab0d231d043484f178b1a102c23280ed08653c562e285e28d131a241b5860f0d5d3c4e39f8f118e821a12787c2cf1dcb174477286888b6f16042db4f0d856607b416e47198e32159a36bc7250dad3c2e2ce85ee8dbf1d0436f4f098e821c7a783c5890b753c16307869505bd3c0e39286889e030e2477fc2ab016d3bf62b58ed29df70a4411e4ef989421c8c39286f289b7162c26d4ef78bea16f277ac59906660b7212ec1bb04ba08f2779c32106353bc62d085c09ddf17e419285d89ddb01942d583c69dd71b0c322c70d0c893ba62c184d91dcf174437f8ee58e4a1cda771c1bd037e15f22e1c5a10b75129624584a488a716242e1444d88a615cc2264ee180ca0e5c1e34edf80be01ca76ec05f078d3b6e2e883690e661cd43564ed98ada3b5e19485d89dab15b4769c3270bb13b4623785d10dbe3b3e3a087309d9b070411e4ecb8b0216d42698ec98e421bf639a86fc9d8f120423840d5819e03540b34ec58b6a1784761c71f1d831d0439f4ebf8b02146c22f85b89d7b16042ca85b69d77103c208802a9d7316042db855905993ade2e482bb065a0c2a2d9c5810b65) (q (ReplayFast.packedGroup 6 0x388232fc65f0ce5100634084008e8302f4312c62501111cf61098e648d4b16bc17b46679eea1a9217ac6710cce191433742ef85de15d417a453387fe14ca39dc17d1e7d023603b808c83c7016c0f141f780b607da2f1c5c50bc51ce61418f908e6f02ec7b8473582e63d4a113c07b044d1cce1fb8f648e5f17147bd472d80ee3f021aec5c506b9170e2c485c28e4b1624778471d82e63fc238dc065016d03de0b980f68e3305cc7eb471580ee3f72389c27b1ef11c462e48f828e1f17247c9470d8b8a3cba384c5c51e3d01a602b806880df015c037406b80ae01aa038c05700e111ce2e3847288df171c23744d58b06135226bc58309ad050603c814083e7016c0f9409180ee0242114c07b0451050e03c8142877f01741df408980ee02221f0c07d07c10ef602e83bc878701741e143c180ba0f020fcc05b03f107d602d81f481f3016407c40fb80b203ea07ac05901e90f7e03e83de811701dc045408f80ee023a167c587059d0b462c382d088531614214442d8b0a10b2215c5850855109e2c28426859b161c166422d80f608b22dac5810b69177e2e285de8617172418544758b8e11d2238c5c708e11c1e2e38ec686231724188430f8b920c3a186c5c9061916e62c085b8884b161421245e18b8a17822f2c5c50bc913662c184d889a3160c26844d38b06134a37fc7250e311bde39287068d2b1c9434a46c98e4a1bfa340c7350d0119e639a867889631c7425846078e3a181a32fc71d0cbd18ee38e863a8c5b1cb431646018e5a180235ac72d0d911ace35a86b28d471ad4351468f8d6a1a3a37ac6f70de91b9e37b86e68db31bdc36c47018e261c2237dc7130e01182e3a0860a8d531aa438846dd8d521b7235dc6a90d751bbe377870e8cb71c3432d46058e5e181235cc72f0d711976397865c8ba31cf42e846d18e761742340c7330ba119fe39c85d08cef1cdc2e845678e36159a305c7150acd12c637d84b088031b44200400f8c16003a303c607001d1816302800e8c031804007464d817e015c326467180b63f9a337c0c900b23d32150c171054119860318fa88c97161c7cc463981063bea30dc5891ded0976041825c89bb162c26e41ff80c607fa103c063040d080e03182028403018c100420580c6081211ec083047918560418ecc8867163421943c780ca0f1a270c58b09c1137e2c584de8873163421c44358b1a10d2218c58d086110de2c684368b7b16242de45c18b1217022dfc5890b7d10262cf85ba84570a6405b40fd81fa08ac7168e570ce2374c6d88e4b17da2fac33b8cbb02a2350c0878e6c82a3083c0618171036601e413a805b018e00c47be86170c32186c396872f0e3a180432586610cde18e432c800f0542050c7b38151045203840cf84af08120c242cd8245090a185233bc1191cd919c608a8e6c8c9b3e240344367847e076a115c0fd045636a470b8e4100f205ec1838281036608b433b86ef0ca6394c150810f1a710a8603c8fd284570a8407e822b1b4e383c64c817b0c9a371c1b386711a6a043c722467b898200aa338c0c11f15193608a8e44866f1a2c152c7130cf508ae15080fd0c9a08ac19b8c511b2e0a94692810f1b590cde0d9807b04ee0c1c19b822d0ce21cbc33f8681021e373c6568ff71e711a0613b8dfa845709dc6448da31b8603040bd830706ce08aa152c20f018209dc7be861b0e3a1a04152433784ee06cc06383369bf730b469380c1041e0a92115c22b0339193603d8277054203f432681b3022a042c6fd871d0ce608b41838dac9bf7186c6568d819a7e1a9e0608f7c8ca30c94134464d81fa0454710463f843638ea150c0fd054236a470b8e41050206cc19b80c7021a34e2150c0fd054218fc08c8e448c7f18fc08c8dac8c7f06cc13b8337018e04640868d3e866f01ec0bd830720060502150c1191c4108ae03d865b0cae1c3439786750c9a3f6a07ec0fd045638b472b8e4b1b0236c4064817900f20a8412080731bf50a860d9827500b63e82115c22b1b52385c7208f6f1aed08ae11582a11b4e35cc0bd86510c7e1cb432a83371b8e190e0618fea866f04ac72242a18542357c19b86430186365a321c2d702fe0cdc6cb83671f861c746d6805b0c863fc4332c1251a490cde0958dac854306cc03d805b04ee05ec183822d0ce619c438e872f0c86199432b86a50d4e030c79d82d702a20a8419b4f3b9afa04ac6b146a782f619446be812b1fd6358a328c17b00b60b5c7df422b9c1e368c6b7817b0ca23cec0618dc31ade0324183807b04ee08ac14f86a702563fd279dc0c91d1f016479d46519c1e35bc064805902f60c1c03d81410c9e193438e872f0c86195c7df8ff502563fac6e140fd81fa19447168e571b6232ec6c0820f00b63a3c7abc0c902f2185c396863f01ed3a3e0608069006a0fc474746698192180e0bc80c100b6180c7be465181fa19a470b8e0f1b4635bc03d830702f603240a0830700f609dc328870d0cea08b411581ad036208fc7ab8de89a23057c698466981fa0a0433482d71abe35dc61f8d7300f2083c0608307036608b433886770e5e1bbc33f86531a220a946b14d1182f601e40af8141018e3482334c2811ffe31446d48d5f0182083c0bf866881fb344407e8f771c2e383c6448da319ee09dc03d8307018200bc1218fb304553dde16b8ff91abd03f66888f771a22) (ReplayFast.packedGroup 6 0x6cc139804101fa0cac1ce80c300e22df45bf8c5119a234940878d5f0e3205cc16a8b8d048a0fc46da803500d2185c30e8f8f0cb604a4116819f1b6e0c3424f84019f021cc2038c39d0726179c5cf810f02e2030c02d827300f619a412283f100e22dac5b38d871b223d8c30b861d1e9618b432d81291ee6067c6c684e909ce127c24e840080e3030c0388d471d3d01c606181291eae01c47b183db1d392e7e5cf804b1a4219a26a3c0351a573d5c0344ba187b601c431fcec70c2d0e761c981b304e6010407e832b073a31446cb8ba1024204546928d5f00621a9c062863e99db083c1088cce99a306cc13980310d4e2e8430b86191e963e3c79981f31ee608b42cd871105760c3434e80df0d2a031416f463f8c2e18647c78f33045a1c4406f4625893a067c7db8f848083010476f43938546368a1c6c4e70456399a16cc61f018605c40cc82a30366016c139807b01fa18fc1f881670baa0c8c16c8f6903c6138c3128d3f1cea3b74063803f07190b665c6824107e201fc061827319da3a0c08d81710366016c03d8bdb17be34fc73a8d7d018e00fc17a82d905aa2e3c169835b1a563a14668819f0cb218ec30383931aa534ae2f5854c99db017c0cc8457026e064c05b82990a992ec621180e0971b030c71c45e781fa0a8c30f8ced021e030c0b8805b04e601ec0928c3f0192179c79e45e99ffa17a42ec45e79762043c61f80c9162a06cc1398163171e1764181837706b6179c2f48b8c9a4f18b47a0438d871a181a676c0c302e206cc02d827300f633b46168bb1018e2e3c725830318f2012c33a82291a4308fc7664cd1891233367c28fd1028519d60b886730cea3dd47ad8f4f0cb618bc0a1819f033a12241b28ccd06b617ac66883fd1f0a33142248c3e99db01fc0b881b304e604640988ced045209040398d2b1ace380c06383f11bfe00fc21180e1197732ec31b4ced818605c402d827300f619cc33a8f751eb63e347a7865b0c5e3dcc67680c7033e050c2448d21032e3e146c74d2180be02dc14c8f851b26139c6c84ced9e5e34825d8c2d305d20bd461f4b8d999a0ffc668461f85460e741088ddf0c3e1c4e1088e868c3f0844107812b199d183600f81da873b0a8c0d9839d0182187c3068ced0486370a318c1b31e963e3c0f9822d05a60c0c1ac460d8c3e0e7406082a3036609cc31881211a16090c017860c8cd3030471c46318c3e0e741518631022a04bc389824319b619a46704713836609cc389822909c619cc7c38d468c6306cc1398d0b1a7e090c35386310451187e30f839d171a373c060810f1ac603240bc83f11bae00d46d84b8f82823ed41164b8d8c3e0e745d08b8f171a0a8c0d9805b04e601ec79c8d268c3f0e74151815f176236ec31a861f1b0136ee5d88ba1036609cc0f98f730b3606cc02d827300f62f6c5ef8d3f018e1a9c01886170c3218047c78f33095e08b4184c3091aa7037c78f80e09763048408a812f1aa618d430f83f11761354e5d081b300b609cc03d81f31ee6166c2718d470c2e18647c78f33045a17241848d53018e00c406f860101c2161c32584af1de1354e7aa8f371a41351e06086a700e22ec46a983d11dc2352a5d8c0c10d4e01a401a8d4697430304139824117612e7e0d9805b04e601ec6dd82411a562e7c5d08f39818e1a9c01886170c323d2c7c786011e6607cc7b9822d095e037c070859b06123c7e3258ef1880e182c3424dbb818206cc1398bb1045234ac3398f870d4d189674384e91cf10e761ce80bd0c4a33b460d80bd0256342a312c39d01360a8c3128c651b7606cc1398241045219cc6e78f5b024a04646938ef11ac53a265ee8e870bb2139c6e98e889def169c2f64ef1818e3e121cec2a3036609cc778839d19da319412182291f9e18ac77b8ced1df6349a1cec1b304e60e7460d8243045219cc7e78f5b0c563c7c0858c3f1e6f05e4797c0c91f093c7e60d8efb18590e7608f812b0226342c12181b304e608a43398f5b07393bee01b80889def04946e74ef1854606cc3128c651b8609046ddc0731b753b360ed81bf0a49392e0d982730482392a31fc32702cd189615180fd0c7e32b458a818906ea058408a8c3f05ea0b4c3124e398366370e1398e4a8c7f03f4151812b0c7d35be77384d68c7f06ac0898161031235f417a82d317ba18962ec8dd30a450e7669f8d7d018e05e47c242a38c4a370c151863f07392fae7ad80f6800702240018228854718946e18beb05463222698c0890c4e3e1c03442a39c42030c1518d31021e35bc0948e391d9a185c03883db1c753b360648ec79eaa03da5dac397076d2ec60d880330c1b08a431880688547015c0618171176a2ec4139807b018e00c403486170c32187430f8ff30c5a3ccc32d860d028603840cf84050906122423786df0e6209141514beb8c4a2faa747c12502c937a60448fb104512fae6e1863f9c4205c408c8d6f019218fc0398de88c7f09cc12081b11d1e08a2312cbeb0c7e1892736c62719ef3d6c7c246259c4233dc05e824304e604ac644802f0c49395e13981b11c973dfc1144dfb8ba21acc1b5463f9c4204ac1cec63f19110e6e1ce839b0af934460348f370cdd2fae5f58c890c7e34447104dd38532179c1b04d1197d632240608d11022a35bc01880c702f236c60348d438c2e32ee7aa8f8497db1a443424beb8256))) (q (ReplayFast.packedGroup 6 0x41c1784d8f846e3bca6c6c48708f535de25a851e9ac30cac18b4d5d81da21dc22d80d91ac20364076887708b636346bb88870942121c6c787210d361b5421385651ab936461f384789abb01e403d8d5c9b1f100445880ed10ee116c6b94d8d9aee104c4434d878b5e041c232844e9b07053423d4d81897200aa239c48b08e535f603c807d0806103423a88869af31b6439485b69aef01e403e8cfb080a1b8c36b84269abb0c446ae847a9ae716442db4d678e4216da6b1c5ff0bb1358637886f30daa1c8c21385570b6d10062fb840081e303c421b44b7897212dc0154d5f88b6109c06c816d033212a26aec14d1039354e0a68d47882611ea68cc07900f60c8468c44018802224a6a1c2a9016d34fe19085d899f7120c67d4d398a7e02da69acfad06d5153e0768432880310042a7881d064617642b5858b113e14a43d485370aff08dc290454f8802173c2d3807900fa01dc03d854f113e14a43d48537065202642f685ef0bb22ccc243832b07ce0c3c44386a10dce11ca2a7c54f10ee10042e7807900fa01ec3ec82b506221a8425a85370dce147c67d83e7110d153e20085a70b1a176419483230f5214a444f83b1096a14dc26f85ef0a420a4412e440180f201dc03d8401090a21dc2c685d906520c8c3ec87a9103a0ad4188857f0d3d100620088870a9e207419185d90ada0534248847a9a4b04a40b347838ba2154c2db457f854a09540e687828aa312d426e454f8a9e172403c807b0fb21cc415a8f810621153e2c387d88803171c2d3807900fa154467d847308ea21dc243854f0b1a17c42ec832b080234922a8c07900f61ba436f86a30e6215442bf83110bb20c8c40e4d2b846e0c52692c07900f60c8c187881c9a4314dc2f74d19903a1f64685c2b50621340e7d385b699f7101423a4ced85220c4c7cb46c580b61b1436086351ed200240fa4ce780fa0fe43164ce1864e3f8219cc3070671336e02781de99a3336c0bc8cd099b7336c6ae81811b65336e0bf817b03063582668c17d02f6360a5efc03700b202ec044871d17b73d543114bcd9af20f4c6ba4bcb8b16077a5d0c4bb0a3d2e7e0bf82d701e9000e7678f7500052e3e1208e56971b05842ec467b898619ea5bfc20b0ce11cf62d485ec80e31cf40384b7d881610c25b5c329055d1cf62a485228e270a2c1bc82ae83e706bc7ec8f3503e51bb60308193016d1aa61be85d88cd7151c2ec466982c2180a332c4b509b5197e29b85228c3f0d7c1b083230c3d195e03086ec8c5717e42f74625860e05ec0a0461f85820c6a19fc33f016d180e2a585d8811f0a2c04745e9832e08aa257c1b10452197c0ea439d89761492047c197016d01c6038808f1ca50c26354866a85b3064c030822a85ab067c0458ecf0cad023e038808f1c890a8e1cd83b6845b09d4273853082c712d429240fd8c76189a047c2a3036609d407e824304523f3c31580bd011d03f60388dad00e2342c30f82a300e203f41168cad02e20b5416c8d7d0326083c061827502c60fc473a80350c9a01a41b286171e9619c47b982d31d110b6610780c31eae01a401a83f11ce90b565ed8bdf02a234fa116c07105aa08b416a80710c3e058c0b880c901fa030c0938e830c4a3a140cb8bdd0bd10b5615180710e260b62116c10d1af901c603882d51c2e36a47208d03061237240b880bb1d1e328c017822d1a72043c6bb80c90e7a36c2184ce411b52340c0958ca3045a048469c422d979a2f2c39e80c7005e02e40d9807904f6016c03486170c323d2c7c786011e6619c47b98229045a166c257824706110b5603880fd054609d41ce80c305aa369c67381b3048608a43398f870c063144107802f00d1180e13a8da719ce06cc33280c3006e180a16ac2d50cd233ec017820f01862d9e0348b358c322cc6767808a8e330ad4185466984ea06cc38c802f0cd11c665988b3502a2336c08781291a32030c1078ce101922e8468d46318c963c4418542d585aa18c464c42d585aa1c643188c1b187e00dc0878c2c8e330b540d9819904ea19a46708675821e059216ac1b304ea016c31880c902e201e40618c1b048608a45c7830305a918c609286308cd3030c301463183320592301c2431bd10e761518071073a369c6738d970366090c05e812b18a2083c6e1439d854601c430f8cfb1b8e04ac64c820f017a0e7408a8d72873b00bc69543759eaa3cda151cda30546383a038c0fd008201c470b8da91c82328c1ba8dc90e7a0e722f3c02903bd12261668687080f1ab41b4439d817e05c403c827b0366016c03f832b073a01a430b86191fe63d2c7c7862d1e6619c47b9822d0576166c2448d7705be01840c9810f0d2602dc69c86e10532031c0708e670c02050c20383ff090611ba244c0c91b610e7601a839c86eb39040af8d3900621cf41ba438d9f0a1914007437586ea39940c4827b00fe122403786171e9618c47b980b3071912261ec839d87e2396a038c04101fa01c47078da719320e7469a810f1ae605e40648e4f021e35cc0608d431ec60fc4726439d8182369c03c827500b60cac0638031073a371c0b886a70c2e186430e8ff30c5a3ccc32d82a10286037c070819f056a0c2c202848309121a84373846e873b369c06381150c0635ca1c9c6170d4d01c6020839319da01c2133c2670bb10b5633986751eb60b4c33740718726) (q (ReplayFast.packedGroup 6 0xd827ffc7211ff31a1c1664ff783a2192a763cec70b713fd616b86089fa717fc76940fd811603f40704fbf8c363f4a251c485094517f61918fbe85ff0bfc2fe46bd8902178a2dfc6170d7a0ef217dc5a305f616fa244c2b309113f867f082e29fe30194031805f190e379c10a8e149fd7019403084509fcf3a141664fe18b423f5c2fa8f069faf02c403280611fae125a7eec4670b7716842dd4fdb80ca018420584509faf104c2284fd3816602c4031806105de168c17985bf05820d7a7e8c3330e123f3e1b48fc38d661d227e0c209194d2cce1948b329f7f05340b34fb780ca018c29d85049f6708446384fb18a6e15327d4c341063e0e227d0c06300c20d3c16082f68c37167430d4def841e082c6f74f9980ca018c25985029ca3019402f8cab041e39427cbc06300c20d141774ce18bae3382362c2750d893e4e13a81e29e3705e40bd8f1a9f230e3c1e483bc8a4f12ec2934f8b818e050a7c4c5a90bdd3e0e1a084911d891b3e1f085310dde1b3a7bfc3230bb107e613d81f8999b05e40648ccc9efb34d42dc4f7b827e0c326aec31f1ab91f4e7bd877b039a1f4a7bdc1d3039e1d5a7bcc7210dfa13427bbc31f0bb13dce29d85a50bd93dc62c985b29edf16bc2be4e438aae15647214daf8b520d146d74f678b2216ca7b2c561083e135a12ec4b502c6097428f4f5987ce0fca7abc4b309b53d4e240848b08dd3d36194809904d53d0629481cf053a095a79fc33306d50e7604280830739399e2c38e669e7b320470e83cd1c3d3cee33b8f0305993ce6340855d084d3cd619586978b4a1a5a797c5ff0a993c7e042808108f93c1601181fe8acf159c778c6d908493b961938eb89d9b14d42a64ec78e421a1c7ce4eb98b1a358a74ec2cf0d1e1cac2db4e8f80fe004c041802303be09b2744c4d31d0b1bec3454e8385660b3a737ce6f0efe14243c24e6f8a22145c4504e679dca192a72fc7210d0e192a3ebc7d7039a074c3bf47d78eb6073c3eb4e47880a109a721c4270db70b3c34786da9bef0c9c03f8081035605a26d7c5f90be1343623387249a0f0c9403f80130106008c7778ce1979609b25f1c67f0df61342423c26d106f004c01181de90471e4c2da480f810a020c32f47978b2a1e5a401cf050e891fe63c982de8fdf1a3c72f479785be16dc3c9c6130e5519d6245847088a702140408ffa8497092c079807f0102399c33a84530f721e4c2ea87968f7302b4057801b01020d640d58ce08f271e4c1938fa48f2f1ee40b447939e2e200c3c98329101e2f542ec479390063c5c3f78793105a116c41b47938b2a0aec03f808301020cb43cb8e431a0e0b7c0cc86930d2a059434386af01b20da416782430f251fbe78b87ef08b61fe2407c80f08b620b419687ee901f20dc19687f89007020c0408daf1c8e0c1c73747978b2a0aec1968f1a88a702b433a8e67049602bc3cb85d506520c9c1ac84528ceb01fc04081150ce9114e042807f0026020c2298803108e1ec41968e431a0e091c7668df68f2f01fc04087970f73042c0b5479780fe02040b4424b80fe0204733824b021e042c3cb882308a617540b4479784961ee43f382b301b23c5c40782cf0d1e1cac75e845b1029092e7338f17101e16143f3807f010602040b28115102a121473a85d506521e5c229882308b63af46868e4717c61c8412586809ceb01fc040816a9ccf01fc0408111022e0592732c81d084917f62d085bf88ce17f42df4e5f8e5616d272dc28f0382080272bc3d90432133447f4e538512394a0e1c1c3038a15f2729c1b90401180602d81af0c01393e1c082ae87f30fe41ca84eb07850f0627583c09c9b01f41fb862c9c9702f40618c0c9c8b062405b4e41831602da71cc36b0d5a1abc34387231d711cfe39f871e9c2f143c75a8e3f09d63ab2171c06100ca113216dc2db0ab20b8a701c46d07bd05060bc80c9028137fe14583589bd302e4017808a976300fc5d84ddf81060a4405b4dd780b23cf26e7c17919ee193c0a04dc987220e3c72f4dc782e63d6407d4dc3831e0c4c14883588c730c4c31c46f3890a128437886f30daa1c8c21684270796155c2d94db59e061aba6aec33b05820c5268cc3351d7a3b0c78a4b33813205b2458c28b06c522b676085de913f12b4269485d8dea1d1a200c89f080222b42fd885c913f100423388ac84bb0a4c12e48778b1221da449c39f078d221e04c826e90ef17ec2ec485d8802170c456483f85661a3c166481d8db21b423ecc48b0902128a3d4c40d0865100620087211b69100634d881d0fb2227c29487a91a32173c3708d5d00fa01dc42e888707ce10042ec80991665100634d8d19080222c403c807b0bfe20fc6db8dc290bb1004458807900fa11cc449481d91261a6c37e87d9113e357403c807b1b8e1204242888710ee0f9c205847f086e05341d1881d10ba0c4428a856309a1371e20088b10b02171434047d98fb2224a6e1c81d1b770cc418747d98fb20e8c3324db7813235f60a6816a8fb335746da87210dc235f443b848508b61b5421285650d0e12d426e81c7059a1f626becdbb1afa36da6ddc481110e10346dbc3b1086d36d642e840111621644449845f0b6d36ce08385af08a936c62d782f09b5b0acc19982de9b53102c2194d5d9aba03b443b84851125369e1d884de9abb35744494d978d3a3c0c7ce4d938b5e) (ReplayFast.packedGroup 6 0x84436246f3843e0fec1f883eb00c6018402a83d31d0e35fc7138d0f00fa060405c86f300023952379c0631c4e01846bf83eb1d0e01542a48e8d05061bcc1fc4c31843e30be24382e296fb16d479382ce8003030410782750c5a375c30b800100d121d643a8e9707b63a6243ac3d710e92dae1e683d307a23a8a456c42f17e907ce10581f2913b0a6c1078ff0911f0b4c1b047dd8e7e3e8a3e5c50f0f0114161048f92887f1674783442f804200442c6858b076d10a60a682c1062d0eee2d48fa086fb120c723421f843e3f7444a85050776115c1be88910a1e164c2d987210d0e1b5421783cd08ae119443584290aca0b3c3e5442f843e0df44488fdd112a143c1dd843f00be04a4659437d8776087c21f842f1fba0df239bccb3079632a21bec89500be04a41be8cb2885f01940108011025235ec2179011076d0eee1dd821f1fba22547bb88910a1e1f72276cfdd112a13b427585b3200a1c7c45688988777141410f8fdd112a017c435845d07761cdc3ffccc30796335239bc21f1fba2254435845d00be0eec669850500be0fac665806300be322c66a8e7b09d222421ddc21f1fba2254435845d0a0a1d3c21f806500c60154010801107a61fd41db858b1b9a38fc759889107e2385c1dd8d1d0a8a152401785d91cd204840ad82751bc21cdc6dc47f587a60f347514505843e3f7444a843f00ca017c3fa87ff10d611742828cc71d2e21d61ec8eac8a0b019402f85048fff11945be87f5843e3f7444a843f00ca017c3fa886b08ba1ffc282c1290246141465547ff9fba22540328ead1bb6143c44847f5843e10fc7ee8895085e0ec444785150fbb087c7ee8895200a3f6c3e588990b5e3e8c3fa876f8e421a1c741443f887e087c0328d4f1fba22541bec50f06f910fe10f806300c210fc1e683d307a2355c6a48d411a66348c6ac874f07d60fc46aa8cdd07ea39ec01780b9112213ac6948d5a887f3f7402f8063184a087c44a8c3309d20df628a88912022223a10fc76f06fa087c02f8c2f00c63094618806518563f74010801108ca10fc61983cb09d230a41db8f9916d51bce36186c10c8a3da40038f84843f0df43b7806500be087c6558129198d0df67ee876f01620194031806100be115c22f84591fae21e4455844d200a3f6c24b85af0f521ffc10f8c8703da1e1a10fc76f1fba0df4379845708be0f3c22c8fd710f222ac7ed87dd0b5e1ffc3c382d103da1a2c336821e8de71dbc02f86f318ce32ca379c76f1fba018c02f812919a6322c65783cb09d2330c1f58ccb1cf622ac379889d076221d2657c76f00be3352633c05f0ede32bc0318c811fba008400883cb09d232a421783b720222dae45586f310e90df63b78fdd06fa3a4c02f8b6b195e048c62e4b6b82520484633437d8ede3f74031805f06fa15245b58cb3191e329c104878708be04a466a4b6b838e0f3c65a820d16d61e1c28a877b096712cc26e4cb580c6017c645812919010df6032806300be403465a854b06fa32046598b6b89d2371a1bec12906f92276287851511390df602f837d0bb22c6c1e78b1686fb0df40598b6a996b018c032900d1fba017c65a81291d561e1c45585131f833f046474eab80c60194806805f08be385c66a8c8b1b8f08343c04cb580c6018402f8c81187232d464d81af02e60ff4275820901861d2c7c94d4d99ce185a3b7cd4d0ede3f746e38eab02523acc6ed8fd788be116443c8f778b563f6a759c3cd07a23a8c75983eb1cf63ac2755c3db07a604a46edc0651d563edc2d58fd69b8f35343b780651b8e3ddc1ed9003025204846ed5003825202fc1ec83db00ca018c71a8e9704260fc468a802f16cd3dde7ee90091d27117c22c80ed10f13a2e2ff8f769b8f35343b783cd07a60f446e381291d45371e1e883d31a9a1dbc0948dc7024237826e3c3d11fba1dbc6a6812907a60fc468e80b907d63ac41fa807d180e018c71f8eb300c23a2c02a901709d6371c75a8e930a8a17ac2ec8fd70b5e400a80bc8ab0de603b443a4e8b825236526a6c76f00c635341e683d307a234cc6a483eb07e2355466e807d07ea0e5401780b91d16356c7f2c28309d61b3a745cd5700c2348c0318d331a53152469d820f04ea3a2c0978d289d1701540b98f509cfb1a1c1684e7b872a0fd405884e31f6e125c2348fe5078535367ee806500c600840088d2f1a9e0f6c1ec82131a9a351473d8781202211941db4e7b8a1e1e1a73bc0651a9e018c697852b09ce40343c0476f80ca1dbc69e83d31a811dbe3b7812300ca37366e683db07a239fa3b7c06100be1dbc09d4dcd9cf60f4c7454d7b9af60f641e68e7e9af739cc1e98e768edf115c232850507a61dbc0318011003e389c5f3820b041e37e472a860304c2076a3b7cfdd0f0e1bcc3b7450580ca01846bd8e7d1b9a10fc05f85051b56032407b86450c3a3944034802f006a34241f88e729ca301940318e1f042639fa282c15b00ca018c70f8bd90bb2180c2a28e7f0a0a394474084e70f01405603b802f0116189c3118f871eb618b403481eb01e9404e2c585d8a02316ac7cc500f8b22177a806c5ab0976141a805c3e70a3d099613282ae9b8f0b5c1408dc6a01301940948eac9f6f16947db4fe59fca0f7a803c3311e510cbe20284250da61b7c7c0847105420674197830aa00702cc0589002a00b169c7ed500386de)))) (q (q (ReplayFast.packedGroup 6 0x3f74435845908ba2252048c15301b2018402f8091026907be13a81578186375a048c05f162e079c04885ff06fe1762048c153001e017c06280b303de307401b81570c823b3c048808b047e02f41578ca482af017c58b8063191602cc0588b9f1f0a03e465e817905a6314c1b081570d6317dc2ec43938dea1ac20f7c05f07e21ffa0f3c00f00be07bc0f3873683df054c02f806103ce30e40318c81161a003c02a83f118260fac65683f5072a07ac62e86f30c8207bc0c081791962312c0ab8603196639ec64d84e904221e020f7c1e700be054c0308267187107ae01b8077018a05cc43c80bb0c4e188c7ad86070c5a07bc07a41e982e639b443c41e7801e01941e981e7017235ec1f88d0e83cf01946bd842f001e0f4c0f383eb1d0d079e00783d30eae054c0318e270d4e39547ec8df900c235fc062803100d2015403e83f5072a079c3208b9f1ce207a46e8871d02e60e4c0f58f6883d302cc1bc82af0652180a0f3c0611afe018c71380b300aa181461281e903ce3924304825902e605fc1578dd106f239c23abc00f07a6019430b86b51af60fac74383f5072a0f823a5c17304cf03147c2415183023e12007c065001e05446bd800f02a601940a880631c3e00c473f821307e2342405c8b6682a30544007806504ce1d5c3a58e6107b6398a3b0c03116611d2e3ab8153001e1d84032874a8ec30194031876110ea0f6c3e98e3690eb01940318e350fa71a9c30c8ecf1bd11d8668b83db1a291d5e09781508ea3060407a426784ce1d42306c2610c191d4630183290166393a3a5c3f110e9099e032842f04cd18fe1ec8bf282a3003c0a981510e96019431f8ddc8e9701940188ceb01721d2c313808a8e97019467580b900c637040188f8700d2084c6ee463f87b20fc46ea4265818a18fc353419d80c2017c099415182a205cc007815300c201940318d6d017e00c46c583d90426361403483f10c32337c767887882a3003c0a98151033a09941c143939eb6031438e81e90c0d0e0e06c816c84cb01941f883ed04ca099e5f983d91801099605f803100ca01542ec86030a8a0994141826707b2084c74a8d4d00d1099e14180bf00ca01547548e6319ce0e4a0cec00f00ca054c031819d19ea0fc471883d91c6d0676030806500c635b4062803104cd05460a8800f02a600c4032806300c206746b68cf5018a099e43c8beb0c4d06760a8800f02a606740328e51041e082c10982671cc6098470042678bae0194306819f1be5067605f803100ca018403486170c323d54767887919be03de06280f682a3003c0a980bf00620e0c30e865b02a20672132ce9b07b23aba0a8c365006202fc1c1861707e20fb406c80b300ca018c008801f04ca099c3a58b33064605743a881db047a1d8444e81511c1a09046f341518b921d5c2c380650fa636640a88dec8fa713843e9489d80ca018c0308e151aea39646f980c51b921802133c5d70baa099c44e42658166099244ec89d00ca3fc41058df28707175c2ea80b300d239441338c190706099260cc89d00ca3062613c0c519ed30667f88fd91be51836008860c833f02cc1c182ae803b02fc0cf400f80be01940308c3d02a632ac00e8c6302e603147c286450c823b3c02f806500c230f463180c500c6321c06c80550022007c5998c2318320fc41f68cbf198a00fc1c8807d001e06bc63b866503c1309603d81b30c09308e01b88798176022a00ec06500be00740978cc6803b007422e845908ae05867f08894803b017c032806108ae036443c801d1832058462781550269058606c887900be01940308c3d018a05e47c286411e663d2400e8c1908ae03640708143007e32fc1f78cc508da332409a805f00ca2c4c05881610bb217dc24b401d80be01940308c3d018a0074627817919761f2a00ec03700be01940308c3d018a018c64380b30162007476280e10c6e18ec7aa8627173e3e1465c809b02e60c4c0448c63192e08fc1218e4f194121e622b87a91fba21ae435845f10f11f2e01b80e08ee718ec32742678022007c13381da8e6700dc05d80fc87f315dc21b421f879631a20a9c21f02a6019402f83f90e6e32aa1fcc21f1862019402f83f9025230aa362c06500c616ac28143f982a6087c61883f900be0f2c0948c2887f3017c0948c32843f0fe41ec821f02a630c40328d7b00ca04a46a746a9849a02221fcc06502a6087c7398c310252351210fc15300ca35ec6188153079a0f4c0948d4882b701846c4415382a630c4094821f02b6054c61886c507a60fe2000c05500010e0e1c186a887f31b141fd806300c201546998d2307d606046aa807d072a1ccc1fc8d5b0a92000469d47338d7e1bce36583e08d8b017c1fd806300aa30941f583f1185a0e5461984e90e661afc36583df08d211b461186c5025e05b2308c6110b711b16058801d06463b120adc06502a630c410f806107d604a468f8d4b03020fdc032812907e2336402f8065185601dc0308d1f00c634bc02a80011a6e15246a78d51042639da0a9c42f043e0194031805f07d6054c69e8cab1ca21b140ad85d90bf6151473f8787201a1f2a362c05f00ca32ac7288e79090e36ac23e846d0ee5054e02f821f0de6309c02f83eb195a0fc42178cb3072a017c0308c390302018c64083fb00aa13a439986bf0d960f7c2368c4b02b6180c0a98c9b1c96) (q (ReplayFast.packedGroup 6 0x109c39bc565059d1cb67d385b88e3b0c045f0471588b2116c4e446f98b3234620a8c50902a1024605d80908d9f06447c1433984fa0ce2115c07f04551aa606387ca807300e435443c187fa0f02315c28b1c8903260648dce88e712042394629864636da113c27d044d1856017872c86bb16041ae44a5890212920cfc191033d183619987088c13016438e460181721c521c1c5f9070510fe2fa843e8b6717dc7b945058bea3c2a276c28f0c29129e0a6847b0af60c6a1e1c07900f6342a1dfc293016d0ee62e2867e8737074c12a4383868a3e221bfc50d039e14a444f4377851208121b7c027002a077a1b3c5a70c550cbe1918314850715ec1794265871e0efa130c1970bd6125a0fcc1b303f1097e2488d4683d300bc0f4422b80be08aa10fc57d073607be25f802a83d70d8c1b0831f063507a605c8d3083cf0d7c39e8358833f11dc24b416189820f9428f415b8b5613fa0abc23704d1054e144820082a3164c2568f790b69003e25685090b6a1c8437e87170b961342000c061001e00040a8815307a20f4c6ca415380c2017c62083cf18850546030805f0002079c007815102a604bc61a415387a601840978d6482a30544000800f02a603640cc815702da0f341e9806107e236220abc15302ae06640a8838282af0004007805f00c20fc40ab8c3a82a30004007806100be05441e681578796310a0a8c1e7025e018402f8001001e054c0a88c3518760fc41f58c0b187e00dc1dc415187a60184097815b1aca01841f883d30062019403180bf19c635c443c86271f0e3f643538d690c1a2f3207bc483080a109206fc5df1d8616da048c03705a900860d785048003003c0a981e70002008404880f701bd03f630785b881bf055c1d1812f00be037c2a480fd02ba31946348c6b07ea0e5427481ea81fb018c01b805f18ae32241b3837f10f1037e01b807708ae0314031805f00aa058462b8c7f191205cc05d887907ea0e5416a80fd0c4e188c31484850c763d6c3038ff30d6a18b432d80df02a20adc1ef8273065d058601b808700be057462d8c651c960fd41ca8b310d7e0f0c2748c6882bb00dc06281e882af04bc062806300be0fc460d8c0d181e01f41fa815703de30420abc39507ea017c03183f1181e307c2a484e903d6308207bc3eb0123008400081e7025e054c062800f00be03dc048817307da055c60b8e6d1845055e1f68173018a017c01f83cb033e3b3c43c8c1e828315b42b4845481ef003c0008021043e05840f3812f02a60314031805f00aa03dc0a083f5072a055c6428c61193e32dc13a817301863fd20abc0c500c6017c02a803f02ae315c62d8c5f04ea05fc5cf82d70c1219047258605184a06bc62c8fc918a9055e01f80c500c6017c02a817302ae327463f8b9f05ae0a0432086090c0a309405d81af192630447e48c7082af0314031805f02ba320c13b815682bb03140f7414180be098207bc00f0002008410f816103ce04bc0a980c50166018c02f8055003e03dc6328c891982328c0b9838f007e030c0cf8f491d9e181461281af193231e40ae8639047a3144181814082bb08fc12f8089183503de0f3800f000200840978153016602c402f805507ea0e5407b836f07e60574132835905a61bcc320871d0cde3112132c5d70baa3dfa0f7c17303dd055e0b9815683ef076c26f40f7801e079c0008021043e05840978153018a0fd402f80f704ca05cc14181f70186329a141c06300be329c13a8c8e84cb017c63441f787ea375a07bc0b30162018c02f83cb01ee32146308c9f0bb213a40b980c3042209d41bb85f7111e07da10fc21f00fa017c1f6826199820f2c667421f80ee017c60b83cb183d067e3208f8482c300840f3800f00be03dc301805f01ee0ca40cf40f796360f2c588409180be087c63040218002079c097800f079a0f4c048802107e23762010c091001e0f4c00081e7025e018c6e28091001e0f4c1e68153006200040f3812f018a03dc6ec83d3025e10bc67780211b7a180c130819e81ef024400081e7025e003c0a980f70172030467440f7825e03dc1e98dca81ef0f4c67786a70ec21862048c00f07a60f340a981e702c2099404883f107da03dc2a48e9f1d4e0fd41ca8fe483d70a0c36740f787e23972048c05504ca0f4c1e68031018a03dc0f58d01012200846f841eb82e602fc06285491a263a9c1fe901481ef099405f83d3006210bc07b86410c8a3b3c30e88791fb23414301819f04c233c20b0c00f07a60f340a9803100c605840f583eb19f238ec1dcc87907ea0dfe1ca86230d6a0f821b3c3fd07ea38f20f5c0631c65058603183f11c65024605f80310022007c07b86411d9e0d9c0444021835e082c03b80b91fb2185c7aa8f4b0c023e141dc80a703e90006617800f0002058404883d102a6079c06c806100be3f7409a8199094e1be435980211fba0f441e688ad07a6018c2ec8e3f1d66151445584eb1d6900860cc837f10860ca43d68fbd0f0d000600781eb185e017c0a980d900c2024409a819907a21fd41f5874f07a6079c03280630042004471f8eb107ea3acc44884ed1c2e164c1db85490a8a16cc8098e690e560dfc00086b3106605fc1b541eb801e02441e8815307a6031403180550b721ca437a8b6b1c7e0fac1f88eb11a3a0fd41ca80b903d6129c0c090148123054c04880d91b52) (ReplayFast.packedGroup 6 0x2bc271fc45d08b62ac271ec3310615326e7098def193538ee0a3847e9c6f2a0c2458a8a9c6b1a543a24e338ffe384c1098c9a9aaf16146ab4c358f0e30d400088291012304e32583311825385e2c58e169c63397c7d14d7b9af6307270bc3290cd63d3270ac1ed1de9383620d847a93db16d47d189ec8fff084410d8c808a8f12d411b852119f2151c7a6433f8ffe403a19ec33d067d37ce2d5850099d3074c6744df1829a11fa6f6c99b03a627aa6f4c28b06c1379e6e486969bc30ccc1b44c1f8d1e307a6eecfc30bc1376e1918353028a0c5a6ecc3510a7e17ba689c3511a260c526eac5ff071128662418a189b9717fc77f838a9acf160c6b34d1581b23452671cce309a507be2d5857d097a07ba21bc529086d36262c18dca996f1014390871f0dc23b0465b8470909716444254907890a241a21bc58303a619dc3648f0305a20b3406c85631b1210da6e8c2b30b321bfa6e7c6790d5919d6242848b0cea3e7c3844ca5853a24925e6c45b090a160c3c18681194a13345e64dcd8bee17c26e5c1d30f0537262fb853b0b66023c2a64dc78bee17ba6e2c5f71f111c5e2ca871688c703642314adb95b62b226e0c09502d932660e98c989b7b12142408ac09b7304fc0b3446388c636a264ccc99127936de2338f229b57074c6ccc29d04a536562fd859f1b170bf42de4d898746135a6c2c485195d36063068d7b9e2631726bcc48509022af26bac48509022a5a4e6c485090227326b8c1ed09e135b6087811502cd359e0e98f3a9acb1b5c6a2489f8a16227a667c3a3199d358662e81cd11fd0d9e2db8ec30bc10a4e14983669abf10542be4d5b9e661afa36bc6e30dae03da692c12f1a49356614e8fd09aaf121425086f10daa3ce26aac6810e8617926a8c4870941353e15982de9a17169c6854d4b8b2a352a6a6c4870b65352e6bc80f69a933be42db4d45880a1c1a681c1070d491e0e3c1868f059a157c2ac8d028ceb101433a4d3d9a7a143c28888f89a8312446a944df875e137a69eca9d0a36243269dcac908be2a8269bca2308b2282a699c2b30b2a0b72698c48509062b62533ca6714e927b62c989ec9a5f0a741b447158e2a27244f1845913a51c56697871508be26fa697c9c308ba273a533c45f14cd34a6508845d140929fe242848314fd348e040801b1a39347e68b8314957f120455f472d8b021cb268ec3170632020c68b4d198102020c18c4d17858e0b240154d158b0e3c3a3c1c72b0f05344e14985ee8a3b0c5428e857c9a1717e41a085f09a13162c3584d059f9e1782680c1cd0599333e2058cce99f3162c7bf4cf7827e11d267ac2c1069e0c5a678c2c1069e0c52677c1cd18b9314e2ca8c52994b171c652421f8b4a087a675c1d31dd131862fa8c608feb1fd42a9855f1d3933a67d18ce79d961c842b18ff899c715647f34b6b96d616e266fc72b1d793376195860e99b33a1444f4cd583a607444604ccf88c610c2665ca1d15060ccc5724cc995be12045744cc783a6074446247f58b021fd2662c5f71efd330e2bc83148feb314c33b85590fe933062328432997f073448d4cbb866632ec24f849906d63f0c3844cbb86663af4618871f09363b043844cb989161b8c3a28473196f3ca465ac13f1ac132c62c485fb1efd283e5078481142132be4bd848112f91b6e0e986da8c1f183c2da4cad85820c72244c1d306661222632c29b18c932ae29486808e073bc438148bb83a6074445d4ca988b20e9c2124ca780a60eda652c40518e11c5e15987171acd328e2ac82cc9943120c24289d695b7120c2428ada993f15d42bc84fe993b161c79d46db839a242a216c6db085932660e888c68cc3005c3304c97895a164c7ca460b8566166c3054c9389c213741da8d8099170cac7924c85838e13722e1c4670b8531e6449844a98e316147324c6b83a6312e6258ebc98d3104c633c5af020e113a632c19906d9318e22e8ebc98c316742f647378b261cda62fc45b18a5317615982cc894f0c8c25341f7805200640fb4c5b8a9a0a24157483f907e17421d0c31f05820cec18b439981b21cf20fbc3a1073207da62cc29b04d1315e22d873c98ab14247b8473d9c861cf239bc5090b6910ae39b842a98a7161c681481d903a10b2628c5910b2e2bca627cee709a5312e1598ffe988b16ac2be4c439f3a0b3c15989f69247146c28789229883155c78a4c3f8b4e15f2078c3b301e130ee2c0858313cd30e61968832986b00044314c338002217a414c001105130c61998832985f04fc6854c1788b6305c2dc4c2d804e3b12615c13f02d130a620a802a984b3f142db4c21833205a260fc565059930762cc83330bc1306e0d280b69833036409f816a982f1c8439486d50dea357a609cf110e3130461988fa31e121c62606cf9d1e4e3e8a3ffc7ff0e89302e2bb857108951cf62db87210d0e1b5439e4beb9ffe16e23e5c5c50f952f3639085b8973f1a141664b6b9cfa1c825b3c4051ea522b601582c91157105c2be489d89161f7244ace83112336d41b6408d850a0232447c01903bd21e62b485d890eb342c788864a90d7350c137484b8e7e16da421c33114bd1dbe3b78ebc906734d475e47ff8e463e8a3facf03059d1f4e2c0858513a51f2e34087211f451efe17c82ee8f5b0cc4388478780021efa3b0c45908b62ad23abc00110951d3e7dc85e08e7b))) (q (q (ReplayFast.packedGroup 6 0x12ec2a0852098b30cb475b83690446316281ac5c91db540ce1ee8ba0a063163476b4631856a18c2817c1d30aa940b60e88554a05715041c14db19b6200aa814c5a7092a17c27f2c3350b2a14447e087931f453c460c88f109f8307b47f24df59bea3f0463d4df5a052083c1058df4a05337ac10a8e18987b015c02c805d1879323e10b8209191d336e0dc8cda99d316442948ce8a04f102c2d7810708a140962c685d88a0b31840478504a01f122c8074d878816361a6a5c45b1a95408e19a82bb06153de625d8f78a04314d45d0501f8bae059a735ce6b09d2386a7cdceb7065a3e6a79fcfc31e7d407649288d303a62312782c1cd039e279a496c92d134a07344a4492d83a2073c4964ae79e0a02da26dc03309b52b2e019806a847b0c9c0b441c3838608f226dc21500d10c36017806a851f0aec1864045808a136c0ef41c183820a3c0ff42e195ce2b2c22d8af280b7016402d82e0a0370f9c23f4ce7852e0812671c10702751556673855519c5339e67385b48e2f161c38b501980a6078280bc4bd078a140a80ac57b0aea113a808c4bb0a0140261f484789bab0c941568dd497db16645f648038b32200c3845005830a020405b4f4383123d0a036c05700d934de01880c7017e050c69b806aa00706041334f3387f63e42071c6411e66038a7f9c083051e02da1dec3f5072a0ef27f8c0c702e2050a0e2c23d038a147a7f0cc2317b618227ecc4b50a413e5e17c8f9698af3fc4356487d8a6e1482415c4bb0afd1fae0a6877b8af60c5a397c48518ad163e7f982f6893f1684429858f1866116c7ec872f0b4e127a397cf171055127e429858f1866116c22b85710b5e0b8c243887d0ef60ccc30687490d661e1c397849f06d51dee78b87ea8e5f0ccc7e88d810fba1cbc10b81c7099613743bd487d9e2e21f22c7c58f1fba30ca2c7cfd91052400c42980010b1e3f84802458f8b1e1e1c2db87210d36000480184870ae611ec09f901120120cb47f35011800216bc3f450099b062022802c5a710c53dee15d8f7aa0073f6441485af0b4e163c2db871f1d8200043f4860d10c53ffe0a68ff986460c5a7fac3dd0a3d3fce195884a9fe31a6c7f347bf80c601843df4fe7856a0c327f2c2bb05b93f86245884e9fb30c9c2b48d629faf169c03280610826124422a4fcf8af215c41794fc585760cb416e4fa78a6e3e862ff82ad0a99214e00088529ecf0c8469543398afe08dc661417b82f60ce26ecc5f71bb108ae04c83f282af065c11540bd8642055a01cc0bd00713bee05d8efa9877161c61d4533850a14ca78ec5811e39003e2c1800e9e3705c478d473b80f21cea448c8911f3932ae2c18caa90bb128442e8f14903b161440e4d359a6a16d273dc28d1c8139ce1a48347016d1cfe39f8f669c2f122c38445078a4213b42834e0780fe02141f94e058102021423f4db19cd239ea691c10718ce15ec6d8461f8646020404180ad015e187c6914dfd9a2e00ac0728149082e3e8269bcf490c3134a62d6850281d3345c0744c359a5234da1d7cdfd1c0a381a074cebb01d200aa0ebcf990aa239cc0eb81d9038e3a9c25a8e170462136c1118083075e30d401580e518362cca68ec02b029234727d0c10101ad3e662a38e729abf0b047254b678b5e357a246c0e509191b5e36b8b669f2b1d5c000845b10a53e4e15a8f0a9d33073474c4f8384820da27bcc5350a413dde2ac8f14990b32143254f7384821c627b8c2230e3122ae2d588aa9edf13b46f94f3b9d2e154279cc08101060c6a795c3311d313c9e2ea816c9e470cc46974ea18656340a748cea11d2130b6616823c9e27125c0cf8f11832e0c5a787c5d50a9924462428910927f0ccc198893e9e170cc41864e058bba3812752c961090a2592739c4b51ce60fac26d4ea19d4217747524e0d9cd23be20a5c14b1c193be62098f6e9de33ff423e4287850e0a342904ee787ce39ca765c287047939ce25a84dd1d5e39ca69ecd3d08b61174556851111f93ad605a82ae9d67063c7624eb19f8e3abe02984da9d5b3a1c51d845d148d3a1e22d8e869d57082c3264ea9855a09ba753c5ff064e404a694cd2908be3a52344c68905991f4e2c387d29d470a541004e9f85ee0c026d6c5991b593a76198836a9d371b9415282509d3334bc6da864a9d2f12d46bb8525037639e25f6cc5d17da36b2730c14708f503a673080e90646052406b811702cd22d600088b50ed53a565008a0508b6282a3fcc5910ff235ca749c903121e3a3622c891e9bdf16b4734857c98e70cc44f848d9806201aa46bc8e311ae236245ac8b518e637bc6f2421d839a0872743c45f146d39fe0e6864a9b7b29ec1988a4a95b736f456d4e7b8b5e22aa73cc5250a7208f273bc97108b625b2739c4b50a4a3f1c26e4e69858639a2736c977132611644c14c9b882611e245ac8b51935385e70b85209cd30b1401548e386660cd44714cb380021daa1b3c59106cd037e2c880de916b08541048c80913332cc72a820f1c4d21f643e88b508b62262732c5af082e0b142be4e63825205b2730cebb005603a42194e5d82da05ac72cc1a51d89390e243833e9c7f390c69dce3f1a751a961308497032a1a92728c1030269392e2d78f2a9c93041c177474f86621d3c1874d379a6e2852533ca6714de29ec22c8a8a94cf299c22e845b14d5390e55d8ad508b2) (ReplayFast.packedGroup 6 0x2143658e2d1c5611b41e98850848f02bc0568361010602047088e2f0d963692103c213043608646f1417b8f16020c0b1817b114907ae36083bc83c70b0479c41e1825204bc0b2400382c6000c0098ede82f714347bc88ae8007020c040800303c205ec1a78cac82f70784001839d0db6078c63b84e509d2176c16980af00fe004c04180230102186c10081df18da31f46248c0f192206c412381eb190605ec333822683d7176c17485eb186e0f7c64641e3815e004c041802301022284457881f05f62104100878503be1f6c0e8864b188e31bc6368687060e084420341e180060e7405780ad03c2078c45788b3103e0bec1af8841066202bc009802304021e140ef8c83041a31d20f1c1e100060e7436d84e903c614343c580af015a008c17d835f04021e3c3b287bd1905078e05780ad00462294454881b05f60d7c41e83310402320a0f0c003073a1b6c05780130106008c04082c11de607840f184e903d61e9c3eb820118d907ae36d84e90026008c0f0839d0a1a02bc01182010eb61d540e98c6c83c7004c011808301020b0477981e11aba02bc45087db0f56074c1008785055e01c67d98c6c80070e7436d880f0dd613a424788b30ffa16640578023040e0174056808500fe01d404180810a564134038857907ea07ac6fb831d1082207c1998c1d052e30546268c950e9205c405d827b03661acc31780031a5e078a375c0af0046081c0568083010231f4624904d0af207ac6418df7063a1b2e18388070fce0ccc413448f810a020c29143df810231240bc808519120e541fa846d091e1bac36583de990f02b424b47bd8026008c0ef808301020cc441e87bd0ed20744623830718dd1dfe04180810efd21ae041808120011dfe18f83188db70e7443586db0a1a142c3b646db815e004c01186db0efd31de452850d0f1521ae3c280af0026008c36dc201190e08340ef8c768d8b355c22b8e8708b23c1c52043f987620fe46d3462b8642096c145831b031e02da1c0c5cf05af145c8164163810602140b142978662377474e4295853214820dac1890ad61b1405b856b0ad20a5414c850081e714f40798d2b08ae3fac2c4858d0e2a410436d8b710ad2115c2b6858d0b12113c820856f0ba6413c82c81b50a9a17a414b8bf105ee2ee416b8c34836b15a42b785890c560e047ef8e9e81f3031407c41af835e06d416646db88ae03642eb8139008201cc76f8b990026011c5eb842310d61b6a695c0f3022a14f45f347ef8b2a1fbc62e4cd5919e277c0e789368bcf014c2f383b686e7036459940f38b1203cc2c6871481e703cc06c90670a7a34ac1b98b330b1607745d3437388ae04d480f818d0bae3a342c4813d060201842e98f01038e06342c4830100c20dcc66a858b197e116c82b4cd58bae377c1344cbf99aa32fc4c74d2b81b2115c83386cf820e04d216fc4d50203158c16640f388ae0364833813500c204f429e85690bae16242c6856d20d603cc16f810706023a3450a8101020a112c2438d2b06561f743678a169a57163446e858b1426162450a85690ade175c2e9838920da17bc50b903719d227cc695894485bf163408389a081e7115c29e80d920ce04f409a906b00c203cc2b585690ade175c2c4858d0ada0b4c1808e8d1ada274c082844b0b2a121c2da871f1d821a4416f904313aa3ca419a833f135214ac83750438ba6175c1c4856920da17ba16fc58d0b12274c2ca832b0fba0b7c4ea82bb068226a26b6c45701b2419c09a813d20d641942b6856908ae112c24385890b1a041408082b305a63a34180806101e6175c821832b10062b54367c6cf1ad9410e2b6856908ae112c24385890b1a0b4c2b5856f0bae174c1c4906d0bde2b54401904320df0c5c0cf851ea0db0a3405b50658566115c06c9067026a0b4c2c4813d060214f407985950b6a1c8438f86870d220b7c1958c5d1baa1b6e36d858b0b1a419445f46db8b16163436d506b88ae0364833813500c203cc09e853d0bae174c2c4858d20d6041408383011d1a41b456389cf14221654159882305be0cac780506d972a1274604506b88ae03648338449026941a62b4856d08a1419e06c85d7008205b2832c1d112fd418e2c5858d158624240e889cea0c305341d04fe99fd20ef2817c529205d417e11b8d5ca0bb3b3c611505b82fe099a5f1c4ad17c541668208feb016d415e2c4858d0e2a162c73681d320ab2b343b08ae8a097117482550538b1616242c6905195561d8454d504f8ad6413604180850a49412e22f8ac2a093011c5da50478b1616345da5045983602dc0c8901ea08716242c68a1515aa0cd452550418ad215b40c58187089d40fe2b4856d020a113c0c581349d1b15bc2eb8e8c9fd715a42b68fea9d1b3ce4125453da07614f4746845d207b116c47e4e8d8a7a162481d8e8d120514f622b903d0a1a145c28c80d90ad615a42e9858910be218455c903f034a14f42a68fdf0a0114f629e80b6a07f175c2c4816d008204f409a8107020a0c042e98eff016e14f42a6503da076162c2c4903d08ba1164574503d8b16162455a903b08b6162c555503b8b1616242c6903b207a2b3428d8a9aa07b16242c685170a322a7a81dc58b0b121634485890f0a2a23e281cc5ad05ed40de0e88e309ae3166c6b845058bea14142a64ce799ce0ddc2a64d7f9c4e35fc16b8e708a83)) (q (ReplayFast.packedGroup 6 0x15ac2b782a9047e05547798b81044e2fbc43e8f4282bf079c3c0815f04b601fc3b4856f05520ab411f8bbd03622d2c0aa81a51de62de407980c717c2045c1ac8bd5044e3ed431243598ad215bc1ac8fdf05e51e063b48781170e02fc3b481e704b62ef40d88033047e01a430c865d03aa1e3c1f88bd68f1f13345f3478b807601ba3c2cb7716be2e1405f8d108f0308645f341e78076175c3b481c704da0aa4156823f0f0a1e2c01985d70b1205a430a8b230a9202fc59d806b0432185c7aa81e7165605d45948301021e0b4c07d8b2083cf2cf459d80830ad615a42e9818f06261c6c0f384ff165e3fbc27287808f17020c09190588f0b00ec2eb8769038e09b411f878502da020c154812f20b11e1630a8b288ed31da412c87848ed31e2c11f876916491e2e12d87858ad61524290476980761852217c58b0b1210bc55c89010a2e2aca3afc58b0bae350c7f1807f108d1cd681e88f88e3b0b4c053809b02fe07cc5f782e7176d1bae2c4871c8c0303cc5a5453d83a2247a299c0f3168d10be21784e709d2300a217cbbb09ca2eba044c08915f506d60978121162e03cc57e409f8b120c04586403b855a00ec04f81b50ad615a42b785d70a9213fc2178bf917e60f3c1e98bf5162204c4020811b03c20bca217c56b013e15a42a484ff055a00ec0da85d7085e0fc40f0853301063f8c08185690ade15b417b808f1b6514ce2c585d70b1a09b43008ca683c3396c729826c836b1624180875b17b22f5c1e98f2d1619027e01d856b0ad2162415482ad0a92027c1808bd7208e3b8400b81e0813f027c001803b05521c6c39a82a9013e000c38d85490a7a019401d856b0ad2175c11f81b51622411c770810700a601446f3850104da1bac81f41b58552027c001871b013e0f6c0b782d30a7a00ec154823f021206d429980fa813f00ec2b58bf90a920fac28f403b8ad60ab411f803b00ce0f5c1ec8c070eb615241698769023a04a4097809f16aa2e545ef875f16751da601d876587b22f9a01dc56b0ad215bc2eb82ad00762c6c3ad854900e6010429e84ff04da300472d83c9180e04c408d82f28077162415683cb00760c045ec853d161900ee1ea83cb0ad615a42b785d700762c4c5fe8549026201cc020811b09fe0bcc72d826c80770b4c00182a90a921c6c3b2810300751d962b5875f84b614823adc58906022f9a39ac16f0db60104131825b055208fc5df8b9b16222fe403d82190a920f6c5fd8bf504fe111421e81b517ee14cc13383ff169e1cd40918b8a8c0300a400c8ce0836b02b42b585690ba62db45b2843d0a923b8482386db0bda140400b805300a207fc0da8b3e8a67191430e86470dde190432e853d047e0f6c300875b04b6098c36d8bbf17362fd401981b10432152421e806903aa2fec5fb80bf0a1614cc5c5818917d118063208ecf0c011d6e05680650ad615a42eb823f165a2cdc77090470a92379c28080530dd609b201dc16f0a7a027c07d803b16760f6457d409f95fe0f645b8403b80760e8c29e80898c8e1bbc3208ecf047e0fcc04486010a92224c04e809f163a138c29846eb83820b4c72d816f010606d43ad904700a22bf458f86eb167d1d6e5968b1116ca1bae3008bdb01f506d60b7808d8ad215bc21e808d036a04bc178408d81b20b4c09982e7011a2c9457d8b3d16422c8c59c8b2b04320ffc14285dd0f1a1cd2046c037011a3f8457f8b5b043207a2046cb9716062e4c5c4805701720ffc046453d8ad615a42eb82a9047e01cc0208edf008609b40098019008e1bac3ad8b2d169e152438d83c7020a140429e8b6503822fd4169812d17be2e2a3adc23f05523b7c02185d7008201cc136801300321bac1ea8edf0032004c02180410ad615a42a4871b078e041428081c105a61d5459b8b5320822db45ef8b908eab3b7c02180410bae04b40b646eb808215ac2b48b3b16aa152438d83c7020a14045b881c101e60b4c6038bdf025a2e5236dc04d208d1b2e29a901086ef0ddc360c1c11ef117067198898840f125c14b80b680e337d42e0820700e1199e1998c728c3f232c45d88f48b8337d410b8219041a31fa2d1c37f1199149e14385390a99123e2e285c91485101e2d18d8a87bf0edc01490188007058c001431d88163112001c0831ef2000a17dcebd1e123ada123c2470af24132001ce6f000505ee79f860c8007000c0bd4297815a02140408ef08007000c01283c70b3e119c78385c10baa39d4125c07f010204840b44247863e3ce2109c0250026187a0f0c1ff0a01006e04280830a4d000e001817b003605962d18db6803737dc68681e102ca03643af8769003602b40578ae70eb60acc16781290d0a10fc76086910f1e307477a852b09ce40343c241658ebe1da400d80ad015e2b9c03f8025002602040b281990eb60acc097843f0f1e187c2cc88e30eca0dac14b86af0a561a548068ef509ce1e120f0c213087e343403f808103c1084e00d80ad015e2b9c6fb801300460d84109886b055e076c10342138426321c042808108fe104c6434213810a020423e8df7003602b40578ae70426091c1b08085010602041258d9b1c1e382c236881310620cb43f9424b9bee006c05680af15ce084c123824b01020d846688057010a01fc03a82fb1b4636846728d9f07ee0f4c05c827d1e8d0bee6fb80af015a0d84109801b15ce) (ReplayFast.packedGroup 6 0x9b226dc5871db5133629a882a878b14e405b421f881636a4813843101de039c1e28e69043d132e74284d4897b12f41e284fe892702147204443855a0e12217ccd319ae177465e43ef88ca36a219bc251066e0b321e0c52b1fb10d6667789ce8613030c33e42f58e1e0cd409f8d8d10950bce1998d2e85e308dc29242eb87ce1492174cd31157e2b1a131c3232049096e7e982ae8453030c114424b864e0e22114c2791ed1089e0bb8e4c843313e427e857c841b02fc03542058182136a0ffc05f016d07ce3308ede83cf12ec6f941e1864605b20eac30903e906d66cb8fe682bf34bc6da8d0082432a1c22d8a76823f210c547411594ee0cc4524410394522a441968a6081f703ec4ff8335146503ee199833113ed03d6221843b0af9027e04f8941129e0cd44b5409f927e2534196895c811b3af45144089933a265422d898480df124c730406d92c2259422d8968808b17dc814403b81862e3a00cc06d003200ec58181b500da2c3401dc03b003201140958131168603cc5c8404580322e1c022812d17c10116300803b8032049408f8b86803301b4156801905a6027c02182ad0b1200641698301169608fc01d8b2900da027c0228b61023634ac37540459df6189c7ad874a80770ab400c82d300da045200cc045003201b42b585690552152401d844509fe081408d82eb161900ee01d8549008a0064031819900da162c2b4856f0ba60aa4156823f01ea1d7c056816f011217bc037808d1dbe411c04f8b1b163a2c145878b1105e213340948ab70bba411458c408d8ad2174c2f7856f047e005c0ff820105e204c40948b1b15fa0264046406f80e63ebc0378aff15f6013c5ef8afc8113018c3af806d05520ab4081801703fe0b9c3aa802d02de01b457f813301f60124028808882073b7c04f82e7161903d62a480450032018c036856b0ad215bc2eb856d055213fc72981e11cb60804102807f035a03d4178808f08a903d6098812915fe2c4c61e8b0516122bf401e807b018a18243208605071e0e5458883ef1629011600c8199008a03d4081810d808604da081c10d00c60ab437581030ebd04663008be0821b16242c68107186903d60cc80f50275011600c819900da162c2eb8589055a0c0417582e7008a2bfc09a8b0f0496336c582811903c21a5c0864119847e096c584815903621894580410d80da2c6c01d8549160a066409a80d9162e15ac2b485d705520ab40f084ff0e3615a42b785d70ba616242c6856d089e40ec53390531c7e121c78884cb06621b1451d4045855a162418080190ad6175c092810d16a63cb401d8b55169e01040f081fb008a2d142669052821b04942c482ad00320c0417382eb047e03cc5b6812117de182412d82630c822f045d18f75036209f4114406f8b1618ca00cc06d00322c1c0378bb717560494299406f82622eaa00cc01900de03d6156806d020e027a037c019021a04645a58019023604640798be0803308fc03780f50032057c0988b6117be049c0988b4a82bf04c45944019803241a207ac01900da2bfc589817301f61924363854900760f0458e401980de01b42b4856f0bae1624156823f01ea0c0417b801915fe2bec5ef8afd049604a4032856d011e319a00cc5690ad615242808edf00320f1a090cb3716da2f7c5a940f580da15a42b782ad047e0bcc04f8b2916c22f7c5a5804380863b7a037c06d0ad215bc156806f01ea0bcc08ac041013d03d62b7826304b601fc03685690b120aa4156830105ee03d438d818f00822bfc5848b1b1602083417a40f580822c12053cba301e62d12037c549007601b402085690ad6140c2178b1a80db01bc05f815f055a1624180806d05d20b9c16981e704b61da401d8acb0c2e3d547a580f503e6029c105867101f62d7a07acb5d0c1219bc5a3815916e901be0af82ad0b120c0403682e7022a0b4c0f3825b0ed200cc5c28b83041619c47a586170f1501b608a82ad0b12057c18082d30ed200cc090811d025201b45c48b4316b205fc06280f50c8a187401d8b95043201ba036c35902be16241568121023a18d45b1827d02ea02fc3b481b100f615bc2b4830105ee018c0f38033047e00ec5b88acb0432185c30c806d1f1e197411381d50ebe2d5c266819116ca2dbc1f783f716d118d605f8769055a16240af830105a605cc3674359855a16240af830102420474094811505a6079c12d876900662d7c5a48b850c1202fc3234121822a0ab42c4815f06020b4c0f3825b0ed200cc033812106b204d40ac86350f0a08645e1463583ce019c2c482ad02be04543b4825b060204841ac813502b20b4c11f81b10ce602fc31a467397122d643128b728c6b079c0338589055a057c08a876904b60c040908359026a056416980330c6a2d8c5bd8d1104322fc2312c6250cdd18d63b481b103ce019c08a813502b200cc11f871d16ae089c3398f870c691c760ba8769055a16240af830105a61b3e01980fb0c8f191430e8635807601aa1acc2d3021e0bac5a18b49169a2d1c05f827d03e5048608a82ad0b12057c180806701b21b3a08ac15f0b120ab408a812106020b4c0f3825b0ed20d645a48b3f02aa2d0433780c90c8e0c1c31a8b4d05ce2dfc5a346258c823dd4113435982be16241568115025e0c0416981e704b61da40798bc116da06c4062871d01ea19047ba825b1782))))) (q (q (q (ReplayFast.packedGroup 6 0x4475e87210d0e02cc3c38cef0f3606ac0ce82e302522cca0cec853090a16540d140b39d7a1c7c34887270e021c8436a85950eae1214000819d162a109c42784030ac215947eb88630166068e2438d4881671654000806500c6018422a85ab10b607b42888d71016638920cec01101b206ac0ce41a188ca127a09dc4850916204a059c5dd05b9026e0d1809b034102c609f8abe80bf0c8c2144055865a3e0c75b401f838e1542008c0b102760bf40008c330ed61e1c008800103a2215c0e3882900c6018402f892309ba12cc2bc857110b60bdc288859319b90046058813b0f0e0bf461980010ed60b4c008801f0726216c2888b0f0b261c8439386fd0d0e1c04166864b0ac60ac415b82b910120eec43180550aa2076c1cc84ef016613c21ccc52b168502ce00083bb10b6018c2758ea10d890156000876b0a221e1c3a6806500c6018402f80550022007c42b81df167a380463d8deb1ad200d41c780b30c0a19043a8439380ca018c25d8d288277000409d8fdd10bd0bbe04d806a82772b9c05840b389d613a419f40b18166067406c80b11866018402f878705de1d5c09d84570b790bbe059806100be119409d40b3905202c4619806300c2017c251875701660bbc141832b10a63e5424283930f0e0e6409c40b380021fa40588c33094606644148f950f0e3af439586b318960db40e3829b0165128e0cc80010c361fa42cf84650a950e4e22b8757033201944298db3090e0dac1c984a28c37019446545bd8e7a1214429459f81b202c461985951052018c02f878705662df444a87ff196502c67df80b08167018c02f88b4816302cc058861b06c220a430d806500c600043f48863066617ec5c485bd0b3e39ac42d4b8980c601846bf4b63a01615dc6c8479384760c6a360c2371b1e0c642b785790582065c2ec8dd30afd19ce33986c115e6146455c46c18a26143455a46739206249428589288a97017c03081388a6714ac6bd44b9897206e426e404586ae01121a9c5a71bb214cc1a980b689fb19cc739853283e70cb47e08793161d006e02184fd09f6152c0f98023002602bc00d41f383e6152c09686c100be2d8c5c2c1fd1c8a348a5b1c4fb09f2070429046c1831622a47bc454b8d823b7c009804109f6017c0fe80b70a963c9c2a6454b83fa13ec2a58b8516c60abc00c85d8970b0d0c32f4b83997e335220bc32904d1006e02f8113025a006c01580b7082e062c22741f382622e0c0f984fb08123cbc1804b8385f213ec5c18b6386522d8a5c1c041025604940b64b8196b639b25bfcadf09162ba25bdc12b024a175c0b6432f865e3b125bcc32106292dde2c1858515992dd65b38db0886b039c21a43ab884600fc1d5441b883610640154b738096077a5b7c5c50b9229925b6c4c3046a14825b4c321046e09aa5b1c5d518b50efe04183be967b12b40e88b3c96bf35446c84b5d9d7a3b0c60e4b5b88ba116c4b84b5983a6399a5abcc9911aa073c0e8893c969b104c2274069806202fc0344b4980f609cc7b44b478bf23ea25a2c5f71f612d0e11b8fd88a0315d42bc8500968307447fb850d19b12cfe1f38ba0967b143426a4b07827e2c1a595c59709163c523d3c7a706d52c96111830e964714dc6304699865a1a6455f43ef81b20fba590c40b08ca10c477088ca807300e47b08f6c963f102c1f784651196039c1cb84309633199c5214b1588b60df2587c5930a2216d2586c3311601184628a861112812c262458102960f315c1b54b03868e2a72580c36b1f5a3e8a57fc2310a452bf61118f7895cf16c41804acb86623ddc7854abf865a0a3a08ac115159d1ff63fe8d728ebf0cb415d875f0c1925ae243884a84fb0a0413e8e08893f127c7ed47ad838e1eb2081c331109503ee07d810281cf039c077802a929f05c469b494d82e63f524a0c48519510c762c6831c927f145c81b4923842a323a443c5c5110d0d1e1a3869691c717dc69044bd8b5612f2186c0b90619194615686509197119481348b38b56405a454c0631fe503460c680d08acf16142b348a1864634723c1c5870f0522662e38bcc801f164c00748878b0e37421cdc52907350d1e7db8dc885270d1c149486b864a3aa2423c5151245210e2c0858713b51dce7c587730d5121060278ee2907b0c8c1948eca906337cc1e342838ae60a0a337c5f90cdd20ae2cd8fc0904f0ca443b465f864e197a40fce5b0629206e1948886902710147238471100f03646dc47cb8b021f2a401c4ad1ae11ff67d68e9c8fe70ec47ab4443864a17fc22143df80a60f7a3f3c5ab08a11f6e0bb81750e7d1f5e2c1858515351ef603d8f448f5717d420343079c120c1c70d466f8cde17c23d3cf1905b90cee19d82c11b251e3e2488c688f1712443c2c4131b2112663ee849909363df23c0c52903a61bf4343810109a51da6175857720351d7e40187430d36333478547559cbe35ca38ec48518bd1bae16b88e48d9f3bfc2ff824a8b87170c18046c5800230cc1ae88628ce739cc0228d388ce314242c98f5e8cdf17e41c383851cf617ba330c0270052324c1db42a380a20a8a32fc2f91f49197625a86479d6213721c1c537070518d6196833514e118ce1fb8e02809305a402481668c4b013c7d54609819e30a2300c9050a2e2ada29cc5370a67169c6e344cb83a2132c168450387ce197a136c2370642) (q (ReplayFast.packedGroup 6 0x272c62581d11209070e081800f033a283450389f114023a545028d73090a1c840e1832b1956250c0d58dd48387003c5068e951ae61c8434d8a051096121c2458a031a8e04fc7f3899e82073c5c0818595001e18d414782930386106c5338a6b0df216dc243848b0e4229a434d8f7b1a8d106e3a88a9908361a643ee851711f11a66243849d09161a6454b813f1a8d1d4620d845b0e77270c49f88fc83872a6c53681c308370aec75e86f916ba1ff43cb87210e560ffc34d86b320463c2c7dd82730e750dce243875e8527003c31a8103051e28f451b8a2d083628ec75e84850e420a4c4d38c310e5e06641b94293833a0a4a147c00f033a290c55b8aa114e238fc5588ebd1872121439081990d3632ac1478979027e0ca40b4c09902d1040e0078a0d13e23c5c4fc8e95140a040c58484870f0a280a35ec48b0d791cee061873a8ccf07046f945438a8602da31ac66713f2199c31a8a2c8ccf2c64196866714191d360e78c968e2f17dc37fc58d1da51bae2fb90308d9f1444559460b8b520be430544118f5210cc2088e5c8d8b07340e789c48b370d143dc859a8d83036433d468393e2254463589a68cf72ccc632881a801f3c5c007466f8cde272233bc3290d0519be0e989768cc30d043bf84fc800300045c243bf80020efa32fc00116e910d600084348c57000458f461b80022102073c00101cd182e000866e843f000410f44938002124a304c0010cc11816000860883df00040f745e980021b3a1e2c001078913f600084fc8bbb00047ae45cd800241b22dec0010c55168e0008dee896f000425b42078002081a2cfc0011159141600085048b3b000468f459b800239ca2b9c0012009157e0008d388aa7000473d454f800222822a5c0011bf914260008c1a81d3000407445078002383219ec0010679140e0008e6889e300046e544ef8002345a275c0011fc5133e0008dde899300046a144c7800217a2047c001011d128e0008efe816f000405b402b800200aa247c0011d75003e00784298002169c6ec85f706463dfc2b78f391bb602da0e2c53707ce140c80581c50ae20a4447144258a6e17dc2f985ed0ae615c42d4847b1b8621f2007c78b001d0046000809900210d261b4822305363d32149ccab12a1003e00782ff05250b8e0e884ad0566182c5cf4293801e0b8c51b8a9b000221346f38a9d0b1217dc76b89bf12da0a4c47c42e3801e16242fb87d7033a3b5c1718429069225bc55189c10a5210921a4c483091e0d2400084050bee06744af879d1bce25d424f84071285127e25682b5065a166c30586ff0d0a1aac34e8ff718ba0da41b5803b0615123e000819d0f8624c46f38529138e19dc36485a2885316745368973138a23fc74c832b11c50b8e000819d101628f451c89511bce120c2948a3f0cee1b241bf88e485273fdc742837e801f0b8c0078a37153625b454c8d750a5206745ac89be801f000400782930852116c43084fc8853000442a84fc88373ab45204293801e0b8c2fb8293154a2a9c4b789c118d6123c5014293801e0b8c3eb842905262ad44bb89c90693074c294848308350a4e202819d05260d2429489310706250c38b84c718950d26241819d0da219dc37a872318aa128c62983490942121c2d98daf14110d26556902b14090a4e00085f7064e17642b48efd10b221f44718293069202da247c3450cbd10a651e8a4112a214a437589a685c73e9c007c00f146e2a6c54f842712da26fc42682b503a619c4581400f884e003c5528aa7138225bc551852903a635d422d8782801f10a421387d7033a120c00787151702070c2948b5883871d84555400f893e120c20285f705c614a44bb879d12e224c429b82b50e7a03642d38539091e17b42eb84b3001e352c4ba89431ef212ec2838355088e070a259c4cf09922faa171c483033a0b8c4e48b5912ed0b8e241819d0cee1b4439186f518aa128c44c82e28947270c4e38d4d0941127e5368973138a14e41958e9911fd123e00085370bee17642b4856b11c617b443e81970522306c6168166887f0ca404c822b02d60f7467b4429947a28e45208483084e25442948ead1b12269a213c5f71dae00645a2442583a635d4733441b833a399a1e0c53707822d12206c001101e13f21f7c5170a1224021e0c0010b523e2404785ec83470c84360419d834617142e38aa9082617140d185c715520f9c6f8819c8777000480d8d9107ce0c4c2f48522873308dc66182f087270c8c3f58df086a7000420d900900550bf61918d7c85c736244b842838afa08ce000867a8347068c6a0819c83b711943d441a38002171c29b885106a606720d0c223078106762e489a70b920684520855f03461a1c166819d039a23920cec5c9091e17d42c4819d0bb1068e2e48a3b0b9a1bc40d184571aa2172424781a1164629020d1c5c90342290421f848e834306842e485c7147217342ae85530b96107475687830b6e071c39086d5084a0e8c2708a3d1b12254404c8f588343171c2e48a390b9a172c51b840d03421fd422b854e834317241f78a36833b0c8c1948950816700042538d830466106a032c625009e39640b640638b8e3b42030c0010132206c1548011966640140b540019fba32cc61981a100220194031806100023e5405987e905f21efc7cb82831b660cac4b588628167214c3ab8f950002) (ReplayFast.packedGroup 6 0x3d9c64580bc8fff088c608476b816a0a443b54495892a342a3fac50d1005004619480108a4b130429247eb890632da1d6ce750759087e232821e85c7161c17143539e3e0d4a308c45b0c211fa629a8fa089d312ec27447e7918e249c81788d4849716c438a8ce909e9082e0d5824a81ff2e9c5dc820b1635035e1918cf081ab0c8c160814901ca03fc06a80d68faf14ac7fa47c3864e0be40d5838a86770be419d47bf83560be467147b9847603a23d4c5371fb112be13d84ae8b57064405b459f8b56167a3cec1cd0fdd1e6e22e80f68f2f14d425d85d51e1e149c15747879182121445f411d823a11523c1c2531b9e34ba341c1cf0d0512e611182fa840712e4101425d87ce09723bfc5831add047e08f8af48ed70f14290476185320a442904757957e1cd475b4751890a295a39dca31090a28ba39ac223027e1da237cc4870d9f14ac5b14361862a0d8418a818f063519d644983c7005219d2352c14d08320fa423f467f8cfe207463886fb1ec919d626086748d33414482590548d07160c62746759cf2147a333c5c70b92294a32fd04d0cbd14961f28524851f12ec455828f0055038e06280e304cd13a629a86671ef1139627284e709d23a02272ce1f09ca38a22b0c051076d13462c2867f0df60e9c268856118e119ce2d48dcc8cdf085427f443f928a12144a3437d86fa03dc06c843e8c1701046404609865210ba300c421158517ce19585f28b7b34bc48a4447888e35e42418ad68b4724cc24289368b3b26a424289ac8a030ca404c85008b37074462e458f9176187c0e7892e85db0bb44f2453f8bee34fa24ac495016d13e60078aa0820716c408143418682166a059cf1f01650186194806081cf039c33941f38b2607ca011c02309f10e6619083988a77003c55b45078b022dda281c481094114062428c16843f163410f44ff80ae3d4227dc07f0b7913e600b860889ef172473344f588a639b225fc5291b5512f668c859c88a739dc5ad845f12f907be22981ee89472b3c2428aea893f284c2428a20892f263c242897e891f29142408a46889b283c2428a18888f35e4561443f874610fa047c08f0bd910ee24a8ef6886f1acc62c44358c9631744fb414f829e10d423e857b1e2110d60a7847e88672a1c2428a7688632a342428a7c885f34240eb441b881610da207c5910bc10fbe34286911de907be20981ee87830d1c0eb43099d7a1cac3598b5d07fe30c46f0817706110ece1738948870b17fc1c28387035306a425143af824604a41c3404f9b0a32bc24189868097012c027816c875b14240b6400185ca00021aac3550a7e37121d0c91d090a24321a6c197092d0bb64d68331137100060eb800085cf35cc39586b30e421a6c19887551ee63eea172c5f700060f02000c00101cd056e160815a854708dc1958b7884330d3c0edc5a911c5056e40f8d0280df104c03740ef834e0e1a073c84707de211c36788fe8003000407383a1028a17fc001853509461532073c0010b5a3de429a86cb1f4213b206fc34b069a02da023c047086610c41d680e6808f103c24780e7076610e200dc26916e609aa000c001003614ac023853b01de037c2438d86803712fc000c001090e011c00d852b0a76037c077401b820e08640fe84bd0006056c64f850305ca006c151415b800216b417381070432076c21e84bb02b50b9e2bb844709fd076e3f384f903b615f210cc001008e16b4001900d0a02163c1a380ef81de1802000c535000103be28d80ee8213120c2428a4e800316b400184bd0002041c33781fd021213fc21d801b03b6168c10c82e505471424075813283b7000c2e9854d1fbe04d600c8eb481df145449340018cde00041769014800319bc25e8003020e113400d80ef05ce000467140ef98ce15b4001866f020e12f4226801b03fa16cc02385ad026a0a8c07741358a1204d2077c0d919b603bc24f860b0e5e106a084c57709f21152077ce91085e395c1d7404788ae000c33a858d08161a0c25f853b021222cc46584f501de125c352818b0586140c21a80e7008e3942077c58d03b603bc283410989f613dc3f3810905da3be424b44bf800612fc0fd862a897f000c6f984bf0c551a0e6c386758b6219d482885170e6919d628d851508ba242a337c5ad0d9518d62c88481091635222c7c4870892163a305c9cb0a2a27a224fcaeb0a2a2ac220dcaa10a2a2b3a20ac197016d0dce2e48caa868b192c6da8fba86730d3c02f42f5868a182a149c32106710a3e20a81ee838735844b94147828e17fc0818a0b14820c9c5579025156a27240ce8a9f090a070c4bb866f0a52399a0e1c2ad001e2aec19a8f4d1036088c0e38630828f040c557800f157629bc5208a0b156a27240a38f17153d051e2c18335033a12140a3852912ee0ca404c81c3154e0f9c8108ab9093e100c1b98d90838719d4245813f184205ea0a3c3350b32067435e87310bc62a9c7c084870162351a081c1031dca070c14781471d5a414438a873b127e116c47c414783860a3c0a382931ae61c7c76083350e76385c20d87210d36104c17a441b91f624fc4e042938df2121c19a8d730e3e3b04390869b1556385c5528d47027e3f9c4e241478206070c1478d730e3e3b040078a3d147606ac149832b1096385c2438a391a8e051c67688b11e9a1a0a149cdd50d050a3e0078ab71c7e))) (q (q (ReplayFast.packedGroup 6 0x1b02135c5870b92174435184f7038e136c38c829b0446105a124c24901b23e7434286871f021ab41a48718849302641948b3302d6066458340ef81de09142138af681df24a41228af70bee27ac1248af31bda192c34582a50df6266c294830301de2a4c25f82230a6e21f4255857109a6238c2f682e5032e37fc5a242499336091457b89eb056a03bc54989291a021a1429b87a91f02088c38c8eb706563714515424593d60924325868f0d0e0912124c0ef15260cc412487190d461a6c122c6ad048a2bb2124c1c704920a6c1118241082e266a124c0ef15260cc41b486b30b0e03bc54983310b920da41a286ad038e1a1c34d8f9d0e323f9c06c8223027e09ac2e882490cee266a135c223038e19dc6f68af307f21da429f8ad0848b03bc54985870b923eec78b8ad1090a17441228c13049e09aa122c0ef15263eec122826b93360ca4135455d8662026413586ad0d0e1a6c7ce8c191fcd09ae74e8fbb03320a6c0b4881b027e1eb2117c22f04d513c6192842e81df3a9c4f58aed0aba2b8c27885ff20622b442028af301de28ac494859b0d1a1b644a08ab88abb13c445784fa89e32bb42788327133603bc51588af0bfe4094753855d15e614a427e8af70bc6063c53145e38b320cd435e85e315c6121c3c2409f8522027a278caed090a1cfa077c5ff03560be419388af01de13c239fcee515a115762c1855c8c1f357482f865c8bf340742fc8f05198e24ea2fcc9251e0a265a270c5b109c1153e193858b0bf21762270cf170e29137e7b9860e876b0c8c1a78cf519e205241da823b09bd0ed61da84e089bf12dc26f854e8e07166416e8e350e111bb619a882a8a0b14dc28246cb800233a233fc8f711da0cc4495461f80ba01f41fa8f68846b08d430f89bb039a259a335cec11655198e0dd81dd03ae10bc41e8b44811f023c47145f1942a121451143998e421c7c3708ec1073117be14e878287f702e4598866286bb387c1fd8e2484f700041ae41b3836609ec3de45eb9cb63a8c18a45e9896a402a2c7c5c50b8e2b822c2c53b09162a922aec5850b0e27422adc3a31eb1154e48f8485121d13b62d68f7909da1b2a2a5c54b1212120c489454b8902241a2a1c8f1090a23ca20ac583082914fe2418ae286872bc42428ad481df0c9c1a180ee81d303c4074451f93c612144e944d794f6121454544d1874e160c5f184d108b22bb222ac32910260eea21dc2c11ecd105633f855b0aba1c0c26b43e585820d3c7b343af8b621c521c5c91112410d864ca848513090d6e2948cea847b29fc11e435793ca12144ea42818a562e8211ac4c50b1d073e2a18520829708d40a5410d820e043467141c18b52040e1aa88e3004b0d5c05b4013802600941db8e06813f17dc29b88e3082a17b2016c16d013e0ca404c802d16d20064154866b0a7e0d842bc857e805b027c04c8329047e05b42d884c5084e0d6c08185150eb6180c40d8f4d00e6070418081cf0b82343c7388e271caa00b41408740839f02641948fcd1035027e2d884c5013e13a4073409f82da0e2c04f82130eb63dfc2a28161075e0f9428f83c708a9027e262816d0716040c28a816d06b616c4262830103ba39c46fc809f039e235c3f3438b885214dc2fb8b4508760e2a22ac14f064615dc2bc857109863c4c2a58c0b08aa045c125451f8646147c29182390a120394125823287cb06440d2820a875f12ec7bc8535032208e42844191864606421c5cdff0a710e26261852086c708c47a6435387ca00aa1a0cd41029d08f6539848114e9053e191814e8323092c072836282df32844e689ce8297052c1a9416d835605b428a84c502de040a072c14901ca059a0b6c3271d7205b2065cd07064e17e443c8eef0ade0d0477e8ed901322ccc11e80cb071606441c4438b9d66402c2f58d90868317e41938ddb1a2602da0b6c16d06820c9c1c5816c832321e42f885ef032217321c5c5f910f2238a0b6c1ab02d90e1e39f861a82db05b404c823d055a37546768f4c86ef17fc77e436382c2148411d802a849703ac6e0420b8a4206a611c80b6829f0f9c6a9814d029e3ff20b6c16d031f06ac0b7c5ff1dfa413419e83271ac615bc7fc8145035105b62ff8efd209a05b43b0820b055605bc24985530a3d05be2ff8efd02da1d841058377098a07741938d6306ca0e1c0d4816f0322059c69281250496201a0b6c5ff1dfa4134193816d0bd21dac1b181a7031e0ebc1c5418f8bd217fc77e904d0ed60d8c0c783270dda358c2b48ed51a4a113a2f4c5ff1dfa05b410583af8a920fb428f41a98bfe3bf482685e882db17fc77e904d02da1dac1b181a7031e08f20b6c5ff1daa364477e904d064e358c10581a90ad20c9c0b6823d01a20ebc227480797462edc5c88b1700663aaa3b0c1970ec20d8a39fc029111d1c367ce88071fcd11e623c854e849716c41258e3e8d0740bc4a945258a521a0a27dc5ff064a0eea26ac70d0df21cfa25ec3a309a909b63ab900b0d4614ac404407f864208dc05e826d0a4a01fc04b84ef09f612f2409c3e7052e104c7fd8d910322151457f80b68faf307437c860c86c308dc1b04479847612f21e2c48716c50eee1f385d90ada15ac23c847f201606441e24399a01e1f5c7a942f187ce0bc41cc85770775202e8058d910a56390a3cdc3a70f3512e625c8f7890131d2460e48038582) (ReplayFast.packedGroup 6 0x2b6c084832d0b320aec0d39023157e01ec1128f1b02de106c0e98689053e36045f68d7b09360ffc23580590155069e0b4823d005e013c34d86ad05e6152a048c02f02d2013c1f390210296068c21880910eae1a74364837f0715068e1f38335057214ac5b18523090e088c3848fb92045052e0178169009e1cec0ef81bb05e63f0c3eb402f805e013c11f844d06820714017804f089a0d040d3814b03460cc42558e99052d068e0178169097d0246577848515a500be048802f1fba068a0ddca5d090a29320d1c04f047e0d040d18001068610fc0eb855307c6143427682448347075c12983410346013c1a08169037610fc26b82210a3e074c3888735182506ee02783411f4640bc38f859d03f23b0419890070df2103a0d1c169009e10cc0dd83e303460cc460684990c020b9a129c04f0686128c8178356844305a421f833109ad00be0488adb0442152c0488adb04a60ba40b4823d009e00bc0b7422182d208f4110804e84a705a411e804f00020ba4110c5890bf63dfc2a5816f02120734795409185ca02447ee82e9009e08fc1b040918122152c11083a1092216ca110c5930b6a1c8434d8687009e02442a58341044205a42a181df0c96137c19584910ce508863c5816e8123013c11f809106c205ba0fcc169091102462d88169009e0734017823d06821cec325868f0e56299c2dc402f839a173c14e80910b6a2c3c2ac8d010d1619b4152821d0442094c12b81f9005e0fea048c29d039a173c390872b0cf21a1c048825682d309b40b44297934612144d0426d8bfe3b5470283770bfe0f9c2938e3b016d077e474848511cd069e4f9848513e905ae000902e82d3013c11f81691d4e07720b4c16905fe0ba20b4c2c90aa2111a027c169034e0ba4027816b09e20b2422341a7809e05ac065c0cb052e13ea065c0cb1dde341c0d3856b0abe402a0ddc7511491068e4ef848513a105ae0b48539009e1e1c2d183811d4e125a0b4c2ff009d05460b58223185d017e0a682370345013e247804f02a212140b482e909ae017c50a851f06920d04525405f891e05a402784d705a2017a0b4c151091e013c02f809904da0ca40dd81df02d10b262e782c882d3173c2aa8169139906ee19481bb03bf071c189881a8377173c2aa83ae82d316e476481ba82a3123c027805f02a200b426b85f1094e0d041744151891e013c0a882e902d21e2c1a1416985d20d0421f84d70652157428f4151891e013c02f80990b9e077c0b4823d07ce3d6481083a302a22a220efc05f04da077a164c16f05ae152a0efc2c1046e0ca42e786770636071c0a6855502dd05a6247804f00be173c0b4859d05ae23a20b4c48f009e109c0b441bb8b9e156c26c416984da03f456481690e421a1c0dd81bf13c906ee2108f9d075d05a671f85b881fb0ca47d18b0d06621c8439581990d361acc0b482c906d1017e304826d08660f8c07e81bb00be295c0ef89de85930a6c09f8b251e99017e30484470652053419c805f02d2128c19581991601077e30484470652157425181bf08ae1e3a0dfc2b50b723b1c5f583450e5506ee07e86090866111c24f834114ae0d244ef40fd8c1210cc223848501fa127c1a08a490692274207ec4850c120f8c219844704da06ec40d829b0d3216e407e872b06561acc02f867b1492036476389d08377182424284470592077c0df81bb05d50b263048447065218940a6842709a5077e30481de84db09b430482c907c72b342428ae8859309b426b82c905a30ca428f82d1087e1574213834287273e743428f81056a0ca433b881b04460a6c1888891027e06640b442d185d20ca40a6862900be05a406c832b03320dac356868705a207442a942c984da0ba426b8003065217c42bf814d0c5205a406c81990a3e3a0c34386ad06d60db4195829b1ffe0e4c40d857b0ade15d416483e30c3515fe13685f109ae129e21f83490a3d10fe525848514b509b6000826d047a18241a084330a2a051a136c00104da1824016844684db00043048427005a0d0424f84a319761f5c52b87430d361d5a027c26d009e0d861a081c484db123c29c804f0682129c7528361066215fc243826d087e1b3c13d426d9b2215dc136457f891e14e42c8804f0682129c75283311e2a1d0c34d853f0eae10fa29fc0010fb914e64c184851325134e30483290866128c524855d13a112fe4fd848513f912ae46e848511bd052e50b84851449024e194826f04d2024c0a5448f8b1217ec25585d88213042424744ab865212fc24b84ab0b46173c3c38b410f2e26442428980897f0ca4773804e89570c8c19484a792a612144ab42b98b320cd42f087430d36408c39a870e8123340416882b90d6634bc7de81750e6612140484489936a12144dc441b809e111c11e816f089a122456d4263813221aa0d1c1a3094d09861308f130a4503be4f584ab1336098c0eb8af315ee171407784bf08362b42077c26315da03bc5318481029e2b8a268c2370646180c7a644bf84c62bdc55c8aed090a075c57985c501ce12ac4cd852909a112ae0778a6307f308dc1918f4d0627006430142638bee03bc531826319f22bca131c5f701de298c7bf89eb01de298c1918539069e28ac15983510a6e2bb42fb826315a21214457856b10fa15fc3318313133637b42848af902ce14a468a4349865a09221a2c1c70d66)) (q (ReplayFast.packedGroup 6 0x8c00e8f2d0265007600e8f2d190201ac7134087810202a2035c3db07a6069c711401d803a388c0438d9d010202440c6806b02363202035c0151c4200140118d2d00ae00c405f806b0c2e089c054c271016d024612283f119e5021e00e8e23000a005471080231a5a11b44a78ff11902193c7ad8037823608a200ec00502ee008c696849d019e00c400e40059c4a021c00a8e21000a0fd470f84490046066409b403587aa389a002c0051c52024470d80871c4a06640118035015200dc13e83bf032a04da054ce2500ba387c02c81a2806b030c01a4037800a38a40488e1b02ea0054710807d0c5a195432180358a92384a002c0911c3605d400a8e2100fa008c6968285000a387401a8cf3006e02ec06680cf00ae02a2066c023010e388c7128199026e11241128e1e81533cc41064035800a0fc470e40058122386c1428175010e388c00a8e2100fa008c6968423006a320405480050e6602ae0208cf281530054710807d010e388c0488e1b02ea0a1401a8c81004634b40208cf301764174317403580ae0f5c05f8f31006902460438199004604f40118d2d010e388c0488e1d084638940548e2902ae131c67980810e66031c6ce40a99c4a065c26780150a56148a048c0cf010e388c05583f104ae33ca043c0871c4a10f470f80911c3a0f2c71340919c4a021c21e8e1f07e233cc048811b048902460848c80810f021c712408b817602fc3058cf2810f10f470f80151c42008c6968441077a022c6b54015802a021c0668090810f0fb467980871b7e008c69683eb1c3a00fc00a822101523202066c0871b7e005408686411d9e0712045ceeb0e95021e0438015025a320405c80231a5a0fac70e803f011602a679e80cc8117008c69683eb1c3a00fc00a843d1c4a094c0454015802a021e1f68cf2802b388c0118d2d010e00546df828d1c4a02a46ce83eb1c3a108c0688d6b018a1cca068c47701a102a600a8dbf051a389471181a1032a02a431d81de815319640b8401587ba09b471180231a5a2eac054839f1e5a38742118edd02f2044c6b580151b3a05643544015897602140c28573002a073c11c8e58802b224c0428027002a034c14740a9837a387c71181131ad60f247138e1f071e008c696842300ba00dc03b80c5052238940c582971f22099405484e504ce038c1c683bf0c82192415b8e090d721b740d883ab0ce2118214bc423006e1afc35c83a88523400c7758f32851b008c69680371c4602ec0bb849d05a905e60118d2d1c460fac70e8423073e3bb4449841302f22d3471280231a5a388c70e84231b5210247ab869918ce00b454f8ac707ae127464081131b7d05e623480231a5a112423b8d6b1b3a05e43b9426d9c42388c64080231a5a00c41f683eb19e638741eb80cc84b73fa40354257819e008c69680370199094e3138f5b021b008c6968445021905560aa8cf283c301dc0118d2d018a06046eb826704e219042b98ecf184636fa068c1e101a109166b58243804605746964221804634b41f681c519e6189c767807701763d6c1218d9d0442111411442439e6e046c6b54221804634b4110844104531d2c6b542219c3e01740118d2d1c4a0d740bb862f04ce09c46b5818d0bb9077e0118d2d018e388c5d881bc838b008c69683ed184633ca0b8c5dd004634b432782a102e2384c275828b060d05c60b885dd038a38a43218e1b0522077c70f839f0a4212ec1e341df82e201e402e83fd0451071614682991c26190c70d41bd87d638720d0c1990046115c09b415986ea18da091cf331ab62ec2086d0031ad503d62368f8a806b00d410640cf9e5a3202066c30d01722cd2011cd0d0045010e7b18e268047010c0118e1d1756048c09381111b7e32046b580bf006a0334067806b0c2e3d544a68f3705a636740a3832302b2180c6798e1303be1852067c043024e320401181a0808703b47118725004638740218c8107ae033c426886108b62152067ce2301da1c940118e1d008632041eb80cd001e38fc06c80cf14ce03d461a871505660fbc74140f59c46033c0118e1d008632041eb80cd001e04340838d5f1c9206247e7876b06bd033e0118e1d1c46010c64083d7019a1c943df8bab1d16051a066c6650047033409380231c3e32041f88cf307d6388408481f8819b008c70f8e23019a32041f883eb19e6088471040cd80a23b7a011c1c5004603b40288bb5096a033c0668051176a2eac61f81d6804703b40288bb5072e00ac25b80230c12388c1cb8bab1c4e3cb464083db01ea170447c88fd08b61c9448140f584b60a34418402381da2eac01181bd01e908f612681e8844b0f3c713422187a207e61ca83f50b7e0c320efc23f0486093470486631bc907160018e26837720dc1c341a7888a387a00ec20d0c3a196c00e41a3889235aa0d0ce1d02df0f64713416987ee0f820a5cc811c3e04261e98e2681570f6c7134091887a3892027cb550bb100be017878b012100be0178169009e08f40a58109065a02ac0b7414b8646024401782d302960ba40168d09088d052e2c485f51efd024601782d301220c8c1a081d7088e00b443b82e8812300bc027823f012206841f3814b03463cec251414b82960686048802f02d2013c11e8adb0212111c19685990a960a747cd81a11a0902ae74c854a812305a401782d3009e08fc2628091047a) (ReplayFast.packedGroup 6 0x9c4dc80fd13c9038e06884e913c103863fe802681a3034446785131385034627189b9019a08fc3e480d113ca165c07189e313da1c8438f872b0d363b0434886b301f2268c60e860d0a5614b407080271d3a3eec75b8fc502ee030c0d940e1819a2d0c07040f989c6038c06889e313da1cac359871f1d8227942cb89b901f209ec7948d3506d214b429780c30f9a05dc3e48d2681f30334195843b05d9038e0b285fb09c6268c467800399ce07b42e1800281a303443e7850481a3278c06687cf0c12277c0e0802c819b03347ee89e2819b038c49b80cd0a5203d44ef40cd819a278406880e301eb19743d440d381a605b2071c93701c603344f081d701a303444ef40e38a52075c4ef40e1805a277a066c0e113be00b407089df126e233c5c180cd0a5240ac34b89b906562bf42f740cd81c22e0c4678001126e277c29485b113ca3e8c39086791ef203341118d99137103863e783c081a70e0c4f080010f9e27b439086d501a614a449b85ff064a13ec81289d7000a1e6c4e140d3992e071c13184c5170503465c18c96819b278c000902b13ca277c06687cb019f3c5c01740cd8a521fa449b404586420aa4117402791d23f740678a59019a009c0eb804506aa205405b40cf804e20541e040cd81a226b2023c4570b75009e40a8a57019e296c01680cd08ae3ab4023858d002e009c1618b21020e361c10f81ef03f60d3481c40cd94ae26b40678a5b005a28ec28a80cd01b2034c518902f0b72255c3958b330d6606641b6829b1e9a08c400840d383560e0c5998a5d19d2255a066c0cd16d5033e52b80cf1b2a28ec52b89ad019e23a406987ab14b9034e52c80d3199e142c25684630995034e2e2850b0b12001401783a706b6255c2fd8ed681a3034452d851113ea07b427183010fde000c0e8820314ad034652d851113ea03443ce895681a3296c4fa81ed0b2a14444118d33065617fc27182ad0886375409587ef19ce248c70c40cf805a3f7452d40cd83a223a2063c6870b35031660083cd17f102ee19d816c81570e0c0b640a99d5e137204ec95b133a0cc44b44091925a232445c81d311c1022e5ab8927133207344f440878bf22e62039c33109a901ae202839880b307b4001402586aa00946e240438812104c2d08c79193500fe202837c806b1d546b981c70e421a6c018c3290132054433b40059fba00145618ac7005a0056563801514ea00c452380350a5600dc29b8ac8806f0cc413d4035958e005453a8035159216a44378102800b0014304897c806b00c45238001006a2b0c7ec87ff139d00d60008031148e2c34198853f02ee09ec7d1872b0d660da4434800507fe21b413c80c30cfa1c843438ff7139d00c6002897d10de008e06f843a802b0054563800107062b247d18721139e1a1c2ff800512fa192c8318ed6802b0cec5234005800a28447ee8ac70b2a242454c851b0b6a1c843438358800b05940028a4704322b2400a8529158600762ed81d6802b2b1c0008005148e00bc3e58219159100167ee8ac7139e0004181823f09da2b142c985b50e421a1c73f8908800700dc64080031c3a05bc01f8e25004634b401b8c81003a00146df8bab002a0434322861d11b20c34060803519e5005601180031a5a38747118423006e0054710803f1c4a0e446408031000a36fc1d486b70d761ad43108633061a05546ce403f806e00740118449087a04e2001c0371902007400a8e21004634b47138ee1007e35ac1f88cf30172000c1ed8e23087a38941fb8181021a07843208d9d1e9203d2001c0231a5a03147138003006e320400a830d0c2e3d547c2905b0302386c71284c7174100fe00e8ee11c4e000c0118d2d006e320401880051b7e0054710807d030e112432b8e2504e20fdc01f8e1b0306079c2e68e130b82030427f403f9c4e000c16c81e6806f00146df812d1e5a008c6968e231c3a108c00a8e21072200fc0028dbf022635ac06280e10c7a1aec71383d5075100760028dbf003a044c70f8c810212008c69680151c42387c0028dbf175607e41de8cf30d8e188446c80c1006b19a4709401d802a388470f839507ea00743798640803b00547108e1f1ad60e541fa801d004634b4062805d000a36fc03e8bab01f23cdc82d82d31b3a386c0398de5007a0f843668607035a06c47048dc30c720de41b8837b171a09ba00ecd6b1c3e005471080231a5a3204018814b077a1b0c36386450c420bbc1334005806a00140118d2d003a33cc61186271d9e3d6c043810d1c3d007601a8043003a00140bb80151c42008c69680591c3e022c30f80911eb600dc79e4059806a010c00a8e21000a0fdc0bb807d088a04346b5864500b201ac7f64091808600140bb80151c42022c0f5861e810f010c00a8e21000a0fdc0bb807d00ba022c317406b817e182a01ac01d1c3a008c6968e23084610e401a80051c46127454c4043813a008c696801d1c3a00fc00a8e21008635ac0358c81010e111470f8f3d04b5021e0cc8023027901ae0218d6b004634b403580c71b3a0634043406b808635ac0358e130122382413f85491c5102460218d6b00d6384c138801d1c3a00140118d2d0106152471482851c36064c38d8e1f0246046c711406b84ee09cc13c8e1b1c1238a404182d88087008c696874b0086320412180aa8087191430e809d003a010c70e401d8332)))) (q (q (ReplayFast.packedGroup 6 0x1b84343867900f201f403b807b038e095416685cf0aca11d474b83e71021064e67d8810831b01e403e87c519f61f1a00fc193003e20ec0c687ba832720d4005807900f6064c41d802d01561e643dd8875100a0b0410c805f1ece2124417832b091614fa0c9c7bb00f201ec43a8f99100906360e88766830f3c847dd400b9fba225c0c987af0fbe002c444818d0dd21a8c0c383c31041061e7ee8897001622240c987af0652061c400807700f60b040ca88b7091608dc21d8261013233f20cacfdd030e20040c983e50f5d063603c807d19f611cc43d86eb116d002e0058fdd03261ebc0c6805f104106360058fdd108a1f7c0c987af00f201ec1e1818d10ea1a6c06c81c70d5a19ea0c9cfdd0fbe3f7444b81951112002c4228187100201e403e807700f6064c4108219116e1e24239829d039a3a6a0c9c07900f6064a0cacfdd00f201ec3ef83411042064e43a81cd0f11061e7ee87df1fba225c0c987af1fba0654410800b108a017c4448187084e22da0cacfdd00160d24422419380163f74422819310420cb474c878883270c8c7ee807700f6065434582a5073610bc4514187866601e403e84731f3e385a065c22d09ce08440ea400b80ea01e403e80cb05fe22240c9887b19f61b8c78181a110420c7c00582f50fbe20040d58b470f1233bc3d782a70929002e17f87df00fa01e4065818705fe22240c9887b19f61b9c3a388b703460684410833b100216642ef8e1706561b8c20288870356069c6ea807700f201f467d86e5054a002c004807b0f5e0e6c0d684b10e1506b605280a30a61069e06582ff00f201f4444819310f633ec45b81a110420cec40086e3080a221c25681d71145068603e807901960bfc444819310f633ec37486a30341068e03e80790196061c17f8889032621ec67d86e90d46121c24588b71a1620840d0c3c30fbd064e17f81930196061c17f87df111201e403e847309161b8c37486e71e061a8c3a383c310420cec40085991c2e177c195852b05261ebc0caccef0f11064e38b88b6831b365c1e1418785fe225a065c2ff019605660a6832700ea3a2c2b7815881973a9c45187df00ee01ec41083c30d3e0a941cd80cb0f5d05ae277831a81573c5c0168001005e02ac294902f019a1f2c4ea845b0e5a171c2e489dd068226ca055c0ab02d640ba055c0ab02d7000401640ab819e061c2dc872106e614a439685c7015626ac10c802c815702ac0b581870b721ca437a8d510849061e0b584c508be003a0b5c02d02d603320abc157019906167e5826e830702141a941798f16204a0b1c163038105d6256850d0a4905c65a585d882df06e45b94159867a0c5a026c3b7009a09ba0abcf9d004d05561598d8106663f441048702820317443bf868f0201054632580268297365427441398856036403081c705bd04de00085b4826712b42cd81d10a1a3a22095c58709b613dc2e8829b038e1a8c7b88268824712042458d5482270cc4124410d8b2a353a072c32301c90426162848c8107020c3dc4103806619ba069cfdd017b02f4466890301a6042408687f31202164c2da87210e561a1c34d86b3020504363b6800f00362414016810d08ae16bc2058c67164218ac0838487058607ec17b832b0a7d0436069858d11de006c81788bd037e134447241099206034c47788fd11f200bc22d872f0b720364390872b0d0e1a6c36a86e10d66040c00d902f117a00fc04c81bf11f60bf44724103920623bc3b6858b03ae18242fb8347198a22f448088e50b26192c26f80550a6e0cac7c488da81a7000446d802d01a502f648188cd017a000446d816d01a713a400d86650aa20ec40e38d3d189502f605e89050a9e003a05ec5db017a075c00d40bd920623342ff902f117a0c9447e876d204a0eec47c88fb08b618d2021c01f0c95006e0818f170a762ad42c8801b0d1e1cac34c85b6803727140218a070036070a021c043021229b2021cf171536010c51e853b017a281c160834101a62a940818ab501f20c8c3f54103808632c451e40f980023e8a069c04301f228f205ec043147a2aac069853b003625cc6ac88fe803702f45368043147a21641568321046e040c163801a82070cf47b340bd938a010c51e8103140e23fc29d8333056613345598e150d2a02f43578f24817b08dc19080bd0036071c2998b6c8213010c19d8a3c820704240218a3d05822ad415181028213010c51e832110ed010e4e281130086059450340438a760cd40218a6d021a1a1432581c702461a4c34d8719044619440844123821a1a1432581c7008629b429d83350b320ad416e81e511fe07344b982ad10d60104038410d85a61a4409140438226010c29d82d306061d0c3a486870d361acc21a8eb71f76071c02a810c808714ec3068487155616142338042824714ec50388ff0dda13a455941138a762ad41818147000238c40e3811314da098c084c10912e5044e29d8ab50b220c0c0a380010b6a1cac35987210d3638c40e3833118223eec26f810d84460a6c20b897282131b1447f41038a7614fc07ccaab01a7121c6a98584819b033401282ad0bfe3b3406940e3855a17fc3e140d381a6277c30480cc81a7038c4f180d30049038e17f802481a31b54370803e804b03444f087cf01c636544f18025000203e2012c535004903e606889e101c636544f180cd099a) (q (ReplayFast.packedGroup 6 0x2a453c800311e106c60d8802d1fba29ea0d8c583005e02a453c88f103622584294837f0e0a1bec34789b51cfe0ee4517821914f906c60d8882714f506c6262814b032a1c8438f86871d8206c451781b38c9626d20d8c005015229e410c843b068229f41958b2b14e506b60e889b4829729dc4b08529015229e43a688f0815320b41a3882d1ef2408425d814b14f606b4266823b12c202ac53b858b03ee02a42cf41ad945e408453e89b514f606b453b83eb1ead06b649f88f0834f210c50e883f13b5068e22f800483430b041a581fd1a0506560ca8f17000216e47d18d3a832b00042dc81631e2e0654002845d001d06560b180010b723e8c22d845f09f105964a8816512b6000422e841d005e009c30885b90806101439489550dea2d7a0c6c18d12a1064e34189a8831b2904007801b14861b2c4d34007800e0e32081c007020505ae003830882b3001c6934021800e008209bc0071bad03e60038fec8197001c31740c7800e3da205dc0070c0d029600387388147001c33e40a1819a18c4013407f808e01f603c800e80f725ec0558abc80f3182407a403180623c8433d40479552011c48c8fdd15ca146c2dc87210d0e075c5708079143e27740e88e7d0c961e0406c8a55131a02ec21d8a85065606c471c407983ae2b8448c8fdd15ca146c02385b900f61c82023c04715ca117403c407b818e277203ccf17158101de034905d0c3101d606c8030803f0c8c0a686a5096a02a4323816a8017034437884a0801329047918a6e800f0024005807d0e42001c09b859302b21002004c00b00fa1c8400380010b7203e478b887f08b6226a003c07f0eba01fc03e8743003e01d41998c1d0a56001c0c68076800f01f43498009000e029405080a30a621c2c7ad8f8d03ea3e1416d4077801601f439087370ef901d6005807d0e4216542da807f00ea100439b850f0efa01fc03c85470f821d4c2a881c700ee01ec159833705362d14432407580fe01d41a3878c80ff01f439081b280f301f439086ad0d26002c00f807f00f220943f287b705661d8c5878f1d1e6a100203cc07d0e421a4c005801f00f601e42ca8fc51f3616d4108829b168a1e3203cc7b500f601e443a81c70aa206e203fc07f0196007c005807d0e86401c39086ad1ae63a7424e87f6819701e403d801f001616443a7807d0e421a4c00480a501463f147cd80cb1f4501fe03e8743003e1f9460e852b0e42002c7d1818d00fe20620c6cd7707d6199203fc5170ec501f603e81c7032a01fc0c6807d038e1a6c0058551005a068a0c6c07d038e06b40ca81a10d36002c07c818d07862094375880c831b3c5c3e2407d8342002c0c6868700fa064c78b87c518ba1fb20c9c19503421a1c00583e501f204dc65187e2831b06f434d8687003e01e40df8abf07861ed203ec195035a070c03e81a70a6e17a203ec1c300fa01e43708cfb083a06543438193031a0f9462e87f0837b06f409b41c3838606b40ca807505e2069c12e81792025070e03e80790dc233ec20e81a10d0e002c0c6888d18ba03e43f841ad883a06542a881ad00fe064a0cacf17032906fe3db8c5d0fc906f634d868700f201ec2ac8311059a1eda0dcc00b005a1fea0d8c1991665068678b869b00ea06540d081b1101a0bc40dc860910e506e600581a1005a00040ca872b0d66219c3e286e10d0e002c03c807d0372071c16685550aca173c23a41a1832a1cac35986e1001601e403e807700f633ec0d081bd034e220c0c98237005a000404c8cfe834f071c03a82f1034e01d417883e70d361a1c37e800b059a068c01685630456000425e41bd80fa01e43708cfb035a220c0dcc00b003e064c401802c835b1a6c005807500fa01dc1f382f1034600b404c80011a35069e34d801f00f201ec3db8dbb157e0c3c3f187b50656076a0d0c609032b06842a881c7035a069c03e80790dc233ec0e3869b0cf2007c03b807b04a20a743ac877507860d040ca41ad8cf2007c03b807b0f3e094414e8770834319e400f8077034206b43cf8f410ee106b60d08679003e01dc03d81a707363d043ac41a78f2201f403c86e119f61e8c34d83c306821e520d0c6e10d36007c03c807d00f621cc67d888306c20d044538dbb1031056603a8346803f06e400f8159001601e403d81a102da02ec07c8383034d06860d08159001606f40d641b98342007c00581b902da06fc20688a6837f007c0d081b9001605b40ac8fa309d21004288877c8373056400f800b01f206f40df87e3205606e20dec00b02b203e400081a1003e229c81581bc837f0744005815901f2007c1c1878c834315440e38159001601d40e181a1038e070c0ac800b037e226c75f88648387056400f800b0eee070c3c68d7308be034a0e1c07900f61d6433088750ec506fe00580f9036506f62da8593080106e639b84008367002c58784e9080106b600d87fb0b2a06b428d877c835b16d400541a78fc621d441241a1868e2c3c2004159803e1c8475381a10d3605640d381ac83630f0c3e241ad801605b434d8383000217fc769856d0ad606b41e1880b104906b6005880b0fc5069e005906102d905660ac81a283431c8437081a11dca064a0d1c7d5078620620c9c6e10d3601e403e818d03460f0c0c941a38dc21a6c40683c30319068600580bb0bfe01e403e888319f61bfc43941958f2a) (ReplayFast.packedGroup 6 0x2401480130172162c2c6801307e200cc2f3801916162c1410b8b1a806716342c580130bce2bec00c8b0b160a00e413c85351639004e00c858b0b1a004c019804f179e2fd436d8397166e329c02b823d1745013e21e8030806700241ec8031002610f460340138012019c00c858b0b1a004c5e483f1165e00cc0f4823f049a0f7c5ce403380322f2410a80531739004e2c6858b002600241e98c070062110400c85d307d60fc4048854d17a62dc460284c707ea2fc413b817f0206014c5d340318ad215b4027844b017a00240278069006600c2034c069009e02f400c858b0bae16341f8839700261584653804d00ae029c05a8b3716a600e403b827120b22e42034c04f001202f400c8bcf07b62f4a027c06b0bae04bc02783f11cc5015e10d8215174d013e00480bd00d603141ec812f172a01ac0948009017a03141ec85d70ba6013c060817700d615b42b4811d088a002405e80c507b2015c03486171eaa099c5b8405780d615b42b4811d088a002405e80c507b22dc40358009017a03141ec874b0c823d6c7678c23167600641f68bd3018205dc05e80bf00ae083c10a8ba70b163f240b78ba917660fdc5a440c5825e00642c585690ada2f1c5c5811d088a04a45b28b4f0e9619043228ecf0c3a308c10286a7165a2e6c0b78bac818302f4604801917a200242c5858d07a60f6410d8bff17ee1b6c1cb8b39194e0312035c0ff170e2f9407380bd00d600240bb8019178a030402b85d70ba604442228105209e05c45ec83cd17ae0fac04380b717ba308c1388e4d0c4501ae00480ff017a162c2c68be107ae0f445eb8bd900d604f207fc0e7022e042c08c40e7801202f43b28141017a00642c5858d178a2f5c36d8397194e2ca45cc82150479031611e8ba4817b00642e9854d0a6a02e658d858b0b12039a014c029163502d6004858d0166415a028c5d70ba60024019904700a203cc02740918032030405c8b2680a7014c00c858b0bae07745e583f10309021e5eb83f11651019e0338029018900ce1ed83d717f100c65fa83d9180d00a6014863f162500a61e583d316210066014803105f200a45f380010032162c2c481dd010d00a62748028806300c400c81350b120c042c581dd173208d4048808f1bd2022c1998bd4806315bc018828b0512340a018c019055d00a62b5904d005215ac018828703fd00c600c8eb5020a00c42eb8385067a065c33a8140806300a400c8105016a15a42eb856d024a393c098844f0b56059a014c0290032162c2c4858d006202f41b282ab1bee13f40ee800901ce2c6c07f8ba7006617e4045816d17ce242c727845d172a1f6c32640bd8062162c2c480e70eb501ae0288bb4806300642b780291a060a2c72582f9055d00a601882890402005c014858b0b12163400480e7076e2fe458d83c7079a3002018c153002e3b7a005c48b0015006e198848b00c6048c1ee8280801f036401840099fba04dc00d8009005a002409b80bd0036003c78b806b028e03ac1fc8155029605e40a841558002299c71f80fd1d59052e0178009032a1c8437086d5007e052c27c4151805e065439086d50d0e1bf400089c1152e2a8c39780f5083e04e20a5c02f0012065439086e10daa00fc31a8014828f00240ca87290dea003c4bc845312e2257c0a3896f0293122c2814147801200041a08073031903ae19480991dae04cc00c881b030a0eb40758bca80d700240ca80010bfe3bf476a814712f225b44b8880b00d625ba099c2a906c5038e07683ac81a70c5c18a8145035102f6055801a80fb0794750400980122a9c5578481017a27242c3807d0582067419180d312ee086455d81d70916006c29481d30da2327437385650ab21c1c65a86bc81a70fe403e40bd9392038c03e80bd153e163474540bd826e002455380d3017a282c00d807d033a101417184cd01dd038e5058137001e2aec0048aa714de034c0aa848b155d02f64bb813700362724505852901a604cc27480ee80fb02f409b807d12ee003c55d8329148227242ae80e314dd051e15687c280fb290403e80bd826e051a03ec07d02c6075a03ec9c900122a9c00d852903a613dc2408aae801327241a0807d12ee04dc00d81d30a52003c55d8a410c961a1c35684f7005e3b9400480bc826f01e40eb407d80fa218422a4081858e1e4a025c145029205340408323009615cc2af823906a2082c2bc832e811f169c29b880f011d03d60008500816711740d140559f8a015425782fa81532e0c037404d994e0132049c181026d023e2fb808f0a9901be0a880cc80b31bac07a4021983a18341ff833305661acc347861306d20dac62e8ef5018605dc010401f864611e2001cfdd000627ec47881b914ee02a453c830104060162001c00311e206e40b18a76800723c453e8005003e29cc0018a7b00de052c25a8961015229e4587872107321a1c2b28d011369007e0018a7b00de25840548a79003e28bc4788b0f0e421a1c73f89b4803f000c53d806f029620b400f406f800629ec53e8005015229e40d68487091629cc03781c7036229dc0ec89b511e2144471880b3145d01be0028a7d035a122c5398487105a024c03784c8835b000c53d8a7d015229e44788511161e0cfc3ee87210a560cac3438293145e06cc0e38551035a29da0dcc1ad0361000e2fd8003080e27ea001c5fb05a6))) (q (q (ReplayFast.packedGroup 6 0x4fc452807f00d6297c0a6814500ee00340468369010e265c04c8045016d023635686ab0dc23b046208706810f3294547406b951e01ac1248711049e265a03fcae9151e279c61d85c5027e01fc006814d14be3e4c35180cf0ba101fe2e2848109161af439885570dbe1c1a03dc5870e6101de2438d5316fd01d612489e680d7061c7c940698c963e740e380748027004c0dd406780260a0a030c0130cbd017e0098e6480bb004c5b3405b80263be202ac0130a39011e0098602807b004c2ec4037802615f2019c45b015100c606f815a804304dc003c02d1e2e013c0038008803b26646978926800f023c0108003107227fc4dd8a9108ba0acc00e876f0e421c7c06d80dd0d0e1b543488031006603ec699884b06ce1fe40d784870302001a019c45d003a1ca437a8a91068200343ec8a868063117400e87210daa27fc3b780dd01b603646258a911072066401985fd006200344b380f703960e9405d86350cb2026a019c45d003a1c7c34887210daa1a1c4ff876f01ba036c1598a91107203ec699884b06ce1fe40d7848702ee001e295803301ee0e94003403396c60032010c08f00421f444d289e913a20ccc22e8c631066212c1b387210e56121c0bb83ff0d361acc6f080c304f20564245800d1aa6351c05889ae8043023c0108033064602cc00e87210e3e1ca439586d50dc21a4437a80371452284c1a08a21001a1f640cc813a806f1b8436a8303011e16042ca82b30ede312c02d803d006e2b3c4cc80db03960d04006858f080a03dc24183a50d0202ec127864f0d9a30941508cfb02d211c201bc76f0566165402d86b318622d74199884b0ff237841ff827902ee030c61380c680670084059808f01f60074390871f0e561a1c34d86910d6610d4621803d059600cc51483b313ed00ce1b583690186023c2ca810d1a66016c0b98275041201545248a6100ba2d7442583ff02b10086047823f065200cc07d80b3003a1c8438f872b0d0e1a6c76086910d6610d41b481c7053609a4111871913ee205c5308595004234cc4258f0d03e205aa019c0b3047e023c00e87210e3e1cac76086910d6600c45098871159e16541598dad0042378460e8c310c1a0ccc77a81811e1a07c429680c3014500c602f800d09060342014c0131ac500766b9808c801b3f74006808f008d003601885db001a00740eb8a1b005229440198add1fca2452019c037047e00a47bc853509763dba014c04f003a176c018800d03ae2a0450d888515ae00a456e85350976002422f8c3103320642014c5db006200dc11f81d7003a2b5c01985db0062013c00681d7003a2a0450d802903e2017478b8abc80bb0acc1998cbb08b61cf43fc8c3116ba212c06d819b07fe024a01bc01d0062013c006803700ba01840338a811102286c56b8a51066600a42668add1e2e07b40f88abd08b605ac42540678c1200da030c05d006e00744ec854713550176018800d006e007402e860914362b5c48a8f1703e62af456e845b0971017600e804f0c122a0201bc01d0bb6075c4c4401d806200b4006c031032a1cac359871f1d821c9c38087210d3600041698591009e0074033806112c61e844aa8b0d1f7600dc803817704f2030c1ff805d01961ef47a4800d036e050c78540618062065400e80670bb6075c055806080cf004c160832303c63c5c00e80310bb600bc0eb807b00ce02ac56b845b13b21cf406c806906560c540ad823904760a3c04a83ac80d3013c01880ab1502065439586b30b79019e034832b00cd01a6160832303c6034a033c04f12c60c8c0f180310002164413d8d350a560664125819101aa08ca030c7210d0e013c4c48a8114a2276473f864b056a00e200ecf170039014e04c83290266038a00ec053003a01841fc802f0062065439086d50d0e1bf400085910b8a26ac0138a4502721c7422d80f50aca12ca030c3f914a1014e030805280bb0cc471e830f0ac60afc15e81430ca63d3c37780a501f214c402e84f280c300c40ca872100b31a1c3258f9d038e015e06c806080a700c4000804f01fa26da028cfa30e561acc38f8ec10e421a6c7c98c11161a401c7dd803702fa09fc06183ff0f79013e0098fd28063004c7e9804f14a600c4541833100a2262c12489da80a3276c0278a5300622a0c1988e99122d013e00980311d16222c2ed81d715be0fe44c5852913b6074c02589db15062b642ed85c5143a332c0d382b31b02126c344404b86460b0406f80d28063004c0238cc5009e011c4ed807f14a60164375804b15be262c2e781d30c961a2c37d889f006203ba007c00f0725013e017804b8026011c4ed8cc50d62109c3338a53064e262c15a8a830096058c56f85291acd012e4ed8a53056a262c50e832d02be245a020c0131efd00ee1d3800880731cac35987210d363a747dd803b1c7900ce49a80ab13b100c62a085a5073a027c34b402985660ccc2ca87a70e0634cc24e861319bd00661a782c101ae0ed47fc804b1f8d004e009804100262dec5f380090026175c2e9801917b20f3c1e58be1024e04b408d8171170e2d840ae80868033002400985d70ba600645eb83d517c2049c096811b02e22e1c5b0874b0c823b3c611804116510066009858b0b1a4122009c5690026115c2b68031001202f41e8801908a20f6c028401981e611245a8810f17b1004e0098b17009e) (ReplayFast.packedGroup 6 0x24ea00ac0011189004e00088d28023000447b4007921e000609b80010652001c04c8067008e09bc7e6836f00c90006010808f03ae013c0ca87210d0e023c00a801100020094009802c8003004402781950e561acc393866d0e421a1c0008007002a26bc4ac8a331a0234bc14e821d056201f2009c1950e561acc3908687000200540088f2312721e940194007811e0c8c0eb800703c6008c0eb80070582004c1918017098617ac68181d7000e0b040098323002e130c2f5857703ba078c00a801d0c7200d40848232803b007400b84c10aee0c8c0eb80070582004c29183c70636067c6d9401d802e15c42bb81d7000e0b0419d83230a560154195801c802f0c8c0eb800706760b04009801f002e17ac01b852b1d42007201bc1d7000e0b040098323003e005c2f581dd002a14846818035802e18e40248f6b0e2601c200fc1d7000e0b0400f85210476018200fc32303ae001c19d81e3058214ac00e832b00ba007a00ec1950e561acc008827b003a2a42019c64b03920142018c48b0031004e0098033000d004e25d904d068e00cc0ca87210d0e1a6c01882c11ef214d459f800d006a00dc158871f1d82004400982ad04b2015c16789e9137626bc2459006806f03340348026802700c416282c32042060c01a80970a6a2cfc160857b0b5a00cc07585d504de004c72e403580620b04276403180620ca425d904d00b6003418e808f00be16b401b8403032a1c8436a86870066004401180991cba03640ab8b1507322b3a018c4bb209a00cc02d85ad006e100c01881950e421a1c02580a8806312ec826800d011e06543908687006600441cc808b13d2192c53080310a6a0642019cf5707d64082016c9991cfe27a2012c01112ce39fc4dd4015804a075c00a402580f200560088015011e249a00ac02d1ae600b401280150e521bd41a08149001900b600a845f0011009600a8011004a04dc4758f17011e00bc485892708b61cf406c803511860b9c02788f4804b004409b88d080331e1400640158042065439086870022033448d8779004a23cc00a8019004e01bc15a808f0072248200cc01903ad0096008891b004203340ca87210d0e183c25a8c85004d00560088609123500460128033005a065439081c71cfa036400a8133002100ce00a80330652011a019c81b0029009600a8329008a00b40ca872100021314012806b0bb600cc1958e8f0876014c036803f08aa0032036c00301fa26a2029c053002901ae0228025002a00b40ca872100ce003401f806b00a62752035c4270029019e0bc80ea808b0054014c325005100fe240845b01a100ce0ca871f1d82000413d8f29113a14ac0194015809e02ac0168015008a019c01f81c112b9019e40787b2807f00b4022803f038202ac0334045815600b400a8045015600b4000806b004a24bc2708b0900e60032035c4c5005a065401f8687056a192c49f80390469019e343893d1fee231a022c1651e2e254a01fc4c50e42065400340159e2e00fc04783230b6200b405580150002065416089850e46053c006889d19720cac1ee902102b500fe01681950e421b541a0800d0f360022018c031000d00ce1e2800c80633c5c018803300d500c678b808f035600c4019804504260684284403381660022018cf17019a00cc0ca87210d361a1c0d5808f033200c40138045007e01a40334045819a009c0ca87210d361a1c0d5808f03320114055806900d900c61098030808b01ac0cc81a5035600cc0ca872b0d66041c0478045150e0b041b5832b02b60c54454903880d7066478b81950e521bd401784a8806706ac78b808f005e06641918329006602ac033806b00db2654070896480d7065439486f50951019e05581950e421a1c000808f0b6202240368b0d0152116c0c94033832a1cac35987210d0e023c01780670066065439486f509520112033c003022a0daa022ca8701c22baa01fc5b105c2164c0908001011e34d4195815b022a116c5758b0d004d00f6050853d0199003e007804f151d003e4f3803d001e011457a403d801e297c1b2811f00d62bd2007c03d0852297c664800d081a279c5478067001e071c32586850d1a1b7c36c8075159a1a6401f407581320ca407684650821019e4cb89e714be0ad42068a8f0b4e238c1958066807b00f4209804f151e279c61d80771a82124412f8a5f027e17cc03a81b5005e0364660407793ce013c5478af500ee297c08f806b849201aa03bc04f008a2a3a035c997009e2a3c4f38331056a019e0af8924807b104c4f3804f007a1e2c1a080772036297c08f813f00d500f60278a8f065200f42fb806715e901de1b08af480eb0ad42e4903509ee01ec2e88dfb1f021a3c0cc830b0e1a0904194899680cf011452f807f00e9011603b807f06820034664804506d61ab435586e11d82179478a852b0aae3144819846e808b021c16083230b5e01fc1b288a503320354125804500ce059c0408604810f289c046808714bd02362cc807f15d230ec4f3808d09161af470b8fd11b021d0c3a481c7049e1a6c4cb8329086d023603f8365001a1d7c2098487008a11ea043ca271e2e2b3403f8ae9060601dc384817b0e861d140cc86870dc21a544f38dad1d06032406c8d450bfa003203fc32b06ca176c08f8333144e0b047fc814506460c5411c88a5016d01165748a8f13ce)) (q (ReplayFast.packedGroup 5 0x1c028400b811e00b41988001005e09aa003c15f000d00261d1866501150006006800b011e04dc00785cf00620ad4000802d1c7e00ec216832901b2026409983ac8003002c01882b5060604dc00785cf001200540378f792042088c1ee807900020c2c24586a10d461b9c3a48c4108dd0026005800d00520c0c09b80650662002402d40158b2e00c400680290016005478a80590e8500560898060801b002c181808f026e003c29485cf00a200e427a804500760034810806f095a165c00a8019090e013c038885c802b165c2e785cb080a122c07b85671aca1b4c182866a801b0f7436b8078801704dc007852900160014012400b811e04dc1fc80330046009c004c00b01d602641948079008e0fcc2a281610099001604781d7003e0014017800d0b8e0fe400a800f0a5200ec0368ee9082a0024039401f8082023c015840b0a8a03c40b080e901060e2200ac18f07f200dc04781d7001e011401c800d091600fc1918049003e18343a287470dee1bd4252819904960394119805f0a5614d403787f5002901261fc80370095001604783f900a200342e3800703ae0014017800f02ea01ba002c08f005a0fe4028800d0b8e075c810802f000a003c28383dd091614a402981d30ba2307c031400d80ea0032015c24704250036047800d010a02b4057820700f90036047800d064608e418d83190af20a52006c06706460204006804901ca00aa006c00d00fa062c7fe400d864602dc24981890ef60032033c06700ee01ea005c48100fe002a03ec07500f9022e01d800e8113160c0804087801e074400d806c80131464004407f88b20022006c47b001901f623e800c80f711fc006407987ce003203bc3e9001901d60a6800c80cf1064006405fa09a064200dc3f90042182461d802900ae0154066801b00be003200dc3310b8a00c424086bd0aae006a02fc05f08a9006e00d859700dd00c603c8057011e008409b800f0a52005c09983f90652019c0668055001a00c403a80990b9e017c20280770a1230aa03cc029064e005c294842f001d01de23886e90dce1a8c3a38aca8063121c01840759e2e014a030c4870f0a018201ecc9d004100460e880108003000401e400f8002003a039c0011d2501c6000809c80df0004077406d800217e2035c0010cfd01a60008b6e80cb00046de4061800238da02fc0010fc101760008a3480b700045454057800226f202ac0011361014e00089d280a300044c140458002264a01fc00112d100e6000899c806f00043d8403580022a52019c00114c900b60008ad4804b00044ad40238002292a010c00113dd007e000894a803b000447640178002) (ReplayFast.packedGroup 3 0x1fba3c5c027800700060014047801b002e00843e98001005e171434086ad00120152001c003001600bc00084f7038e15440364003801600bc00187d3011e000400280690046009c01285d10d1e01fc047806918e21594680801c801700bc001800100160fe40478069003a04dc00780870111002e0008007005e023c1fc8069056a0ca4005803d025601ac09b808680170cc413540099e46004a003c00500ba023c01a85c500ae1f4c000802f0ba21a3c003800f0022192a003c7d3000a000404780350b8a00bc2e8868f00ba010c02b4003800e00240014007811e00140048023005a014c15a83310016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26090 : (runProg 6 (evenMask 217) (s26090,get4 s26090 0) p26090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4363,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5444 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1998 u40 40),(R Z6646 u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3317,(R Z7550 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4625,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5626,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2351 62),(R Z6808 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3547,(R Z7753 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5133 u84 84) u100 100),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5966,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2661 u116 116),Z6984,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3780⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z6278,Z1649,Z1649⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7259,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z996 u28 28),(R Z5488 u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2149,Z6730,Z2149,Z2149⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z308 7),Z4676,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1199,(R Z5671 u100 100),Z1199,Z1199⟩,⟨(R (R Z2475 u40 40) u64 64),Z6832,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3595,Z7812,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5177 u84 84) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),Z6034,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7047,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3859⟩,⟨⟨(R (R Z781 u12 12) u14 14),(R Z5317 u90 90),(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨(R u65 Z1704 65),Z6379,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7325,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5530 u100 100),Z1077,Z1077⟩,⟨(R u107 Z2222 107),Z6760,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5066 u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5767,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6857,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩,⟨⟨(R Z620 u14 14),Z5209,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1583,Z6106,Z1583,Z1583⟩,⟨(R u117 Z2862 117),(R (R Z7135 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R (R Z5355 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z6478,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z3121 u116 116),Z7416,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5576,Z1113,Z1113⟩,⟨(R (R Z2266 u12 12) u43 43),Z6785,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5096 u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1365 u28 28),Z5827,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6911,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3735⟩,⟨⟨(R u78 Z692 78),Z5237,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1604,(R Z6194 u28 28),Z1604,Z1604⟩,⟨(R u57 Z2945 57),Z7185,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4134 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5398 u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6554 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R Z3233 u64 64),(R Z7484 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4374 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5449 u100 100),Z971,Z971⟩,⟨(R u57 Z2100 57),(R Z6702 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z268 u14 14),Z4643,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),(R Z5633 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2403,Z6812,Z2403,Z2403⟩,⟨Z3566,(R Z7758 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5150 u84 84) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1464,Z5982,Z1464,Z1464⟩,⟨Z2668,(R Z6994 u28 28),Z2668,Z2668⟩,Z3789⟩,⟨⟨(R u71 Z739 71),Z5286,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z6314,Z1656,Z1656⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4422 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),Z5498,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2160,Z6740,Z2160,Z2160⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z315 7),Z4692,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z5686 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6840 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3613,(R Z7821 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z588 76),(R Z5185 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6062 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2790 62),(R Z7080 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨(R u76 Z790 76),(R Z5330 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1734 u38 38),Z6402,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z3057 121),Z7347,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z5545,Z1083,Z1083⟩,⟨(R u107 Z2233 107),Z6766,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,(R (R Z7650 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5073 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5773 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2572,Z6866,Z2572,Z2572⟩,Z3661⟩,⟨⟨(R u78 Z631 78),Z5216,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1589,Z6122,Z1589,Z1589⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7150 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z3886⟩,⟨⟨Z866,(R (R Z5361 u90 90) u100 100),Z866,Z866⟩,⟨Z1820,Z6506,Z1820,Z1820⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7438,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4285 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4561 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1124 u118 118),(R Z5590 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2295,(R Z6791 u116 116),Z2295,Z2295⟩,⟨Z3505,(R Z7728 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5108 u84 84) u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1373,(R Z5841 u112 112),Z1373,Z1373⟩,⟨Z2623,Z6935,Z2623,Z2623⟩,Z3741⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5245,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6210,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2949 121),(R Z7213 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4140 u84 84)⟩,⟨⟨Z919,(R Z5407 u90 90),Z919,Z919⟩,⟨(R u117 Z1914 117),Z6570,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3247,Z7495,Z3247,Z3247⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4391,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,(R Z5466 u112 112),Z977,Z977⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7575,Z3337,Z3337⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4654 u112 112),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1169 71),Z5642,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2439 107),Z6817,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3572,Z7772,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z576 76),(R Z5156 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1472 u30 30),Z5998,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2675,Z7003,Z2675,Z2675⟩,Z3825⟩,⟨⟨(R u71 Z746 71),(R Z5293 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6334,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3019 57),(R Z7281 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),(R Z5514 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2183 u110 110),Z6745,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3385,Z7605,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),Z4707,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5692 u100 100) u112 112),Z1235,Z1235⟩,⟨(R Z2530 u53 53),(R Z6845 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3618,(R Z7838 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5196 u90 90) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1557,Z6077,Z1557,Z1557⟩,⟨(R (R Z2848 u53 53) u56 56),Z7101,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3873⟩,⟨⟨(R u1 Z817 1),(R Z5338 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1755 102),Z6425,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z3071,Z7364,Z3071,Z3071⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4484 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),Z5560,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 Z2239 107),Z6773,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3446,(R Z7690 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5082 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5781,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2581,Z6873,Z2581,Z2581⟩,Z3682⟩,⟨⟨Z651,(R Z5223 u100 100),Z651,Z651⟩,⟨Z1594,Z6142,Z1594,Z1594⟩,⟨(R u57 Z2937 57),Z7157,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4122 u84 84)⟩,⟨⟨Z879,(R Z5376 u90 90),Z879,Z879⟩,⟨Z1827,Z6522,Z1827,Z1827⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7451 u28 28) u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4565,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1129,(R Z5597 u100 100),Z1129,Z1129⟩,⟨Z2318,Z6795,Z2318,Z2318⟩,⟨Z3519,(R (R Z7739 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z484 78),(R Z5117 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1390,(R Z5852 u112 112),Z1390,Z1390⟩,⟨Z2635,(R Z6957 u116 116),Z2635,Z2635⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R (R Z5251 u100 100) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R Z6226 u116 116),Z1635,Z1635⟩,⟨(R u121 Z2955 121),(R Z7225 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4151 u84 84)⟩,⟨⟨Z935,(R Z5419 u100 100),Z935,Z935⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6594 u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3260 u125 125),Z7514,(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4399,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5481 u112 112),Z986,Z986⟩,⟨(R u121 Z2126 121),Z6724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z7586 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4670 u112 112),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1175 71),(R (R Z5665 u100 100) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2455,Z6823,Z2455,Z2455⟩,⟨Z3589,(R Z7801 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z580 76),(R Z5171 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1497 u125 125),Z6018,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2682,Z7023,Z2682,Z2682⟩,Z3837⟩,⟨⟨Z758,Z5302,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z6362 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3031 57),Z7313,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4445,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R Z5524 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2188 u110 110),(R Z6754 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3413,Z7619,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),(R Z5058 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5700 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2542 121),Z6849,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u76 Z596 76),(R Z5202 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1579,Z6090,Z1579,Z1579⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7122,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3877⟩,⟨⟨(R u65 Z840 65),(R (R Z5345 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z6442 u116 116),Z1768,Z1768⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7393 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4492 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5567 u112 112),Z1103,Z1103⟩,⟨Z2253,Z6781,Z2253,Z2253⟩,⟨Z3471,Z7705,Z3471,Z3471⟩⟩,⟨⟨Z440,(R Z5089 u84 84),Z440,Z440⟩,⟨Z1361,(R Z5821 u112 112),Z1361,Z1361⟩,⟨Z2586,Z6894,Z2586,Z2586⟩,Z3713⟩,⟨⟨(R u78 Z683 78),Z5229,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1600,Z6174,Z1600,Z1600⟩,⟨(R u57 Z2941 57),(R Z7170 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z909,(R Z5391 u90 90),Z909,Z909⟩,⟨Z1834,(R Z6542 u28 28),Z1834,Z1834⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7466 u116 116),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5612,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6800,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,(R Z7748 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5128 u84 84) u100 100),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),Z5899,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2655,(R Z6969 u116 116),Z2655,Z2655⟩,Z3764⟩,⟨⟨(R u7 Z716 7),(R Z5257 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z6254 u28 28),Z1640,Z1640⟩,⟨(R u121 Z2962 121),(R Z7246 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨Z943,(R Z5431 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z6622 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3294 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4344 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5446 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6650,Z2083,Z2083⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4627,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5630,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2354 62),Z6809,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,(R Z7755 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5136 u84 84) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R Z2663 u116 116),Z6986,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3782⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,Z6298,Z1650,Z1650⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7262,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5492 u112 112),Z1023,Z1023⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨Z3372,(R Z7593 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z309 7),Z4687,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),(R (R Z5680 u100 100) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2477 u64 64),Z6833,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,(R Z7813 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z585 76),(R Z5178 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6042,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7051 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3860⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R (R Z5320 u90 90) u112 112),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1712,Z6386,Z1712,Z1712⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5531 u100 100),Z1079,Z1079⟩,⟨(R u107 Z2223 107),(R Z6762 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3425,(R Z7643 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z5067 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5768 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6859,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨(R Z621 u14 14),(R Z5210 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1585,Z6110,Z1585,Z1585⟩,⟨(R u117 Z2864 117),Z7139,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z6486 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z3123 u116 116),Z7417,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5579,Z1114,Z1114⟩,⟨(R u107 Z2271 107),Z6786,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3500,(R Z7716 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z464 u12 12),(R Z5102 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1366 u28 28),Z5830,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2613,(R Z6915 u116 116),Z2613,Z2613⟩,Z3737⟩,⟨⟨(R u78 Z695 78),Z5239,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1605,Z6198,Z1605,Z1605⟩,⟨(R u57 Z2946 57),Z7196,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4135 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5401 u90 90) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),(R Z6555 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3234 u64 64),Z7490,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4376 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z5452 u100 100),Z973,Z973⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6714,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3323,Z7569,Z3323,Z3323⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4644,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1163 71),(R Z5636 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2404,Z6814,Z2404,Z2404⟩,⟨Z3568,(R (R Z7764 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z573 76),(R Z5151 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1469 u30 30),Z5986,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2669,(R Z6995 u28 28),Z2669,Z2669⟩,Z3821⟩,⟨⟨(R u71 Z740 71),Z5290,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,Z6318,Z1658,Z1658⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7276 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u53 53),Z5501,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2161,Z6741,Z2161,Z2161⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z317 7),Z4702,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),(R (R Z5687 u100 100) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,⟨Z3614,Z7827,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z589 76),(R Z5192 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨Z2825,Z7089,Z2825,Z2825⟩,Z3864⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5332 u90 90),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1736,(R Z6410 u28 28),Z1736,Z1736⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7355 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4474 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,Z5549,Z1086,Z1086⟩,⟨(R u107 Z2236 107),(R Z6769 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3441,Z7654,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5774,Z1296,Z1296⟩,⟨Z2573,Z6870,Z2573,Z2573⟩,Z3663⟩,⟨⟨(R u78 Z632 78),Z5220,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1590,(R Z6130 u28 28),Z1590,Z1590⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7152,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R Z3903 u84 84)⟩,⟨⟨Z869,(R (R Z5362 u90 90) u100 100),Z869,Z869⟩,⟨Z1821,Z6509,Z1821,Z1821⟩,⟨(R u62 Z3181 62),(R Z7442 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4562 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u118 118),(R (R Z5591 u100 100) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2299,Z6792,Z2299,Z2299⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5109 u84 84),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1375,(R Z5842 u112 112),Z1375,Z1375⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,Z3752⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5246,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6211,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z922,(R Z5410 u90 90),Z922,Z922⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6577,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3257,(R Z7499 u116 116),Z3257,Z3257⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5467,Z980,Z980⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3339,(R Z7578 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z290 78),(R Z4655 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1171 71),Z5645,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2440 107),Z6818,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,(R Z7792 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5165 u84 84) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1487,Z6002,Z1487,Z1487⟩,⟨Z2676,(R Z7014 u116 116),Z2676,Z2676⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R Z5296 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1669 1),Z6338,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z3020 57),Z7282,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4442 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,Z5515,Z1054,Z1054⟩,⟨(R Z2185 u110 110),(R Z6746 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3386,(R Z7610 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),Z4708,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5693 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7849 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z593 76),(R Z5198 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1560,Z6078,Z1560,Z1560⟩,⟨(R Z2850 u56 56),(R Z7105 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3874⟩,⟨⟨(R u1 Z823 1),(R Z5339 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1756 102),Z6426,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z3092 u64 64),Z7367,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4486 u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),Z5564,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2240 107),Z6775,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3447,(R Z7691 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5086 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5782,Z1341,Z1341⟩,⟨Z2582,Z6878,Z2582,Z2582⟩,Z3707⟩,⟨⟨(R u78 Z679 78),Z5225,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1595,Z6154,Z1595,Z1595⟩,⟨(R u57 Z2938 57),Z7159,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4123 u84 84)⟩,⟨⟨Z882,(R Z5380 u90 90),Z882,Z882⟩,⟨Z1828,(R Z6526 u116 116),Z1828,Z1828⟩,⟨(R u126 Z3200 126),Z7455,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4567,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z5609,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2319,(R Z6796 u28 28),Z2319,Z2319⟩,⟨Z3521,(R Z7741 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z493,(R (R Z5120 u84 84) u112 112),Z493,Z493⟩,⟨Z1391,Z5855,Z1391,Z1391⟩,⟨Z2637,(R Z6961 u28 28),Z2637,Z2637⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R Z5252 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z6234,Z1637,Z1637⟩,⟨(R u121 Z2956 121),Z7232,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4158 u84 84)⟩,⟨⟨Z938,Z5421,Z938,Z938⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6602,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z3261 u125 125),Z7515,(R Z3261 u125 125),(R Z3261 u125 125)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4400,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5482,Z989,Z989⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7588 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z304 7),(R Z4671 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5666 u100 100),Z1182,Z1182⟩,⟨Z2458,(R Z6829 u28 28),Z2458,Z2458⟩,⟨Z3591,Z7802,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5172 u84 84) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1498 u125 125),(R Z6022 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2686,(R Z7025 u116 116),Z2686,Z2686⟩,Z3840⟩,⟨⟨Z778,Z5305,Z778,Z778⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3033 57),Z7320,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R (R Z5525 u100 100) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z2217 107),Z6756,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3415,(R Z7621 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z336 7),(R Z5060 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5707 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6850,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩,⟨⟨(R u76 Z597 76),(R Z5206 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1580,(R Z6094 u116 116),Z1580,Z1580⟩,⟨(R u120 Z2856 120),(R Z7126 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3878⟩,⟨⟨(R u65 Z843 65),(R Z5346 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6446,Z1771,Z1771⟩,⟨(R Z3118 u116 116),Z7405,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5570 u112 112),Z1105,Z1105⟩,⟨Z2254,Z6782,Z2254,Z2254⟩,⟨Z3472,Z7706,Z3472,Z3472⟩⟩,⟨⟨Z450,(R (R Z5090 u84 84) u100 100),Z450,Z450⟩,⟨(R Z1362 u28 28),(R Z5822 u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6895,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3715⟩,⟨⟨(R u78 Z684 78),Z5233,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1601,Z6178,Z1601,Z1601⟩,⟨(R u57 Z2942 57),(R Z7172 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5395 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R Z6545 u28 28),Z1838,Z1838⟩,⟨Z3211,Z7470,Z3211,Z3211⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5615,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6804 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3531,(R Z7750 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5130 u84 84) u100 100),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨Z2658,Z6976,Z2658,Z2658⟩,Z3769⟩,⟨⟨(R u7 Z719 7),Z5269,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,Z6258,Z1642,Z1642⟩,⟨(R u121 Z2963 121),(R Z7250 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z958,Z5433,Z958,Z958⟩,⟨(R u7 Z1995 7),Z6626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7533,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4371,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u84 84),(R (R Z5447 u100 100) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),(R Z6666 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4628,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5631,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2360 62),Z6810,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3563,(R Z7756 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5137 u84 84) u100 100),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1459,Z5974,Z1459,Z1459⟩,⟨(R Z2664 u116 116),(R Z6990 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3783⟩,⟨⟨(R u71 Z733 71),Z5276,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,Z6302,Z1654,Z1654⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7265,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4419,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5493 u112 112),Z1025,Z1025⟩,⟨Z2157,Z6735,Z2157,Z2157⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z310 7),Z4688,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1207 u56 56),(R Z5681 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6835,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3608,Z7814,Z3608,Z3608⟩⟩,⟨⟨(R u76 Z586 76),(R Z5181 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1541 126),Z6046,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7062,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5321 u90 90),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1714,Z6390,Z1714,Z1714⟩,⟨(R u121 Z3055 121),Z7329,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4229⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1080,Z5543,Z1080,Z1080⟩,⟨(R u107 Z2224 107),Z6764,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3427,(R Z7646 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z5071 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5769 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,Z6863,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R u78 Z628 78),Z5212,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1586,Z6114,Z1586,Z1586⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7145,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5357 u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R Z6494 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7421 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4511 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z5586,Z1116,Z1116⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6787,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3501,(R Z7721 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R Z5103 u84 84) u100 100),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1369,Z5837,Z1369,Z1369⟩,⟨Z2619,Z6919,Z2619,Z2619⟩,Z3738⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5240 u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1606,Z6202,Z1606,Z1606⟩,⟨(R u57 Z2947 57),(R Z7200 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4136 u84 84)⟩,⟨⟨Z917,(R (R Z5402 u90 90) u112 112),Z917,Z917⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6558 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z3235 u64 64),(R Z7491 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4383,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,(R Z5453 u100 100),Z974,Z974⟩,⟨(R u121 Z2115 121),Z6716,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7571,Z3326,Z3326⟩⟩,⟨⟨(R Z270 u38 38),Z4647,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1165 71),(R Z5637 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2423 u43 43),Z6815,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3569,(R (R Z7768 u28 28) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z574 76),(R Z5152 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1470 u30 30),(R Z5990 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2670,(R Z6997 u28 28),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R u71 Z742 71),Z5291,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6325,Z1659,Z1659⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7279,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z35,Z4432,Z35,Z35⟩,⟨(R Z1049 u53 53),(R Z5509 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2162,Z6742,Z2162,Z2162⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),Z4703,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5688 u100 100) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2509 57),(R Z6842 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7828 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z590 76),(R Z5193 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1554,Z6070,Z1554,Z1554⟩,⟨Z2842,(R Z7097 u28 28),Z2842,Z2842⟩,Z3866⟩,⟨⟨Z811,(R (R Z5333 u90 90) u112 112),Z811,Z811⟩,⟨(R u102 Z1743 102),Z6418,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z3059 121),(R Z7356 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4476 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5550,Z1088,Z1088⟩,⟨(R u107 Z2237 107),Z6770,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3443,Z7661,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5777,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2576,Z6871,Z2576,Z2576⟩,Z3665⟩,⟨⟨(R u78 Z635 78),Z5221,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1591,Z6134,Z1591,Z1591⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7154,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z3927 u100 100)⟩,⟨⟨Z875,(R Z5374 u90 90),Z875,Z875⟩,⟨Z1822,Z6511,Z1822,Z1822⟩,⟨(R u62 Z3182 62),(R Z7446 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4287 u90 90) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4563 u112 112),Z164,Z164⟩,⟨(R Z1127 u118 118),(R Z5592 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2310,Z6793,Z2310,Z2310⟩,⟨Z3512,(R Z7735 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5113 u84 84),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1381,(R Z5845 u112 112),Z1381,Z1381⟩,⟨Z2633,Z6940,Z2633,Z2633⟩,Z3754⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5248 u100 100),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6218,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2952 121),Z7220,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z926,(R Z5411 u90 90),Z926,Z926⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6579,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3258 u125 125),Z7505,(R Z3258 u125 125),(R Z3258 u125 125)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4396 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5471,Z982,Z982⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6722,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,Z7581,Z3341,Z3341⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4666 u112 112),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1172 71),Z5652,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2446 107),Z6820,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3575,Z7797,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z578 76),(R Z5166 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1495 u125 125),Z6006,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2680,Z7018,Z2680,Z2680⟩,Z3833⟩,⟨⟨(R u71 Z749 71),(R Z5297 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z6342 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3022 57),(R Z7288 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4443 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),Z5519,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2186,Z6749,Z2186,Z2186⟩,⟨Z3388,Z7614,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),Z4730,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5696 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6847 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7851 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z594 76),(R Z5200 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1566,Z6079,Z1566,Z1566⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7112,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3875⟩,⟨⟨(R u1 Z825 1),(R Z5342 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1757 102),Z6427,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7371,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4488 u100 100) u112 112),Z88,Z88⟩,⟨(R Z1101 u30 30),Z5565,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3469,(R (R Z7695 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5087 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z5788,Z1355,Z1355⟩,⟨Z2584,(R Z6879 u116 116),Z2584,Z2584⟩,Z3708⟩,⟨⟨(R u78 Z680 78),Z5227,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1597,(R Z6162 u116 116),Z1597,Z1597⟩,⟨(R u57 Z2939 57),(R Z7161 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4124 u84 84)⟩,⟨⟨Z887,(R Z5381 u90 90),Z887,Z887⟩,⟨Z1832,(R Z6534 u28 28),Z1832,Z1832⟩,⟨(R u126 Z3203 126),Z7461,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z194,Z4570,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5610 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,Z6797,Z2320,Z2320⟩,⟨Z3522,(R Z7742 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z514 u12 12),(R Z5121 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,Z5862,Z1392,Z1392⟩,⟨Z2651,Z6964,Z2651,Z2651⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R Z5253 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z6242,Z1638,Z1638⟩,⟨(R u121 Z2957 121),Z7241,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4159 u84 84)⟩,⟨⟨Z940,(R Z5424 u112 112),Z940,Z940⟩,⟨(R u7 Z1990 7),Z6614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3291 126),(R Z7520 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4403,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u28 28),Z5486,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2136,Z6727,Z2136,Z2136⟩,⟨Z3355,(R Z7589 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z305 7),Z4674,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5667 u100 100),Z1193,Z1193⟩,⟨Z2461,Z6830,Z2461,Z2461⟩,⟨Z3593,Z7804,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5173 u84 84) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1499 u125 125),Z6026,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u117 Z2758 117),(R Z7032 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3854⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5312,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1695 65),Z6374,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3045 121),(R Z7322 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4448,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R Z5526 u100 100),Z1070,Z1070⟩,⟨(R u107 Z2220 107),Z6757,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3420,Z7622,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5061 u84 84) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),Z5762,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2547 121),Z6852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R u76 Z598 76),(R Z5207 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1581,Z6098,Z1581,Z1581⟩,⟨(R u120 Z2858 120),(R Z7130 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3879⟩,⟨⟨(R u65 Z845 65),(R Z5350 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R Z6454 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z3119 u116 116),(R Z7409 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R Z5571 u112 112),Z1107,Z1107⟩,⟨Z2256,(R Z6783 u28 28),Z2256,Z2256⟩,⟨Z3489,(R Z7710 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z460,(R Z5092 u84 84),Z460,Z460⟩,⟨(R Z1363 u28 28),Z5823,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6899 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3732⟩,⟨⟨(R u78 Z686 78),Z5234,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1602,Z6182,Z1602,Z1602⟩,⟨(R u57 Z2943 57),Z7179,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5396 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z6546 u28 28),Z1871,Z1871⟩,⟨Z3231,(R Z7472 u116 116),Z3231,Z3231⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4586,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5616,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6806,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,(R Z7751 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5131 u84 84) u100 100) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u76 Z1430 76),Z5958,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2659,Z6979,Z2659,Z2659⟩,Z3776⟩,⟨⟨(R u7 Z720 7),(R Z5270 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,Z6269,Z1643,Z1643⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7251 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4167 u84 84)⟩,⟨⟨Z961,(R Z5436 u112 112),Z961,Z961⟩,⟨(R u7 Z1996 7),Z6638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z7535,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4372,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5448 u100 100),Z969,Z969⟩,⟨(R u57 Z2091 57),(R Z6694 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z7563,Z3321,Z3321⟩⟩,⟨⟨Z247,Z4631,Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5632 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3564,(R (R Z7757 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5149 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1461,Z5978,Z1461,Z1461⟩,⟨Z2665,(R Z6992 u28 28),Z2665,Z2665⟩,Z3787⟩,⟨⟨(R u71 Z736 71),(R Z5285 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z6310 u28 28),Z1655,Z1655⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7266,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5497,Z1044,Z1044⟩,⟨Z2159,(R Z6738 u28 28),Z2159,Z2159⟩,⟨Z3375,(R (R Z7595 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z314 7),Z4691,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5685 u100 100),Z1210,Z1210⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6837 u116 116),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3611,(R Z7817 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z587 76),(R Z5182 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6058,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7076,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3862⟩,⟨⟨(R u78 Z787 78),(R (R Z5328 u90 90) u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1726,(R Z6394 u116 116),Z1726,Z1726⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7337,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5544 u112 112),Z1082,Z1082⟩,⟨(R u107 Z2226 107),Z6765,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3428,(R Z7648 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R Z5072 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5772 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2567,Z6865,Z2567,Z2567⟩,Z3651⟩,⟨⟨(R u78 Z629 78),(R Z5215 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1588,Z6118,Z1588,Z1588⟩,⟨(R u120 Z2913 120),Z7146,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3885⟩,⟨⟨Z864,(R (R Z5358 u90 90) u100 100),Z864,Z864⟩,⟨(R (R Z1814 u100 100) u103 103),Z6502,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7428,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z141,Z4559,Z141,Z141⟩,⟨Z1119,(R Z5588 u100 100),Z1119,Z1119⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6789,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3503,Z7722,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z470 76),(R Z5105 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5838 u112 112),Z1372,Z1372⟩,⟨Z2620,Z6926,Z2620,Z2620⟩,Z3739⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5241,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1614,Z6209,Z1614,Z1614⟩,⟨(R u57 Z2948 57),Z7209,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4139 u84 84)⟩,⟨⟨Z918,(R Z5406 u90 90),Z918,Z918⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6562 u28 28) u116 116),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3246,Z7494,Z3246,Z3246⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,Z5465,Z976,Z976⟩,⟨(R u121 Z2117 121),Z6718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7572,Z3333,Z3333⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4650 u112 112),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u71 Z1167 71),Z5641,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2427 u43 43),(R Z6816 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3570,Z7770,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z575 76),(R Z5155 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1471 u30 30),Z5994,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2674,(R (R Z6999 u28 28) u116 116),Z2674,Z2674⟩,Z3824⟩,⟨⟨(R u71 Z745 71),(R Z5292 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z6327,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3018,Z7280,Z3018,Z3018⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,Z5511,Z1051,Z1051⟩,⟨Z2177,Z6744,Z2177,Z2177⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5691 u100 100) u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2521 57),(R Z6844 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,(R Z7832 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z591 76),(R Z5195 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1555,Z6074,Z1555,Z1555⟩,⟨Z2843,Z7100,Z2843,Z2843⟩,Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5334 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),Z6422,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7358 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4482 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R Z5559 u112 112),Z1089,Z1089⟩,⟨(R u107 Z2238 107),Z6772,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3445,(R Z7676 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5778,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2579,(R Z6872 u116 116),Z2579,Z2579⟩,Z3668⟩,⟨⟨Z641,Z5222,Z641,Z641⟩,⟨Z1592,Z6138,Z1592,Z1592⟩,⟨(R u57 Z2936 57),(R Z7156 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z3947 u112 112)⟩,⟨⟨Z877,(R (R Z5375 u90 90) u112 112),Z877,Z877⟩,⟨Z1826,Z6518,Z1826,Z1826⟩,⟨(R u62 Z3191 62),(R Z7447 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4564 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1128 u118 118),(R Z5596 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2316,Z6794,Z2316,Z2316⟩,⟨Z3517,(R Z7737 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5115 u84 84) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,(R Z5846 u112 112),Z1388,Z1388⟩,⟨Z2634,(R Z6944 u116 116),Z2634,Z2634⟩,Z3756⟩,⟨⟨Z705,(R Z5250 u100 100),Z705,Z705⟩,⟨Z1633,Z6222,Z1633,Z1633⟩,⟨(R u121 Z2953 121),Z7221,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4150 u84 84)⟩,⟨⟨Z928,(R Z5417 u90 90),Z928,Z928⟩,⟨(R u102 Z1957 102),Z6586,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3259 u125 125),(R Z7512 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4397,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5472,Z983,Z983⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6723,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,Z7582,Z3351,Z3351⟩⟩,⟨⟨(R u102 Z292 102),(R Z4667 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1174 71),(R Z5664 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6822,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3579,Z7799,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z579 76),(R Z5170 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1496 u125 125),Z6014,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2681,(R Z7020 u116 116),Z2681,Z2681⟩,Z3835⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6346,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3029 57),Z7301,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4444 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),(R Z5522 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2187 u110 110),Z6751,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3412,(R Z7616 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4731,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u57 Z1244 57),(R Z5697 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2541 121),Z6848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u76 Z595 76),(R (R Z5201 u90 90) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1574,Z6086,Z1574,Z1574⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7121,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3876⟩,⟨⟨(R u1 Z828 1),(R Z5344 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1762 u100 100),Z6434,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7384,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5566 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,⟨Z3470,Z7699,Z3470,Z3470⟩⟩,⟨⟨Z436,(R Z5088 u84 84),Z436,Z436⟩,⟨Z1358,(R Z5817 u112 112),Z1358,Z1358⟩,⟨Z2585,Z6880,Z2585,Z2585⟩,Z3710⟩,⟨⟨(R u78 Z681 78),(R Z5228 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1598,Z6170,Z1598,Z1598⟩,⟨(R u57 Z2940 57),(R Z7168 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z897,(R (R Z5390 u90 90) u112 112),Z897,Z897⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,⟨(R u126 Z3206 126),Z7462,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4571,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5611,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,Z6799,Z2336,Z2336⟩,⟨Z3524,(R (R Z7746 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5125 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1393,Z5868,Z1393,Z1393⟩,⟨Z2652,Z6965,Z2652,Z2652⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5256 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,Z6246,Z1639,Z1639⟩,⟨(R u121 Z2961 121),Z7242,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨Z942,Z5425,Z942,Z942⟩,⟨(R u7 Z1992 7),Z6618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7522 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4404,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z994 u28 28),Z5487,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2145,(R Z6729 u116 116),Z2145,Z2145⟩,⟨Z3357,(R Z7590 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z306 7),Z4675,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R Z5670 u100 100),Z1196,Z1196⟩,⟨Z2467,Z6831,Z2467,Z2467⟩,⟨Z3594,(R Z7806 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5176 u84 84) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),Z6030,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7046,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3858⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5315 u90 90) u100 100),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u65 Z1698 65),Z6377,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z3046 121),Z7323,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5527 u100 100),Z1076,Z1076⟩,⟨(R u107 Z2221 107),Z6758,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3422,(R Z7628 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),(R Z5063 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),Z5766,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨Z1582,Z6102,Z1582,Z1582⟩,⟨(R u120 Z2860 120),(R Z7131 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R (R Z5353 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z6462,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z3120,(R Z7413 u28 28),Z3120,Z3120⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5575,Z1108,Z1108⟩,⟨Z2259,Z6784,Z2259,Z2259⟩,⟨Z3491,Z7712,Z3491,Z3491⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z5095 u84 84) u112 112),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1364 u28 28),Z5826,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2611 u118 118),Z6910,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3733⟩,⟨⟨(R u78 Z689 78),(R Z5235 u100 100),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1603,Z6186,Z1603,Z1603⟩,⟨(R u57 Z2944 57),Z7182,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4132 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5397 u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z6547 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3232 u64 64),(R Z7477 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4587,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5625 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6807,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,(R (R Z7752 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5132 u84 84) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),Z5962,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2660 u116 116),(R Z6980 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1644,Z6271,Z1644,Z1644⟩,⟨Z2965,(R (R Z7255 u28 28) u116 116),Z2965,Z2965⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5437,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7540,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26090 ok26090)
