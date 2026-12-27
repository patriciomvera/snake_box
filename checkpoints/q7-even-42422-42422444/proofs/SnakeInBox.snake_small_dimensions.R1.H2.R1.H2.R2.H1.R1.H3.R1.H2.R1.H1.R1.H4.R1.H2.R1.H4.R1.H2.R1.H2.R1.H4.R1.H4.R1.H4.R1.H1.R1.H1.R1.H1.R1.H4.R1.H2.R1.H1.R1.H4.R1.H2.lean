import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s27595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436316774) (lf 90117) (lf 90117)) (node (lf 128655344099490) (lf 963882476215304264) (lf 128655344099490) (lf 128655344099490)) (node (lf 122060489244826) (lf 1071957877390688292) (lf 122060489244826) (lf 122060489244826)) (lf 3195163)) (node (node (lf 112711552835717) (lf 1144042956669141032) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 9371927891819419615318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 1071984267414585406) (lf 128108608643271) (lf 128108608643271)) (lf 3408215)) (node (node (lf 84023517546408279781031942) (lf 14362820694) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023044291) (lf 1044931879700398088) (lf 127008023044291) (lf 127008023044291)) (lf 17114718439) (lf 10469310471)) (node (node (lf 10625756950164884619280) (lf 136354877866086) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5839151123) (lf 1044931880505704468) (lf 5839151123) (lf 5839151123)) (lf 2040041) (lf 10470227992))) (node (node (node (lf 1597603) (lf 139649520484392) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1080983764853276744) (lf 4228243495) (lf 4228243495)) (node (lf 14967070935) (lf 1044939578295173158) (lf 14967070935) (lf 14967070935)) (lf 3326247)) (node (node (lf 2214731785) (lf 100067101442102) (lf 2214731785) (lf 2214731785)) (node (lf 104466155389082) (lf 9150666042126304673878) (lf 104466155389082) (lf 104466155389082)) (lf 9076870068535266164902) (lf 3375461)) (node (node (lf 10268893333) (lf 15704342600) (lf 10268893333) (lf 10268893333)) (node (lf 120410282221763) (lf 5682263784414951669772) (lf 120410282221763) (lf 120410282221763)) (lf 16174948529) (lf 15435874315)) (node (node (lf 15235080355) (lf 1035927976699035702) (lf 15235080355) (lf 15235080355)) (node (lf 1745107) (lf 999900282413105174) (lf 1745107) (lf 1745107)) (lf 140203773386943) (lf 119856968712216))) (node (node (node (lf 1220741) (lf 1053942375476805672) (lf 1220741) (lf 1220741)) (node (lf 1378131176212152338) (lf 8412670172889455689804) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1843361) (lf 1044946175633473578) (lf 1843361) (lf 1843361)) (lf 3408193)) (node (node (lf 10403094675) (lf 1008918478260535372) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 9372026973210245202010) (lf 1597507) (lf 1597507)) (lf 1630363545429098570) (lf 3260783)) (node (node (lf 10404368998033136959498) (lf 125358553464916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14027432139) (lf 828747003226963980) (lf 14027432139) (lf 14027432139)) (lf 2023543) (lf 123151745351691)) (node (node (lf 56627600613411) (lf 9371972910223507357750) (lf 56627600613411) (lf 56627600613411)) (node (lf 14430036119) (lf 8191210137324945391642) (lf 14430036119) (lf 14430036119)) (lf 3449251) (lf 9371909843336049639448))) (node (node (node (lf 10201669764) (lf 1117010363385823272) (lf 10201669764) (lf 10201669764)) (node (lf 101717107957927) (lf 9371954907919625748556) (lf 101717107957927) (lf 101717107957927)) (node (lf 8634112179769926238370) (lf 909831590682116158) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342667)) (node (node (lf 117108525703317) (lf 12483739702) (lf 117108525703317) (lf 117108525703317)) (node (lf 15369674957) (lf 5460866824533992112136) (lf 15369674957) (lf 15369674957)) (lf 69826572574827) (lf 3375481)) (node (node (lf 87971467575436) (lf 128657491050586) (lf 87971467575436) (lf 87971467575436)) (node (lf 53331750395977) (lf 7674755338759085572108) (lf 53331750395977) (lf 53331750395977)) (lf 17114783959) (lf 1008926169741606923)) (node (node (lf 26940786647049) (lf 981902378993926230) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159665344664) (lf 127555698163744) (lf 123159665344664) (lf 123159665344664)) (lf 3326221) (lf 128653330300968)))) (node (node (node (node (lf 155659) (lf 17046929534) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1117004865827602504) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690034775) (lf 828755801064947750) (lf 53332690034775) (lf 53332690034775)) (lf 3326235)) (node (node (lf 112161729912964) (lf 1409096) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416630936) (lf 8855446079352376918102) (lf 12416630936) (lf 12416630936)) (node (lf 135805324288199) (lf 8191291228506517274698) (lf 135805324288199) (lf 135805324288199)) (lf 3391835)) (node (node (lf 118209782145171) (lf 15436562534) (lf 118209782145171) (lf 118209782145171)) (node (lf 180325276262470) (lf 999900281473581064) (lf 180325276262470) (lf 180325276262470)) (lf 202317723713616) (lf 327691)) (node (node (lf 15033704600) (lf 139653681234026) (lf 15033704600) (lf 15033704600)) (node (lf 14295916739) (lf 8191264177221939052564) (lf 14295916739) (lf 14295916739)) (lf 2089087) (lf 83567715876888))) (node (node (node (lf 1409359877) (lf 13690830888) (lf 1409359877) (lf 1409359877)) (node (lf 3288719401) (lf 1117015860944044104) (lf 3288719401) (lf 3288719401)) (node (lf 1144037465621479638) (lf 1044949473899970598) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244331)) (node (node (lf 5436088337) (lf 112162669690956) (lf 5436088337) (lf 5436088337)) (node (lf 11732696719070564040734) (lf 8486511200076538052698) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 136905372803303) (lf 3506533)) (node (node (lf 10268893321) (lf 116561923440716) (lf 10268893321) (lf 10268893321)) (node (lf 15772246211) (lf 6272559594774731063308) (lf 15772246211) (lf 15772246211)) (lf 974899) (lf 16643981323)) (node (node (lf 1351717) (lf 1144014369366540342) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 1044943975268007958) (lf 52232641372183) (lf 52232641372183)) (lf 2089185) (lf 128653061865496))) (node (node (node (lf 319495) (lf 139650460008488) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 8634040108973627719756) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 855785096081817648) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 12013723795) (lf 1144030865128407124) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 9150612004428334268512) (lf 1630403) (lf 1630403)) (lf 13355938164155175485482) (lf 3375473)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1712331) (lf 828753600296828940) (lf 1712331) (lf 1712331)) (lf 8121147447) (lf 1008918473160097803)) (node (node (lf 88859811120682653817520134) (lf 9372062982216054931510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798001593970114710) (lf 1044949473094664218) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707) (lf 8855446045267516456984))) (node (node (node (lf 106507) (lf 1117012562409111592) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 9150666036628746534988) (lf 101717107859607) (lf 101717107859607)) (node (lf 195719848542244) (lf 1071961177267748926) (lf 195719848542244) (lf 195719848542244)) (lf 3457357)) (node (node (lf 7822122132367603810436) (lf 117659958689846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 125358554316994) (lf 1044916486537379848) (lf 125358554316994) (lf 125358554316994)) (lf 61030076833839) (lf 3473785)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (node (lf 53331750363153) (lf 8191291194421656813580) (lf 53331750363153) (lf 53331750363153)) (lf 16577650871) (lf 1144034160575987723)) (node (node (lf 1400875) (lf 1008926175781453914) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 1044949473497317408) (lf 1794139) (lf 1794139)) (lf 3260687) (lf 12483657884)))) (node (node (node (node (lf 548883) (lf 1117010365802020950) (lf 548883) (lf 548883)) (node (lf 96768634421388) (lf 1026938369496236104) (lf 96768634421388) (lf 96768634421388)) (node (lf 53332690001951) (lf 1044931881713664038) (lf 53332690001951) (lf 53332690001951)) (lf 3277089)) (node (node (lf 385035) (lf 14631141466) (lf 385035) (lf 385035)) (node (lf 136351858475160) (lf 8634103164865969160278) (lf 136351858475160) (lf 136351858475160)) (node (lf 127008828350631) (lf 1071984268622544976) (lf 127008828350631) (lf 127008828350631)) (lf 3318163)) (node (node (lf 117659959222418) (lf 17047175294) (lf 117659959222418) (lf 117659959222418)) (node (lf 58829979623499) (lf 8191246156226359771144) (lf 58829979623499) (lf 58829979623499)) (lf 202317723467824) (lf 128654404042763)) (node (node (lf 2885984291) (lf 963872587053187126) (lf 2885984291) (lf 2885984291)) (node (lf 14430134419) (lf 7010456384819777716246) (lf 14430134419) (lf 14430134419)) (lf 1720444884563509310) (lf 11543969816))) (node (node (node (lf 9463472261) (lf 15435874344) (lf 9463472261) (lf 9463472261)) (node (lf 62125695639569) (lf 1080990361923141704) (lf 62125695639569) (lf 62125695639569)) (node (lf 193520556818464) (lf 1044931881982099498) (lf 193520556818464) (lf 193520556818464)) (lf 3211569)) (node (node (lf 1812111379) (lf 126456320852070) (lf 1812111379) (lf 1812111379)) (node (lf 17047216314) (lf 9371954915616207143002) (lf 17047216314) (lf 17047216314)) (lf 131957033582820) (lf 3457383)) (node (node (lf 10268876937) (lf 125358016593996) (lf 10268876937) (lf 10268876937)) (node (lf 1679437) (lf 7305577262904345001996) (lf 1679437) (lf 1679437)) (lf 1666396739890462770) (lf 1053942375476805643)) (node (node (lf 94569074278532) (lf 9371900852629469298742) (lf 94569074278532) (lf 94569074278532)) (node (lf 12618104422856248573974) (lf 828753601236353050) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139654621692128) (lf 918817891968155672))) (node (node (node (lf 40134925950981) (lf 1080976068271767592) (lf 40134925950981) (lf 40134925950981)) (node (lf 34638307680295) (lf 8265123241897275113548) (lf 34638307680295) (lf 34638307680295)) (node (lf 15772459235) (lf 127555698294832) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 1026940573351444570) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 8855491120846208843872) (lf 13624729795) (lf 13624729795)) (lf 129207851638955) (lf 3482023)) (node (node (lf 119859250954395) (lf 125358687682646) (lf 119859250954395) (lf 119859250954395)) (node (lf 1663175) (lf 7305676342096147333132) (lf 1663175) (lf 1663175)) (lf 7986798679) (lf 1026937269984591883)) (node (node (lf 12215181474) (lf 123157785346120) (lf 12215181474) (lf 12215181474)) (node (lf 16711950551) (lf 828755800662294560) (lf 16711950551) (lf 16711950551)) (lf 3260681) (lf 9150620972045170425880))) (node (node (node (lf 1155085) (lf 1053965465221333032) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 8634103163766457532500) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789605) (lf 999913478834339920) (lf 15369789605) (lf 15369789605)) (lf 3260753)) (node (node (lf 954848893111279748) (lf 126456051843126) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 125358554316932) (lf 1044923083607244808) (lf 125358554316932) (lf 125358554316932)) (lf 13503584176538450182190) (lf 3219847)) (node (node (lf 4228112411) (lf 136354475212896) (lf 4228112411) (lf 4228112411)) (node (lf 12396716473473078722576) (lf 1044917586854330388) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 25233924214) (lf 1144037459110920203)) (node (node (lf 102815948431523) (lf 1144034164602814554) (lf 102815948431523) (lf 102815948431523)) (node (lf 1558297154224275482) (lf 7305658340891777351716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227925) (lf 1523868)))) (node (node (node (node (lf 1335429) (lf 1409064) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 1117010363385823304) (lf 7449485359) (lf 7449485359)) (node (lf 123710025195735) (lf 936849888703545382) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 1140957193) (lf 15704883306) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 9150621006130030886998) (lf 105015911211163) (lf 105015911211163)) (lf 9076870068535266394310) (lf 3440993)) (node (node (lf 18143619768329) (lf 14630469704) (lf 18143619768329) (lf 18143619768329)) (node (lf 12175328519691862294538) (lf 1044949471886704648) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16175194289) (lf 14227767307)) (node (node (lf 12013838499) (lf 1035930181091246134) (lf 12013838499) (lf 12013838499)) (node (lf 1744981) (lf 828752501456273430) (lf 1744981) (lf 1744981)) (lf 17114718431) (lf 10201137176))) (node (node (node (lf 10000375941) (lf 17046683688) (lf 10000375941) (lf 10000375941)) (node (lf 16107577516) (lf 1144042956669141064) (lf 16107577516) (lf 16107577516)) (node (lf 15101321377) (lf 1071957877793341482) (lf 15101321377) (lf 15101321377)) (lf 3424567)) (node (node (lf 3422740499) (lf 116559775957064) (lf 3422740499) (lf 3422740499)) (node (lf 516129) (lf 8855491117547673960538) (lf 516129) (lf 516129)) (lf 1925227) (lf 3457387)) (node (node (lf 12416393353) (lf 139651667968076) (lf 12416393353) (lf 12416393353)) (node (lf 1495239061920104460) (lf 1044916486805815308) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 125356808634379)) (node (node (lf 1026915284114751620) (lf 9371909859828724056118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14967038151) (lf 936849887898239002) (lf 14967038151) (lf 14967038151)) (lf 3227907) (lf 8855355973274968883224))) (node (node (node (lf 79791760533807327459983364) (lf 1117009263874179112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512784544503578662) (lf 9371927886321861476428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 1044949474571059248) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 86321931657363) (lf 1080987067414872160) (lf 86321931657363) (lf 86321931657363)) (node (lf 15235375299) (lf 9372026976508780085344) (lf 15235375299) (lf 15235375299)) (lf 129207784521898) (lf 3424627)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (node (lf 1958087) (lf 909828289194442764) (lf 1958087) (lf 1958087)) (lf 16712130791) (lf 1026938369496236043)) (node (node (lf 126456052375714) (lf 981896881435787340) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101239449) (lf 855785095008075808) (lf 15101239449) (lf 15101239449)) (lf 3195149) (lf 112160655638568))) (node (node (node (lf 1207006482650996746) (lf 1035953265466703912) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 135802505322647) (lf 8486484176279750525014) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808365639) (lf 130857454469230) (lf 61029808365639) (lf 61029808365639)) (lf 3424597)) (node (node (lf 47832447049751) (lf 139650191573046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027664485213765386246) (lf 1044926382142177288) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 17114734831) (lf 3408255)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 5839167571) (lf 828753600833699860) (lf 5839167571) (lf 5839167571)) (lf 2040055) (lf 1080992560946429963)) (node (node (lf 102266125508770) (lf 1144037463137697888) (lf 102266125508770) (lf 102266125508770)) (node (lf 122610245066907) (lf 1044931881579446308) (lf 122610245066907) (lf 122610245066907)) (lf 3277079) (lf 14362574934))))) (node (node (node (node (node (lf 155653) (lf 15704752234) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 981896874993221704) (lf 97318390292645) (lf 97318390292645)) (node (lf 122060489179290) (lf 7674755351953225105444) (lf 122060489179290) (lf 122060489179290)) (lf 3244315)) (node (node (lf 112711552966797) (lf 1144050653250650152) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 8412724221582542372950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608643239) (lf 8781587036667273412678) (lf 128108608643239) (lf 128108608643239)) (lf 3424599)) (node (node (lf 100615582834835) (lf 14631256154) (lf 100615582834835) (lf 100615582834835)) (node (lf 15503909063) (lf 855785093397463048) (lf 15503909063) (lf 15503909063)) (lf 1144046262788374758) (lf 1277963)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (node (lf 6107586579) (lf 909828289731313684) (lf 6107586579) (lf 6107586579)) (lf 16712016057) (lf 981870490875019288))) (node (node (node (lf 106663500726404) (lf 12214255656) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 1144034160575987784) (lf 7449468967) (lf 7449468967)) (node (lf 140202699612375) (lf 1044943976341749798) (lf 140202699612375) (lf 140202699612375)) (lf 3408169)) (node (node (lf 3288473609) (lf 1008906383632629814) (lf 3288473609) (lf 3288473609)) (node (lf 102816283967642) (lf 9372026971011221946454) (lf 102816283967642) (lf 102816283967642)) (lf 9076870067985174806694) (lf 3391845)) (node (node (lf 88520954929289) (lf 16107044936) (lf 88520954929289) (lf 88520954929289)) (node (lf 129206375243971) (lf 5903624713299868942348) (lf 129206375243971) (lf 129206375243971)) (lf 1085498367650955440) (lf 15704342535)) (node (node (lf 12013887651) (lf 1053942375476953142) (lf 12013887651) (lf 12013887651)) (node (lf 14295916693) (lf 127555698081814) (lf 14295916693) (lf 14295916693)) (lf 1148553160883421374) (lf 123155503644696))) (node (node (node (lf 1351813) (lf 117660227125288) (lf 1351813) (lf 1351813)) (node (lf 12550856883) (lf 8043744298613848326220) (lf 12550856883) (lf 12550856883)) (node (lf 15101206689) (lf 8191291210914331230250) (lf 15101206689) (lf 15101206689)) (lf 3522881)) (node (node (lf 12013707411) (lf 1080976072298594380) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (lf 1630363545429098538) (lf 3285391)) (node (node (lf 10404368998033136959498) (lf 126458065109076) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13758980237) (lf 7453178237092054122508) (lf 13758980237) (lf 13758980237)) (lf 8523817079) (lf 128649974579211)) (node (node (lf 56628540153895) (lf 9371981917422762115126) (lf 56628540153895) (lf 56628540153895)) (node (lf 16577650839) (lf 7674755346455666966554) (lf 16577650839) (lf 16577650839)) (lf 3482023) (lf 8265123213309972791320))) (node (node (node (lf 1122436) (lf 1144031961552699432) (lf 1122436) (lf 1122436)) (node (lf 105015777091751) (lf 9371981929517390020684) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 936853188446388286) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 117108257235077) (lf 12214403126) (lf 117108257235077) (lf 117108257235077)) (node (lf 14295867525) (lf 7453115184498247565320) (lf 14295867525) (lf 14295867525)) (lf 69826572574823) (lf 3408249)) (node (node (lf 86321998758028) (lf 131956025983066) (lf 86321998758028) (lf 86321998758028)) (node (lf 62127843418185) (lf 8191264172823892541452) (lf 62127843418185) (lf 62127843418185)) (lf 17114783927) (lf 1026940568519524363)) (node (node (lf 1333091880732508196) (lf 1008923976758198358) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 136353804877976) (lf 1071957877122252832) (lf 136353804877976) (lf 136353804877976)) (lf 3162383) (lf 136349911810088)))) (node (node (node (node (lf 286731) (lf 1116992773615976502) (lf 286731) (lf 286731)) (node (lf 96768634470564) (lf 1035944469373550664) (lf 96768634470564) (lf 96768634470564)) (node (lf 69825498701915) (lf 1044928583178731558) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 139275) (lf 13691617356) (lf 139275) (lf 139275)) (node (lf 16644513974) (lf 9150593984532266614870) (lf 16644513974) (lf 16644513974)) (node (lf 128108608413863) (lf 1044957172897398858) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 100065759912082) (lf 15704997994) (lf 100065759912082) (lf 100065759912082)) (node (lf 180324806475784) (lf 127555697967112) (lf 180324806475784) (lf 180324806475784)) (lf 202317723713584) (lf 116553870016519)) (node (node (lf 123156108116120) (lf 136355548954736) (lf 123156108116120) (lf 123156108116120)) (node (lf 14295916691) (lf 8191291198819703324692) (lf 14295916691) (lf 14295916691)) (lf 69826438225983) (lf 1008889885857480728))) (node (node (node (lf 2483101701) (lf 14630469672) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688745) (lf 1144037459110920264) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843297) (lf 1044957170481479718) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 5436219409) (lf 116560716202068) (lf 5436219409) (lf 5436219409)) (node (lf 140200551866551) (lf 8634085152666482901082) (lf 140200551866551) (lf 140200551866551)) (lf 136905372803301) (lf 3359079)) (node (node (lf 12416393367) (lf 117661435084876) (lf 12416393367) (lf 12416393367)) (node (lf 15772377291) (lf 6493920523659648335884) (lf 15772377291) (lf 15772377291)) (lf 811091) (lf 17046683659)) (node (node (lf 10773348921001831055364) (lf 8043699250522946633782) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12618104422856248672326) (lf 1044949472826228758) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2040049) (lf 131951596797976))) (node (node (node (lf 581639) (lf 136347495497768) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 8855401037858544992332) (lf 12550824083) (lf 12550824083)) (node (lf 6778806339) (lf 891813893100847152) (lf 6778806339) (lf 6778806339)) (lf 3227975)) (node (node (lf 14161207443) (lf 981902378054402134) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 9371972933313251541088) (lf 1663171) (lf 1663171)) (lf 131407411962059) (lf 3408241)) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (node (lf 1712327) (lf 7453232280287582666764) (lf 1712327) (lf 1712327)) (lf 8523800679) (lf 1053954470104891403)) (node (node (lf 88859811120685952419553286) (lf 112162668904520) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101255893) (lf 828752502127362080) (lf 15101255893) (lf 15101255893)) (lf 3178761) (lf 9371954879332323426328))) (node (node (node (lf 221195) (lf 1144034160575987752) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 9372026965513663807564) (lf 135802102669479) (lf 135802102669479)) (node (lf 23891583012) (lf 127556637884486) (lf 23891583012) (lf 23891583012)) (lf 3490125)) (node (node (lf 954848893111279762) (lf 119858981978166) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 116561924341892) (lf 828744803935240200) (lf 116561924341892) (lf 116561924341892)) (lf 110621361578709332567834670) (lf 3506553)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (node (lf 12396644407632368042000) (lf 1044949472155140108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9372063017957162926262) (lf 1026943867054456843)) (node (node (lf 1342097980609806346) (lf 1035947773545726042) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232909905995) (lf 1044957170078826528) (lf 52232909905995) (lf 52232909905995)) (lf 3293455) (lf 11544002632)))) (node (node (node (node (lf 548899) (lf 1008926173768187994) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 1035945568885194824) (lf 3288719403) (lf 3288719403)) (node (lf 69825364451415) (lf 855785095410728998) (lf 69825364451415) (lf 69825364451415)) (lf 3326241)) (node (node (lf 385031) (lf 15033794656) (lf 385031) (lf 385031)) (node (lf 16644513944) (lf 8855464093750886432854) (lf 16644513944) (lf 16644513944)) (node (lf 135805726941351) (lf 1071984269562069086) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 1253401) (lf 13690830920) (lf 1253401) (lf 1253401)) (node (lf 12175256454401242972170) (lf 1044943974328483848) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16175194345) (lf 12214255627)) (node (node (lf 2886000675) (lf 981886985562701878) (lf 2886000675) (lf 2886000675)) (node (lf 14698569923) (lf 8191048005539336503318) (lf 14698569923) (lf 14698569923)) (lf 1720444884026638398) (lf 1026915283241828376))) (node (node (node (lf 10000343173) (lf 15704342568) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795094032) (lf 1144040757645852744) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 193520556703776) (lf 855785095679164458) (lf 193520556703776) (lf 193520556703776)) (lf 3309873)) (node (node (lf 3422724115) (lf 128655344107626) (lf 3422724115) (lf 3422724115)) (node (lf 17047216310) (lf 8855464095949909688410) (lf 17047216310) (lf 17047216310)) (lf 136355080093924) (lf 3359083)) (node (node (lf 12416393365) (lf 128656551526476) (lf 12416393365) (lf 12416393365)) (node (lf 44535388921869) (lf 7453151215494289850380) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 1080963973643681803)) (node (node (lf 125355869642914) (lf 8043744286519220420662) (lf 125355869642914) (lf 125355869642914)) (node (lf 14967038163) (lf 828755800259641370) (lf 14967038163) (lf 14967038163)) (lf 3162371) (lf 1008889885857742872))) (node (node (node (lf 40134926016521) (lf 1117004865827602472) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638307581975) (lf 8634058123372137234508) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1071957878195994672) (lf 15369789635) (lf 15369789635)) (lf 3408201)) (node (node (lf 1220629) (lf 1080983768879988826) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 9150639026026098540640) (lf 14161600707) (lf 14161600707)) (lf 130857656139978) (lf 3506545)) (node (node (lf 119859250946194) (lf 128657222615126) (lf 119859250946194) (lf 119859250946194)) (node (lf 1827019) (lf 7453250294686092181516) (lf 1827019) (lf 1827019)) (lf 7986798647) (lf 1080980466318344203)) (node (node (lf 15436406946) (lf 131953878499400) (lf 15436406946) (lf 15436406946)) (node (lf 15101255833) (lf 7453250305681208459296) (lf 15101255833) (lf 15101255833)) (lf 3293449) (lf 9150638986443679940632))) (node (node (node (lf 1206973497100812292) (lf 1080987063388209192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 100617327796375) (lf 9371972926716181774420) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241445) (lf 127557308973136) (lf 15638241445) (lf 15638241445)) (lf 3342673)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 828752500516749320) (lf 1630279) (lf 1630279)) (lf 132507192090855) (lf 3416479)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (node (lf 16174948557) (lf 828747003763834900) (lf 16174948557) (lf 16174948557)) (lf 25233924214) (lf 1053967664244621323)) (node (node (lf 129204227498147) (lf 1035951072080609376) (lf 129204227498147) (lf 129204227498147)) (node (lf 1558297154224209946) (lf 1044926384021225508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162391) (lf 1278024)))) (node (node (node (node (lf 1597573) (lf 119858310889512) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1144031961552699464) (lf 3154468903) (lf 3154468903)) (node (lf 15101321435) (lf 999900283486847014) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 2214731789) (lf 16107536496) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 9371981935014948159574) (lf 102816351084699) (lf 102816351084699)) (lf 9076870068535266394278) (lf 3473761)) (node (node (lf 18143619751945) (lf 15033172040) (lf 18143619751945) (lf 18143619751945)) (node (lf 13758980291) (lf 1044957168468213768) (lf 13758980291) (lf 13758980291)) (lf 16175145169) (lf 14362001419)) (node (node (lf 15235063971) (lf 1053944579600760886) (lf 15235063971) (lf 15235063971)) (node (lf 22817710162) (lf 828753600967917590) (lf 22817710162) (lf 22817710162)) (lf 17114718399) (lf 112160387203096))) (node (node (node (lf 11074117765) (lf 102266795638824) (lf 11074117765) (lf 11074117765)) (node (lf 1966257) (lf 1117024657037197384) (lf 1966257) (lf 1966257)) (node (lf 15101321377) (lf 7453340383171314171946) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 5570224147) (lf 119858310889544) (lf 5570224147) (lf 5570224147)) (node (lf 4228259873) (lf 9150639022727563657306) (lf 4228259873) (lf 4228259873)) (lf 61030076801099) (lf 3506539)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1495239061920104460) (lf 8781316788803793485836) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859763) (lf 128655343566859)) (node (node (lf 125355869642884) (lf 9150566945342316298294) (lf 125355869642884) (lf 125355869642884)) (node (lf 16577716439) (lf 999900282681540634) (lf 16577716439) (lf 16577716439)) (lf 3260675) (lf 9150503878454858579992))) (node (node (node (lf 79791760605864921497911300) (lf 1144030862041055272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544503578646) (lf 8412724216084984234060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 1044957171152568368) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 117108257235091) (lf 1080989266438127716) (lf 117108257235091) (lf 117108257235091)) (node (lf 14295867587) (lf 9372063005305799114848) (lf 14295867587) (lf 14295867587)) (lf 1071985919098699946) (lf 3473779)) (node (node (lf 88521223348365) (lf 123159932829786) (lf 88521223348365) (lf 88521223348365)) (node (lf 1958111) (lf 127555697999884) (lf 1958111) (lf 1958111)) (lf 16712130775) (lf 1053959967663112203)) (node (node (lf 26940786663461) (lf 1035940076964331596) (lf 26940786663461) (lf 26940786663461)) (node (lf 16711852185) (lf 891813892027105312) (lf 16711852185) (lf 16711852185)) (lf 3244301) (lf 116558702215208))) (node (node (node (lf 1207006482449645572) (lf 1117019159478976552) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 8634058128869695373398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029808136231) (lf 1044943977952362558) (lf 61029808136231) (lf 61029808136231)) (lf 3473749)) (node (node (lf 84022336846697872777953286) (lf 1523784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736542807803314182) (lf 828755799051681800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203773485287) (lf 3441023)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 1044926382947483668) (lf 6107603027) (lf 6107603027)) (lf 16712130745) (lf 1144042956669141003)) (node (node (lf 128654404575394) (lf 1117019163908309094) (lf 128654404575394) (lf 128654404575394)) (node (lf 122610245001371) (lf 855785095276511268) (lf 122610245001371) (lf 122610245001371)) (lf 3293463) (lf 14631010394))))) (node (node (node (node (node (lf 286725) (lf 16107405424) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 1026932871938015304) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410617757850) (lf 8191291207615796346916) (lf 120410617757850) (lf 120410617757850)) (lf 3277083)) (node (node (lf 94568470126724) (lf 12215222326) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653868811560468630) (lf 8486511197877514797142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 1044957172628963398) (lf 131407277777095) (lf 131407277777095)) (lf 3490135)) (node (node (lf 118207768879251) (lf 15033909344) (lf 118207768879251) (lf 118207768879251)) (node (lf 126458200121538) (lf 891813890416492552) (lf 126458200121538) (lf 126458200121538)) (lf 1974385) (lf 128653330300939)) (node (node (lf 10805805208) (lf 131957099724906) (lf 10805805208) (lf 10805805208)) (node (lf 14430150867) (lf 999900282278887444) (lf 14430150867) (lf 14430150867)) (lf 2039993) (lf 1116978479696379928))) (node (node (node (lf 1089541) (lf 1523752) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1026943867054456904) (lf 7449600047) (lf 7449600047)) (node (lf 17114587355) (lf 7674755353052736733222) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 5435957257) (lf 1053942379906416694) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 9372062999808240975958) (lf 1564735) (lf 1564735)) (lf 132506789404901) (lf 3424613)) (node (node (lf 101715631349911) (lf 16643981384) (lf 101715631349911) (lf 101715631349911)) (node (lf 129207314784459) (lf 6051198665889813790732) (lf 129207314784459) (lf 129207314784459)) (lf 974947) (lf 15704342539)) (node (node (lf 15235113123) (lf 1080963973643829302) (lf 15235113123) (lf 15235113123)) (node (lf 1745045) (lf 1071957876451164182) (lf 1745045) (lf 1745045)) (lf 2089209) (lf 125354526933016))) (node (node (node (lf 73735) (lf 119859250413608) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 8265105227498765598796) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 1044957170749915178) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 14161191059) (lf 981901278542774356) (lf 14161191059) (lf 14161191059)) (node (lf 5570617411) (lf 8486529217773582450784) (lf 5570617411) (lf 5570617411)) (lf 1630363545428901930) (lf 3309935)) (node (node (lf 102814874558611) (lf 128657088397396) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027432077) (lf 7453205258689818394636) (lf 14027432077) (lf 14027432077)) (lf 8121147495) (lf 139646433034251)) (node (node (lf 88858040197222780681601030) (lf 9371999931821271629878) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609976631495) (lf 8191264180520473935898) (lf 122609976631495) (lf 122609976631495)) (lf 3514795) (lf 9150566928849641881624))) (node (node (node (lf 10201669764) (lf 1008926169741606952) (lf 10201669764) (lf 10201669764)) (node (lf 105015777091735) (lf 9150639015030982262860) (lf 105015777091735) (lf 105015777091735)) (node (lf 23891583074) (lf 999903583229689918) (lf 23891583074) (lf 23891583074)) (lf 3391821)) (node (node (lf 117108525670533) (lf 112162400469046) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369609349) (lf 1044912088490803208) (lf 15369609349) (lf 15369609349)) (lf 62129856897071) (lf 3424633)) (node (node (lf 87971467526284) (lf 136354072559706) (lf 87971467526284) (lf 87971467526284)) (node (lf 62128917192781) (lf 1044946173620207628) (lf 62128917192781) (lf 62128917192781)) (lf 16577781975) (lf 1053962166686400523)) (node (node (lf 1333091880732508168) (lf 1053959973031985238) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 136354475983000) (lf 1044939577892519968) (lf 136354475983000) (lf 136354475983000)) (lf 3211535) (lf 139648446742568)))) (node (node (node (node (lf 548875) (lf 136351925371000) (lf 548875) (lf 548875)) (node (lf 96768634470540) (lf 981902372551442504) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332690034719) (lf 828759099599880230) (lf 53332690034719) (lf 53332690034719)) (lf 3211553)) (node (node (lf 253969) (lf 14228488276) (lf 253969) (lf 253969)) (node (lf 136351858475160) (lf 9371954913417183887446) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407143526599) (lf 1044957173300052048) (lf 131407143526599) (lf 131407143526599)) (lf 3473755)) (node (node (lf 117657945956498) (lf 16107651184) (lf 117657945956498) (lf 117657945956498)) (node (lf 180325276262408) (lf 1071957875511640072) (lf 180325276262408) (lf 180325276262408)) (lf 1657386792661942320) (lf 1409031)) (node (node (lf 1335331) (lf 139654083887216) (lf 1335331) (lf 1335331)) (node (lf 14698602707) (lf 1044949472692011028) (lf 14698602707) (lf 14698602707)) (lf 1720444884563640414) (lf 1053925882802274328))) (node (node (node (lf 1409392645) (lf 15033172008) (lf 1409392645) (lf 1409392645)) (node (lf 7583703087) (lf 1080989262411497544) (lf 7583703087) (lf 7583703087)) (node (lf 53332689952801) (lf 1071984265803972646) (lf 53332689952801) (lf 53332689952801)) (lf 3326251)) (node (node (lf 1204243) (lf 119859251085402) (lf 1204243) (lf 1204243)) (node (lf 12819316918) (lf 8855446081551400173658) (lf 12819316918) (lf 12819316918)) (lf 1117024664621465828) (lf 3408231)) (node (node (lf 101715631349909) (lf 119860458373196) (lf 101715631349909) (lf 101715631349909)) (node (lf 129207314768067) (lf 828743704692031500) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 918834384642424843)) (node (node (lf 125905692565667) (lf 8855355989767643299894) (lf 125905692565667) (lf 125905692565667)) (node (lf 12618104422856248672278) (lf 1044957169407737878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040033) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 139646433034280) (lf 1122313) (lf 1122313)) (node (lf 837769598262853778) (lf 9150548943038434689100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7181492323) (lf 936849889374634032) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 12013756563) (lf 1026938374328189014) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 9150621011627589025888) (lf 1728707) (lf 1728707)) (lf 131407411962027) (lf 3441009)) (node (node (lf 102265051635858) (lf 119861129461846) (lf 102265051635858) (lf 102265051635858)) (node (lf 1827025) (lf 1044926382410612748) (lf 1827025) (lf 1827025)) (lf 8523800663) (lf 1080976068271767563)) (node (node (lf 88859811120685952352403462) (lf 117660227125320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16711868629) (lf 828753601639006240) (lf 16711868629) (lf 16711868629)) (lf 3211529) (lf 8486529178191163850776))) (node (node (node (lf 352267) (lf 1026943867054456872) (lf 352267) (lf 352267)) (node (lf 135802102669463) (lf 9372062994310682837068) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638241507) (lf 936859785516154954) (lf 15638241507) (lf 15638241507)) (lf 3178833)) (node (node (lf 954846693886673028) (lf 123157516910646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125358017364100) (lf 1044917586049024008) (lf 125358017364100) (lf 125358017364100)) (lf 13503521126143666995246) (lf 3539321)) (node (node (lf 6375612447) (lf 128657893703776) (lf 6375612447) (lf 6375612447)) (node (lf 12396716465226405969936) (lf 1044957168736649228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2039929) (lf 1053965465221333003)) (node (node (lf 10994736874783047434250) (lf 1053962172055240794) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232909840411) (lf 1071984265401319456) (lf 52232909840411) (lf 52232909840411)) (lf 3326223) (lf 116559776546900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012564825276506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 1053959967663112264) (lf 3288719399) (lf 3288719399)) (node (lf 12913288357932669026334) (lf 891813892429758502) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3227941)) (node (node (lf 385055) (lf 15302230116) (lf 385055) (lf 385055)) (node (lf 105015911276715) (lf 9150611998930776129622) (lf 105015911276715) (lf 105015911276715)) (lf 131407143297191) (lf 3375457)) (node (node (lf 18143619768341) (lf 14227767368) (lf 18143619768341) (lf 18143619768341)) (node (lf 12175328511995280900106) (lf 7674755336560062316552) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 132507192074449) (lf 1523723)) (node (node (lf 11208532131) (lf 1008908583326974006) (lf 11208532131) (lf 11208532131)) (node (lf 14698569875) (lf 828750302432985110) (lf 14698569875) (lf 14698569875)) (lf 17114783983) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 16107044904) (lf 11074084997) (lf 11074084997)) (node (lf 1450156) (lf 1080992560946430024) (lf 1450156) (lf 1450156)) (node (lf 15101321425) (lf 999900283755282474) (lf 15101321425) (lf 15101321425)) (lf 3309875)) (node (node (lf 5570207763) (lf 136351925502072) (lf 5570207763) (lf 5570207763)) (node (lf 139650796044470) (lf 9371972930014716657754) (lf 139650796044470) (lf 139650796044470)) (lf 136355549880550) (lf 3391851)) (node (node (lf 10805780617) (lf 131955086458956) (lf 10805780617) (lf 10805780617)) (node (lf 182524299550794) (lf 7674512144379207122956) (lf 182524299550794) (lf 182524299550794)) (lf 2023635) (lf 112162668904459)) (node (node (lf 1026915284114751620) (lf 8265105215404137693238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134471) (lf 8191120065332397817882) (lf 14430134471) (lf 14430134471)) (lf 3187075) (lf 1080947480969412632))) (node (node (node (lf 40134926082057) (lf 1035944469373550632) (lf 40134926082057) (lf 40134926082057)) (node (lf 65425170161703) (lf 8855419052257054507084) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789603) (lf 1044939578966261808) (lf 15369789603) (lf 15369789603)) (lf 3424585)) (node (node (lf 1243006692703223812) (lf 1026943871886327904) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15235342531) (lf 9371999954911015813216) (lf 15235342531) (lf 15235342531)) (lf 130857656139946) (lf 3359091)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (node (lf 1958091) (lf 8191120057635816423436) (lf 1958091) (lf 1958091)) (lf 7986667575) (lf 1144030862041055243)) (node (node (lf 126456052375714) (lf 136351925076040) (lf 126456052375714) (lf 126456052375714)) (node (lf 16711868569) (lf 828759099197227040) (lf 16711868569) (lf 16711868569)) (lf 3326217) (lf 11544002600))) (node (node (node (lf 9887797105876965343236) (lf 1117015860944044072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642742935) (lf 8265123247394833252438) (lf 105015642742935) (lf 105015642742935)) (node (lf 127558718603428) (lf 1071971072872398928) (lf 127558718603428) (lf 127558718603428)) (lf 3375445)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (node (lf 56630687899719) (lf 1044925282630533128) (lf 56630687899719) (lf 56630687899719)) (lf 16175194347) (lf 3359103)) (node (node (lf 4228112407) (lf 128658162139236) (lf 4228112407) (lf 4228112407)) (node (lf 131956429430988) (lf 828750302298767380) (lf 131956429430988) (lf 131956429430988)) (lf 3080313) (lf 1080989262411497483)) (node (node (lf 129205167038635) (lf 1053965470590124128) (lf 129205167038635) (lf 129205167038635)) (node (lf 1558295504352788506) (lf 828759099465662500) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543) (lf 13691486284)))) (node (node (node (node (lf 1335443) (lf 123156845821992) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1008926169741606984) (lf 4228243499) (lf 4228243499)) (node (lf 140202833862875) (lf 127555698212902) (lf 140202833862875) (lf 140202833862875)) (lf 3260711)) (node (node (lf 3288473613) (lf 16644407416) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454634) (lf 9150639020528540401750) (lf 104466155454634) (lf 104466155454634)) (lf 8781695141208057757862) (lf 3490145)) (node (node (lf 88520954929301) (lf 15301640264) (lf 88520954929301) (lf 88520954929301)) (node (lf 14698520779) (lf 1071984263790706696) (lf 14698520779) (lf 14698520779)) (lf 16175145137) (lf 14630469643)) (node (node (lf 11476983971) (lf 1116994974384062518) (lf 11476983971) (lf 11476983971)) (node (lf 186922681647124) (lf 1044931880639922198) (lf 186922681647124) (lf 186922681647124)) (lf 17114587327) (lf 116558433779736))) (node (node (node (lf 1155205) (lf 981884780365135912) (lf 1155205) (lf 1155205)) (node (lf 16107577516) (lf 1144046255204073544) (lf 16107577516) (lf 16107577516)) (node (lf 1843409) (lf 1044939578563608618) (lf 1843409) (lf 1843409)) (lf 3244351)) (node (node (lf 3422773267) (lf 123156845822024) (lf 3422773267) (lf 3422773267)) (node (lf 401441) (lf 9371999951612480929882) (lf 401441) (lf 401441)) (lf 61030076604459) (lf 3162479)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (node (lf 182524098199564) (lf 7453160222693544607756) (lf 182524098199564) (lf 182524098199564)) (lf 1728691) (lf 131953878499339)) (node (node (lf 1368103) (lf 9371927874227233570870) (lf 1368103) (lf 1368103)) (node (lf 14967038103) (lf 1071957876719599642) (lf 14967038103) (lf 14967038103)) (lf 3318163) (lf 8043744270026546003992))) (node (node (node (lf 79791760605869320014209030) (lf 1026938369496236072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437512784544503480342) (lf 8634085144969901506636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772442819) (lf 1071984266475061296) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 117108525670547) (lf 1144039661221429348) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369609411) (lf 9372063008604333998182) (lf 15369609411) (lf 15369609411)) (lf 1957999) (lf 3506547)) (node (node (lf 720662262378037388) (lf 125358956118106) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1071978771065159878) (lf 7453340366678639755276) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16712130743) (lf 1080981565829988363)) (node (node (lf 22542605918217) (lf 1080976073238118476) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711950489) (lf 936849888300892192) (lf 16711950489) (lf 16711950489)) (lf 3260685) (lf 123155772080168))) (node (node (node (lf 95118293049477) (lf 1144040757645852712) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 8855419057754612645974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219142) (lf 1044946176975650878) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490133)) (node (node (lf 84023517438318590189256710) (lf 13691732044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027736550504451858438) (lf 1044928581165465608) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943847) (lf 3473791)) (node (node (lf 6509830169) (lf 128658296356966) (lf 6509830169) (lf 6509830169)) (node (lf 5704933395) (lf 828755799856988180) (lf 5704933395) (lf 5704933395)) (lf 16712130793) (lf 1144046255204073483)) (node (node (lf 128655344107691) (lf 1117021362931564650) (lf 128655344107691) (lf 128655344107691)) (node (lf 120410684874907) (lf 999900283352629284) (lf 120410684874907) (lf 120410684874907)) (lf 3326231) (lf 15033663584))))) (node (node (node (node (node (lf 548869) (lf 16644276344) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 1053954470104891464) (lf 95119232770189) (lf 95119232770189)) (node (lf 1826911) (lf 1071984265669754916) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 112160656171140) (lf 1523884) (lf 112160656171140) (lf 112160656171140)) (node (lf 136901614297241) (lf 8634085150467459645526) (lf 136901614297241) (lf 136901614297241)) (node (lf 131407277777063) (lf 1071984267951456326) (lf 131407277777063) (lf 131407277777063)) (lf 3359067)) (node (node (lf 118209782161559) (lf 15302344804) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535120453641) (lf 936849886690279432) (lf 44535120453641) (lf 44535120453641)) (lf 62129856716849) (lf 131951865233419)) (node (node (lf 15033704604) (lf 136355146301546) (lf 15033704604) (lf 15033704604)) (node (lf 14698586323) (lf 127555698065428) (lf 14698586323) (lf 14698586323)) (lf 16712016057) (lf 10200875032))) (node (node (node (lf 872488965) (lf 589864) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 1053965465221333064) (lf 1450033) (lf 1450033)) (node (lf 17114587351) (lf 8191291208715307974694) (lf 17114587351) (lf 17114587351)) (lf 3195179)) (node (node (lf 3288604689) (lf 12483657800) (lf 3288604689) (lf 3288604689)) (node (lf 8523341879) (lf 8412724223781565628506) (lf 8523341879) (lf 8523341879)) (lf 136904835916005) (lf 3457381)) (node (node (lf 10805780631) (lf 17046683720) (lf 10805780631) (lf 10805780631)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 16107044875)) (node (node (lf 8338730055520019054755) (lf 1116992771199664182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1761367) (lf 8191210135125922136086) (lf 1761367) (lf 1761367)) (lf 2089201) (lf 126454038577176))) (node (node (node (lf 188423) (lf 123157785346088) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 8412679180088710447180) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 8781650071668893925418) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 10403111059) (lf 1008922876307046484) (lf 10403111059) (lf 10403111059)) (node (lf 6644359235) (lf 8855464099248444571744) (lf 6644359235) (lf 6644359235)) (lf 1630361895557480490) (lf 3342703)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (node (lf 114362968260748) (lf 1044923083875680268) (lf 114362968260748) (lf 114362968260748)) (lf 8121147479) (lf 981896874993221643)) (node (node (lf 88859811084653856798556166) (lf 9150666024534118629430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211661586583) (lf 8191291202118238208026) (lf 118211661586583) (lf 118211661586583)) (lf 3547567) (lf 9371927857734559154200))) (node (node (node (lf 1245321) (lf 1035947767908483112) (lf 1245321) (lf 1245321)) (node (lf 135802505339063) (lf 9371999943915899535436) (lf 135802505339063) (lf 135802505339063)) (node (lf 195719848542244) (lf 127556101013566) (lf 195719848542244) (lf 195719848542244)) (lf 3440973)) (node (node (lf 702645114753925252) (lf 116560447045686) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15369674885) (lf 828743704423596040) (lf 15369674885) (lf 15369674885)) (lf 69826438324327) (lf 3449251)) (node (node (lf 2214846491) (lf 139652607492186) (lf 2214846491) (lf 2214846491)) (node (lf 62128917192777) (lf 8781559983183671934988) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943) (lf 1080983764853276683)) (node (node (lf 1333091880732491784) (lf 1117010367815286870) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 136354475966616) (lf 1044943975939096608) (lf 136354475966616) (lf 136354475966616)) (lf 3244303) (lf 1409180)))) (node (node (node (node (lf 286739) (lf 136349911810120) (lf 286739) (lf 286739)) (node (lf 95119165653132) (lf 1008923970718318664) (lf 95119165653132) (lf 95119165653132)) (node (lf 69825498701911) (lf 7305703377987562766374) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 253963) (lf 14362706006) (lf 253963) (lf 253963)) (node (lf 136351858475160) (lf 8486529212276024311894) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407143526567) (lf 8781650092559614853200) (lf 131407143526567) (lf 131407143526567)) (lf 3490139)) (node (node (lf 117659959230615) (lf 16644522104) (lf 117659959230615) (lf 117659959230615)) (node (lf 1663051) (lf 1044939576281907208) (lf 1663051) (lf 1663051)) (lf 1657386792661942320) (lf 1409035)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (node (lf 14430134467) (lf 1044957169273520148) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640382) (lf 1143997876691861528))) (node (node (node (lf 2483134469) (lf 15301640232) (lf 2483134469) (lf 2483134469)) (node (lf 7583703081) (lf 1053968763756265544) (lf 7583703081) (lf 7583703081)) (node (lf 193520556818512) (lf 7453277332776530870314) (lf 193520556818512) (lf 193520556818512)) (lf 3178801)) (node (node (lf 1543675923) (lf 123157785968736) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044470) (lf 9150593986731289870426) (lf 139650796044470) (lf 139650796044470)) (lf 1117024664621465828) (lf 3424615)) (node (node (lf 10805780629) (lf 123158993305676) (lf 10805780629) (lf 10805780629)) (node (lf 1053962173263995074) (lf 7010429357724455305228) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 679987) (lf 1008906378532012043)) (node (node (lf 125905692565637) (lf 9150503894947532996662) (lf 125905692565637) (lf 125905692565637)) (node (lf 12618104419007622332438) (lf 1071984264730230806) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1974497) (lf 139648178307096))) (node (node (node (lf 22541666164741) (lf 1008918473160097832) (lf 22541666164741) (lf 22541666164741)) (node (lf 1499191) (lf 9371909871923351961676) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 999900284157935664) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 14161240211) (lf 1008926174841929818) (lf 14161240211) (lf 14161240211)) (node (lf 1859779) (lf 9371981940512506298464) (lf 1859779) (lf 1859779)) (lf 131407411765419) (lf 3457393)) (node (node (lf 119857237680274) (lf 123159664394326) (lf 119857237680274) (lf 119857237680274)) (node (lf 1958097) (lf 828755799320117260) (lf 1958097) (lf 1958097)) (lf 8523800631) (lf 1144026463994478603)) (node (node (lf 127005875298467) (lf 119859250413640) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150809) (lf 1044926383752790048) (lf 14430150809) (lf 14430150809)) (lf 3227913) (lf 9371972893730832941080))) (node (node (node (lf 614411) (lf 1035951066443415592) (lf 614411) (lf 614411)) (node (lf 105015642841255) (lf 8412679184486756958292) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474425509) (lf 127556906319946) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 954848892909928580) (lf 125356540198966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125358554235012) (lf 828750301493461000) (lf 125358554235012) (lf 125358554235012)) (lf 13503584177088541540398) (lf 3187075)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (node (lf 12396716473473078755344) (lf 828744804740546580) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 25233924214) (lf 1080987063388209163)) (node (node (lf 10994736874783047434250) (lf 1117012566838542426) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1558297154224275530) (lf 828753601907441700) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157) (lf 12215091254)))) (node (node (node (node (lf 1204357) (lf 1117015863360159840) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 1080981565829988424) (lf 4228259887) (lf 4228259887)) (node (lf 12913288357382577635358) (lf 909828290939273254) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3162407)) (node (node (lf 9961448981879765155846) (lf 15436447846) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 105015911276699) (lf 9371972927815693402198) (lf 105015911276699) (lf 105015911276699)) (lf 135805189808295) (lf 3408225)) (node (node (lf 13745439023113) (lf 14362001480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328519691929477130) (lf 8191291192222633558024) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 16175194321) (lf 13690830859)) (node (node (lf 11476967587) (lf 1026922981836488758) (lf 11476967587) (lf 11476967587)) (node (lf 8043744303020015894674) (lf 1044923084546768918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114783935) (lf 12483493912))) (node (node (node (lf 1122437) (lf 16643981352) (lf 1122437) (lf 1122437)) (node (lf 16107577516) (lf 1117021358502264904) (lf 16107577516) (lf 16107577516)) (node (lf 1843423) (lf 127555698245674) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 1812127763) (lf 139650460385406) (lf 1812127763) (lf 1812127763)) (node (lf 516145) (lf 9371981937213971415130) (lf 516145) (lf 516145)) (lf 136355549880548) (lf 3441003)) (node (node (lf 12416458905) (lf 136353133035596) (lf 12416458905) (lf 12416458905)) (node (lf 1495239061920104460) (lf 8191020978444014092300) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603) (lf 119859250413579)) (node (node (lf 125355399856260) (lf 9150548930943806783542) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134423) (lf 855785094605422618) (lf 14430134423) (lf 14430134423)) (lf 3195139) (lf 8265060162915189489688))) (node (node (node (lf 79790579942186610048679940) (lf 1053958868151468072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11437260579116744491030) (lf 9150566957436944203852) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15772475619) (lf 1044943977012838448) (lf 15772475619) (lf 15772475619)) (lf 3457353)) (node (node (lf 10182981044251920580612) (lf 1035951071141085280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161633475) (lf 9150666047623862812768) (lf 14161633475) (lf 14161633475)) (lf 130857655943338) (lf 3391859)) (node (node (lf 88521223397517) (lf 136353804124246) (lf 88521223397517) (lf 88521223397517)) (node (lf 1827015) (lf 1044931879968833548) (lf 1827015) (lf 1827015)) (lf 17114800375) (lf 1008923970718318603)) (node (node (lf 15436529831) (lf 963882482926272588) (lf 15436529831) (lf 15436529831)) (node (lf 16711950549) (lf 1044931881311010848) (lf 16711950549) (lf 16711950549)) (lf 3178765) (lf 1277992))) (node (node (node (lf 9887797105876965343236) (lf 1144037459110920232) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505322663) (lf 8412697199984778100822) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892455) (lf 127558248497246) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630687883331) (lf 828753600028393480) (lf 56630687883331) (lf 56630687883331)) (lf 16175194343) (lf 3383707)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (node (lf 1728595) (lf 1044923084412551188) (lf 1728595) (lf 1728595)) (lf 16712130793) (lf 1144039658134208523)) (node (node (lf 129205167022243) (lf 1117015865373425760) (lf 129205167022243) (lf 129205167022243)) (node (lf 12765570287405265141786) (lf 7305703376888051138596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927) (lf 14228357204)))) (node (node (node (node (lf 1597587) (lf 136350985551912) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1035947767908483144) (lf 7449468971) (lf 7449468971)) (node (lf 15101321431) (lf 1071957877524906022) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 5435957261) (lf 17047060606) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454618) (lf 9371999949413457674326) (lf 104466155454618) (lf 104466155454618)) (lf 9076843046387410583718) (lf 3514795)) (node (node (lf 101715094462613) (lf 15435874376) (lf 101715094462613) (lf 101715094462613)) (node (lf 15772262603) (lf 5534689831825006821388) (lf 15772262603) (lf 15772262603)) (lf 132506789224625) (lf 15301640203)) (node (node (lf 12013854883) (lf 981884780365283382) (lf 12013854883) (lf 12013854883)) (node (lf 22817710100) (lf 855785094336987158) (lf 22817710100) (lf 22817710100)) (lf 140204310388959) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 1035927976698888232) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1144050653250650184) (lf 1466419) (lf 1466419)) (node (lf 15101206689) (lf 8191264189316566958122) (lf 15101206689) (lf 15101206689)) (lf 3350935)) (node (node (lf 10134659219) (lf 139649520484424) (lf 10134659219) (lf 10134659219)) (node (lf 175926021586976) (lf 9150666044325327929434) (lf 175926021586976) (lf 175926021586976)) (lf 58830516477995) (lf 3244399)) (node (node (lf 1270031589404983306) (lf 123159530176596) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 182524299550732) (lf 6272586616372495335436) (lf 182524299550732) (lf 182524299550732)) (lf 135255098540210) (lf 112155286896651)) (node (node (lf 30239321546787) (lf 9150593966940080570422) (lf 30239321546787) (lf 30239321546787)) (node (lf 16577650887) (lf 7674701303260138422298) (lf 16577650887) (lf 16577650887)) (lf 3350935) (lf 8265105198911463276568))) (node (node (node (lf 10201669764) (lf 1035945568885194792) (lf 10201669764) (lf 10201669764)) (node (lf 105015777091763) (lf 9150593979034708475980) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772442787) (lf 891817192172601406) (lf 15772442787) (lf 15772442787)) (lf 3260747)) (node (node (lf 86321931657349) (lf 1144046258291196016) (lf 86321931657349) (lf 86321931657349)) (node (lf 15369674947) (lf 9372063010803357253738) (lf 15369674947) (lf 15369674947)) (lf 62129856929895) (lf 3252619)) (node (node (lf 87971467575444) (lf 126458467762266) (lf 87971467575444) (lf 87971467575444)) (node (lf 1712209) (lf 7453376395475658784780) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 1144031961552699403)) (node (node (lf 26940786663433) (lf 1117004870257147980) (lf 26940786663433) (lf 26940786663433)) (node (lf 136354475983060) (lf 999900283084193824) (lf 136354475983060) (lf 136354475983060)) (lf 3293453) (lf 126454307012648))) (node (node (node (lf 112710479093893) (lf 1117021358502264872) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 9150566962934502342742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012121219110) (lf 1044949475510583358) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 84023517546408279848181766) (lf 14228602964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027736550504384708614) (lf 828759097586614280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17114718443) (lf 3506559)) (node (node (lf 6509830161) (lf 131956831289446) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 8191120062033862934548) (lf 6107619411) (lf 6107619411)) (lf 16712130745) (lf 85772107841560)) (node (node (lf 1053944578930204834) (lf 1144050657277231224) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 122060489244874) (lf 127555698196516) (lf 122060489244874) (lf 122060489244874)) (lf 3162395) (lf 15302099044))))))
set_option maxRecDepth 524288 in
private def p27595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a236fc03300bd0a0e34e842e84f709ec29b82828dbb01a469341bb809206ea36dc0491a5516d602585b48db301bc69646d580d23572368c1691b091b1e0b48d728d8b05a4699407780d201da0f6c21b03d9016e022805a80af011402b4059808a016202ec04500b904fe035813e838b01240e2407b80d201ea0a1c06b02850bee02582fa80e701a4039431580de0c5217cc04b05f10bfe02582fe85fb012c17e41c9809207220e6c0490399071e02481c6839701240e54101808e040207ec04701f903fe02380fe81f7011c07d431380de0c4a18bc06f062d01d6034807480f301a403c46bd86ca0cd20f7c06d03dd0c6603783188d731b9c36c46af8dce1aba341c6e70d05195637386548c731b9c31c46a58dce1a92332c6f30cc916e636f85b88c2b1b7c30a45f18dbe17c234fc6ef1add16ce37785b28cb71bbc35e46458dde196a321c6450c851a7634f869c8d1f1a7c34746858d3e1a1233ec69f0cf919ae34f866a8cb31a7c32c46b38da21ae2358c6d10d6119a636886688caf1b4432b46a78da21a9a2ddc6f70b751aae37b86b28d271bdc355463f8c7e1b1a348c63f0d2519ce31f867284831a4412046c38d221b12308c6c30c2116de37885b68a631b7429846358db614c22ddc6d50a61090631a8240802b16ec00a45b98b7200522dbc5b7002916ce2d980149b2300c402f4cb9806e32e26a0c0311a81363e22e80228247048c0854d8d88e60bb231ec5f70c79362e1c684049b13103c46546618c7e19822ffc6ef0bfd361e1a783469b0b02bc08a80fa8bd3040c0684061806e018204bc5e9012d360e1e980609ab301246ac4d818246043400b8d409ae3191c2e545bf808a01bc2df8d7a8d5b1b5c3564d2d858635c253dcabd1556103c53d4d2b9a56025a32ec6490c971bc432e45e7812e34b407e45e3812e178c2f386ef0dbe172c3258059000e0be26bfc2530bf501de01380769af701141618d7a9afb01146bdc30705f535de6bb80969af319b41b64d179a2e025a6bbc5e70b9e016a2f6c5ed012d35d61d2812107cd35ce022811901f935c625e83189adf178c04b41bb8376071a36bc6f30dae14c26b6c51f047534ce08c80a103be08542fd4d1b885a0dc230fc505047517ee02285fb0d22187c0e2800f000a346a2fdc0450ba617ec6994d2b9a56072a6acc0b702de01b4129813f1ab235ae2fb86028c571a443154d69877a04326b3c1b71acb065c10646518c7e19426b1c03b040e35860cb81b08bcb179404b4d1d812e347409f4d23832a348a6afc12d05253576022809900e601646adc5cf0bb5356605b80fa9aaf0dfc20483f09aab10245654d5386f60e6a0f5c06d03d5177e31586910bbd354610482349a9f150c205863a8b7b16f433946258da218926a6c587051d340e1bd8d028b8b171433e4d4b999a10c26a4c6f90d131bcc3444d47886233342b946e58dce1b922f5c5eb012d3516342869f0dfd19de37986769a87153420785908deb1bdc37a8cfa9a83048c02f4d3f806a019230dc6df0c35173e36f85ce9a6f011c04b8d2d020118be21f81888bb31bc42ec46198c5e08ca0f6c06d0092064c69b81ed0c32189e37886269a5734ac30d4d27812e01d42f186ef0bad185e018803302c516fe32885bd812e16fc2f645b58c2e187c2da85bd0b96193c6934d3d8bce025a693cd2700b534ee36f864a9a73187c348864e9a6f064c0e34d3585860ea417f4d3380ae000c07d4d31806a018a318c5d90de218c2697cd2d012d34a669480968bef1b7c2fb4d2d8bee34ae36f85e69a5317a465f80fa8c6716f43194d27800e0bea2f9c6ef0be53496089805e9a1f015c04b8d0f0b95348e13181d08c0b1b0c3024d218dde185a300c6f10c01347e0cb82008c8f1bbc32341418282025c68ec6010de21792305c60b0301345e68b85ea8c3b02fc08545f98bf21b0c30e4d1b81f6015c2f986ef0b95346630685ef8de217ba68bc1c51a2b16f430f4d138df21ad637986b48377187c04b85bd0bd506ce0d980190375344606381528c5f025c3178d0f8dde178a686c19503a1342e0ca81d28d9f1bf428585c38b861b3a2e0c5c10dca15d2684c01b004206c2683c03700c532ae2a18caa8c770d9c66845c78b8e18ea682c19f034214fa681c39d1a0319f42b985c58b8a1baa2e4c5c90de933fe083828099fb15142b74cfb8a8616422e4c5c90dc215ca67cc367085d33de2a882f5075533d6122802299e7150c2b94cf19976008a677c54f0b2118de37b863699db10bc33b86f30d2d33ae0bd80e102bd33a61bd839c99cf03dc12d46d98db214c233cc6e70cf1339633a86878dee1a1a671c6870dee1b82670c5c10c72096a33fc6f70cfd337e14f82a1049207ea66ec01d003e118266dc1a503f533662aa8cd781ee0eb266ac58d0a12334e37a86f70d9133462b78ccf885e333637286e70d31332e1bc839a9993005c00f82ea998f06640cb82a2998b0a8c661c19703f533063268cbf8d8617e265ec481091214fa65dc199033614fa65cc13500c132de09783e6996b06740fc4cb38ae2119c658c6e30d471bcc3514caf86220fd2656c54309461374655c5710b1e32a63708ca78dee1bd2652c5470ae5328e067814e994315242b94c9f87120e2c0114c9d8812326e1bf83ee992b0d8464a4c998386078a64bc36306ce297a64ac2f50611) (q (ReplayFast.packedGroup 6 0x7122e2c5c50ae93ca627182a71cf53c9e6bf830896e70fb45b94f258b8a0e6a791c19303751bd637a8cf28b6b076c2da4f2182923bb278fc61103012f6e5ee830717b53c762b785bb0dc13c6e22784749dfb3bf457c4d7f8cb21baa250c2211afd1276250853309393c662ba8f178b8a332a78acecf0ae93c4e2a1858c9e2311142324f0f864a134a786c253044234ba785c133074a0f9a784c13703110c4e16183129d0705bc7414f078bee03fa6c9cd9301ad35c600980051ae13c161538c649e07111c2324c0f81ee2baa5f8c64900e92e561838b1a96eb2fc40f08c0e96df045457545f98bf2046408d8b6e8bf32dd408b8b94820307342fc81009e0330ac642847b19250a0e14185909dff1634141c2830dfd3bf60ed8b009df705240af4b718232046c5b84ef9840608d277bc1df03ba2fd277ac44f093d3bce7118dfa9de31744326830705f2001c02c45b5842a06ea0e3c5b5038d3bbe1008eed84860a7a775c223038d3ba65eb81df179d3b9e09381889dcb13f422b84989dc702c40a14ee19a0a074276fc3ed02853b7602381770bd53b6e1c78ed985b214fa08ec11d02193b5e10d81cc9dab0814316c19d03f507be18e8db683db012c23d806f097a064c0f781ec846318fc27641ef83de18b4313863f0bca08c42764ed382c2059406081529da31acc3464ecf8dc63b3635184649d970e14764c5690a7d3b1e22484649d8b0e341ff835107913b0e2058ec30a56149c2608d130b193b0e2058e471d6d3b0619a8ebf8cd61aa275ec475008638aa75dc31f068d3ae6270844905e2130275bc40b07dd3ad626f844d09813ace041820c9d63089c2854eaf9812305c25e8c1e9d5b06a42334eab8d4a1b32754c1c318393a9e1b185089d4b329c2c74ea38cfa0e6a750c4dd0b1d3a7e27786c30bd53a7618883ee99cf15546734e9b8622131a74cc02700ad33862e1850884b7152412d45c799c21bea12dc25b0ae6171c3764e978dd6328274ac40b07e11ae635c86fa9d2706740e94e91807a0222747c5250a560eaa746c1a3034a14fa745c53f034a0a8a744c06d042617aa32ec2c305fe197418c4e87858611ec17f4e8588f60bf2741c0b70bcd3a0611081791a7939fe10280889cfb0a640a64e7b8a96163a73cc2031cef065c0fc4e7596b600b45c346f58dea1b82739c449196539c61bd83f09cdf32c42b84e6d871a37e2735c44908d1097612e82909cd3142c733c5c30dd1399633c86b69b7736ec17c45299a920fc212ec5ad0311095e12b852904b9398e013833300e9398601f80ec9cbf05bc05b813e9cbb356c0394e5b814a179a72cc0cd02a5179e02385e69ad705bc09f8d6b01f9395e02180229cab1164729c5670a7d0646109819103dd18c631882329ca3031c0884d2f82d234bc07f4e4f85320ab2726c29903f1392e2618e49854a07a414e4e478d1e1bfc34686b309c21304292858c9c8b0ac414b8d9e9c870f2c1754e4184860a7271fc08302c938f622384669c770de41ce4e3386f238ca71cc40f1a8638de2188e358d3a1bfa719cd43073a19e437d4d038a86340a078c38d080103ae078801701d538c6270858e85e3119435286b685d30ba400d82f09c5f170c2884e2d807a0d0c715c2cb05d538a6334833c9c4f102c2184e25864a36ca711c6770d461194295839a9c43104c1fb4e1f86f2387633b839a9c37020c70cc14902c50cde1b083369c2f199434b4e15820e384e2b483c89c2315a413f4dff9bfe3812707c6790735383629c847500860b341754e0b880e33ea704c569020e09fa703c1f50545381627084c49c0711442694e01864a0ffa6ffc6ab0cc537f633b840f1bf71a5c2174df9829210026fbc455004537d620583f29be71bac2b94df18dc615ca6f7c45508a6008a6f6c38707fd37ae037806d098937a61bf83f69bcf07d426a4de58266057a6f1c45108e937860fa829c9bbf19a43464ddd80de01a419d4ddb80de01b46e64dd9898e375e2b78dd58dca1ada19dc3650675374e6ab8dd18d16373e37285729b9b11242634dcb86f60fd26e4c2990569371e2b085a29b8b01243278d3b1a2a34f400581c6978301bc34f4ba7802e06c2356c6ad08fd2e4e01e808697232e440b78ba697232e4c5c8817717812e4e0ba817102f22e4a5d3c17302e22e9a324c5d90c9135c617d8d7100b5370e02383a91a6a33040804dc1805a011c04d80730da236fe2f985d69b7b115c2694dbb9ae201625afcb6708f62d7a6dcc031010d048e06381229b6f10846dac38d07fd06e629f8cbb0046114c0dc4db3871a10641ff45df8436064c2ef4db1829a054406783fe9a2f01ac024822102e2345a6c7c45f1b1d36be16782ea9b5b1ae434583ee9b57331c0db4da9881206026d3c51d047536966ad80749b4716bc11d4da1843e34f26cfc2b10c2b0acc12182a2835706440f786150355367602182ea8c1b060403a85d90c19366e16782ee9b3309e4138853e9b2f114426c4d9581aa364e2f885da9b0b009c04c85de9af300840db4d73997606da00ac0fd197e00526b7c2c905d5357601082ec9a670ea4080460b8d3e182a696c69f1af134ae66381b09a4f35ac0a146f784ca0ab2379c3bd021d1bc62cd82b08b43168415945318d0a14c2377c34501111b9e16482ee8bbf01cc2ef81ee859f0b3c166853e8c53166c15946158c2a) (ReplayFast.packedGroup 6 0xc3c4ba8961128a26247fa89870a86340c09e8fd29a07058c0698d029feb25844a2837b1312261418785ad12da3adc345868d0d4a170c7fa4e0f83d20c3c2d2902106aa338c8118e0f128225247cd88e69c1f40941bd8e0f201e23ba812c37b010640944bc502392ba25947cd88eaa04316944b08945130e0dec1aa8ce3201e23ca672c1f103d20c3c2d585a719ca40844a0893d1296252422484c70d761acc34786fd204616bc49f5023881637d467d8f95027a0a9477788e6a04316bc041830f20420dec81184c912d2409622484c7203b1adc35d86790d1e4072811c97b1c1f112470784c6a04316ac187895d12ca3e744b34ce599ca251280fc5730dc619dc344901d873a372c069813d02c5406e292856ea0333f141cd5017810616bc802500f9e4a3282671c2ab19c5401616e82e5004605140b1816101b20622672c30f0b5e3392079c0f30fe13c7622685451e39338e2b185a2834b06940cb847481e70c740f4830f01e64014671900e9ff724f47fd89449ba337447f34fbd9ffa3ef437d5015818e053a809c2a711e5404631d892099c7200c40385a903e20c3c40287fb0ffa40442b085630ff21fbc64e8ce3194140461a881e9061e0d542d182ab0fde328437186b51d6a131c40084450abe128c2d182ab03a1403e40188051012381427086b30d6a1bf436588070a86163c15b850a9ff73fec4a5500d9c0a375e2a18dd6a017170435b4e659cca0e72802c0f3063a4012804c2a5027a0a7a803c4a7089e3fc2802c5ad0b4a0c3c7f78802a0071ad4800c6cb0a113ffe2c38aee9ffb152c271858c9ff7251c761893e9ff338f428581db08fd3fd67fa822704223fde0d4846a9feb14447f9c36712413fbe3fe8fef10113fc62ac849897ab31345ea842d189d28c627084e714613fbe3fd8ec310093b6e16b801f0ab60f2476d824302153fb627084e712fd03ce18e80f29fcf0dec75b4fe386f63f8c75b4fad8046092c18dc3910a7d03ce1aa831b06e6169c2d780f29e9f25744bd89791fce2542079cfad06a23d3c0794feb879204141f3425b86f6096c6e54f4f840616ac7f5851d08ea14e42998f4e9fd7005c1774fe59fca2022672c96112da2624264c37b1d6e096e672839a81e707c41a8830f0046053c17285ab03d21fdc401851d01e60acc1ef83e70ad2041c1e483770a720e6c24c867b0d662024264880081e707c40f4829f1dde14f411f853707be0f24079825a9f5b07c47d64a8588262a127a7cf4f05663fa670983de9e9f092c14f80c71e9d384e1c881091c253f9e20986f49f533ea43fe4fe58ff6201c6e58fe38a8637427d6c3431f5a08447f0c043036d3f7e3478c9c9f7f329c7ca425b9f7e096a7eec40b0de9096e4bd897911de0a9c12d4fdb906625f475488f29fb304ec1f24fd78d0e1a527eac01b036d3f4e6e88dca9fa31a1c6e54fcf886633342ba4fcd856604b41404fcb85ea2dd46bf44c9889a139c2644fc989c239727e3c683075516d623d80ab0b693f1633e86eb19e528be5178a349f87138465545c98a8617246a14fc19c0a138435986fd0b1d3efe40387ef1f3711247cd8ca0995332a46504fbd8dca33ca7d5c7f710063eac371880919e6201a7ddc4e31cf53ee66ea8cfc9f6f388c7dac6e30ae93ece2bc853e9f6315841ef4faf8a3a11d27d6c21108e6148a7d5c6770d6a0e6c29584c69f5305f43c04fa7833a08027d2c0c101dd383e70786b69f4727cc27389f89f4325fc273898c9f3f328447c4f9d99e611247cdcdd5098d07b610981ec9b1b010c6c6460d81361832778c0a51de13a060248e809b8705dc6e145bf814a16fa798c0b11e613b0e2708ec29dbf05cc76f4d6b816e35aa7ccc02d00e538861bf8e209f2f08740f54d1b8152346a69ac04b1a691b5601386d49ebb010c7ae4f95854e33ba368c0470da1336e04c8076806300c403144cd899a336a7c9c0891f2300640fd4f8f889a131a7c6c47b038d3e2e29583f49f1305242014f8782923e16200853d05453e0e1b2842e8eb701bc3ad8c9d0ec93e060a48f5a9eff090c13e4f7d8d4a119a7bdcdd119393de633586d29eef007400b81b68bc7178c000800d1b753dd60ca81d49ee714ec24f4e678a22399c2ba4d718a7a0a020e3cd71038d3b5e0c98ed681e3108c0784f71807e03ba7b7cc6f18f212f461b4f6d8aa2151c2a68adc9ed728bc51984df147128be27184e1145d3da62b3844f09313d9e151820319892fde0138bf69ecb11ac755850a9ec704a46c84f61831e08840e24f5f83e6083a7aec20308e6065c0da4f5b870e100236ec09f0db93d6629f82cf1eab116c0114e5d8a863d525fbc0991cba015a5bacb7503be2fda6d1c45d0646134a31ccda3031114b60fa820a84b3138c2c786fb0c721abc12c852d08fd021601e80849d9f15142238ecf0ae13bae23d8eea9eaf055c0434f558b921632306c02d0c1916d60c785b49ea716141494f519cd215ba7a7c3c907bd3a260f5862b1d113d3631982329e9701a40378b4a9e9315d47a3c37b1e493d161cb853e846f081411b4f438b4e0aca7a0c3d903093cfe30781809e7b05dc1d480fc9e7705dc07d4f3987320baa79bcf250add37ce1d586851be52fde0ee8bf69e6b00b404d80749e6715a41424f31805a035a797c5f10c0535fe2b78d7f06153cb612986c48b7b16f41b74f2b831e))) (q (q (ReplayFast.packedGroup 6 0x1a948044dcd92f6260c224905085e340b41aa8249003203cc1a8830f1b9a227c83282f1112d41be316829c9b9b0b8444a42f1a0e611240f482f11b99419622482f11f2540b6079907b05c640b40798dd920f61adc832846320dd419640487ff061e419467986e30d6a3e4c400507b81e61f9c17183431fbd41e60fd82a29d9b1124766507786c210ba83ac2431d9541ce22d9073053a14d415981cf094541ce00e82491eb20a742b382b2a0e3104c541506f8686083c820cf770c293ee629d829c9bb303cc7c088071bb203cc7c087e701e63e0481e830f2082169c4008fb91011410681f81ad208141b6226847ca0d7159429f4dd99bb203cc7c087e69bb30c746ec50638692413e1aa85229f37159c7ac4dd981e63e0440380f31f02169c4048dd906a2169c18787ff08923ee43f788011f360acc14e85370a76092482790629f370c3c0f48f9a9bb303cc7c085a71012090c2a180f3070e40f47c0830f0ffe3ee44008567207214fc22d80231726010c10781e91bb14026205868b0df637d4264d00919f503ce26489450b5603ca834c2430aba14fa7f2c93d129624fc7f28942a0cf14dc24f506586a20d547e64fe58816344a737cccf19e538ae7378ec681e716bc2d38e2b099224f449f894b081603cc1a8830f06aa3f34689894281e7132449f8e2b127a252c20589490a860c3c4a084491a26250c832888d1fca03cc041820f035232ca832ce2b099224f44a5840b065e0b5c81c894b11ce0acc153828b18c9344e7c98d13202d13262d384c89d473b1c75186a8a0c7074425144c98b56132276dc3d51db513262d78e2b09920c3c4c48961130e3f8c4b644c98b5616bc2644dd180860bba264ce2b099237441a883551f9a227c18790629c830a9472050639122224c7f3840b1fc61a3c4c086ff202f139c2a5858c9ba313247158dd120b53ee67dc8f929ba337447f24e739b9e199c19a4dd1a02e03cc04181ad041d13262648e2b061e227c44888931fc6227233cc68b0d4a39aa264d0631c560c3c6e88fe50992259433c89708993150c715830f1fca03cc041820f035241842648e7312d14186739895c9ba30c3c6e88979126e41844b24dd19ba225a4497906112b5374665885431ba22572830c37b20c1418e71589671e92263a830c39b0cf61a9c33486b31cd60cf46e681a900e207a4107505f8ab614fa82ec23f0545416e165832e8c2b053c30a82a0a0b307a46e65057881e163223ec2f508fa15ca82ac6930dc111f637486b108f9414e22390518a8a32ca478c54511e137de23a82e51bed413e26e84c11a263f4a826c67d1995412e12190498ace0a02823c3fd0a7d38ae18e8e2aa08718b47bf4f8592e6139c4b54ebf867a3afc2344e2b9f0a38ac7c387e69db30b5c76c4fcd894a40fc24e8f691a193e4e22684e709813e468218f911f2618b40a48e6d02c20c9c011840102c6337c0d1853501da04747e64e2b9f0a38aa822c149094614d42005043803a07ea715cf911c553eae01d80869f0b16ac2d38fab1f0a16bc3fe4fab9f0a200c7d58f85085641141a888071012150c2b986e1194e410c3f782a71fa6350c26e84e70ff2200422784a52075410e12182a3053a0ff41528d430b1e1fe42739043100141167c288031f0a201c7c287ff101232c62248465196233ca821c5670792041c1f35041889e129423a81af1c1d40fe22784a508e940f61ca814b08013eae2d385ab061e3e140f48faaa077159424c503984863952809d013131140de29e829e9f0b05242008f85072a0b5c0f885af004601f40b1816101be062230ac14f0c2940d609e83f29fcb03cc7f282a10546090c7a14f1d86f63c727f2c5ab063a04f42d387f7061e3f92819c56507bd40c62b0853e8d6f0b8c0f886b7205b020c7ef50218b560f927efc2cb074a008c0a281628d6f0b8435b4dd78a9226e235bc1e9061e200c35b85af0b5216b46eb4f9d88260fba35bc8030d6e0c740f4830f0ffa1ffc6e687fb0d763f7c3fc46b79f3a07c41718c9f06a207a418783cd1c1e092c70990210ac214fc2228803100e131c35b86e50d4a15bc763854911dd40861a882cb0046092c7098fef85660a7a7cec2e11f3a07a418788031fde0f5c2d48dd7900e20246eb90209fdf0c747ce82991fde16c41aa85a31b8e1504816502f881218ea816c7fb100a1ff440387f30c7610243fc4fef863a200c7ce830f0b4a3fba7cec1e9061e169c2d582e11006201c4048f9d0ffd40ae2078a76a053005c0a750278d6e1a947635023874a38fa80fc36708653396171802281e70c74079808319ca407c0a9816302c204bc81150258ada16c2811c0ed0032080280fc01d040140663448dfaa01f007c00d80eca00b33f44c14ce581e60c746724eb788e60842707c2cb004519e61bd86789bb311246ec4d039e4a15d233cc40b1d6e1a2c34486790d2e10c41ce817b01a638fa672c1f103d20c3c67290171a06383c8029019201e251c4a5900d1291403e041830f06f6403c2638525203e262c702898ea03325944b1900d12cd40164b089451312261c7fac37b2031383e2d680832009340e0f88ce5010616a48024ce583d20c3c6728e0f1a063fd4810900f1282251c75c894aa043131c224897b1c0a25da80ec6ab0d91403e1bd8083061e40727fac95d12c63ae44b34fd38a9e0a9c2c74d038106) (ReplayFast.packedGroup 6 0x3fec8628891111622241bd8d011aa60c4433e8e9711e537ee1bd83611a02354c188867721a237ea7fdc8ed12e224fc662895a9fcb0dec7f24d0186c234027f3c6771aa53f961b083111a030e6c19a86690cf533162a48d011aa5170612d857f0b823f6c83245c18486096c66288930b8224dc4c7892512ca261c18883611fce377c19a45c191221704345889f1132222c7ebc3111fcd33162bf89291296245449e8945127e0c4420583611ff63f946628fd6a0c302240b14f33820e3cca662c13d094a3312821c37b195d40ee1b290929fb707ec74ac01900420baa662d0c1198a11d2729c44f1ca5340e2039016999b0dec74a4c71884639b212dc89d218a3334638825b05ca430416e8fdb1a053c96860847505ba331c859425b999a31c417282dd1e4a096a7edc377215e40c2792c5610a72433a12dc89d029231c466682e505ba4204862828b027a15847928475208606c481d81950b36126c7ed825b1edd3c966388ccd0b4e0b9416e81450ac212d4830857506ee3c92862c57f111942068379081020e0a4a81dcd6103623cde124829c84b3153c12c4ccd9e6e33348608475198a14f429b82e505ba40ea860c53b08aa41e2856c163196e058281dc53f213242b27cfc0ed214d3cde63885b105ba051466682e5218237dc81d857f051615a47cf8471036232ec1bb83b5093e22744468f370a8615144c150c186a60d341ad8df7068e3544291503b98e20b741728ccd208640ec86785370ad2428e159829ca07716c42bf80f318e216c416e82e5199a410c29e853908ea14d42bf83e7076a0edc85183470a2e40ec0d8819505023dbc7ed50a382b2055c018813a999b31c417282dd08da333485783b3077614fa7cfc2631f3d33362d88c710afe03cc17282dd0a36144c66690cf077e0d72666c3b519993e164b6897312e23e1472e425b861e096c44850859c5a0d141ae50818556158c7cf8f7ea08706948594f9f8c5a39ce857829c999b146c289835c9387150c2a48545138531c61ef857f999a0f3466685a505c233342d58375213a0b9c16f8429210a420485c8d13074242cc84c857f18e1333684e82e705be333473983850ac2433a739c2e1213a33342d38e731f3e42c486290cd130e249449b896512ae325c8504f9f9ce6222c8668d131f3e261c4b290a112ad3e7e7cf90bb21813e7e07090429ce7256c4a7892f12da25c44b7891b0622151c1b18e72999b33342d84d1386ca0d9c4894ccd85ce0b7c17090a321920e141e78d13112633344444d13a07e159465d90b2999b222c1b08ccd130e263c4b289810816344a666d0d3085e1a643728f9f19fa3332869c89f08162242868c98908162582864c2e11126432409e83e501c23a440b150a385ce0b7c12190a3070a15a4867d0992165428e1708893219204f485183e4a19342e4445888906c243244a6895306223f5a866c955126a258c4c2892321970c441b09094a193224480ccd5708124062863c56f0dd61a7421783651135431644d88850a9215bc37486eb0b861a7444590c386ca144415e8432a18315bc37188990d12223c4488c9d0622222a85fc44d09be130a85dc5490a8e23a27ebc42f1fae0fca7e3cfc70d31420685c90bb217e0d4484050bf926a258c4c28923217b0c4484850b9a172259c2048958a177255449a8963130a26344bf84091a2542e6207840b1299333e2058ccf19e542164ad894f125e25b44b9896f06224212802ccf3200942de857829ea05f151c81750b5870a40c2859d0af0046051483c50b1a0e60514086906ea087090c8218e9102c9410e155856320de0a740929042a15f0924856c24b0045396e0378e5aa15711540d350a986a23f7a853c18902bd42961b290a0a14703840b1907900320222850c311212926d62a38549136941be12182ab0ac641bc142509f8486338c1558563099b0a74266853e9a33035c68c8180a13b0e1c0a4840506a63e02667c361199d426e2708f12a133092422a853ea12f0c4476150958812406464e4a2186ca0d845104eff8a9a3bfa51ac36506c228d2725c44d09ce392c73d509389c21422848c3611911423e2a1840b19a1344e1888d129b9f373c366508d88263c4a734ce6919e5422e2718508a113127c843c359093542161bf84131c8e0fba841c4130b1942061aa90069f3b0dfc7ce4f4f8aba090c14e829f0c5a05147a7507f81a641f60bd815ea0f704f4839c24305560a7a832c24305560a727c8cf87063a3e42830c02304923d62828c3ab0d061a2a4e2c5430a92271235bc5af0d6d40b62d589868d6f1adc816905a9fbf042c1e446b7a05a0bc4079896112da226435b85a71312102c40180f305e2226417180831d66083c28c851d1fbe34c40c6819516da30ac6228b1b1926088c6c2502d81e63e0440182f18b560bc2815c40b20553d3e1428f7f050e04326ecc2a71a850bc62d78dd920b6169c1788dd912ca25c40798351061e263c2058f4f05c61adc40380831d66083c28c851d1fbe0654689849d13013d3e178889c937726ec1538ac29cd7159c22d853e9b9b104c2058a8a85e33764178905a999b150c4b5895f0f4e102c0be8d468d4b333467942f18b4e03cc6ec85af06a20c3c816801d04920d5417881f1053a185415282b301060b84759820f0a3a06a40ca819b093a3b2c6e6854320c23d3c8328e6b12d6)) (q (ReplayFast.packedGroup 6 0x262c117883687eb25641bf83f49c6f18a414e452989c233521f5c0bd0b5e2264294889b07d638da837c2b7195541761538caa995f052420245bd8a0e16f25fac307038d19e633c8cae97970b241824b9995e62e645f78bf517f63cb45e550018622293266bc41319ad3d562d780bc9c6f227c7e18e33856e433266cc5670935335e1bf8cd68833106473649b78d464002294c52911391c362a6854f136d14a62d680bc88371534209837f0a521632206c0bd063a106c7c443eb8b5202f2120c2a71c6d02f682e8893017a2262078c353215102f666c80f1017a437c7aa82430482224444f8885054e3f72120c399074e1124121823f11221c3c3868885048232842a4817d0dc61bac37686b50dae1a7432184310866101c20683eb098213746e382a50b4e0afc44d822f1a01336605e824301e238cc7aa8cd911213d5671980f1017a090c8374e33a1be02f26a2c4591ea933ae0a4829e9197104c1f840bd817a224a341c54d01ee3e546a283ac899315947ac442186f60fc637186e10d12329c26483f08483223c44683cf0f2102f644c842101e202f412083cf0f2205f43418e33113e150c2058d468d070f3c3c8817d110a3284375869d086210cc205889f11120d9c86e46078a9238aa120c0f11962232a05ec42101e241fc05e9073027a374c44740bd849e11241f490b9113e150c4478ceb06fe38dc6a1813d0df21bec83c86d70d06063405e83ad0482181c72f507f884203c466c907e99d70a9414f813d1ba53366447888508120dfc6508dd30dc21bac09e867f0d3a33642188ceb0f2141fe21083e901e241be873888c9c670f3c83744219c6610844484e33a16243b4448858902920a7c152888f111a38e483f8e32a1df05246388feea1db232c858d09d1121427e2a38549136541be83790b1070a0ef484f50eb86224022654cca91f29232e465889ea1d3044c14850df8a7a438a792c38f1ca935262058ccd1a9233ba465d05d119631c444680f121d21584448889906f63c9486f88849e4b11242a48ca10dc61b5c11f829f053a04f40f48f24a1d30aac873c891198a221286fd07320ca04f40f48f251f6943762d3889aa1030c4435e4f4f8c8a175a792c6890d6a0fc48728f17880e13742d14e8984263a22680c0ab0a0e086430c48cb912622340788f17119641cc09e85750dc61a244478d571121232e85d8f17112222144478ca10812232c37186eb01a61a2434e8d571a0210c278bc14920e622144478f17194103c6078889c9d4b0de475148cb8ae61b8c33b8e3b073a0dec4654e659d4a1b2271bc54d06fe104c29485909c5301fc0b248a582920c8486f90ae81e303c444946598cb21aa233ece370b2118b66a182b9086103c607888950c5a16ac44d462d913243a4792840b0cfa156c22484e11e9e0dec4528e290d121ad466684c3027a07a431682a3110a08fc2a786d69c531b2c37c850b056e164a452c4e10892102c7328791110a05f41218431114a1a5c09e8e289e9f0f34446462d8ab6090c1438cff0c5a0a8a792d0dd11213a2e117850a9ccb0dec1cc840b0a9e420437c86890dae333411f813d1e4938a63448e70914b429c1518e8b01a607a41bb8e6521c919f633e813d0b564374874889b1b122244447854d1aae1a3c37f8f951a86163415284e11e9e229266fc40b081e29f233ed05d0b4a437466f867d21d136262058d888cfb19f4121855d07b638a233ed0b90b5622642248891110a226c447854f1f2a13841bf86f90d6a1b5c33e90e48f7b102c20787bc99bf169466f90e6a1d3169444f50e7a1ce15e474550e7a1ba429c83c8021003a0e8c1cb50e58892130a870cfed09be260a86ec5a521ba4384210c4211cd943860a490e30a6a14f41c3839520f20a8c87080190c5a41847f7828701120a0408e816099bf090c66f4e8b9d1641e286ec14901e2437429e8387072641e400c82eea1c705247fd8df8a1c3052479250df81be01fc0b14e33913e38cc44750dd82920c742024ef386ce3bca86dce2320014366226855309be435e0e1847e9e4b3c9483c50d59da2130282ec0f11129385e70b83348f2705f43c94f9f81a60e7a7c8c361203138a683c82a3003a00841cb8e8c8b830d8c19a457f9c521a3212dc043036103c62e0814901e215fc2c0825a8aff03c42e085a5029215fc7c88f9f20b943161b38e669ba7151c6e945c1a18a1702869c22f1ccd431e863842ea1a30e3c8184dfb8b56258a33ac50b0d9637ec36445c18cea1702867c38f0a7d43362708e68a19304f48214dfb8d6a329c72546758b02224c2bf888d1bf622441bd839b0cea1a1c44f8ccd027a096a6fdc88b0afe37ea6fecdfd199537ee4498891111a37ec4444ced86c233b46a950c78d3a1b4a862c5a501e1206e117881aa18300f40b150b389c23f4a83ec2630539417682e8fee9fb70c4475a4f9f829215fc1218fda9e4b006400e8f9e9bcb04dc6f246938d261b2212dc2e51e4903c644e857f0b82052412d907d112642cc07890732176430420390c7111543060a484010a7a3f6a859c57f0b82096c83e85b0a10313842a7858c99bf0acc66f507d8292169c7c88fdb20bb14f47fdc35308093f6e7ed82a29f2305247c884029d2f101c7364d01827a41f233ec1e920b9170612d857f0b823fec33e8937124a25244b28fe5130d19f612d857f0b82) (ReplayFast.packedGroup 6 0x21322f1c1d302260ffc018828b0256379409b824f0caa093c0e9830500621bc42f188430826103c43245e38bc6104c207895a8bc721dc6148c23179e304457c8c0b014a0c1c025816d0426178a43bc04910ee08540ef8afd15da2c64578806d015634ba43bc049173a2f5c5808c5718b230c40bb80a9060e086c2f146f1827a074c18280310d8a1bc44ac884710c6077c77482bb1841218e57683a91625211e5ce83a918ad1b1643b88631106374c435465596362eb45f58c5b0d8a30aa2e2c3cf052600f401883a5004606240e982b1214e031c884458d961631bc61b8c5118ce307402280a300de084c0bc910e866f06ac23982090b5e081c6cb81ad010638341f3833707bd0fd61ad834d0a450cde01e82eb0592332419b834f069a074c15883ff1c2a054c12682cf05160f0c5c883f489432ef461c8c1f18d235645d243f598f231bc6358c3718a207b460e43378a46137401e82eb0592332419b83f507fe1f1c157828b049a0b3c2a084a10ae6267463344a18dc2329c4ca43f589ba101c7c28e5d07ea16342a589fa87eb277c37f869d16190cde01e82eb05920cdc1fa87c703b10fd616483370f8e0a2c7544337880e25cc49c89ff1296171419b852707350cde2b986eb124e1a7483b41ab810600f4018807122220fd40d5830f06a238b4165832f06a60d241c382b1080216bc0ab81470046115423a851d041607a47498e8d0a820cdc14983e50786211c5cc89cf0ca90cde1e784a10caa27444fe840f066e1b8c6798a9909ce2a7219bc665066d27464e886530dc633cc4f389fb13aa27dc64a89de93a3199435a8337098a27d219bc40f139a0cdc4eb465593fe27442b941ab8b5e2f8c1028b110caa44440188463074a0a4c28e847508aa074c61b8c1d16163dbc63c8b8717fe087c0ee802903552ff60be8b7497c70fd41058be3034a08025f1c3f516221954888851b04160f94100838517c63a325fac99913392f8e1df8bd587760d725bac36108652c4632a8a8d8b5e0f9a4cdc40f14fd195601e91110caa082c4cd82df079e148428e84750a7211542d7830513d7008c1ae8429028e10124cdc655041600f404182eb08a63eba32ac3f5007a020c88882051d26080401081a505d616bc1e7851b060a0d742038429070e3a342a084a18942266c4f389d513f6277c4f582f519060d844fb44a189422b3c43b8a2b15b63f2c54644a18caa1a642504b0d885e0d8447d499b99e63974375869d13fa27cc218499999e61bd437082a7194e266c80b899893fb3e8c4fa49f385721bd24f5c9fd09ce27ea4f4cc750b16318a4e8c6e30cca0cf449c44a1927210bc1b0892687eb00f404191110062114470184d50b5e11d418783511c5a0b2c1028e9303e6146c195835300460ac406e83f50942062414990a7018e2e6442389cf939e314c63482bb17c5273e2c58c5f18c631246098b0317b202a410c847b03b62fd2423cba11836313c5848c651e5a2f7a250c0dd079e044c0418031108e12842dac157018e04ea250c15f17fa3b9c5c884a10b1616d40358bb68943307c6008b0d174a314c63481db014612822dac58b17f6317c6318c490b6a304a423cde5027a273c42389f313a227a44f182f508262dd458849cf939e33cc4ea89ef13ce3e444ef49cf8dc61ba434486571bea27844e789d9192a27aa1fac0dd07ea062414990a7018e2e644fc8bd51092444e0f081db15ed0fd61e783f5027a057c0bd89f90caa1a2c34c89f1193a10cc50d8361149d0fd64fc86550d160fd44b346558dca19542ba8a3f154a29b464a8adca223444488991158a32082a889c2010a260692888c4510a2611d2887c1df0c3144365858c5103be3072885c5690722091c29f4cf786fe104c67b4995932a1632884cbe116162e8c6338c511e5a307203cc4f500f1441e2038e5c932b3f4c4ca840b132533fe2b48cfea20715d44b38f47129543e60418346932314f413e47c787ce38541ef47c3854e26423dfc7a108261e7a03cc45100f211d42c090f88f7b1ef43e184130f7d1f063e384090f8143fe6068ef715fd3c1612682ce97fb3c145fe4d17808203b25fecb0918ca306c5dd8c4f17fa028c77b818f1a2d43f60c185b0933b0a9c4ce50f980f2114423a84fd096943de06180c50a7d1c360668fb28af7150c3864079a1ee43d41038451220601e4123855d21fe14fa03cd0f700f243d4881820708a215ec14480d921f2033c0b150f98512036487c853e80f30d6403c457783a60a0203cd0f521da440c87b82071cf2133c22884b9069e01e487f857721f9440e87b90f5040e440c14980d9220b04dc0b25103a1ea081c8768e79099e12e427e834f06b212d403ccc6f00f20b0c6355101848e09f287fc0cf018a058a87ec53f018643e60668162a1ef13f487b4f4f82c204bc0b1407998de31445ad8c73013a0ccc18a8f4f00f143de87a820721da06bc26781f308a2074c1a7835b00460d641588473059a0b7c1ff815321ee43e487e8e1507be0a1c13d8121024e057a87ec24d0a7e06bc031815321ee43e40898579051643ee6358b0b18e62d6c18386d49d53260c47c8ea9107143e6076818902b943de0a98ed302c6060c73050f588a24372879c395080143c62a28a9aa1db1144873c1f521bf135486ec35509b142c649a83611245280e1b38a21140542a61538d48a0ff)))) (q (q (q (ReplayFast.packedGroup 6 0x51406c810501a12b9e60e8bff16162d6c0ee8bf69333090c67f49958ad2433a2f4c0d90bd122c67b690f0915f354c4ad48a98402083a377c0791c0517e62fc8aef16de2b9a1d9c5af0766227a2c6c4f309a90ece579889d07660b840d583b308a20b9c2c688cf08e9163667982e705be11442c6851309aa1bbc1d286eb0d3a05940bd88a9114e2dd445746ef83ee42bc64f86ef1c1d0c6e2b2831a87670ecc44e486b86e6413a1d9c3b315e5216e19b89ce8b6b0d3420144a182c2357c0b143b3933211442da84a108ea3af412d82e506820c940d88d610a46065426e885b054a0a7488182a519e6150c3708ca70766265242dccab113d16d60d585b510b6380c28a834690b716d422881ab0a261354172889f064a0c8c435830f10b521ae0fb8023028a42b22dac5b500360b2c2c645b58b6a1294187845109ea0cac26a8e93113e114426a8999035621ac4678197007e07e40b1829b027a15d437186890dca22c4804889090d715d41758019006e01040fc816502c60a6c0bd8189027a0a6458686eb0d3a1b8c344886b1b1210c2586cf3305162bf60f6881893332664579c0bd110d27f629a908893f70d4424e49f5826e31dc63c858b18cd27a6290834693a3051c87949cf871a3b224ccc99908a2147428c847509aa0b946b0499988a2147428c8ebd1c051286228847500861282467cd6110ed096e0cc825a918f031c08548c5803a2e9a45bca7f20022a72459c6871be922c649f8dcb12b522ae05780fc90ef114427a84d490e3043414043f588a20fd2435c8cf1b96231a432c27d02560a12431c1d319fd216e45788ad1fc622aa42cc32d1c05215e5ed8aee909b0e540a38ffb037310040a38022835706e417081ab1d2116362c68e02908f0d4c35b41ab835606e416f85af007a211c0d68840908f211c0d581b905be16bc01e84750a7214ec22a80230ddf03743774847835606e416f85af08e6147410581f1007a2106857883f874a0e8401186ef828a03440af8127214d06e60d585af1c5a06e481f86ef040e02f4378c4f31c051bbe22784a5207e38b42d7803d1b2e02f404181ad04120bac70686ef059240e471b81d120cd06e60d585af037202f47168e03007a163628984a0837306ac01e808305d60b3471685af1082114c23a8209040e211c16480210a0a06e41a681d30b1a0a743e382b28b1b00c4722858d18ed06e60d5803d01060bac2d7884108a611d41048207108e008487685050a4613740e981b9059e38dc2b483de837300f417582cd1c5a32bc11f8243007a0bac1648e2d00622c2c6398c1d18d6314437881df060e101c0dc883f1095211e1458243059e099c14e4841835643b4239851b0a26147401e808305d60b341648e2d0b5e00c41058841059e2f541ef4841995e3a4c11f853704860a6c14581ed108e06e241fc6f51cba0a9c41f84e71081211e1ef884702be034c6ba83c9080e21346798e5d0dc619dc1cf885509ce215a423c3e707be05ec09383c9080e211c426c84b10b221d44348ced10a5211e6798e5d0dd61a74218886f09ce21c20dcc88310fa216c4358f1d110106ae2d781b905c23a440d5903f035a082427b86ee9087159c41dc3370a7d1bbe2528523069612747b481d0837306ac1ef8565089e129481f803d0dde06c400e8199032a06e41da849e8ddf06ac1ef8565089e129401e808305d60b2427b84988d8b00a402c4655854e20ea0f6c1ed15e63bdc5f745e3850207f6065853e835706ac11a81fc8b8b32145ca8c8c87670f7c79983e6842715a418d41fd8356084c0fe852306aa06ac0fe82130b5e148c26e803d0062141404482e105ba0ecc1ac85c51ac23dd41ad828b0de1171629183590b5e11d46fb85390a660d6c7f583de8943114426c8d6108e90ece26e803d076611d40d8819906b60f7c6da85690a7e0ddc2f188b6876714e41ac835b0f8d07f60d581fd06863a4219bc245066d07f62d781fc842700f437741fd8a2606ac0fe85b508e611b432a82e105ba00f401883df07ce0ecc6da821302ae056425083770b8a0a2c2b4853f019a33d22e2c5c502a5128645b85e31162139c459421387be0f9c08983a7068a00f40188de5210a0ed41df83c105622e4436288431a0a128444f858b13d231246308c33176e2e7c10980ab00de3a0a421c02303a602b4250889f0b1627a46248c61160630cc5cf82131cb5207e1e183b70a7d1b165dd8d6b17410ece1dd83b3077a14fc362815702b2033409d8023048a0a2a362c4071bca0ac440f8d05048a1b1240fc02303a6091c362c89f17ea26645fd81ed103d19560d58e908bc722d42a18e5d0ade1b8c33b88af08160e6c46245c5820a04ea0fec5b5035607f22dac5131c0507b688990fe835706ac239820920c607b21fad0f509a90cde123802283db06ac103820908e606b401e833705be327c2d785c507ca16bc1fa8305007a00c4282811301c2178c1a7802303a60ac40f685b502be049c2c6884283db0ffc145812b1bca04dc127813d0caa213442386c50b16315463e8c2118f630f45f2816d03d9211e432858b12b2211c43182bb1dd1219662a8b0f03be3082426cc81185a317458e8bed1e5a2eba2f1c5af07ea0c1401885050a4613740e985e30de1210e61a8c1b17422eec6ac8c648de32c2c6358c5118ee31cc60e858d060e077c152884b1956) (ReplayFast.packedGroup 6 0x49412e4fa382ce2c8409588c69f37168459d4997854e265a4ffc3bf076a14fa4cec99d13fd270665089c09e5b0dfc7964217842e314a6d4c04101dd03f60b78cbf0c0a184407e8da902853e661498e109f2326e420489bc8023004417c4f7597fe30740ee8b0a969b2d5c5a68ae49dd33ba4578477f9eea1dfa7c2c1a90a593dd60be87dc96f72e0457481df16f53dce1ee83d508513dbe00c802105dd3db61c2906a9e6b0d942194f2d862243541f74bd98a6e14ec24c4b9f97b204645cf4f278a6e3dca78ec35106960d1a786c021003e0932785c5471c553c1e00f8393029a101275cc347061e3ae2782cefd03e239ca77ec023029642da77bc1f5010e083a6adcd5b19b53bc6057817701f907260c781dd039135e60218d7905dd3b262e580569d6f0d145c94eab813e31241998bf08f83042c00e81d88f7b1ef43e087ca9d53115c26a41b583ea07dc0da4e9d8aa6435a743cc1d1746094c6334e8388ae13ec26a4be5844e2f92730c2810bc63b2c0864df19c4637c2722c1f10545357600c8d5c9c7b0d8c28842138426008a71bc3251f112fe61ad83531b792fce19b8f9a95eb2fcc77e8af497e72fcc0ef81dd17f12fce5f981e1182138562058f129bcb151c2048cd09a3302bc0b48d189b9f0dfc74e4dcda08e0a8a2c6c4570b1936fe06080c5080136ee2798dbc932314d44c84db582d602a42f64db197fe31440ed8c1c875f14bc1d74d899b9e14425a6c1df169934be0158d2e9aef00ac02c426b83ae074c1358d049ad7012c34f4d5f816e03f26acc2991b6134e61f4814e9a673a340fc4d2f83c2015a694c2c305f533fe0138058992b005c64a4cf580da01ac59f4c95803e0bb2646c021003e3c12642c7a30f3e103c3d74c83889e129c23a4c81833a074263ec0c7021931d60068013037531a62718fbb0d9f08bc3674a73864a10123e7c7cf14e60f64565439d839e06c21bcc3791f8a0e72632c5391ff6100235cc6b90b21318e1b185091d561192630cf270add317e19683fe97cb112435386b317ca119a260d003098131760218e0e98b7108c6da4c5588f631aa629c0451aed313e0a181ab00b1312616182f8987b02c40b38142987305dc69946d19e6a36fc3684c3588a21352619c36721b530c622b8de68b8f15342e38d429857052481b43ad829237921c0c0af07020eb2614c30f09a5308e2058420984306a471e4c0b871a108c1e44c01982a0ea460d4117822e04545784bfb8a7614cc1404bf5848637825f2d0e5035207a410546fb888e1be437d86fd0d461abc2e18ff897c7379c0fa8fb897b714641084ba7822a2e9a5eac09b1f31047605f811c977b01247864bbb80de3a7a5dbc0471a512ebe23d8e871a72072a5d3c1691155000e08c8ef1060e32fc3638011000636ea5d2c041199203a25d0c6a308d52e6602082ea96df0c741ff4ae789aa32d42514a8d82120a02109c337042520fe133853e8c0311d422982ea892714ec299827e835718042e640f3892614fa03cc0f305c216bc07981ab00f20e941d9c18902c901e61d980f300f20b9c81f81ad05be113c41f89f58ace327c41d483f81e60ecc0d580e102c601e481f81ad05ce0b7c011814709ee03cc1e7842900f206ac0708165094a20fc15789f5122120fe1d98079207e06b441f49eb870e0e2c0a946ef81c2441203cc5af00f20ecc07981ab05be2b9c5ca82e7151a008c06e8163018e1bbc15881d304f51bbe882829280f303cc54683b303562b9c5ca89eb041a0804377807916270d2429149eb87660b7c17381ab15ce2e5401180dd02c603340a38165193e148428c8639079e15ac18289eb0a7e1144197483f9626090c2d780f305be0b9c41f4a8d81e60b9c16f83b3151a2e5458985af16dd2e5622a81ad08e92dbe121883e96270ecc07981ab05be0b9c5898b6f04192c4e8768b6f041e06b45894b6f83e22c6a546c3b303562b9a378cfa70de2126a435c3730a451bc6279820081e703cc37881ab151a21ac586c373068d21ae252886a951b0ecc37880f30a422a341a890f88de303cc252844f1d7a1bc41d9903f035e0bac16481ad03562c341008a8d04192c3681f81af05d60b24252844f1c1a06b42d7903903a240cc24f4a8d8a323f32079c0f31519266e0b28161018239821e1c24702a506966e6899b155d03ce1e180f3034a0ecc0d68b0d03562dbc100820c96df06ac1d983c301e6069428e85af1a62044c5ca852121f20d4487d4b0d835612861b98eba834b0ecc0d581a481e716bc1ef83b303562b9c58681ad035e43b416e80f3041a3a4c250899916370acc58844a1851612841218b1a81e7148487c835301e52c3623a8453161a37da573c51d1d6d0f0e2d781ab07660f0c5738b6f034a06b40d7811305d60b24100820d1a62148487d8b959e1644125b7c4511d7a1bba573c3b303560f0c23981a5841e2b9c23a81a508a222a2573c51d04210f0e2d783df15ce2dbc1d981af035611c423982eb1d7a0b245ca820d1d2626641d3811318de30745ad8c511e9e01bc04e8e4f0536319c6d783c307762e8c63b817704a63c1c7404b958226148469890fa96df0ecc0d7828b048615a46d74b1b85323cca573c3b3022606ac10782111d26147423a853b08a60bac06f803702c60a64799828b15cd2c4e8578023028a3d9a588c023028a42da586c53b0a72)) (q (ReplayFast.packedGroup 6 0x2cda02dc049163e016c12e8b2704a62cbc0e48ae1038a11dc12780470126007c00b826d16560d2c59a82b3055a196c2c4855f215e06ec0ee8b39164a1204242853f1676033c590806b0bd61b0c27884b91ecd06ee0248b1f00b6094c5978093038a11dc127826d16560ab41a58b350cb60acc0238f231652393c590806b037617ac0c786c304722c92136c3590126436c0e2847703922b840ef8f231652012458f805b04a62cbc127826d0c5601ac7f1426d9676141c132c34b166909760e2848b1671072600b87c0838b016c1278049163e024c056801706ae0d441a58b3716662cd40bb806f0cb62cb40e285e70226017c12e8ae102322c8a0e2c01f074e0c1202dc049163e024c056801f06ae0d441a58b3716662cd40bb806f0cb634dc1d3830506ae2cdc0248b1f02ee0d2c59a865b015a024c1a88b3300de2edc08980470bd6345400b847700be2b8459c848b164e3b5c0e581c91652077c5928f5d1655001602d80050389094600e9084820b19b47c68ae08093041459780c7019209440248b2d05461bda12ac3531665094632d8b351a5a2b8405090ff164503ce6b68b38809304145978049165a09947d1404981e62c9c02480c7164201ac0498017012e17ac69e86051a2a1b0c69d8251167609541a8835306922cc459a847b04da004c7758fc516560b1425c861f09d90b1600e82010d6e08ea136cd7d15c204a402f4255818e2c84035809301e62c9c02480970c0a094459d8d3d1a7602b400b8b331dbe2cdc1ab834d16622cd423d8d7b15c23ebc081805e84a302b412a4105818e2c84056810504a2181412ac35b06aa13ac59b4251820a050c0638b2102e203cc593804900d6024c04b41b58b3e14fa0a1c65b069e2cd2082c0c7164205c415280f3164e032404980ad003a2cec082865b166a0d2c1a6834916622cdc599847b0b160fb40a186c10cbe13c436c84b905fa2ca20a1c65b166a0d3459b834916660fb43028142820b2cec0638b2102e203cc593804900d6024c30485eb1a7a345469d81b5074e04141e08b3108f63a1417f8013058e0b140dd81cd04aa09440308b2d0b762b8437080550ade2ce42c387d0836b031c590806b012605c40798b27009217ac361801f036a2cdc136847b060a2cc2136c58b012613c425c8602836b0d5c5988b2d036a04ac08741b581e62c9c23d8049018e2c84035809302e217ac68a82a50196032400b801d049e09b476b81cd0db614fc594818f1f8a3bbc5928b2b08a206d473c460981e62c9c02480c70c0612e423b8b3b164205c403580930bd61b0c278858b17f22cda301c0c7164205c415280f3164e0124064801d05fa2ca40c98f9700d6024c31385e485fb0a7c10040f385fa03ca24bc491092e14fa2dcc483167103ce00e81d08127024c00e80f303a113ae76f8b3281e7024c0798b3b044a13aa111c307082903ce049801d206d025624780f281272c9c1108b2f012a0ac41118b3b06aa2ccc1ac8b3105860d6c59b821b165208545958221165e024c04880ad003e005c857829916420fb476f86030c12198418c84b91ece2c940c785b9005610566838ae0812b088c59d835516660d6459882c306b62cdc88c8b3504362ca410a8b2b04422cbc04a8093012202b400e858909fe07ec100820305322c94590818f07da3b7c30186090b721a44015841515c210b487a51198446445e1a78b3aa22705e47d18265165d4446888819f034227fa888c0210609443e25e8b28a20b0aec5975103844a34f227cc23b09f20aca87fc1270c5d43ee339836a8cb70294054865aa1eb32e459150f380b2001c17d50f19d1a080286dc0a70146196e32d8b22a1af028c69744eb89d62cba86ac48b03a540de81b81d2a19f003459482ff215b11dc7495085849e0742833c7c115c1040608980fb02d204dc591400f82ea011c129800b1a7a34dc30d800f0399002e004800b0201418e58f8275165d07f606481fca08f044c08c810b163d40061d383a92001048e0bb817302da2c7c5908b230246085c5705037890e2ce2819c56704de124429f5017860e10d459a421d80da087469e4e57859e395a801cb2d04d22c7a696c0370f8334b403242178cda012c59580ab03c200ac02d85cb0c8e348410b8b27042a063c35581c51676093c1ad8355166e2ccc5e08c4902ee05cc1d38b1f1ca22c8210bc66d165602ac0f0802b00b6175433985d30c66172c323900308ee08cc59d835b06aa2cdc599806f18920e9c1d48b1f024e1f0463e827516422cbc0b8821684672cac0f080ab0432141c1195003815635ec59983551676141c0c8c19106e140060888b1e9ff3393c59446bf814a016a336c3070cb732e457044119b1a2c9c055865b0cda1afc69d830706e2064423b8d0a85fb09a45964191860e35f46bd82fd03222ccc2088353166d3fae094806089d7098c5964239852a16241018f67047212e427f850509d62cea791c06d1e453f8e7278b209f9705b4764c34d166d00060e586db1a4200047644fc583b6077c1608b249b1b1aac1604d2d82722cb2355c0ab0446077c1838f8c8c5708540248618858334c45704191801a0b0459c82190a0e02ac02585ed0bd634b431f862b06621aac276847708f62c9c6c68b2503223a4c59446ab85860b1c00980ab00960cf433186ab1d12131a7d7c6f302562cb27d1cfa31646) (ReplayFast.packedGroup 6 0x40028b351a5a2b8407c800f164e08540ef834f1676013c0248baf06922cca024c11300160e9c07a8048809f003c5938005166a022c6968ae101f2077c10a81cb1a42172c31086510002436c0058057000e3f2c17f8b23074e004c58f81771d9100060078b27000a2cd404580f9042a34b457081df21b6002c027805b074e0444086824f02260002045c47b222d016e0028b3501f2003c593821521b60b1488b404f800a2cd488b80f9001e2c9c58f8005166a085486d82c507523b22002c2f301f2003c5938d2d15c2077c0024049821a2c7a007c00f166a0d24599804f00922cc2027c00f04c901260078b351d92003c59a80f900160d3c59d804900b605b40bb8b23163e049c085404984320b0c03790db1a5a2b84022800b1a7a34ec0278d3500920bfa027c21921b634b457080451782172c00584771a162c9469781130c5e2c8c02790468057048c596400f967203e46968ae1001e2cc40158477090e2cec10c8507011604040f08b25165a10446918d0d04d213bc5978b1f0b1605d459b85bf04a9040686d8d2d15c204040038d7d1e9a193a045c5071a5a2b8418390db0b9617543238673032100ae0078b3101f2089c6968ae11a162c9401581e10202174c31982330116074a091d11302ee2c7a07cc0f9165504166408d0d041d040618386be81f3369c59c40f39a0a074a024d0032001011e10c8d3c800b2cc45938005164a03cc59d86ab0829001610a804b0cb6002c6c68b3b06aa0d6c5998b3700de0b0c11180470bd61a7c69e8d150b9634ec17c9001049e00141604047801605b40bb8b23163e32e40238ae11892193c3288d150baa01740028113009103ce10a822706aa2ccc1ad8b37044601bc32d8d0715c200ac10b8c53012705b4591408b844e2cec1ad8b37031a012c32d8195033a2c945948e890246016e0bb817920c5013e08c90028093093c085404780160e9c009c1270219003e245911103a500360b68bc08017002c59b804f00162cdc006801300b62cc40248b1f012602b400b834d166a003c591816900062b841a9805f1666044c03785e6801f022c0058b37008e2cac1a68b350026003c593809300b62cc423d8cb90cda2b841a9823504763a140ee8b330a0a193c59286c30406443c276408b80162cdc1a68b3500b62cc40078b2708f600340098049163e024c0e48169164632e4082404780b62cc40078b2708f6002c59b800d0026012458f80931f8a07240b48b2319720d3457086ab1669004e0058b37001a016c5988049163e003c593800b166e02b4009816901f22c8c65c843906b62b841a98b3b166611ec161834d166a35f43268cbf03120404596401381e6012458f800f164e022c1278013165e016c598800b166e06ec5908047012617943138143031e06fc72781eb1651063e0078b2703762c840498f231ff1050e127847b1f35022e0058b37038a013e1ad8b3a8027016c5988049163e003c5938047012602b412981c51676097469e85e5176e173c30d811300260bd417b804f1ec200140a18b24809f044c0078b2700922c7c02380ad002e07042db804f0115004e0248b1f012602b45db8113008e34f430d8d3b001e2c9c02d8b310db60734009818f05f62c9402a8142838b003c593800b166e016c5988049163e011c04980ad08f603cc69e8bb71a76186c08981cd0026063c1a682fb164a2cd418381439a7e2b82079c00b166e01bc12a408b80ca2b82007c1bb1642033c00f8017003a07440e985b91085003632d834d1669002e00e800b164e42140058b27001e012458f817700b62cc41d481bb1642033c0668093015a007461c85fd0ca2022c69b806d00de00345948b3305fe0a6423b8fa703b2134413b853e81170074079400f80162c9c00e800f011603ce0e2847703a5022e597808b00b62cc40568049163e003c61c85fd0ca2002c5938177075206ec59080cd0126007469b800d05fe11dc12e81d9167609fc70885630b161d7a045c05b166202b40248b1f001e30e42fe86510bee002c59381770752011c049808b1a6e0874867408b83762c84067826b08ee0712007c00b04a22c9a005c049163e002c129800f165d002e02d8b3102862cec23d8049163e05dc1d48093015a07140058d36801f003c591805b166206ec5908049163e024c0568017049e2cb472782b316521694036808b0142419a045c177075243a42f3400f80b62cc40a18b3b08f6012458f8177075206ec590809301e601b4045800b1652003c1278e4f165d03ce11c8b2b04da196c0798b3484db016c59882391656012458f81770752024c05685e7022618e20a1c25d04722cac0a18049163e05dc02d8b310752024c0568d37049e094c27c8b2e8473012458f817700b62cc41d48093015a005c86d823915c232e459182c7167609b469285e684db0074036806f16522ccc13684cf04010b1e86d8049163e05dc02d8b310752024c162c47b1f8a0722136c1bb16420a648824239a1b6012458f817700b62cc41d4809303be072423d8b3b167208e412ec06f06aa2cca11cc049163e024c0bb8b2d00b62cc41d480ad0bce34dc089824f1a9907266e28c7505fd071602d8b3100922c7c056865b166a0d341a48b371b862cca0ddcb390376196c86d8b351ada2caa0ddc049163e01ac0b780ad0126011c68e405b80922c7c02d817706ae))) (q (q (ReplayFast.packedGroup 6 0x2a044d98a7f14ee153c71547cb881e2ad47858ac28f832a9c1288a751e162aaa3d4c10317e51c8e2a6905686430c8478346d3803a1b4a37dc53913f9072e2b281ca8def04c436f46ed813233fa352c56d0d4909a60aa82688db301a467a45e3848e178a168c2d11db511f62a3847c8da7005c42646ab8a9a335a352c54311611a661228e6a85e312e4178465b941a288c2078a1c8c7f3b8c7978f308c6300fc678462782de357a310c03d05960d0c1764619813a18c4039450d8a6a35c20bcc1790b163a7a1e2d0770d2e1a6435186e50473406c23242318a1a26142d38231130e08e44b68989078a196c4c48619047225b421882310d4a261a30cc621128a18644ba82311f6e261a310c50d130a169c1188987047225b40be87a9079e254c4c4840f13e51866401850d130a08c40c842bd857a3f3a287c231130e15d437189750a1e388c4a2450d8462261c28686208a1f143c4a98619079e1ea230cc231130e08e44b6817d0aea1bac34e901f1241143e1188987047225b42a3856f0dd21bac2e1869d0a1e430c499450f8462261c2a388030462261c2b786eb0d3a08e44b6850d086622640bd817d1c7e03843d4450d84723fcc4b64231846216ac4c242318b4a242c401823912da2624287894512420d9c2868961029231946fe89531cda0e34203823120d21b62286c239113225b42058ef319da25d428689328a1f08e44b68ff31312186411c896d0a1e10ba30cc90b100608e44b6840708163e044b0450f8c4e1a6a286c5a5131216ac4c2823912da0d9c31f897d0a06138c2a585850a1e254c20782310a1a324a287c5ab130a16944c484e30d56186428746ab931208e44b686c90da6329c34e8e7b0866404c0be86ab0f5118fe2d58985047225b41b385a51312129c2278b9505ca0b8416e8023128a37f44a98391108618fa36dc40f05051b662a788f28d83352c65246bf8cae1a6a31fc63f131208e44b684070cb7103c205895312c2200c736890a8c7f20cc4798989047225b449083670cb50f1620389890a8608c611c83c5074e10a41188985205a3294375904d128a200c1c3863e8463248411c896d04621afc31d89868d7f248411c896d06ce0d3449087a91066019c02a8b070b0e2c62118c9210462261411c83c512da0d9c31d89870d7e1bfc82683db12891afe4c28989047225b46a19013050e20cc1a6822f0cdb08ec62642318b56200c4c389890a0a01e411889748c7f438c4854231847225b439187251d9e08c21e2c3c50b56261c33687a9078a141431f89528d570a947048243121518fe11c896d13121c8c3928cf31cba1bd43758225054a404c34e890b086210bc1218db51e6618fc14e90ad09d919b61e285ab047225b40be8d47130d197e749829c846333cc375869d0dea39741128e6f086208c46da43c592a6197c4ba83c5130e261411c901112d9143611c896d094e20cc490897d045e0d9c7fe84e30a190f164c28989078a25f47fe86ff0d3a08e44b68cf912410f162ad844f0cda0c041e28c830a7e010c857890a8cdb113c253835b1fe1197e4a989850cbe2514490823912da18ec1e689868cc3073c0d3465f847225b44c28ef31241196e7ca822f1c5e1bf2327c4e30df63ff2321d015053d08e62d789850c3216bc32189330b5a261c4c282391241190e2d78985106608bc2d685a91312261c2a185711216196c47982430dd2170c288835f0dc61a247348643054a162c14f813d1132200c87c8149061e0fcc4b046438b5e2614419822f0b5a261c2d489890a8615c437686430dc619dc327465b8b5e2614419822f0b5a261c2d489890a8615c437686430dc619dc153864f857e200c44c817b1c7e0e944a284411f3e38fa319c99b042118ae2c7850d99a61432313c5c30c321442310d0d31065186611788328c132e7c5814603864a136426b85390b320ffa2e9c32b1b6d16fe27d8dbc8b7713844db8ec68b73399428442c7874a0b1a2dbca4d05c23b1c54a459f889e41aa2cbc1f7034d164e02083a5199203b227cc0f3050113ae5e68b9b02322bda267c1a920a5122e22285251d42135220acd67036510466c784d887870ef463e42f78b26334c75842d9890e075a163c041201e0bba162c01d00423a546fb82ee858300f46cd427789c24392136c1610072057a135c03f0076058a134c0c1029d099e56d83db0f950996224825d9d82119212aca0314422952128c1a515b508e61b18e6684670d8470b8b74844707d4107421d86ca142210bc2d9065d07ae6168c0703ba2c720efc4f3186107362d4854312cd072e22c8301093107261b18ce0838f102455141c594f2103c55441c1955a337c56041bf84860f0a0ddc3111c8e0fca0c8c5a700f1063e1bf88ca828713847534123865a134a080c55907bd03e6754820b09ba3ac207ac0790b61024e0fa84d88117099c2cb82b280b70c9426c404f8a7614cc13e4049822603ac2fc4047814e011a015c03d1c1d003e86e850280170c7c6de4005832a395a000c001166200141ab802b166d001607c800f164e085486d8d2d15c201140008b3106a22ccc03781df000a2cd41ac8b3b0a0e1862002c00106962cc2000c00b000201241278005163e044408583bd024e024c59b4005800234b457080f9001e2c9c0ef8215000a2cd404590db038e05dc0b48b3716462cb480b8f088093) (ReplayFast.packedGroup 6 0xd640d184db033e077400c8265033209744fc83d9079e0d441ab8ded02820914124853b06b2068c26d819f03ba0064132819904ba278c4da82f319e61b8433f895b06fe104c1d5425d860a0d441ab8ded06960bcc12e82e1207e099c6f6895913c227944e6840b217a275a133c54706d215bc12a86e10dd6329c33f869d04ce27c42078d430762094c6134267933e26f44d5840f20ed09761a883571bda0bcc12e854706d215bc3708993194e37644f8425d82e209744f242658a6e0ab42d1425d9c5625420eec3cf06a20d5c6f6853b06b205040d184db060a067c122819900320d2c1ed823f05e6097414181dd146e286413289a683bb0f3c1a8834b06b20c141ab814103460914124853b033e37b400c819909b609741ed81dd04ce0bb2132c55504c9099e1e7835106960d6418283570282068c122853b033e37b400c819909b6097417983d907b60a0c198830b046214ec1ac835109b60d5c1a5823f05e6099c13285550976169c4e342679542169c133430b86ce0c2432986570d461a6c21784090b6e2a72141c3db1bda25920eecded05c240fc03189650506277c1b081dd081222dc185886083bb0d8485e8c05162e309c0ee887e84bb0f6c1e783d9155e2b4c5458a29137e0dfc2aa825d15920b8481f8a5f15ae21d40318311192e0c2e6128c0303ba2c5212ec23f089218d4353846482830d441ac853b09a605020b8c5490a8626e20a0c17102820f3c1ed83d902260972133cded15160c2c17190af13cd09761ab8359047e0e64179825d05c20b8c85783370402099c1188957097609944fb44bb8af615544e4426784ce27142b986e1194e19fc25d837f075610242098ad489772a1c54f840b0f861642133c267097612f4715857b1bad12f654b840b132e1bd225dca83136a38aa133c54706fe099465286e30dc21b5c33f84491d1e104c3e7426586fe10241d586810d121b5c64e84bb097e311a12ec35106ae37b41a582f304ba099c25e83691bda18fc50d8a4f06c20c44644833504ca199c54b86e505ce328419b8f908c7f150c20582b98dea0ae46a344bd85e60da450a8a9f199e2922133c30b06fe10241338a65146e2b7c83b854d1f8d0c2e45b8aa5143229340d2909084cf10241338a6d219628fa133c37f0a9a08cc1d586850dfe3e544d7824313bd09761a883571bda0bcc12e8ad3151609441338a5f0a9a08ca12ec2f304ba2b5454384130a860dfc6f9425d929e0bcc2a3837f04ba29842098df284bb151c17982330473104c4b9423386fe41446e7417182820f3c071835106ae37b4182835907b60f6429b82f30b4e168c15682e31b7a0b9c01e8171046628a45078a251e16289a119c23315a6297c5648ad70622112464b825c846708cc11c8ac715060d8c2a38c60847308e41b18a891e162b42119ca4514b63c2c52e417182e208cc18583698a8e0dfc2048df286170c2c5258a49148e0d9c763865906110c2e1b0823915262a4418883090d7a199432942398612194c32b86a30dd208e2119c30b116e2934119817b02ca2042185c40906d241dc1b0830a86d329a41b3842f06171afc184417182e20a0e51b8a1914764294504417182e2281c50a8a351bc905c60b88a05145a42945084171889238ac23285470d52285c500866b210105061ab83590a6e05042d182ad05c620520a0c35106ae37b448c87c1079e0d441ab8ded060a0d641a583db07b21f2c0a08a75155e36f46f68aab050605c47e48aac82e32aac25281711cb90a0e7858aa682e314ec29b849b0a46322c25e8c45040207ec76a8243020905061ec83cf07b60d441a58359060a0d5c6f687c10f961f446dd82831cba0f3c1a883571bda0f641ed834b06b21f0418287cb0fa236ec141890b05e605c417190af004620cc1008e59015a03245c886f50ade0894374865706120c2c1b48141176a2f1425e89ec82830114035814082e30f3c6f68dbb01c60e6408988cb0402248472c893310260cdc01e89450c7e05c437a48139bda0f3c409492197162dfc4908b88928b2d8c5b4892116a924ce5da8bc5178e248625e836114a5232e121881399e61b843758ca70d3a41dc5218dd913550a0e6f68abb14fe1534465881305c6295c1b08283191212f46218201048626ea465cc8f06c2295c1718813a15e27ba3e8c35106ae37b41ac834b11961f4455d8abf06ce138464747d186a20d5c6f682f312161f441708813157229f47858ab290270d9c63047d19bda095473747cb95022b0c55885470f9618ec56047cb8a7614dc6dd8abd1e162ad481f84a505ce126c19b8d0c8f830f3c1a883571bda0c141ac83db07b214dc17987d10f96168c46588b11216196c49081c112661f0452c836115611f0632d89450f8201e44094945881e0d84521493392163182490c84d18c1242e2a385431501232e29d84d291630694561484d86ce0d8c52847cb86b20d4429d84d3079e0d441ac830506ae1f446f683db07b2205441982e70f9520ce857833705691f2e53d87c10f962a0453f8cb114ed20561a883571bda0bcc2d382ad05ce2052156d0af066e0ab2071c0db01c6008a40ac3db079e0f641d282ed006e00f440a81bf04be09c47a781870275205615682971e9e256c40a8255213e318448c47d19bda0f6c1e783d90a6e0b846de82e3215e0cdc3e882ad0b451f4653d87c10f96)) (q (ReplayFast.packedGroup 6 0x15b40c88a26953f383c87c4a278c0e1ffc30385490ade1b846538a9d0b4e16bc4bd89691f2a289c4834a9d8c0e15242b786e1194e25442d385af12f637644b44a959d9a1b8a460c367118129de53b8fd3131925d61b3897495273b1c4a04a1b95e61f9a508c5331421193e29b8a1a8977151c25d454b8a96193a001c0a10005267e22d899e8da7007c369481180d62042138c295033d068e13881a281fb011468740b7816e03f2162c01905892a1e2d48a868897112c2324a8b900a29f44044a87926a239453e89388a4f38ac2938ea2875f03dc1d78ce6950b3bec70c817b00fa10c420389ae950315244a08cc519a23a5c4ae4a7f817a241a53ec4e120b929ee11890b3130529e63bc8ddb0ee929de7d0823094eb08240444233881208ca342d02b0d09057601f815c94db1adc20148f18a9223c20e2c1c508162a1235fc24b0d7d29961c689d11fbd283624e835107fe14d45064a61828a057c06884411dcd290e521820a8fd702f43f54a5f8a86163a52ec4711489296e01d803f02c92966227908894af008c6f7899494ab108c7624a4d85be2932529c6af07fd29461218e4a949f090c0c74a4d889e0b9c4fa4a4988a2442a522c3a10a7d290e7d5820c946b14ec51a4a3f85ce37ba51ac533146928de16e8df690bf37f442f4a35850222dc0e94a2d99ba442a513c407081639b44ae465f8486197c79943c9870a0f22342c685154d289601e816494470e1c29f4a219c3e1be250ec137024e0a0250dc53d04e60f224f0c24313c1133e10584cf04190b061608346942f285c05e4a198ada0f9a50bc07d02c928561e08f26942314e424883c8941f0c3c6f646438c860a12506c539093527864f0829e9353090c14f8c7d05092696081802290e3178c43844c9871e132245dc40b1f0222ea136c26d1f01268e06080e8914301f4176450f9342228447d892319e61b846538fd309ba0a9c2a48f291c62143c4444115822a3462287c91f1862143a4d0c9df124d22864d289df11f626a42a188a1134241bc7a849a189ba138c27089a11862268a503c65b0816104c5074a05810605822e3c0f70b8d27ee64089fa938b13844e24a0389fa3b941a88dbc9397272c6de49df8b4e277a500c3850991277e4ef87f293fb157c27d85a293f33d040c349e782a6058a4efc5a51112248c4ef88fb13ce16a407083cf13f2020c70d8163027a249448d89171ba624624fcc9250b5215d437485c313f125160a4894493f3246c68989f7857a14424f3c889124623ec48e85a9124a1e6448d817d0aea1b8c37586a30d3a3cd448980831d8e08c411189b30352279a4f9cc8d05d927c619285be93df08ec10549ed98fa429a4f3c92520a6247a4efc9150b4a277a4f2c14920e5278e22e90d093c331f413f49df8fe624944e988fb18e23d2448c49dd9b1e379a360c4090d81274e2d483de939b166c6f349cb86a2128a295c52b08c9272622b8ae6938f020c10749c58b862f9428545a18a76090c2d084d4937729cc7008325053226ea4dfc1f51f72024a136c38704d910ee6158cae84db0524657832d087609b485b49bd8a7a32ba4ddc35b09ad26e625a8474936f1abc62f8022936b363c29f49b389f630c24d7cf871bf207c435749ab853205424d3c1f5069e135a4cfc1cf19b1265e05f810c83fb07f40864259838609624c9c54509be3d424c3c083042102360468058930b05b40c0497d874a345a4bac4df0a1125b678785391c01258602090c092a707d470382a10a76090c3148de6929f14fc14d8d32928b10947ad49338a7614dc29e8ee1093d248649089cb06ca274a490c36106ce2772485ce931efd232e1a88e028d274364349850a916f11540ca8474907f0ccc66d469ba1721a6c4ad483397d22dac6e08b8c902b2eb45f58b6d1b822e3a409cf1b05dd2046034806f168505c62a381708fa3265410946cd8a7e1abe1ca8393004511ee5f68be708f62f3a265c4cb1026115c35785a71009132e3f887e721ce132c3f387f103ea14ec85144cb8fe21f9c0fa8243053a0a9440484cb1bce1f4426e881089971fc43f381f508ae1abc40284cb09ea135a267c03b036d132e22b86af100a132c2d58801100e1abc40287e70fe207d426b8c351bce1ffc29d829d0d9a1fbc83284cf03ea0c7c1958ef7002e1852366c24f1e851abe40087e70fe207d4409853b08a2381c3ff86af100e1b3426e84d720a606a418f832b20523bda366c8070fce1fc42a28f5120a6089c7c246af8fe21f9c0fa8801102614ec14e82a5088a1f5c11788150a161b3436486af194e3a7473d87ef20ca202240ac4e30b4a2022409c7f121ce1f9a408ccab100d1f4604981f520d215741218dcd1946381a3e7c5630a7d1f2e09980eb874a03aa0d5cc3d0356015a3e1c5a907c91f0622f81f309a91b5e0fa820c8d7f052c1ca80d08d3725cc209894e8d0b41c456546818816102450d466799fa375485f465982da05dc5cb463f98f2315460e4635a15e3fba2dbc337107d015e01480a10236015a2aac06d00d22d4225fc1f5186902160428346897b0c946de43b183e6117c0d343ab896a378a1b4c54b08161642185c3650a210ab608480d08507010c23986e684cf33246d4426581323a6212ecb77022e2e5a0eec53b09f1068e0648110833f14dc29e90f082830f641e7835106ae050412282490a76) (ReplayFast.packedGroup 6 0x1f2664b87c893932b74566840f1531251624384d49267355455a432386461362490c35309ad24561938db691632c2c5f08119174507160e28ab708122a6a128c1c5159d06960d282511162102455247f5990e1fd458e43218a060c8463c48f9860224ca078c0f1003e0cba479c3a517491e2e3c5887e91d32fa41838be684bb2dc412e4253961e2bb45748ae515e2094c6e0449f93fe127a264c31b0992008a439c4571ed90c0e181835c90a3007c177484f909e0d841b38850909f21cc1b1884e8f9328ec50483651451045e08b8aec8f7313cc6dd89fb0b191ed627989c88f631ed43d883650f65094e576825315f11ede3dc87c906c61eda457cc8105b230d2315c4e10c551e264578af686431e2419047b986c20d9c3dc44db86a20d6426d48e19466284c2098a1e915f30541838c18801f003c26a487d86a21214701486f9b1e135242fc04105dd2156437885510be21f23fcc34f09391a061018cc28cb7281c32d868114550006014802700011e267b58788873f0d9c1cf47f5860e32423f7c2e106e9071e5858c73060e31aa0e0c1c703811e2e429831110d11e265188a3c8c0f0d8453441c195122b6420981c0838f337c0e381c0873f431c288437d839e3982190ca2f14710bce7ff8af0857b37bc19b8eca857341542b8425584860c8419b417f8a8e41b2032c17f11e6019412a82b880cb019415c817f0b5205c42b886e30cee23a466588e680cb01941ec82b9857a0ae40bf80650c6e1fbc47088e70fea3d2447542bd85720b840bf82f2857305fc47687ef02fe15d4375869d0dc619dc50d82b9057a15b41be88e111ce2a146a988ea86fb034c47088e71c7633a4474878b11d50ae615e817f0fde05fc032856d079e064415c42bd82fe1fbc0bf82bd11de3edc47342bd82fe01941e782bd05730ae447488ed11ca23d4470894506ca379447542bd80ca0f3c0bf85a7057305c447488ed11f2103c15c417f82fe08c212ac3d300c905fe12a8a1b02fe181c2a485710dc2329c1cf854914ed05fe0bf80650f120f3c303837d0fea0f4c2a4890d120a0af41b388fa86fb15242b886e30dc2329c33b87f9030616a471f80d306fa22bc8598ce912cd22be67489628ff315242b886e30cee1fe44578549122a3d2415e8367123124567a489628ff324544a346078ff2181c2b681910fe1181e2b680650f121fe40c88606914b00c457b4607914a181c66287fa914b0f3c3fb47f980ca1e240bf8aab0a9238ac48383cf0fea25047a4895c8feb0e3465788a521dd181e1c685a71012181c72e840705e20ffa303c4dd09ce20042b2903f089e129424d8cbb03a10e7e40290b315510df64a390b3129505fe0bf825580ca0f4c3c4417f84aa3284375869d0dc619dc332878900ca044c3fe87f50fe60d845ba817f079e1fdc1cf833f073600b4039837d1b2909563fc8a190c0e328437186770f1215242b689210f16354c4ad8255057a258a3fcc7f90c0d286630380650f120f3c2a4856d03222862303c0650f120f3c53e8a7b0c0e24c253dc5491be2241c53d896894fb0f3c65086e30d462a4a53dc91d06c22a02513ce2d02c91e2e63880f48f131e243c585af0a9215c437186770b52289c53e895992b2332c4a54a2792aa332c4a34915927e245415e4a19927e24a451389468f1718dc3c4c06507b21e243c58a1894ef1ff440282bd06ce1fca50cc2e10a92286440287fd0fea289e1b282bc9433152416f8a1b12420b9c42081ad03e227ba4fbc4b517292486486890512420af23c5c9f70a9215c43708ca70f1527de3c487f98ada06423c7c1e90ccd1e26303878912a23c644a047898f122a74303896912ee15242878367057b0af46c4478b8ffa1fe46ec85a710111e261ec80648c6f15b41ef43af870e3fec7ad406584620ebc03287ee875f0ebc03286370b52208c47a88f90d6308bc8664637904623b447a90d306ce238a1d7c56d03220194179c8ef037b2a542ba406580ca06f43c04065944e2a840de8a8b0ada0a4450c818b0fae0b9c03282579f522bbc02a87f283cb113c7b641bd837a079453e825721a60bcc2d487ae85e71e8c1b3879884af29f42a4856f0dd2170c3c785a90f1627dc1b3878883cb06f451387aa837b095c53e8aaf150e2a842a4856f0dd2170c35885a9107208bc86c850b09ba15242b78839045e1b8465386e90c4a29ec2278ab10aca249c02a81e5037a128c1798d7e84af2abc5438aa1144e16a42a4856f0dc219fc31b8ca70dc619dc53b8947131a113c7ca905d080e137412b89551aa6258c20c890c84af0a9c07b86ab075e243412b896305e606f4822499b8106266c4c34ab18ada0f8a48ac93f06ce2452557ca8714312a8e11d8986950f289c5508aaf15462ac48698a7d0b52249c1b182e1150d2ac65518aaf0ada0a445508a2705ce248c0328055079625540878c0e95472a8c557caa10a9215bc375869d155e2ac486982e11a26246c1b1892e956320b40be82e11e6a20a2557caa1144e15242b786eb0d3a25bc0be82e1216210ca21bc4371f012ab684c82e705be3eb2555c6070ffd2aa62d48808951716a45454aa3944e20d453e85a910712a86513856d05222a8c28784b7154201540338b0a9547152471587a495431524715882e944f2a8451385af0ada0f9c2a4856f0dd61a7417087810fea1fcc5fe87fc9543))))) (q (q (q (ReplayFast.packedGroup 6 0x9140ce83b08c3313f4754407f9b46008a03dc0d920c1009603284cb00f601fc04180250dae14642d38415946a14ec6f34025899601fc041807b0a0a15b423185a7055e217c28d8521130e3acc6988c81051610548868b5b18ce307462880250442186242fc4cb00ca01fc18f90f8882b020c20a898680ff01ec1b9807e8b330b8c16d8a8a80ff132c032807b0b4e221c1598599151601fc75d459989ea368a177c2ef10be38a203dc4cb158e1664231807b0882020c16381648c070d6c2694599899615b4231807b157a2a8c7bb8ab707ce0f941c285b105c615846784123864a0b8c6f685b11466180c2cc814703e6048a55ec56d08c601ec14684b7047a2af203dc4cb066215b4231811305162b1c0418ac9073203841e781631ca212dc5d18b5b170e39d40578d9300f52b262ba86e309962b1c041806508c6388c47f8d7904452b1e231823d0ada0a2c25b8abd98a22064117889a95772af429c8aba95272c2c5498b5a958705245194ac193a226da55fc42516dd2af61928cae95773c3c1ad8e36956f00847ea4ab59aba32540154a8b95162c42557c1f509fe0c7c26b4a958fce13742718c31100111f6223847c951707dc7394a61880e25b252ac30f20b1294e26e8c3093770c9404989bf0a7226ea528c3871e1e380426e9106946b07d485144cb89960192513cba10dc52826504837d0ffd282626589f7837a200a4dcc4131e5926c622b884284ef09dc80e903a8cc33edc4a5445b88b6198225dc3a709750c8e22e832291c3113c51a4179844a05e22d0c56114a90a5614a85a08db7153436d48998a9226c23e1cf030c6919762718ea68c6b41dc1b08ec70816103c19a865d061116f610c85bc8b2f0cac35b437d83ba113c31a837d05ce0b7c1d0884287372a2c526437d873607741be903f0c6a165c74a88a9007a29844f7459783ba40fc11d81dd06fa084471684fd1c050e6e0ee837d0c6a159c81f82431b5e00f454e437d8b2e18d40ee839b0ada0a4c2b3844f149a09141be46a5870e210a2cbc39b0b2e0f6450d4597873618d40ee844f149a09140e78597110d166e2d48a1a8737077431a85750dc619dc1cd83771ca6090c44345939c1e294a0eec59314a218d42b686a5113226e41ba88e114120b9c16f83370ac627dc25a8a8508ea37bc2cd81dd0f85166e2b183cf10ca16742cd8aae944b41940f886bc9413294447089b911321a9431a856d1d2a289450488a8944b158c1218daf00fa2a724fbc2df05ce0cdc3698def144526e62d386a491c322642c98a1a91332a54352c56d0b2603d452845938b5215b45288ab50b5e164c44c89f7079626e4488890d0d4a15c43708ca70dd2170c118909b219a1384113820b03d2199c4708ea713b526e62b685af0b26294417386d31bde26e24fbc2e705be27dc35e48999132221a2c9c5930ada0f8c52885af0ada060c51284b50c01289606f8a248b272adc2d78a510ada164c66483d31a2e28244f345939b660f4c2208593144d2ade44c86350ad215b42d78a510c6a090c1678daf173201f4108816514fa18e244cc63504862ad444f85750dc2329c37186b51132392c44b4ab58b52378c528856d00f212d21cdc39b11192a2675385c109ba30a2528c7f114a22ad455b863510062a24400478f8f1e419255bca51152b15b454a8de2956b169c52841dd82120a4c0ee490b8ac60aac485906495671bd44044a89a0ca07a4333880494a318d454485750dc61b8435a8ca7100620243f88a511001124e090813309252ac626985a386a6168a0eec53903b90af617382df05792abe5e5905b06b92aae00b80e513cd29ee87b8da894c33a5417582cd20720802330c2450cc1282625a803d0c01208e880810d04f518d60328635153615b40c88ab08c6b18d42b685af155e208a31ac63500c91af68578c9f00460e945304635953618d455585490ada15c40c886bc905307dc42046bd906a20a435e882c8c6b18d4555806521da209231ac0650b522a6c31a888705ce0b7c58d845114f518d631a85490ade1b8c33b88911aa6223231aca9b110e052450485a912c218d2558cde3115e16c42af84b495570194555856d155f0a2c6f188af1a0e08ec0f64aab8ada064454d46bd8dd2170c37186650d792aa61b18d1312352a86493836312712a7611d82109537019454cc7e708a2439c3f84a958b4e12d20dac3251e1e016c0f980230d5e101470080cd03692a4e6ad8264951713f43e04a898fce1fc4543cef7007a088a540c5651f5929ee1248a7a8d7b1af410e830f15012a1674989ee950313747014a7da1fa059253dcde3115e165a53bce9320f929d60a990a694df07cc86f47c59bde1b323ddc7c506221eea4e5c35106b2135a2afc4510abe13ec4e549fd9d06393c4fe4a2f8ac2316c2118a2e94d300ec53a4a658622130251ecc811d5128e63bf8be094670c9453984030a7216647874a3188ba0bb2517c35114c928ae6ae82cf08c11656299859509a51ede27f84d28f631edc3d84a29859e3d12208c023065a1042091cd8f0246008a50fc3ef19360dec537481782fa205a50cc35106ae37b233dcd8f144507260e4867a84bb0d441ac84d2822f097408b8ae88de7231c3798f5a94271abc2004a0982920e4c1968404871f0e3c82f42519a62071a0e2c1c504a1281e5878c7f060e31ea4fdc3671bf9) (q (ReplayFast.packedGroup 6 0x17543768b48800f0cc405b8c15074a13ac62482f9182e001c71680591b4a2d2203bc0bf173603045d884eb01de0e9c31385f50bb20e94664833110a202dc60a80ed07ce32dc0988bcd15ee02840018c19068a01dc5a440ed8ab603b2077c3a510a20f7c2bc80eda1ee11b460e40b780820e9437380ef176202dc6d480ad018602fc5cd80ed089e0c6c08090f681db05bc16484eb06a20c141ab8c17074e306c31383ed1a4d031606280c3059211b465e80ed21ed02de1d280410dce0b241758183016e231406c86df003a0e9402086e705920bac0c184eb077e11b42288f75017a07fc1a883591d5e1e321dfc0410dce0b2487b8475091203b61df8304816f0e9402086e70592008c6f780ed074a010437382c905d6060c0778bb109d60d5c37b8121025e306c57b8b9b179a028405b8b15050606644ff8bcb07be156452c4b158ba213ac5f790d7046a3032077c3a500820b2417580c101de056478e4b0f89d610a43de8c1a8a37146c60e4b078b560f9a581c44117992bf665e8c1c941b16ac49144eb89d62f340898a0c95f32bdc01383a706be0b2c1648c17182a1e247554af395ee0114606806906b20a0c60f81ed1a012bc60098b9a89d713ac57b811300cd13ae026817b09d52bb606483c10025068e0b581691826068c5cd4ae787722b9c60a4ae986a6305a573c3a7077a000c5cd4ae588e607b2570c129173513ae275811302362de456dc0bf12f929ce14c8c08946f22dc0e84a33814a0dac3378d3b0b9e43ca4fcc0831d720d7c2dd431f894e0c7a221c3251e1e14e422149e78292254a4e8c147072a29ca4dbcabb01791c360d681af0f891bee108820b00fa28ca2cad03d08a2016c0fb82e5136d0c7e2ae844f05ca2b3429f86cd116e1bea0dac31f1b0e380a0c1c1831c7e281406081b5146e261a221d0f9069a0ffa0dac2dd0299060e4fc82dd0106058c0c184431392114417290ed0e1a16c40da89e71cb2033c29f831f0b29110e0c1808308863aea386c08302c6060c4e4845113a2033c3864a37939208ea4fcca0d05ba036451b89f914fb12ac0c849f9941a0b7406c89d08307060c4fc847309562a8a4fcc2dd172a28dc5068183010603640b18145019e033445484711f65060e16e89f9141a060c0c88083172a28dc17080d902c6051406680cf115211c41ef903114f927e60c889f8941b11040c449f988e62a8a4e8c14d154527262d5819092430d6c49048f99eee146402189dc8823052c20848e98a9a138484148cb8142182a43bc47305d1216e2078efe90671e9c0be896a902b01b46d0480f87d210a23fac2dd06f91e3e47c84c88cb30c3c26e8e03046115562d482ab20ca0b942aa81f703e202f22aac2dd162111ee3c7806488ab159c52682431b5d0e762b3844f05ba0b841729089073a204a1fec8cb200d0a3612f828c875f06bc782425383ea1852000c349059600041978de306aa21dc77c852280030d2482782cb075e0d4c1fe84550002113c02188431a1a0d54506400188aa0d4c165800113a208d40a6c1af035a008a000c455059600040d78f050fe1000622a83af000223140a6400180020d4c35b84511d7906e60578f3a800311541d783fd06a60b2c02180011bf23c143f3411791d22bc2000c455000206b411a40018596115473c83af0a3230d41a885ab0086342c53483fd0b5e169c1a983490a0a008c0dc89f9015a36fc06384711a6211ec0328117049e094c41988150002029432c855500b2172c2ea85f30ce603ec68d8b968aab02943fa8a07060e08942aa8bb7175111ee6988d0b101e0a2c127885b13aa17144e4847b0fea20cc503858b085a2b6a407c1c7101d1156165847506fa378c22a85ab15c20b9c0c88efd172622a445a4ae19bc616ac1d785a706a6332403c86b702990ebe63283af1d792ab67748b7b169a00b46c98bd48ad716ac2b5405d8142017210ac04b00de34f20edc21503b63caa522c043007a22a2267c4a30a3a3e9c26747b58f6a24ce2ba86e30d46212676382308f6b1ed422b88490ace090c52247b5909236ec1658dbb126626c43da832b07611ed62b387b49267159c279838712661ed254bc2e3136124ce22b87c1076227d2424c58d190215b42318025051636ec64a8d5d156a3174707803710922aac0fa823515f921261958dba8d0b21243428a969187381c29d809291830e1455640118be6191c1d480111e79212634289328cab19544244851802e2142441c88306c20d8c46c48839182230a3c9c79311a9077617081dc90e314d4438487b90f621fc226888295bf07c48554add83e2116a109c2dd05ca11b41094a37972a008c0d78a36906720cc5d5419d835a0672546c2e7193d29562b48a8c9373158c2368a5491072184441885310d226e443f42ad848e0ab256cc451001d2b5e170837c95ab11447874ad3881e2b462178e351ff92b3e23a80430fa1251622b8cb512892b3616e82e5066d295617383a110770b7c41d49ed82920a8c52a8d8a932f265c4f64a8d848e2a32565ced9065d21c629c853d10e128ee17188408e47288439147c9861e4252303c7c915ae181c51d4ac984860aac6f046039c020c9430145998b3202f23dacdbb06a21ed2563cfed04612af686e886e946707cc56042ad87220ab24d2c567066e219413f81cf1349217e0f88f36876301f4555419d88b6) (ReplayFast.packedGroup 6 0x2bc023800d183210b40548087182e05b403784eb0b7a307c116836f0cde17dc79e83591829004602e8046801b011c0038b79001a2e6c0088ba7197e174403b8d0715ee015c1148c0d0a4208ea03bc047001a2e6c008800716f202bc0438c1702da01bc27585e701420472008c3a901a900360438c17008e05b4037800716f213ac6838af7008a00a40508011176230741a5800d182a0fa41618d1100ee03f44658215081234ec17f84770b0203b203bc34f183e089410f8a73182500360068d0715ee30740088bb1014201140438c17008e05b40bd806f09d60d2c60a809f05ea01dc46585e50bd610ac207864b0d860c4c19883750a0a14542778c1e813f341c60e8011176205ec03b8087182e0b0c6838af7183a0284022804702da01bc27588cb042a17942f6842b1a76192c34882ff06260c6420b833109ce027c1ba4077818e001c1a78c1f0432089410f8c0d1826302428f8e7d046e0592008caf70142001c5bc8029008a021c60b804702da01bc1f681ab187a18142ee8097045230346b6807700e62d22006c011001a3fac57b400d810e305c023816d000e2de427580450052028402c85cb0ba2191c322800d0c2206041a7834b183e30541618c491a52102427483188023011c0038b7909d62e6c0598af70052028402c85cb00220352059c03700c202fc5a48eb7068a031448b83cf1b060f54174819106e9011e60d8357008e02cc05ac02d0f1200c45a440b3869a306a023cc1b069a13ac0038b791836341c57b8029014201642ea86730b96173c1ab8c15183200b45a4803d01662e6c0b480468167306c0168b49007a306406b891706ae30540438c17058613ac0038b791a0e2bdc01480a100b2172c32382fb0aa2175433985cf009601bc0238167034605ac5d88c13018e39441ad8279183e0b3c23c8023031a16cc05980b50a620e02023c087182e0b0c32382fb009601bc34f8047181a0d6c60f881509ca302405d836c81af0d5c60a8087182e001c5bc83a7077a312406b8b9a81d316ac1ef40d799822e9a02ec05d00cd02ee1988e7e8163001c5bc80ad015e2bc2043c08716920d240164013818e004a043c0e906863a4401e808705960bac3108399000e2de40188af7005202ec1a88c1509d60c1c05280590b9a17bc06b80ad015e02c40118b9b17622e540888c7d0b0226e41ec80f4813f145460f40759c1e134a016c4eb01de2bdc03a802d221a2fda016c0ef15ee027c0038b79005a02c45d880af173613ac36a80430f1204bc1648283060a31f472883a10f5103be698809f9a0e040403ac15b047500b60ad8c19013e001c5bc802d09d601d457b816f182e0ccc73180ef0bb61e242f88c1d01ae0e64141823b020105be03a8af709d60d443c486d480eb306404f800716f213ac01b8cb900c22f340948b9b00ea305c165816f02d200b4306811506623ce20b7cc19085a0d4c60d4075813e00b41998d9500e9056e68384eb15ee1b5460c8af70a0a027c3c4835106ae307460b8c1b1cc60ccc2ed85e10bee19cc1b7842b02aa2f2c24484810952050616483df07ca0e840a0853e82ab001c5bc84eb074e0f047788b9a82032bdc27581ed17ed02ee1a1803d17260b2c2758e431c5a2ad41e783cd03220d2405d40e98692306206ac34b182902fe5cd80bf018b2e6c1a5834d180102fe0038b79015e00b42758ba70bea17bc06a40b9973602bc79e405d87522b82013c33106660bac01e8b48800f009c0038c1d00820e946d480c50dcd001e00386f715ee10ac2758c1500ba30643c480a5074a02e41988a3306d611dc33785cf183a35dc5f784730b5a12ca05cc0a5004e001c21584eb17262e645a482cb0dda305c2ea833321f5017660a8007004e1bdc21f8435179a306c1d2805d02420f745cd83a90172099a02ec027074a01040038435183613ac47989a301d20d045d88dbf182e0fb43c14027800e10f40138b4902b62f340ac8bb102ce01ac003842b09d6306405481810c1e184c2e78673017e3054025860b0dee2bdc3c4805d1aee04041b8822b17de29a460640bf817e04766838af682030cc41b540bf8592009c5a4815b179a05645d88167000e10ac2758c19015206043088c1d074a2e641418a051629009e003842b00e21bdc57b8027179a040460c80bf0f120b241d28f1d173102fe04c84eb0dda02fc2e88c1b0c222612080c43d000d009e37b8af7004e010400384eb02aa2ec40808b9b023a10fc60c8af9025e03bc1988e42825f0f043c44101887e03fc60c8af7013213ac2eb85cb1cc61bb460b83510f1103fe2ff8e5e81df1bb404c8da4817f02a427586ed0b9a17647318ae8808f011c05bc35b183d01de6a88f74800f0e9400383df0b023072003c077016e30541d283a70dee2bdc00382e9017e04bc1ea8121179a2e6c0018c1906ea169c03c8da8817f0e9403b8d1681771ec460c4007874e01dc05b8c15074a2bdc0038c1901de35d45cd80b9196e2f3205ccaf709d60d145a48341182e307416180991e960cc405f82ff08ee03b413281690b9635ac2f986450d8e03fc18a80b90176154c22684e90d5903be1ea8d1681db12d4259851f15c902fe57b8099004e0cc45f84007874e02dc60a84eb060e001c5e68ae70006306c5cd842d02421eca003c4eb016e30541d380a5060e01dc02083a5025e001c074865102b6))) (q (q (ReplayFast.packedGroup 6 0x329c0468ad509ba26344868f13080e165204fc08d121a201404cc1830819023604489471f6e25da044c8051136022404c897706fa02342b681ad035e2a3404f890d048621042d884530f9d027e04c897700ca43b44864099811224d4046896f013225541e787ab0aea1bac34e8bfd12450266046896f194a1bac34e80990f5605f4360843112c6101c1c380ae81330384046896f194a1bac34e86e90cae1b8c33286a30a8e022449a8ecf013225fc491863520ee2dd44c68407121a226c0bd8ac913fa057a04cce2b046102360468963013e02942d4898d01660a9404c80b11eb6101c72e8ac7121a09b44024099870e026472940b18b52263467986e1194e1b8c35a8089013e0df4046896312fe02c426e8e5d080e24347c08804816302c47018ded1a0608c2058c043061e0fec7c980b1046102ce2d4898d011a258c044809f06fa010c65586f509ba101c6f680b3158e02c619680b1186902ce0468963070e027c052869914990296052808d12c6022404f837d008623d4032905d054e114426e86f509aa216420380b1832e008c81e890c813f02344b18387013e23d42658ca10dc2329c2d4898d1f2a101c057cdf91219027e4bb85750dc61a8c04f40a58b52263204fc08d12c61194222844712fe159c511809984862432046c5a9131a33cc1ec87ab011a0f2c4aa408980ee263481283cb100a022404f896319e61b8433f8ca705c2026204fc9d114a20b8c6c7409992aa248c2b6908d19ee243426e897f18620042044c07701122632046c6e10cfe1aac4868a4f11e902262a1823105c238ac4bb4077900a01dc7da894701123f9c4b14089900a02240328ac31219022640289e51219021e6b08c3480ef16944c582e3121a226c0c1897705b62894012405d807203040ac80e680b316ac3d640578f5a32ac82e82a50f2a2fd43cb404b8b4e1eba023c22f0f0d01162a282b908fd00b603e820c8053137c1178692804f289c2ba40138aea1b8c711888c8023226c008822f1031004611e8011111e009c0098892804f0f4c25b829318a1004e44e889b1cce0d9c4444011913a226c2a38d89047a12dc4448c5106c60d9c149828b1126093c1ec8133025604dc09c8b81173a2f5c58086d1060e2d5c62b803d0dcd00364218ee0800f004400983a706b22f2c0068bcd0162001c5768127021e21c457e400780220d5c60d8d0715ee0d2c60c80a5183e11dc0038b79005201140438c1700de13ac5cd8177005a009c6068507043205e45dd80fd176e304c2c4910d03da093c15a8dc908e6010c6d5402d82ee341c57b80a5183e01140438c1700de001c5bc84eb18123abc40a821f0b9e3b742f286c50d86192c27884ed08260d8c18b402780220d5c60d8b9b02ee341c57b80a5183e01140438c1700de001c5bc84eb004e172c2e785f30bfe440c0dc8c13049e393c76f8bb0804f00441ab8c1b173605dc6838af7014a11dc0038b79005201140438c1700de13ac3628027182608940bc850506c608dc36e8b48804f08ec2d382b120960aca009c00716f2341c57b80450022021c60b84eb06b2307c0098c19014a009c1ab83c118362e6c0aa80af02ee17d42fb8e5b102a176410c8c09181a08d4102883f1691009e01380131832004460e8d07001a2f345e5848909020d5c60d81410b4a12a4253802d07c21b9c093803d17362d240bb823b15e500b604383db1bda2c3a013c00d1605004e1a58011802600345e690ff0021004e05a800d179a00b45a48c190022004c05280268027021c60b8013182a312432885d5001a2f340168b490022001c5bc84eb0d8a009e6a08af680270e9c0068bcd0022021c60b800716f213ac0138af70052049c05880131762011c21c843f183630643c4817307da02946274047801a06245e64027874e00345e68d81002300345e68cb90021005614c820080232e6c60a8087182e001c5bc84eb15ee00a40238011004e3122008c047000e2de457b802900222e6c0578087182e3054161804b00de13ac3c4834f183e0d3460d81771e7a00542fa85fd031a192c328831505fe12e475784e90bce028c04c8c0d169208140fd404795ee00445cd8c150752306c023834d0f11011e0038b790052021c60b8c15058613ac1a68c19014a01642e585d50c8e19143398d29062a0db426f80b6804f19343288cbf0baa023445540119736004460c8331001a2f3421f851b06e900461988087182e00345e68333169200f47ab8bb10022029465c8af680230d7c0038b79001a2f342758cb915ee1e24014805901fe172a006c00716f213ac023816d001a3064054842d0302183c2fb8027182a004405c4027808e003460c842d015200b45a4805706622e4c01e8089080e05ec0438c17000e2de4164802705da0e646f6815f00ba2e6c08a80291149017668880c7215e1af40a68ade80af00340168b4900ae01144524057808e003460c842d0152021c60b816d00de13ac305800d008e306421680a902da13ac02b8b9b00ee00441ac8c1f0432303404f850500b90046006802d169230540088f630f1100460438c170586173c69d800d183202a40038b7909d60be400886c515ed01de0068047183210b4054816d09d63cfa02bc057181a187c03b409f801a00b45a4821f046e302203bc00d008e306421680a902da13ac02ec36f1e3e19c202bc00716f2) (ReplayFast.packedGroup 6 0x33945044099957602620b9c2d9146d05be2a38f7a82db091c2f4416986a6165a061c0c31ee1059e03b898a801713f4005415f8a6a2ac20adc451146105561308a768283171c2978682823b113c5ca80bf15021324121878e822b170c33486a708ca111454440ef81de25a40a08231024225bc08e811481df03bc4b5812112de0504118882d045e05544b990cd12e2129c08e892f15520dd411d8c5882ab1694090896f023a24bc4b88575105a1ba411785c3155214420a0c89301de25ac22b90e7120904be8598fd30257294c118411d825e050409781550aea1b8c33b811d127e1ff44828d5313ca256a08ec155025e04ac4b480ef12d6224c3fe85750dc61a8c42489f109f604744d98a970f820ec464f4155825625a40aa802512e105562d2812f92e604844b78893025e08c43fe818313f225a2097c12f09ba04844b788930ffa060c5518969105a06a41178f64825f03bc4b5889318622412093c4a50f71048644980ef12d604840ef8904824308c42d58971024224fc2938126824316ac090812792d2169c03c87fc824316ac4b880ef12d61ed43fe40ef88ee04844b980ef12e240143708ca7024e23b47e984dd120a224c20a8064824f11dc077812112e2401437186b512e6049c118812f195613744828893048607d425f8de71c0e25a429c853320a606a410787fd028a01f44da4127889a139c2618cab03d2390448240ef824225cc23b85ab12de049c7948fbb11da241409782430462392c35a86cb056e03ba093c6fd0b8616ac4b7812112e6224c0aa896912361974093892e82ab1be43518f02825f224c1528bf51209048609085a712dd0486482891b112604844b48155125e056c11885a5025d056e557889282ab111c1b18f0318c61aa435184dd09be19ac36582310a2207d411384d70dae0c3c0388338824304840a0c5a512e104be23d89708257224c093c1830ff904862a28893105a08bc4c98f510462137425f411d89f6368a08ac92f022a13844b985a508923c544b841158892318c48d41019e1a278a07fc1f708b503f657f8587160103d62718e6881df438428540ed852615da02bc96500ae255a02cc4ff13b9015e07a89368097122c65940478096011c2d280568097012c3d585a700ad012e02b80ef0095015e02b87ad023a011c02bc057079a03b202bc05700b21eac3cc836701fd015e3d7879f00b21eac02b87a50b5a03f43d18ad30f4d015e3c380ed00b21eac3d781010462015c3d3854b07ae3212080c0590f561ebc3cf854d01da138422485290982101c50787be80af015c02c87ab0f5e1e7c2a685ad0f46321466a84dd097a36f43e487a080af1e6407687af0b5a015a076c7990f0e03b43d781150f4601643d58797045e1e04080839e81db16b407687ad023b016407787aa81db011c3ce80ed0f4a1e6407f80590f561ebc6198ef309ba1384203840b046225b43d040478f5a011c3d280ed81da1e0202cc0590f4a1e042d58078822b04543ce879f209a1bac2d58cf30f5904563cf854d0b1232143d187ab022a1e943cc83670c762b443d680fd0f4d04563d58589190a1e743d18ef30f310406203840b1cda1e8202bc7a30f36011c3d6858906c201643d583cd190a015c15b839e80b3011c02c40fd8b5a03f43cf87a302021e6c3cc8361022a16943d7411590b6137427083fd046104063cc879f05c21e742d687a30b5616943d589fb0f5d03fe2d687a280af1b6c3cf404b8b4a1eb2023c56d01fe1e4402387ab009615b402b404782021ebc023879115921e5a023c56d00ca0094023879a820315b40804047808e1ebc080c79100af015c3cb40478f5a04043d385a90a8a1e8c1b280471b1104063d681010f421e5c3c08791029241cc4f38064820316a43d183650f5a0404499879718621e42080c4dd09f608c42248a6481ff24cc3d6405780ae03fc3d3405783ea3aa426e805681ff3b3c3d640fd8b561eaa077c0ef0f3103d66e7823081df15d437485c30f360d8c023851081db060c3c840d7870e383206ac8ff19962402062c7bb0fa502fe02184748177090c32140b980f2201a05bc23109ce263a058c569016102d64c0886105ea212a040c5af010226dc3f340b382422b6a058c27d1e660a4a040c5a70b5e0c745868081016236dc05980830b5602d412a829d054a101c5598806816b0acc05a8f0481670c742d78b0d010202cc0a585ab03e2008c6db80b585b60f7a059c4050a7a391435740b193761adc81e83ff1bda0e4c5868081004602c428e8209058902c67c4840307fe0e4c58680811e0a356481e80231bda14f429a820b035a0dcc16040af937a0a8a052cc310461027604d809d17ad027e5108dd8811b15b41d54077921a023403b823121da226a03bc89b0112027c25c85750dc61a24032824312de01dc4b1808d128e20146118183131a24d48649072813f01dc4b1808d113616a44c684b900ca090c679818f12aa1b8465386e30d6a392c402897f0306113c18d8f25029a0df203bc805121a027c4b78089128e01dc046837d02921064663826b14262554203841d131a0de437a80d3054a38646b182a0813f02244a385750dc619dc04f8ccb12a9027e48688051d2e15d4375869d00ee24d483b892280ef01dc04480a512de027c0468ad509ba251c4c6872303de2552052c5a9013e38944aa8ca50dc2)) (q (ReplayFast.packedGroup 6 0x230a078d0bb0ae21b8465380651f6e24ec47f88e71bb2252c4d985a701e1040637d8a5b158103c6032856d11e2059c1b28fb71b12250c1139053035214b447f40e78a123c5c21740dd8006017c05bc0b7074a0f3c1e590a6816f0f3405b40cd80ca243a05bc3cb016e029c2d840b7816e056406e80e5079e029c00180cd020a1b7c2d581910a32147407380651b1e21bc0f9807481cf0a2441b8f75040606dc0cc90a3055e267463340cd816e056410880e501ba025401185ab079e039c55b40b780060f341e782910796231c1d981571b2217e402340a78b52029c05b80f1079e033408083b302a2020c102815b21bd04060cd80f1079e029c00180b7020215841c280e501ba017401186311ebd066e07880a7000602dc080896103360374020802283370f3c2d490a6819b03c41e785a9014e000c05b8101019a2584020802301ba429a066c19b01e2029c00180b7020215840a8815b13e642d4066824d029a07cc105419b81e215841c2898703060b8c6b940f18fe202de0538aaf014e07d405b8e07054214ec4e640b7814e02dc29d90e6816f02dc0a280a70b4e15841c289b500fa03160218a9c816f029c00180b7018a43b464a814e818b000c05383cf016e03140fa85611c0e230c1508351052a0f22062d0151c0e092c08540b7879e1bcc2d040a78b4a028600180650006201c1e78a2f079e16a40c488070b4e16a4050902306e9028640385a7079e16a400183852046181c2b080f105222f74062817d12e102566b2821080bf132c403404188be29ba01cc1b7033629ba019c023215e3912006c0a1014e2c02001c56900060e1465d80951fc1000e1e78041007202542b483850006084401e8e551eb20bb44c3800c8007000c02080950c4200f46c8805f00720f2c1e68569070a3b2c72a8f5905da0d140418033016e0c0a019c48d091e06e2001c3850006017c020803907960f340198569041e3b2c87881a1108e16c41a9835519c506860d081bf092e0a4c030823b0a42071c3cc82291c220ef41ae422984ea18e42fc41bf893a0f0411b41a197b614042d8405f80be082c04a83cd0455017e02080391d96120c1c28699079a000c019805f14020b8c0d0801512c208a20d0c569052609f202fc56902120ab400a8284808302541e684b3079602541e68039006615a41c2804105c60b6c02f8ecb145a118474681a1041e271c1a281bf13be08b40dcc2931eea06e2116c56914320f041428615056106fe02082db0066025401c8ecb08c206841e681bf0782091a0dfc04105b60e14171805f007202541e680330ad23b2c2308e8d041e0d1414981c68083025401c80330ad228ac7654003808206fc04a83cd007200cc2b4838500be0f2c765822d04aa3414011846101ba28440018f990b3a16c2001c569070a00e47658033012a341423084970906008c1e583cd074e0a4c0c5800d0a42000a12ac0391d9606fc1e6824785262fea116c0391d9606fc11682379ea62fea116c0391d96116401081d2837f025401c8569070a042402082cf05da008c74689c7037d08a65048806812b0f3c04a856900720e142cf84f902120af2073c1910082039a062cc5b018a31b20dfc0eb01cd00e61e68229045a0914123803900460af455b83cb05920f3c6c882db1c1e090c29d80330ad20a4c0df823704aa074c6378f751b6e1e2a12ac6f1222a1262114c22d048a091c01182bd156e0f2c1e782db048608a450442378966144c2674229874a245453a41bf86ea12dc0e389df045206fa01cc22d048a090c0198039115108b6122824300662912114cf2717b207be1ad864e837f12b41904095879a0a4a019c3a5012a010c04a82e30066090c0a88a09079a20320a8c07d0ba62aaa04ac3cb0066091c1228e0f079e02546db81bf214d02560198245048e025401182c9079a0f3c29d8e0f09a60b6c1e582431412062c4ea8229069e282402f8857022e161c40640958066091401cc247057a06da019cecb08be117401c8033159207d45fa89cb0086008c1168e12806700e41e780331d96117422f804302b607bc04a8151055a008a04ac3cb031238fa01cc3cd079e21cc2b48385007203b44da4039879e3b2c43983cd0796114401e80370446083c26880951b6e2aaa019cecb10e608dc1e783cb079a1174228845f004600fc019803901ca083c04ac18b0966025211bc0db10e60f34076422d856207d4490422b8a3a12da04ac2931d263dd451c400d879a005c00f83cf0796062c7bb8247070a15a40768293045629547098095001a120c1168a0904522f82116c86b084e16c205bc41f084e0d341ab835b080e0e441238017003a061c11683cf07aa33244288a49043e167c0318247003a074c79982a5016e07ae3f186f50fc902de0f58ab3016e2602116c0eb0212005c02f822d0b0a17e40e38798845b005c02f8109074e0a4c00140ed8212091c00e856901d908a640b8784800731cc5858ba317c2000c63540eb845203aa115c391048e125c52a4229803e007407188510f960e44123801d0b3e218a10fcacd08e21f4210cc81f1c2108560c187f0840305943f841ff90be02f20fdc57b09762a920dcc18b104e1dfc08b41ab8fb20d843ee40af829202ba0d1c2dd156d06160ab8184831b08bc185418188da43da0bcc40f0c5905de12185630556219416780051a0a) (ReplayFast.packedGroup 6 0x6c032824f0012023c048806f00d204b45ae8b3d055218f407d412d803601ac6b185a915ae1dac3b18dd30eb1046600d8065048609145268738820f00ac371801b00ca158c0838119079e03c42118c0b06b2338a08cc01b00ca041c01586e30e720f3c00d8065089e158c034806d01e20e342118c0b139e0c0419b80bf090a371c12f827107fe38b45a7411580de01b41a890d5188104360378069067903c634480df80d601bc06f40e58b1e3eec26e8ea90e4103860fa8ad881bf1c646e5871c818b006c037806d201900ae2ba801b8e061ca42d6870f0e2a00ac00d80c5140a058c0358069168204b40c440c5805601a403680c5053216145a740c590be0514015801b0b56037c0628a9e81bf16941a0818300de01a4036834716a620444d381f1002a0d3c5ae8b67069a2d8c2c5877b0eee409c6ed401b805601bc034801b01c2037c1438b5881bf00ac034806f01c201b45a981f103ea204400a8b5d01be039420385ab0b4a10a40cc834d079a04545b0819b06ca0a9c39940e581c201bc034802b16c601b45a981f103ea204400a85a516ba006c2d583d501be07040a880f1054e1cba070c0df01c207d482d40e18036037c01586d901c2039401f85a506a60cbc35b82d102b2054c08a40e58b4a0aca070c06900da0a1c5a7403f86aa2f8a00dc02b076600fc01588110b5601bc03480df04d201b45a98299028a07c40fa829b0b4a006c58880e5047618ca00dc06900de006c0708d4505aa1c842818b5f03a62d2a070c06f00d220441348b45071e04342148b3d16c61ef408c86df15c500fe06f802b031216941a9803f042e0cbc16b82d120d2058406f85ab02b2056c08a403f844643b401f803881bf00ac035806900da1c540a48e191022058459f81f10da6062406f8327004500ae2d2802a8067381c1258058805716ac0158083006603840a88147120a01bc034816f0cc606e20a8c06b00de1dc43b4874f02a237741e686631fa21d520a3c02b0066038403e808301de03c470381f50a76092c55e40f180de06843a38ec30e950386035806f0ede1df43b3873d1bea102c346868f0d661bfc7ca873304863bb41518e07054a081c53c836919061c82019c02b010603c407080330e9a1df44918361028e0a9415387331dda1cf20a3c0e100fa01ac0378bc3177e051c158403380fa020c019808302ae0d9439a415780d62ee42c18bc881c30d242da403393ce26bc3698c65080e00cc1c990690e5601bc03680e10e961cb42a782a71f8103866ee80e10cc63efc39840f1805601f40788905028f0d4c4d740f1880a0e541c98033120900ae2d285ab005603c40a48905028e06ec0a4808302ad06ee03e8d8f09a613640f9835b158103c62d585a5010601bc03480f1120a05bc331873d03730cec39a416f8e6e1a1c035806f1bea1caa078c02b0b56169403e8083028a024c0b7840708520f340cc8115033606843bc87670ea63f9407841a180d601bc034833b01c2198c4598764833701ac03780690efa1da43aa833b1bbe39c20ccc06b0e921db43b7877103761d82049cd8f012505be01585ab0b4a01ac037806d02de1db43b787710ec2381427086bb08361a3c3ab8dcb079a24fa0b7c08300d601bc034811502a6156c1e6816f0efa1da43aa833b1bbe372a0b7c16f0eca03843b3416f80fa01bc036840b187e0a6c14c81f1059e2c420a9c15102de1c9a0a8c06b00de01a43be87690ebe0cec6ef8d56805716ac2d2808306a600ac0ac811502a2085c197801f05ae054c83482d102b71cac0ad816f80de01a419d80e10cc61a1c3ad415b80d61d9c39982410eb9054608a814902a100ae0ad820707ea020c0158739040e05bc30c872082df06a40b78734805701040a2802a82df01bc03484471d7d056e0ad86210b02378a0adc5a50b56020c0ac811502a2052482d415980de01b43b6876f0ee2381435986fd2166241439781490aba090c5654157822a054639e873b01c21caa08ac06f0e9a1d3c3a58ec30e8e052439a40f18e821d1439f874312460386037806900da37fc19d403788c6132c0328025005e00dc08a8c951aba3b3c0a888fb02ae0d842ba86e30dd6199434e833f066a10cc038830f02f6059407880e11065055e2318065022a00946ae8c9502a2241208ac4cb005e009408a88a3117a15242b88ecf0dd2235c2e187b511b2220c288822f1039045601b802f110a118c2a48115078a277c65488be822b101c2658065022a055c47d88bb117d055e2b886e30dd21bac35186650cae1a743e1889e822b118c4ef85a70aea1ba408a889a806f0094445802500ca118c64a8d5d02a200dc47d415182a2188462e822282a307d44df862909ad00de2658065005e15b406e815100fa03941d88037008608440b283e5026e0cac6f6842506ae0d342d8851d038d05462b6802f004a118c06e80651aba32547078d8f09a613744eb847d13b603c601784cb00ca15b43da85bf0b61026e29c838b070e0e2402090e70762008a017c1511f6e00ba039c8fd1116279c496402f804a24a4017806508c6143c47d88b91d9e077c505402f86c215d476780f10dc61ba437583a70d46199432b869d089611ac19f830916ea026c01780730c920bfa0a8cfb7127d04166e98105193903c60128065099603bc00980f111fa24ac4f3892d1ba605bc082c13d061e)))) (q (q (q (ReplayFast.packedGroup 6 0x38c3f14103900e15d4075c6e1194e1b8c35a88011012392c40140db81b6045c0c184ab0b5e0b7417082e5215e169c0908da91f4a3fbc07581028243036c17084ab0b5e0f9c2d780db0306045c17282dd215e061c683846d010212ac2528121202a04ec081828b042607c40aa81a6824316bc06d811705ca0b7485784ab05460a7c0f882b30426040a08bc21501b5040e17083de81c726040e1880a81b712ac1be8a7d100d00265c982108003146416f81ad035e00045218c9f066e05340718e53020603440e989ab04f5000626e81ad0b5e144c3f8824302420e6400182df151a16ac214814d1ca60a4c056810301b6074c1ac811305c2034427a8187069e34c45218fab13562ab4413887b022e281c2e287e105760714004817f173a000460841218fe216ac2d78243035a06bc0908a5707bd04861ad83590b5e3fa2082c45103ea3af46cb40ab8242113c1218021021a1f42022c4e3088e093c2ba80451f7a03d48298cab0dd2076c2e1861b211602ac08240b590d221fc4308853016a08cc43a4143817e358209bc88d1e32223a096cd09118a0e5a042c1211519002e2b6800b010904860d68adc80430084170812100ee04b409b8aa121a620e209bc147026e050c1184147824201dc445888906c6434c40c41438736008209bc021024201dc56b85750dd2170c09b888b02862222090c12d089e008456b85670b5e129409082df017e296435290b9085231dc1308a5c825b04b42d38076825b04b40108ad70aea1ba42e185a901de04dc445818d103104de0d68a4c825b0b840104125842a221a010c0210c6d047e47e818d1049035627d844f04860aac0af8e528043113c2b385750dc619dc2b685af0b520084152811f024a21f406a812d0016251206ac5750dc619dc2d785a900420a9409290ed01a904960928076825b32b444f411f8042113c2b3856d08ea047c1ce8183211229ec13a82631a620f8c220813a823f047c010412584623f0c4ac411f889e159c05f8a5904de36ba010c5a90042227c010811f0fce3c84443411f8b5e01dc2ba86e1194e1b8c3448891023e223a010c5750dc619dc2d4802112b216bc03b86e1194e1a24092893b1aa62532092c11f199624f208fc413211a23a432c8c9a8043113c0868567004215d4371867701a900861218f0500421b3208cc82b0d6208c45fa8902822b15b4008410d835e041e172837c800300045de410580023a0204bc001012d02162278567010a421c77a40859112159c11e824304fa0a9422785e32092394c239837d15ae341c0f68105078e0d5c1a5835114523e240424105906a08f4656810518962bfc1838e66820b237c11788208017159c1218105096e22741be82e509061fd412185670a7e073c01180cf06fa073c121800b20f10416462800481f70f9400183e681cb344c85840df9d522602062c589013102762d680ee813316944b34091850a047c0928164811f16a401b406f86ca434a036c5651de901ae0a282ac80d307d42088e06805715fc821401b83063acc47c89c6801b3b4474d4009801a02745a3400180363ed4015870f0e2a00243708ca70d12000400d806901de1c0c05b89e70e36041438e4069800207d400d856d079616bc2d4871b02ce1cac2a380e5054a0a9c5fa871280bb04dc220818a8013002438786890e2e037c00089bb0e290026332810c8003000400d82312016376a000c2310036402c0048001018a1caa000c00900ba1c8403587270e3e006c032856700de01a4036903f094a0004121808f159631045b2820719850006037806d1a3e31041588000811f113c25280bf207e006c032856700de01b412186cd108e065c620406b80360194004805d0e4201ac037808f0eea1df467986e30d121cf412180910ece372c710875303ca1d72048c0990e0d023e00d806500120174390806f00da024422285250ae21b8c34480fb011e137426240fb80d601bc3bb873901021d8c6e58e210ea241d43ac409180de01b4263408f803601942b3844f207e129424d899f1ed20d2c08a86810a450176037806d1f1d002602e80090e4200ac37186b50cca006c036808f0cce1c442d4876d1bba1c140c1874a811f169c037806d1f1e1de202ec0090e42006c03687730cce169c3ba400980561b8c004871f00360194047805d20e6006c03282431ca60ddc344806b00de024420383f907ee1c72078c1f11519024600d80650d6a338c26e8deb0e49017600d80650ada1e5c0488e530526006c03289911f4e0172048c19f003615b4149805d80d601a40368bb3169e061402e8bd116fa364408d8afa811f113c00d80650ac615b4035806900da0aac3cb808f1ca643c46cc828d169e2ecc0c2805d1b2217e2047c01b00ca0aac04780f1071a03ea047c01b0ada01ac0368ad713d6347c1498bb28013006c032810700120aac39c80911ca603ec56b838b011d03ee2d486370035024600d81070ada04644e94009803600ac37180650012090c08c80910e71002601586e300121c7c048c6890b4e1c9c00d80df0e1216a486980ef0e061c5404c8d128013006c032800902061c7c7298ad7011f0e240a6870e8013006c03285a7020e158c13f8009070e288c72984930e720eb435f81768013006c032856304fe00241aa85a2801301bc0368009187604dc11d8bd3057630ba004c1130b12) (ReplayFast.packedGroup 6 0x246420588fb0fe601742d584571bce07d406b8bf5041a248c26e82a505ed01763f9806f0b5608c407589191112001448e8923212e27e448940058186247c03780eb01ce129c2d28005050e0f547b9865b18ed0016073806f1906017407d88c500de320c2ae84a70b56209c030823d04b6001488640fb80de320c073844f07c2010c25381ad159e087c19b8d6f00da07bc0e5405d80de320c0738043094e15741f0805d04c22b34036405d889e01740e78ace81d701bc2d2806f01d6039c0638c8300860c7c74a845511f503ae48e80e700de249c07787f30b56248c47d824302920a8c0f4888913ce08c44fc8277122503a620580e881cf039c41388e30a9e0a9c063806f111223ec3f980eb123a283409786fd0b8627140958e8a81d701bc2d5818321da248c06a8231045e18aa063c91f018703ac061888901ce248c06388268187238c07589230186039e073892681d716ac03740e986f61ae2073c5a500dd031e2718c69045e0a9447d8bf5048619d411840c3854e0964413406f924a15d43708ca70dc61a8c44480c70fe6030c47d81f521da247403780e597ea035c152822309163ab2037c0c3111223ec876892500de143a06bc07d0486381c87381451b1d031e06188fb111243b44d040c3924a24cc11887f311f6249406180c7123a019407180d7124d038e0c1837d035e06b401780c108a6210206bc9250186031c48e80011246060c67986e90b86424c06ac0e501dd031e3f588a68187249411885af124616a441386b1124d006e0fa801a81830434017856315ae06b464f883a803f43b400f406f923a01662d78036805f00bc02c89f7018616a402c8a1b005e030402c806500de1fc41558243121641cc14e815503e202ec0a5870d0f8a0b9450440c3805e1ffa02cc02f0ada016205ac56d1592169c008409188a215b404684b5028501be017806f012213ec3f384bf0fe10246037802f0b52019450d80ab0fe101be01787ff005e3edc3fb405980be030c3f3402f80de169c01780390ada0044145806500b222bc003855f110a225c0e1881880b311446f180bf118a358427f886e8073019425c856d21da07d44d98033041e342c257828b186e2d6c003821b032636145858035007100ce03e8033028a0162017c02f00de01944438183008207442af85a90b4e15b404885490ae61ba42e180ef023e059a048c8f10ae61ba447a88fd104a170c0c680ee805f16a4037802f120d01be2d3806f0ada0244564801100de41944f28ac920e6090c155856d018211444a7855506fa035468580b10259024604881250199024647e88ff0b520244077806f1f6e241c2ba86eb0d3a1ba42e1890d1f063cd410e830b080e05ec26e8227186a39dc0cb820702023b4a048c37d019901be2d380b50b36060c04885a901de243447e806f1049024615580b50b36060c1be81ad018e030483282430156242c10381d3012102d62d485a7019a279415585750dd61a7437485c30dc6277c05a80d7128e19dc3518d531d8e2ae206bc0c11c46035c49f40b58b52169c06689df13ca0aac2ba86eb0d3a1ba42e186e3018202d403b80d786ce039a068cfb711fd031e2d480c71435033647f8fb7120d031e2b685a901f5030e56487f0818316a42ab8fb0817311bc53d406d9ade01b205acaa71fce24fa056cd07038d0176227849e803f00040664015832200263f880018b5e002400a80010a6e14ec4608b06800316ac000835b06ae036c5ca8015023a074c00482930c7e2604032856914aa35a41404015801216bc81040098b4e000400a800901b62e541ab835b1f9a074a00ac5ab0b5e01e40c34009800216bc2d380090852020406d80d702d216ac202814b002a37bc17383de802b052c06d85af08ea053416f83de8013000400480db0b560ee409c806d133201944c0835b0c7d002606d85ab0002169c00483b9077a0f3c0368079002a0a2c1218102802b3dd4886813b035e030c7d28f668013036c2d580010b4e0eec1de83cf00f2002453d813311c201943f1400980020ef409d80db00020ee403685a70b5601e400084070516197c15281ea8003036c5ca80010012090c56784710b4e0054172837d0b5602e200ac0010012036c5ca8243159e113c00185a70c02060c2d581028013000406d8b95001204740ea400981b600042d3811d0b560a2c003806500f2038a000c5a701b6000423a81170012296429b8567002a0d641a585230406428a00ac4f70939002600085a70b5e002400f801501b602fc23a90b7215e0534067856b0a7d007e0048f42802b0b7c074400980021adc2d78009002a0b7c166906907bd005612180db017e11d42d7814d002a0a8c0a280cf018e030483485b71a0e061c7ec401581b611d40a68243172a081c00a8b0d19922a346cc83a501a1002612180db0002045c05f84750d6e169c5ca85af1dda16ac14e80790406081c0049015017609ec2a0801f029a030458680ad0526044c0048cc90732017409c8aad016a03ac2b8401f803e053a08bc0db172a074c06d8b9503a2036c5ca85af149a03a2004d03d0b250006299845300022724227853901e600242d588068013019405d8081075e0df2000c5a7056614e435b85ab07fe00240c888070b5e03ec1ef8ad705c20002004c6b7089e2f2c2d5835d0a420dcc0c884710011036e23980da81c7)) (q (ReplayFast.packedGroup 6 0x15d437485c30dc61a8c00981f504860a8c4dd8ac90646094c65180171362003c22284670352082c113850b152a2022072c5750dc2329c6558cfb1fba137407240eb87fe009a073c01903f2437a009c013110e118c02f85750dc61a8c07380eb1e2241d2073c7e7110e10dc01385a901cd03ae3f38887111e03ac07ad09d004d03ae4498037110e039c83d8dd281cf227c67980e7110e00dc44985750486102c37183f10d4614aa073c88708c60f2c447818f0486017a072ca61004d024e42380f0805b05140fa8093047600b2019c0330445031e1b29073027a406401389e50ffd030e12182cf015b0b8c35e405d88e20172037c06f00ba16c2052c243035a07c454290aa810b090c0428e52811f16ac1ba408983d202ba043c43d08e6071a00fc05f1536341c02f805b010e019404483d905ce023c0568473003e0dd400180a508e6031406340ad85be11444208e7921bd029616f802307b2114446280a518e6443442740a58dde081c86f408f80be016c2398089010e007c1ec837500ca11442b68003032e136c14580ac8113022402f806500b60b9c0d8805f00b611440cb90de8113017c032805b0ada43b4033828f011216a41fa820319020abc05b810f08e6443422080a4811302dc1f2408785c2017a02dc06500b6009c02f837d15ae132c0c18f49111901ce0178cf3113215c202dc05f08a22b5c017837d0996060c3018377071a05c42b886e31c3a223200fc06500be15b4039801f01b60a2c68380e4803f017c00f805b094a15b4017807911e215bc3718677010e009c6a987ec810f017c039856d003e00bc03c80810fd1016e02f812700be01cc00f808709ba00bc4e185af00b615cc01386e30dc219dc6538088810f114405f80871bc502260178d53127e3854464407380be15b400f802f06fa010c43b82eb1a1201e408287f0803f017c00f847315ad007e02f801f024e019200fc05f003e07740328451017e233a00fc05f0ada064400f87f080bf00e402f8039006e0f6401c80250112222c0448039011e030c67986e10cfe00942658065016e2394023892b0d5601ca044c0030072023c0618cf30dc61a8c37485c30cca00dc232844500ca16bc5448088811f023c01c40c38072009400185750dc61ba433285c3006e0194488889f0b5e28d449c80890a762a2202fc02505d100e647780f5018603ac02f80030b4e00e405b83cf11aa236c3c980e6807303d4075805f0006030c2d389070072427446a88cd11b640bc01340f58b5203ae44a87ff11de017c05b817100ca03ac153897a81d715c43708ca7120e25444f3897b004e104c677405f8ada00bc032894100be225448389e701d63d1c01340eb99e62702072c451000609740e383450369031e45b81d880b7114405f8de315aa016c0cb86af06b63802062c1731479029602386550c11027e00183751ade094204ec06715d502660338b088097035c36b4027813a012c4a68027018a23ac1ee83db01de24f404f8098813b009c04e804b018a23ac023802708561694052404b804e026401383d5004e011c2d68003004e03bc0be804b12ba16ac4b18367018a23ac2c484330d2a224465389031fa604bc0708ac6818b009c2d5804b12ba1fec0628963004e20ac11780c7050e000c2d680ef06ce0dd433640c780c2011c001882b00aa258c1178027047603f2062c1831121012e0138dfb1056012c4758027018a259c3fd80c71d161b2c36486a3194e240c424889103ea0392063c027018a259c271895f09c208c426e890318622242025c04b112102964b382a7129a1a6c0a0405989c208c2025c04b12c620ac01380c512ce0a9c634805909ba13844af80a5120501663678fd2809716ac013404181ae088a013c04112ce169c0134041818e01644b2804b00ca01044ae40c780b2162401387fb00f2234202cc96500960164013404b9206009c063804b0972000407540f181062c32075c95d009606f44b240c7809612e401387fb1eaa22b2025c04b112102d604184a0809702d44ae890304621fec4b285750dc2329c2a181f501ae2fd410782a50352012a05ac589004e01e43fd4045a1da0002013c0270462011405a8962808b01144b287fb1122060c1be802700ca259c23880c0816b25942ba86e1194e150c71882a512ca2244013811900c901164b280270aea1b8c35182311d8e2572013c04512c6257405a80c712ca009c01b81cd0b5215c44b386e1194e08bc41e8fd31e52137407540b5804e257405a801081d721146188866816b259401b85a912ce03d40e68f5109ba02d4618895e816b259401b81cd0ae21ba42e1802513b201d671e8002804f009c4ae8045912201068768902804f118c008802712ca258c020802f008a259a020c463096e000c01381a90ff62a8c4b2857512c6010437485c301d616c442680b50a1232541d884dd1b1e01d2075c00307b20a4c21e8c7306c624b2022c965008a06a42ba86e90b86257c07c81f51205009e013896481bf137427180de81cf0d9c7e740c79036234a061c24f099501be632814b147d0176121856320ca03c429f400d93f20faa002c00d1999000e03785ad0006245c48d80e700de15742d289270a9a103c002879902fa23ec2c289e1054a19f2002c06f07b60012001c0e7000a000c4444005923600144ef89271112031c07580e700de) (ReplayFast.packedGroup 6 0x272c11381e303ce014c028800f0b5e248401090e701ba14e43e3400f801e010c6c74021897224843428c450bbe2db200cc05b00be090c004856d00160064299845f03a6008405888651351008602d805f00160094004801908be074c22e85390ada00442d781b30966005c0108e4d00d6363c420816d01da0f8a010c0210012006429c802500b6017c2b680110b5e15d437186890486002c25980030026135c4e582a3061e04f40a4835300ca1f1c1e7829300ce0d240e34065804e1a141f94021803214cc29c805b00be090c26e84cd054a019200cc00900b615b400884f500b6017c121800b004a008400c81d3001215b400885af036615d437186890966005c00984d309aa0c3c1a8806b19d60a7c058802706a61a1409e8f011bd22a3a035c0191c9a185c11a8af480430094004805b00be15b400885af0aea1b8c3448243002601ac26984d5061e07dc3e8806d1c9a01bc414802307c6008403d406f86520022036cceb053e009c342903480d70094004805b00be15b400885af0486004c26e8065054a33ac54589950d0a397444f4065802632ac46e405b804a002c004856d21da01e40488ad8804b004c01287fe80731974001402595320022010c30f064a009c3428a1e8017002c00980390042090c02d40218016019408a80650042002c00485af0ace115c29f8dbb0b4e0c3c1bb85750dc61a2400981371446009401340658012115c873805b8026002c48340258d0a0fba010c021001601ba010c00908ae3db4004845721ce0334005c00908ae15b4012805b0042159c52480650b5201ac1be806d1eda265429f814d1c1a437c6b080e700160f4c149406d80d6016c010806500da0cdc18083d306fa000c2b680610526021a036c243021a221a035c2e50ada002402d802100ca01b4524845700d601fc3fa8acd00ee26c203fc47300d901de1e9881f05261432036c56708ae378c05f807680cb002402d80211492159c012845700ca378c05f82bd00da01de10f8acd039e127a036c567013e36bc130806c80cb0194239837c80cb002402d802100ca0674109406b890e073c03f406588e6016c0048025011a221a02dc00900b6005c01280c50ada0a2c2398d0700bb08ec88640258012115c81f84a50b1a02fc6b084a51b7640fc2c684f304062c4a004c0250ada01740c8802500ca01740048a1a804b009481280658126019403b805d004a060c404406580ee01740128065012601ac055891080d7009403580770b5e15d437186b5131226344c18eb5217e2024488830f011101ae032805d004e01dc2d78025002e15b42ba86e30d6a01ac010809702ce08c47ed8982812f299c5358a63045e264a035c05d06fa024c0d781ad00ee01ac012880880d701dc012805d0ada244412180ab14ae03b406c806a812701dc012889e80ef16bc03b801680bb025c012801312f6005c02e807780ee1ac4118405d8b5e0172037c013112901760328025014a01bc02e80930aea090c3708ca70152029c0138f2102920a947058a6c8153004c4bd40a78dca004c205818f2012108405380b7148e0c4454840a794e20c4452040a5802629fa02ec01312d1009601285a901dd009603285750dd2170c0178025014a169c170837d00ba047c48640a5804a169c04b802f014e10ac03285630026241c4a880770556031c0ff80c31261025e00987fe80df004c48340258856286a00bc819004a20948768016806f00bc564801e804b005c4128025016a10ac2b68001006e007c04280a503a6025c44085630556038c03780ba812f00dc00f85750dd2170c4128017010a000c0008835016a25d44184037804a00bc41c4025802e009441290ed0462150c67986e1194e00944128017000200dc41a4025904a02d42158025012e009c4db87d4812f3fd405a840b004a005c412842b19e6423c37a8e5d0dc61bac15284dd044a1a2434e8e27015205ac068830f07de0fcc1c1813f0c0a025c38585990e0103461708e03017a1f6a012c01706fa20943eb8025004e0344001402582920092068c0b5002e10ac2b68d4f211e20d40c881aa811b114404687f5020e008407f8a80816b004c417882d0b5e20d440c85a9104a43b42ba86e1194e20e41188543006f38cc718402584d634aa00bc82f0027118c02f8933002e009450480131d9e01044848037002e282405a8567140502d6231856d096e1ed425940258aea0094371407386561eda01bc0b50026019401b85af005e034451a853b1bce13747db80730dd21b842e18ca7128e142c4a582b714bd02d67db80b50fee23fc4998243002615d437186890d46381c02089e7027a00b40d48027061e3e2c23340b58aea1b8c3518ff70b5e004c00b8a090aea1b9423180cd0486010405a80ef046203947db80f921d6009a07cc2430aea1b8c35a8f2113da0a942e4893a81cb1bac34e86e1194e1b8c35a8929184605e401389ed125502d60178660815b0b6c056402583522e8200bc025126602d400b8025126602d407c80130b4e03bc40480e5054a2fd43f840f98b5e02d44998025002f005c3f840b58aea1b8c3518013016a16bc7fb8aa2816b004c499856d01f203ec05a85b081f703bc009808312660094231802f1592169c1d880771546000c0db90c5044e025207cc56d01f200bc2d3812281f30c9404183470b62145c221401780ee))) (q (q (ReplayFast.packedGroup 6 0x8201fc585004100f61ea8020807725f416380210afa060201cc0210b0231ca01bc5810041000e0018e230ca500ce2d28020805f00840eb8ee10a723fc2016c0211a1a07446418f6e8057005c5824013802631aa014c5ab0041009e0478020804b16b40104023801603aa00fc2870b5a044c2d283db07aa16ac585801f18d6004c00c837506620d14011823b18a200945ff834f1a1618fc8868854804b009c5854023850e2c2c00f8c6b002616b42d58375068a0cc41ed8113004600945ff823b18a2009e0f08a92804b068c6e84023869e401a00fc28707aa0f6c2d2855d06a20d2c1648bcb06b2267c00f8347007a1b9c19b8023134a204c227853f019e0ac46b182a2803f367464182e88027007c585400f8a7614dc24d83591e4d0036007800c80030f3400983cd016e014c1e6800080430004010400f86a6003a000c001006d002600480ea803f00646394003861a000a00cc3070005005e02a8002802b0d9c001401185ea000a007c401004d0036202802680130e34013400585de0ba2000c01300020014006802b003200b4118818318e20024752802e801b004c013800d00320dec002802d0462060c7518008801b001417080010b4e059c2d480ef00060d9c01680a1005e102421786970d4608c47638008800b001400680ee800b00042d38167004a00b41188365000a02840178013214203d2002c001005a08c400c800f0cee00140098c71004e3f94001400f8002169c0b380390d9601d2006c5a9000100160178ccb003100060028167004200040168020800b00840078017001a0024010802d000a08c2007c0250a0a0034004802d001e00ec001400d802e00340128021002a059c008844f005a08c40078029003e090c04280190066009c4e7802f0006072466540338622000c7538f790b8100a62a78167004a000c1b182a70b71005601090ed0001004602c8021002e141407082310022138c2828039005219d4121801e801b060c0094005801a004a000c0130b4e005c00a85af01de015c00c88470876009c00082a1053a04f412190a9003d000600a88470876009c2d385af00ae00640ff80ef046200040048449002e07a4002801f0a9e0a9c0748d49047e04f417e4005802a211c21d80270b4e16bc02b801901de08c400080090892005c77680f1027a0014012402d805a059c00a803f137d00b6009850500660104187802d118500ce28286230086005c4d98ac90066016400f81a90072326400840438d9607d402f8e8b0021010602080270d461a2402180171f3a00bc05b80191b9604f44a94043a1da00244d9803318420162020c9e7002500ee1b180171d4e1b2465385bb046200ec1528fd300422fd400f403b86c6318c29285b880570e1c55f401b99763f8200ac5a7002a006c2d780568037005406e85af008a169c2c680591e86090c15190ed027a0024223801b044606a427a84d7061e0cac013804307e63df4345401b808a005400d8f4304860a8c06b8a871b72082401d802b029601a433d886f032a022c289910d00a100ae2d3804500363d0c06b8a8721da410200dc01b002500562d380130056005402082b28057011400a820f00e2012c11885a700ca009c6cf813d00320094188802a80cb004c0b480ae802b169c00a405b86c2000a00ac04b008a16bc152801500b6036c082405b802e163402c80090352111c077846900261a844f38ca706d2009a00ac001002600540a48cc704d606da00ac04b035208c40008009004e005409e8019004a0dec33c40158026011400a82a300b601f40ae405b800209240db404b808a004c759852100c9011600a8299008a004c0fa80010b5e169c0364045940a004a00acf430b5e012c0108243055618e4113817b054a061c022805b0012005c0778231002a0afc03580190c8203c471c86890d6a009401789ed1fae009a02dc24303ea13d42c687c121ce074c2998a1c8097008400985a70566012c2d7805b0b4e0114032806d802a0ba2035c35305e1019600d884721f1016e2d7818700b6169c022834f06e60d24174801503ea135a02dc5a70561015e0098015816e00540418021010210a435b89e9012a02b200ac021004a02dc032805b046200540048449213a00bc118802700860dfc1888dad047e015a032c021002a08c4004844900ca02dc121909d0086015e013823100ae005c012868d0d1e153418886b30dfe164472484c680cb02dc0174009801225e202fc00901bd016e00481fa80af002402b405980122602029c0091169014600487e2808700240d24039801241fa01bc009113900be0048956804b002449b40218012243a00fc00911ed00660048948802f00244c740138012201a008c009106d003e004898f00b2059a005c387004d002600b85750dd2170c0098011004a060c004800f001623f448480391221005e0098025001215b403c81668027004c00789068023003c4434009801e221c017801f004a00242d38011002e117422f8fe11546228454e4017804a0024017800f002e01cc1d840178012009401785a70022002c2b684b50ac6005c6838019013635ca00cc9ef150a2bd41028a9c80231144060400f8012003c01785a7001615b401b801f00220244832400f804a002c0048017002615b4001805b0966017c2ba86e90c4a00644f381f50082035c0d48f770dae) (ReplayFast.packedGroup 5 0x1ac4024009801201b4005803d00cd00260058009078200f40c4801f008d00260058015003200e400b801b023600440038027068a0d0400f83bd021202cc00e800917062e1469c8b72803f013401e85f9007622c200ec0b302c9006e008803717c1005e005803d008d005601b8c6a802300f4317400b800e002c006801100160104003804b02520054121828103a600dc1624015801600c40988cb9040100460088063001600340034011800e002c01a800d806e007a005c02917960034005846300c212c4009400d87c2002c231800700960d2c3178375069e0b1c1a283a1096208ec00d80f31b6218fc0b287de8017002c01480ef07c2003400a87ef0071003600680ef005205f4008400d87c200340054011803a20d2006c02905c20122005c047001625cc0be801d1071002e1f0800700960044407800b01e6208c158800d052e0f0c27c401187c200b4017801110ba2a0c00b817d00c2062402f401180220084207802300c221b41a8802a805f06245ef817d10da005c04c402d958a1f340be8879003b005c0c4806715dd001e0148007005e00f4029810b003a1874463802d03a200dc02e90a70fad00be01b8007005e00b402e8111019200cc1598e511fde1954633402f800e0444003802f03ae011402080c9019614fc2278850805f043c003402d9fd6001e01280ef0052010c012802f000e000401e802d045e08ec038402d805200b411d81891336226a016c37501aa00e2003c02f000e00a40218025005a0f840328375009200e400b805b002a292c4d680f7013901960218007005e00b4014806100ca001c014802f004a010c01683e105c201cc44d8c81138e06547f0402d808200b4014823b00d200dc8864073805208ec017822f00e300dc628402f800e00a441a8015007200dc1a587f9008a0d3c017406f806e22c2036c0371615001e0128029000e01bc4164007806601bc41a801500720acc0eb8037047601b40038c67174644245858c511d0e08840ba862f0146044c2fd406f80da075c032406d80ce010c034c131026a00c40b2404380860104012818b00a201a41d285f880d301040234065806e0172028c04100c1012602083750f6200e2021c04900ca1f5c014806d008601a4098823b03ae44340f680510171010e022844f008629ec5c3406d81a601a2035c01501dd01a60128049030e341c09d4049804a0122032c7d7005200dc6838b0b1af22ffc11d81e118a101260c580610092011a010c4090471007e00f802080bf0bcc01040599906008202bd069004101567f8802080a70f4401040518afa0082025c55d004101162ac80208087129c010404187b6)) (q (ReplayFast.packedGroup 3 0x34001818900de011a008c34f006e003c00680090022001c025827b04fa013c50a81fc8023002400184950025003e00680090052001c00783750c5e0ac401b8011039e08ec00a8539002e0d2c02a4017869e003a00ac00700ae40e422b8a3b133602f2008c009001e00dc158800d000e412c00a87f8801f00340038003001200dc0098011206600540079048802b0f044cb4011801a001c01b80030026002429c8011076a0b4c24a81cf07c20d446de83a313ea062450b82b08023001c43883b70a190036003800b801a000e001806900cd000e00480110ffe002c1af8051009a000c3fb40119a620162005c0390052) (ReplayFast.packedGroup 2 0x3f00660094003800b008e00040c5800304ae1f5c000c00f001a001c001800900220054009862f002e09cc00c8459089e265c00080048027001c00b82730032120c24880128033001c025821903f9005e003804b009e128c1e081fc802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27595 : (runProg 6 (evenMask 217) (s27595,get4 s27595 0) p27595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s27595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5654 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7530 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z292,(R Z5189 u84 84),Z292,Z292⟩,⟨Z1391,Z5795,Z1391,Z1391⟩,⟨Z2642,(R Z7796 u52 52),Z2642,Z2642⟩,Z3718⟩,⟨⟨Z519,(R (R (R Z5331 u26 26) u29 29) u90 90),Z519,Z519⟩,⟨Z1805,(R Z6837 u52 52),Z1805,Z1805⟩,(R u103 Z2868 103),(R (R Z4049 u14 14) u84 84)⟩,⟨⟨(R Z780 u14 14),(R (R Z5410 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u57 Z2099 57),(R Z7126 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u128 (R u108 Z3114 108) 128),(R (R (R Z4735 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5072 u22 22) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5684 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u103 Z2438 103),(R Z7603 u52 52),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3506⟩,⟨⟨(R u7 Z339 7),(R (R Z5210 u22 22) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5814,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2664,Z3775⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1902,Z6885,Z1902,Z1902⟩,(R u128 Z2924 128),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5449 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u98 Z2164 98) 108),(R Z7254 u28 28),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,Z3257,(R (R Z4791 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5098 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5711,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7676 u52 52),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3615⟩,⟨⟨(R u65 Z418 65),(R Z5261 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z5836,Z1659,Z1659⟩,(R (R Z2740 u54 54) u61 61),Z3822⟩,⟨⟨(R Z621 u14 14),(R (R Z5376 u26 26) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u98 Z1951 98),(R Z6922 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3018,(R Z4487 u100 100)⟩,⟨⟨Z921,Z5498,Z921,Z921⟩,⟨(R u108 Z2224 108),Z7367,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333,Z4875⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5163 u84 84),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1369,Z5737,Z1369,Z1369⟩,⟨Z2556,(R Z7735 u28 28),Z2556,Z2556⟩,Z3670⟩,⟨⟨Z479,(R (R (R Z5313 u26 26) u29 29) u90 90),Z479,Z479⟩,⟨(R u98 Z1755 98),Z6713,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2827,Z3858⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5393 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z2041,Z7022,Z2041,Z2041⟩,(R u121 Z3056 121),Z4623⟩,⟨⟨Z982,(R Z5551 u29 29),Z982,Z982⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z7451 u28 28) u52 52),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3380,(R (R Z4917 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R Z5661 u100 100),Z1114,Z1114⟩,⟨Z2402,(R Z7568 u28 28),Z2402,Z2402⟩,Z3449⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z5196 u22 22) u26 26) u90 90) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5799,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2647,Z7834,Z2647,Z2647⟩,Z3735⟩,⟨⟨Z535,(R (R (R Z5335 u26 26) u29 29) u90 90),Z535,Z535⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z6845 u28 28),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R (R Z5414 u26 26) u90 90),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2117 121),Z7160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3211,(R (R Z4756 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1187 32),(R Z5691 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2450 u79 79),(R Z7625 u52 52),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3521⟩,⟨⟨(R u7 Z343 7),(R (R Z5224 u22 22) u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1579 u29 29),Z5818,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2697,Z3782⟩,⟨⟨(R u108 Z581 108),(R (R Z5363 u26 26) u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u103 Z1909 103),Z6889,(R u103 Z1909 103),(R u103 Z1909 103)⟩,(R u57 Z2941 57),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z864,(R Z5453 u100 100),Z864,Z864⟩,⟨Z2207,(R Z7276 u52 52),Z2207,Z2207⟩,(R u128 (R u126 Z3293 126) 128),(R (R Z4795 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5114 u29 29) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),Z5721,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),(R Z7688 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R u65 Z427 65),(R Z5276 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5841,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R Z2745 u61 61),Z3826⟩,⟨⟨Z635,(R (R Z5380 u26 26) u90 90),Z635,Z635⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z6961 u28 28),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z3022 57),Z4527⟩,⟨⟨Z941,Z5508,Z941,Z941⟩,⟨Z2241,(R Z7390 u52 52),Z2241,Z2241⟩,Z3341,Z4886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,Z5750,Z1375,Z1375⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7740 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3675⟩,⟨⟨Z488,(R (R Z5318 u26 26) u90 90),Z488,Z488⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z6746 u52 52),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,Z2838,Z3862⟩,⟨⟨(R u7 Z710 7),(R (R Z5397 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2048,Z7028,Z2048,Z2048⟩,(R u121 Z3060 121),Z4647⟩,⟨⟨Z1023,(R Z5559 u29 29),Z1023,Z1023⟩,⟨Z2295,(R Z7481 u52 52),Z2295,Z2295⟩,Z3386,(R (R (R Z4923 u14 14) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5027 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5674 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2408,(R Z7586 u52 52),Z2408,Z2408⟩,Z3472⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5803,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2655,(R Z7848 u52 52),Z2655,Z2655⟩,Z3756⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5339 u26 26) u29 29) u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1879,Z6866,Z1879,Z1879⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4239 u22 22)⟩,⟨⟨(R u1 Z817 1),(R Z5422 u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2125 121),Z7179,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4768 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,(R Z5699 u100 100),Z1201,Z1201⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7641 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u1 Z392 1),(R (R Z5230 u22 22) u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5822,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R (R Z2715 u84 84) u100 100),Z3789⟩,⟨⟨(R u108 Z587 108),(R (R Z5367 u26 26) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1924,Z6894,Z1924,Z1924⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4355⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5472,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2214 u44 44),(R Z7322 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u128 (R Z3315 u96 96) 128),(R Z4838 u100 100)⟩⟩,⟨⟨⟨Z157,(R Z5145 u84 84),Z157,Z157⟩,⟨Z1352,Z5725,Z1352,Z1352⟩,⟨(R u121 Z2538 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨Z436,(R Z5286 u22 22),Z436,Z436⟩,⟨(R u65 Z1698 65),Z5847,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2764,Z3830⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5384 u26 26) u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6975,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u57 Z3032 57),Z4567⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5525 u29 29) u100 100),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z2274 108),(R Z7424 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3355,Z4896⟩⟩,⟨⟨⟨Z247,(R Z5174 u84 84),Z247,Z247⟩,⟨Z1379,Z5775,Z1379,Z1379⟩,⟨(R u98 Z2596 98),(R Z7760 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3692⟩,⟨⟨(R Z492 u90 90),(R (R Z5322 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z6791 u52 52),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R Z2851 u39 39),Z3868⟩,⟨⟨(R u7 Z719 7),(R (R Z5401 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z2055 u39 39),(R Z7051 u52 52),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4671⟩,⟨⟨Z1054,(R Z5565 u29 29),Z1054,Z1054⟩,⟨(R (R Z2318 u46 46) u61 61),Z7494,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3415,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z5678 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2428,(R Z7592 u28 28),Z2428,Z2428⟩,Z3500⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z5809,Z1487,Z1487⟩,Z2660,Z3760⟩,⟨⟨Z551,(R (R (R Z5355 u26 26) u90 90) u100 100),Z551,Z551⟩,⟨(R Z1897 u39 39),(R Z6876 u52 52),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u128 Z2913 128),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5426 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2136,(R Z7205 u28 28),Z2136,Z2136⟩,(R u128 Z3245 128),(R (R (R Z4787 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5704 u100 100),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u108 Z2487 108),(R Z7651 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3575⟩,⟨⟨(R u1 Z401 1),(R (R Z5248 u22 22) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5832,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2719,Z3806⟩,⟨⟨(R u108 Z592 108),(R (R Z5372 u26 26) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z6899 u52 52),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R u121 Z2961 121),(R Z4399 u29 29)⟩,⟨⟨(R Z915 u90 90),Z5480,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z2220 108),(R Z7357 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3321,Z4856⟩⟩,⟨⟨⟨Z163,(R Z5155 u84 84),Z163,Z163⟩,⟨(R Z1363 u28 28),Z5731,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R Z7725 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨Z467,(R Z5295 u22 22),Z467,Z467⟩,⟨(R u65 Z1704 65),Z5851,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2770 u118 118) u125 125),Z3837⟩,⟨⟨Z683,(R (R Z5389 u26 26) u90 90),Z683,Z683⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z6995 u28 28),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u121 Z3046 121),Z4599⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5534 u29 29),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z2281 108),(R Z7444 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3373,(R (R Z4910 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R Z5178 u84 84),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1386,Z5791,Z1386,Z1386⟩,⟨Z2625,(R (R Z7768 u28 28) u52 52),Z2625,Z2625⟩,Z3710⟩,⟨⟨Z512,(R (R Z5326 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1787 u39 39),(R Z6816 u52 52),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u103 Z2859 103),Z3882⟩,⟨⟨(R u7 Z725 7),(R (R Z5406 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2086 57),(R Z7097 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u108 Z3103 108) 128),Z4711⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5571 u29 29),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2334,(R Z7520 u52 52),Z2334,Z2334⟩,Z3427,(R (R (R Z4943 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5655 u100 100),Z1103,Z1103⟩,⟨(R (R Z2345 u110 110) u125 125),Z7552,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3445⟩,⟨⟨Z293,(R Z5192 u84 84),Z293,Z293⟩,⟨Z1392,Z5796,Z1392,Z1392⟩,⟨Z2643,Z7826,Z2643,Z2643⟩,Z3719⟩,⟨⟨Z522,(R (R (R Z5332 u26 26) u29 29) u90 90),Z522,Z522⟩,⟨(R u103 Z1808 103),(R Z6839 u28 28),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2873 u87 87),(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨Z797,(R (R Z5411 u26 26) u90 90),Z797,Z797⟩,⟨(R u57 Z2102 57),(R Z7131 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u128 Z3115 128),(R Z4743 u14 14)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),(R Z5686 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2439,(R Z7616 u52 52),Z2439,Z2439⟩,Z3509⟩,⟨⟨(R u7 Z340 7),(R Z5215 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5815,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2665,Z3776⟩,⟨⟨Z577,(R (R (R Z5360 u26 26) u90 90) u100 100),Z577,Z577⟩,⟨Z1903,Z6886,Z1903,Z1903⟩,(R Z2927 u118 118),(R (R Z4297 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5450 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z2166 108),(R (R Z7255 u28 28) u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3263 u125 125),(R (R Z4792 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5106 u29 29) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u121 Z1274 121),Z5717,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u128 Z2500 128),Z7679,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3619⟩,⟨⟨(R u65 Z421 65),(R Z5265 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2741 u54 54) u61 61),Z3823⟩,⟨⟨(R Z625 u29 29),(R (R Z5377 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u98 Z1957 98),Z6926,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u57 Z3019 57),(R Z4499 u100 100)⟩,⟨⟨Z926,Z5502,Z926,Z926⟩,⟨(R u108 Z2225 108),Z7383,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3335,Z4876⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5164 u84 84),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1372,Z5746,Z1372,Z1372⟩,⟨Z2560,(R Z7736 u28 28),Z2560,Z2560⟩,Z3671⟩,⟨⟨Z481,(R (R (R Z5315 u26 26) u90 90) u100 100),Z481,Z481⟩,⟨(R u98 Z1756 98),Z6725,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2830,Z3859⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5394 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z2042,Z7024,Z2042,Z2042⟩,(R u121 Z3057 121),Z4627⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5552 u29 29),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z7452 u28 28),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3382,(R (R Z4919 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4964 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5667 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2404,(R Z7576 u52 52),Z2404,Z2404⟩,Z3469⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5800,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2649,(R Z7840 u52 52),Z2649,Z2649⟩,Z3737⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R (R Z5336 u26 26) u29 29) u90 90),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R Z6846 u28 28) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4149 u84 84)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5415 u26 26) u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u121 Z2119 121),Z7164,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,(R Z5692 u100 100),Z1189,Z1189⟩,⟨Z2454,(R Z7630 u52 52),Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R (R Z5225 u22 22) u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1592,Z5819,Z1592,Z1592⟩,Z2703,Z3784⟩,⟨⟨(R u108 Z582 108),(R (R Z5364 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u103 Z1911 103),Z6890,(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u57 Z2945 57),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R Z887 u22 22),Z5456,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2210 u44 44),(R Z7285 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4796 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5136 u84 84) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),Z5722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2515 57),(R Z7690 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645⟩,⟨⟨(R u65 Z428 65),(R Z5277 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5842,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2757,Z3827⟩,⟨⟨Z644,(R (R Z5381 u26 26) u90 90),Z644,Z644⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6965,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z3029 57),Z4539⟩,⟨⟨Z942,(R (R Z5521 u29 29) u100 100),Z942,Z942⟩,⟨(R u108 Z2269 108),(R Z7401 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3351,Z4888⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5171 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,Z5751,Z1376,Z1376⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z7752 u28 28) u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R Z489 u90 90),(R (R Z5319 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z6754 u28 28),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,Z2847,Z3863⟩,⟨⟨(R u7 Z713 7),(R (R Z5398 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z2052 u39 39),(R Z7029 u52 52),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3069,Z4651⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5561 u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2306,(R Z7486 u52 52),Z2306,Z2306⟩,Z3388,(R (R (R Z4925 u14 14) u22 22) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5029 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R Z5675 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2413,(R Z7588 u28 28),Z2413,Z2413⟩,Z3475⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5804,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2657,(R Z7852 u52 52),Z2657,Z2657⟩,Z3757⟩,⟨⟨Z546,(R (R (R Z5352 u26 26) u90 90) u100 100),Z546,Z546⟩,⟨(R Z1893 u39 39),(R Z6867 u52 52),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u128 Z2909 128),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5423 u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2126 121),Z7185,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3235 u61 61) u64 64),(R Z4778 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u22 22),(R Z5701 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7643 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u1 Z395 1),(R (R Z5231 u22 22) u29 29),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5825,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R (R Z2716 u84 84) u100 100),Z3801⟩,⟨⟨(R u108 Z588 108),(R (R Z5369 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1928,Z6895,Z1928,Z1928⟩,(R u121 Z2955 121),Z4359⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5473,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z2216 108),(R Z7333 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3317,(R Z4842 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5146 u84 84),Z160,Z160⟩,⟨Z1358,Z5728,Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z7696 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3653⟩,⟨⟨Z440,(R Z5289 u22 22),Z440,Z440⟩,⟨(R u65 Z1700 65),Z5848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2766 u118 118) u125 125),Z3831⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5386 u26 26) u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6976,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u57 Z3033 57),Z4579⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5529 u29 29) u100 100),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z2275 108),Z7428,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3357,Z4899⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5175 u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1381,Z5778,Z1381,Z1381⟩,⟨(R u98 Z2602 98),(R (R Z7761 u28 28) u52 52),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3696⟩,⟨⟨Z493,(R (R Z5323 u26 26) u90 90),Z493,Z493⟩,⟨Z1765,(R Z6796 u28 28),Z1765,Z1765⟩,Z2852,Z3875⟩,⟨⟨(R u7 Z720 7),(R (R Z5402 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z2059 103),(R Z7058 u28 28),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4679⟩,⟨⟨Z1056,(R Z5567 u29 29),Z1056,Z1056⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7499 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3422,(R (R (R (R Z4940 u14 14) u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5065 u22 22) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z5679 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u103 Z2429 103),(R Z7594 u28 28),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3501⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,Z5810,Z1490,Z1490⟩,Z2661,Z3761⟩,⟨⟨Z557,(R (R (R Z5356 u26 26) u90 90) u100 100),Z557,Z557⟩,⟨(R u103 Z1898 103),(R Z6881 u52 52),(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u128 Z2921 128),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5427 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z7217 u28 28),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,(R u128 Z3246 128),(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5088 u29 29) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5705 u100 100),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u128 Z2490 128),Z7654,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3579⟩,⟨⟨(R u1 Z402 1),(R (R Z5250 u22 22) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1614 32),Z5833,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2731,Z3808⟩,⟨⟨Z593,(R (R Z5373 u26 26) u90 90),Z593,Z593⟩,⟨(R (R Z1948 u46 46) u54 54),Z6900,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2962 121),(R Z4407 u29 29)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5486,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z2221 108),(R Z7359 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3323,Z4857⟩⟩,⟨⟨⟨Z164,(R Z5156 u84 84),Z164,Z164⟩,⟨(R Z1364 u28 28),Z5732,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7730 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z470,(R Z5300 u22 22),Z470,Z470⟩,⟨(R u98 Z1743 98),Z5852,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R Z2771 u125 125),Z3839⟩,⟨⟨Z689,(R (R Z5390 u26 26) u90 90),Z689,Z689⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z6999 u28 28) u52 52),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u121 Z3047 121),Z4607⟩,⟨⟨Z971,(R Z5537 u29 29),Z971,Z971⟩,⟨(R u108 Z2284 108),(R Z7446 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3375,(R (R Z4911 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5185 u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1388,Z5792,Z1388,Z1388⟩,⟨Z2632,(R Z7780 u52 52),Z2632,Z2632⟩,Z3712⟩,⟨⟨Z514,(R (R (R (R Z5328 u26 26) u29 29) u90 90) u100 100),Z514,Z514⟩,⟨(R Z1788 u39 39),(R Z6819 u28 28),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2862,Z3883⟩,⟨⟨Z758,(R (R Z5407 u26 26) u90 90),Z758,Z758⟩,⟨(R u57 Z2089 57),(R Z7105 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z3104 128),Z4719⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5579 u29 29),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2336,(R Z7522 u28 28),Z2336,Z2336⟩,Z3428,(R (R (R Z4944 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z5657 u100 100),Z1105,Z1105⟩,⟨(R (R Z2346 u110 110) u125 125),Z7558,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5193 u22 22) u26 26) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1393,Z5797,Z1393,Z1393⟩,⟨Z2645,(R Z7830 u52 52),Z2645,Z2645⟩,Z3722⟩,⟨⟨Z523,(R (R (R Z5333 u26 26) u29 29) u90 90),Z523,Z523⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6841 u28 28),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2878,(R Z4107 u14 14)⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R (R Z5412 u26 26) u90 90),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2112 121),(R Z7134 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 (R u108 Z3116 108) 128),(R Z4749 u14 14)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z5687 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u103 Z2441 103),Z7618,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3512⟩,⟨⟨(R u7 Z341 7),(R Z5218 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,Z5816,Z1553,Z1553⟩,Z2693,Z3778⟩,⟨⟨Z578,(R (R (R Z5361 u26 26) u90 90) u100 100),Z578,Z578⟩,⟨Z1905,Z6887,Z1905,Z1905⟩,(R u57 Z2939 57),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5451 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z7256 u28 28),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5107 u29 29) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),Z5718,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,(R Z7685 u52 52),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u65 Z422 65),(R Z5269 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1674 1),Z5838,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2743 u54 54) u61 61),Z3824⟩,⟨⟨Z631,(R (R Z5378 u26 26) u90 90),Z631,Z631⟩,⟨(R u98 Z1963 98),Z6940,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u57 Z3020 57),(R Z4511 u100 100)⟩,⟨⟨Z938,Z5505,Z938,Z938⟩,⟨Z2226,Z7385,Z2226,Z2226⟩,Z3337,Z4881⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z5165 u84 84),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1373,Z5748,Z1373,Z1373⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7738 u28 28),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3672⟩,⟨⟨Z484,(R (R Z5316 u26 26) u90 90),Z484,Z484⟩,⟨(R u98 Z1757 98),(R Z6729 u52 52),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2832,Z3860⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5395 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z2044,(R Z7025 u52 52),Z2044,Z2044⟩,(R u121 Z3058 121),Z4635⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5555 u29 29),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7459 u52 52),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3384,(R (R Z4920 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4977 u14 14) u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5672 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2405,(R Z7578 u28 28),Z2405,Z2405⟩,Z3470⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5801,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2651,(R Z7846 u52 52),Z2651,Z2651⟩,Z3738⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R (R Z5337 u26 26) u29 29) u90 90),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z6847 u28 28),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4189 u22 22) u26 26) u90 90)⟩,⟨⟨Z811,(R (R Z5416 u26 26) u90 90),Z811,Z811⟩,⟨(R u121 Z2121 121),(R Z7165 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3232 u61 61) u64 64),(R Z4764 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1191 32),(R Z5695 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2463,(R Z7632 u52 52),Z2463,Z2463⟩,Z3525⟩,⟨⟨Z387,(R (R Z5227 u22 22) u29 29),Z387,Z387⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5820,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R Z2713 u100 100),Z3786⟩,⟨⟨Z584,(R (R Z5365 u26 26) u90 90),Z584,Z584⟩,⟨Z1914,(R Z6891 u28 28),Z1914,Z1914⟩,(R u57 Z2946 57),Z4327⟩,⟨⟨Z897,Z5461,Z897,Z897⟩,⟨(R Z2212 u44 44),(R Z7290 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5137 u84 84) u100 100),Z141,Z141⟩,⟨(R Z1282 u90 90),Z5723,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2518 57),(R Z7692 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u65 Z430 65),(R Z5279 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5845,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2758,Z3828⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5382 u26 26) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z6969 u52 52),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u57 Z3030 57),Z4543⟩,⟨⟨Z943,(R (R Z5523 u29 29) u100 100),Z943,Z943⟩,⟨(R u108 Z2271 108),(R Z7413 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3352,Z4889⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1377,Z5752,Z1377,Z1377⟩,⟨(R u98 Z2589 98),(R Z7754 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3689⟩,⟨⟨(R Z490 u90 90),(R (R Z5320 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z6762 u52 52),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R Z2848 u39 39),Z3864⟩,⟨⟨(R u7 Z714 7),(R (R Z5399 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z2053 u39 39),(R Z7034 u52 52),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3071,Z4659⟩,⟨⟨(R Z1046 u22 22),(R Z5562 u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2310,(R Z7488 u52 52),Z2310,Z2310⟩,Z3390,(R (R Z4927 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5034 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z5676 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2425 u39 39),(R Z7590 u28 28),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3491⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1484,Z5805,Z1484,Z1484⟩,Z2658,Z3758⟩,⟨⟨Z547,(R (R (R Z5353 u26 26) u90 90) u100 100),Z547,Z547⟩,⟨(R Z1894 u39 39),Z6869,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2910,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5424 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2128 121),(R Z7192 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3242 128),(R (R Z4784 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5702 u100 100),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2485 108),(R Z7649 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3560⟩,⟨⟨(R u1 Z396 1),(R (R Z5233 u22 22) u29 29),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5827,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,(R (R Z2717 u84 84) u100 100),Z3803⟩,⟨⟨(R u108 Z590 108),(R (R Z5370 u26 26) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6896,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u121 Z2956 121),(R Z4379 u29 29)⟩,⟨⟨(R Z913 u84 84),Z5474,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z2217 108),Z7340,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3318,(R Z4846 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z5152 u84 84),Z161,Z161⟩,⟨Z1359,Z5729,Z1359,Z1359⟩,⟨(R u121 Z2542 121),(R Z7703 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3654⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5292 u22 22),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1701 65),Z5849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2767 u118 118) u125 125),Z3833⟩,⟨⟨Z679,(R (R Z5387 u26 26) u90 90),Z679,Z679⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6979,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u57 Z3034 57),Z4587⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5530 u29 29) u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z2278 108),(R Z7434 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3359,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5176 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1384,Z5789,Z1384,Z1384⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7762 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3707⟩,⟨⟨Z500,(R (R Z5324 u26 26) u90 90),Z500,Z500⟩,⟨Z1773,(R Z6804 u52 52),Z1773,Z1773⟩,(R u103 Z2854 103),Z3880⟩,⟨⟨(R u7 Z722 7),(R (R Z5404 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z7072 u28 28),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4683⟩,⟨⟨Z1058,(R Z5568 u29 29),Z1058,Z1058⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7512 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424,(R (R (R Z4941 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5066 u22 22) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5680 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2430,(R (R Z7595 u28 28) u52 52),Z2430,Z2430⟩,Z3503⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5206 u22 22) u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5812,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2662,Z3762⟩,⟨⟨Z573,(R (R (R Z5357 u26 26) u90 90) u100 100),Z573,Z573⟩,⟨(R u103 Z1899 103),(R Z6883 u52 52),(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u128 Z2922 128),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5429 u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7246 u52 52),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u128 Z3247 128),(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5094 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5706 u100 100),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7658 u52 52),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3609⟩,⟨⟨(R u1 Z404 1),(R (R Z5251 u22 22) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5834,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2735,Z3818⟩,⟨⟨Z599,(R (R Z5374 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6911,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u121 Z2963 121),(R Z4411 u29 29)⟩,⟨⟨Z917,Z5487,Z917,Z917⟩,⟨(R u108 Z2222 108),(R Z7361 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3326,Z4868⟩⟩,⟨⟨⟨Z166,(R Z5159 u84 84),Z166,Z166⟩,⟨(R Z1366 u28 28),Z5734,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2550 121),(R Z7732 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨Z473,(R Z5302 u22 22),Z473,Z473⟩,⟨(R u98 Z1744 98),Z5868,(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2825,Z3840⟩,⟨⟨(R Z699 u94 94),(R (R Z5391 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u103 Z2024 103),Z7003,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z3048 121),Z4611⟩,⟨⟨Z973,(R Z5539 u29 29),Z973,Z973⟩,⟨(R u108 Z2287 108),(R Z7448 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3376,(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5186 u84 84),Z290,Z290⟩,⟨Z1389,Z5793,Z1389,Z1389⟩,⟨(R Z2634 u52 52),(R Z7785 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3713⟩,⟨⟨Z515,(R (R (R Z5329 u26 26) u29 29) u90 90),Z515,Z515⟩,⟨(R Z1790 u39 39),(R Z6827 u52 52),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u103 Z2863 103),Z3884⟩,⟨⟨(R u32 Z777 32),(R (R Z5408 u26 26) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u57 Z2093 57),(R Z7108 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u108 Z3105 108),Z4727⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5582 u29 29),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2339,(R Z7528 u28 28),Z2339,Z2339⟩,Z3430,(R (R (R Z4945 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R Z5659 u100 100),Z1108,Z1108⟩,⟨Z2401,(R Z7566 u52 52),Z2401,Z2401⟩,Z3447⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1430,Z5798,Z1430,Z1430⟩,⟨Z2646,(R Z7832 u52 52),Z2646,Z2646⟩,Z3733⟩,⟨⟨Z529,(R (R (R Z5334 u26 26) u29 29) u90 90),Z529,Z529⟩,⟨Z1825,(R Z6843 u28 28),Z1825,Z1825⟩,Z2888,(R Z4111 u14 14)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5413 u26 26) u90 90),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u121 Z2115 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u108 Z3117 108),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z5689 u100 100),Z1182,Z1182⟩,⟨(R u103 Z2444 103),Z7624,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3519⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5223 u22 22) u29 29) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1560 32),Z5817,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2694,Z3780⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u103 Z1908 103),Z6888,(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u57 Z2940 57),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z859,(R Z5452 u100 100),Z859,Z859⟩,⟨Z2189,Z7262,Z2189,Z2189⟩,(R u128 (R u126 Z3292 126) 128),(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5108 u29 29) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),Z5719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),Z7686,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u65 Z424 65),(R Z5270 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1675 1),Z5840,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2744 u54 54) u61 61),Z3825⟩,⟨⟨Z632,(R (R Z5379 u26 26) u90 90),Z632,Z632⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6944 u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3021 57),Z4523⟩,⟨⟨Z940,Z5506,Z940,Z940⟩,⟨Z2230,Z7389,Z2230,Z2230⟩,Z3339,Z4882⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R Z5167 u84 84),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1374,Z5749,Z1374,Z1374⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7739 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R Z487 u90 90),(R (R Z5317 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u98 Z1758 98),(R Z6738 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2836,Z3861⟩,⟨⟨(R u7 Z707 7),(R (R Z5396 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2047,Z7026,Z2047,Z2047⟩,(R u121 Z3059 121),Z4639⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5557 u29 29),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7472 u52 52),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3385,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5000 u14 14) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5673 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2407,Z7581,Z2407,Z2407⟩,Z3471⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5802,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2652,Z7847,Z2652,Z2652⟩,Z3739⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1871,(R Z6854 u52 52),Z1871,Z1871⟩,(R (R Z2903 u52 52) u64 64),(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5417 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2123 121),(R Z7170 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3233 u61 61) u64 64),(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1200 32),(R Z5698 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7637,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),(R (R Z5228 u22 22) u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5821,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2714 u84 84),Z3787⟩,⟨⟨(R u108 Z585 108),(R (R Z5366 u26 26) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1922 u69 69),Z6892,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2947 57),Z4343⟩,⟨⟨Z909,Z5462,Z909,Z909⟩,⟨(R Z2213 u44 44),(R Z7292 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u128 (R u126 Z3304 126) 128),(R (R Z4798 u26 26) u90 90)⟩⟩,⟨⟨⟨Z155,(R Z5141 u84 84),Z155,Z155⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z7694 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u65 Z431 65),(R Z5285 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5846,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2761,Z3829⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5383 u26 26) u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6972 u28 28),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u57 Z3031 57),Z4551⟩,⟨⟨Z958,(R (R Z5524 u29 29) u100 100),Z958,Z958⟩,⟨(R u108 Z2272 108),(R Z7421 u52 52),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3353,Z4893⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1378,Z5755,Z1378,Z1378⟩,⟨Z2590,(R (R Z7757 u28 28) u52 52),Z2590,Z2590⟩,Z3691⟩,⟨⟨(R Z491 u90 90),(R (R Z5321 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z6783 u28 28),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R Z2850 u39 39),Z3866⟩,⟨⟨(R u7 Z716 7),(R (R Z5400 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2054 u39 39),(R Z7043 u28 28),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4663⟩,⟨⟨(R Z1049 u29 29),(R Z5564 u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7491 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413,(R (R (R Z4937 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5040 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z5677 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2427 u39 39),(R Z7591 u28 28),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3498⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5203 u22 22) u26 26) u90 90),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1485,Z5806,Z1485,Z1485⟩,Z2659,Z3759⟩,⟨⟨Z548,(R (R (R Z5354 u26 26) u90 90) u100 100),Z548,Z548⟩,⟨(R Z1895 u39 39),Z6875,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u128 Z2912 128),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2131,(R Z7200 u52 52),Z2131,Z2131⟩,(R u128 Z3244 128),(R (R (R Z4785 u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5703 u100 100),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R (R Z7650 u28 28) u52 52),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),(R (R Z5234 u22 22) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5831,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R (R Z2718 u84 84) u100 100),Z3805⟩,⟨⟨(R u108 Z591 108),(R (R Z5371 u26 26) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1946 u34 34) u46 46),Z6898,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u121 Z2957 121),(R Z4391 u29 29)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5479,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z2219 108),(R Z7353 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3319,Z4852⟩⟩,⟨⟨⟨Z162,(R Z5153 u84 84),Z162,Z162⟩,⟨(R Z1362 u28 28),Z5730,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2544 121),(R Z7716 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3656⟩,⟨⟨(R Z462 u14 14),(R Z5293 u22 22),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1703 65),Z5850,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2769 u118 118) u125 125),Z3835⟩,⟨⟨Z680,(R (R Z5388 u26 26) u90 90),Z680,Z680⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6990 u52 52),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u121 Z3045 121),Z4595⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5533 u29 29),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z2280 108),(R Z7442 u52 52),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3372,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5177 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1385,Z5790,Z1385,Z1385⟩,⟨Z2613,(R (R Z7766 u28 28) u52 52),Z2613,Z2613⟩,Z3708⟩,⟨⟨Z503,(R (R Z5325 u26 26) u90 90),Z503,Z503⟩,⟨Z1779,(R Z6808 u28 28),Z1779,Z1779⟩,(R u103 Z2857 103),Z3881⟩,⟨⟨(R u7 Z723 7),(R (R Z5405 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2083,(R Z7080 u52 52),Z2083,Z2083⟩,(R u128 Z3102 128),Z4691⟩,⟨⟨Z1067,(R Z5570 u29 29),Z1067,Z1067⟩,⟨(R Z2321 u61 61),Z7515,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425,(R (R (R Z4942 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5071 u22 22) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5682 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u103 Z2432 103),(R Z7596 u28 28),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3505⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5207 u22 22) u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5813,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2663,Z3763⟩,⟨⟨Z575,(R (R (R Z5358 u26 26) u90 90) u100 100),Z575,Z575⟩,⟨(R u103 Z1900 103),Z6884,(R u103 Z1900 103),(R u103 Z1900 103)⟩,Z2923,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5446 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z7248 u28 28),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3254,(R (R Z4790 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5097 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R Z5707 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2498 108),Z7675,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R (R Z5257 u22 22) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5835,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,Z2738,Z3821⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5375 u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6920,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4471 u100 100)⟩,⟨⟨Z919,Z5492,Z919,Z919⟩,⟨(R u108 Z2223 108),Z7365,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3328,Z4869⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z5160 u84 84),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1368,Z5736,Z1368,Z1368⟩,⟨(R u121 Z2551 121),(R Z7734 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3666⟩,⟨⟨Z477,(R Z5311 u22 22),Z477,Z477⟩,⟨(R u98 Z1746 98),Z5871,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2826,Z3854⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5392 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z2030,Z7016,Z2030,Z2030⟩,(R u121 Z3055 121),Z4619⟩,⟨⟨Z976,(R Z5540 u29 29),Z976,Z976⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7450 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3378,(R (R Z4916 u14 14) u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5188 u84 84),Z291,Z291⟩,⟨Z1390,Z5794,Z1390,Z1390⟩,⟨(R Z2635 u52 52),(R Z7789 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨Z518,(R (R (R Z5330 u26 26) u29 29) u90 90),Z518,Z518⟩,⟨(R Z1791 u39 39),(R Z6829 u28 28),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2865 103),Z3885⟩,⟨⟨(R u32 Z778 32),(R (R Z5409 u26 26) u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u57 Z2095 57),Z7115,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u108 Z3107 108),(R (R Z4733 u14 14) u84 84)⟩,⟨⟨(R Z1074 u69 69),(R Z5586 u29 29),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7529 u28 28) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3441,(R (R (R Z4946 u14 14) u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27595 ok27595)
