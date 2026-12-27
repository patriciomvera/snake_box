import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s28022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 8412670166292385923136) (lf 12953329809) (lf 12953329809)) (node (lf 114912455614601) (lf 8191327237512327004198) (lf 114912455614601) (lf 114912455614601)) (lf 7584129097)) (node (node (lf 1663115) (lf 963880277192015879) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1053968763756265548) (lf 130304007577741) (lf 130304007577741)) (lf 14027399313) (lf 1076488969238724782)) (node (node (lf 14161240211) (lf 8043555121041219354652) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685179542) (lf 7969660047360073564168) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 14564384969) (lf 210014640652350)) (node (node (lf 14698111123) (lf 8855337969871575646252) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 8781442893991406600212) (lf 46734412161093) (lf 46734412161093)) (lf 14832836817) (lf 3547567))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 8855473088855513284672) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 999906881764573252) (lf 120410416439491) (lf 120410416439491)) (lf 131407546245323)) (node (node (lf 385055) (lf 125353386082380) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 9150639019429028773972) (lf 16040468655) (lf 16040468655)) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 117108525670533) (lf 900805692481929244) (lf 117108525670533) (lf 117108525670533)) (node (lf 1392794) (lf 6125057697579801018376) (lf 1392794) (lf 1392794)) (lf 52232909840411) (lf 3227913)) (node (node (lf 121506572230805) (lf 8634058105779951190060) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 7969786155846221561878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15504023779) (lf 3178833))) (node (node (node (lf 4630683653) (lf 954857684640038923) (lf 4630683653) (lf 4630683653)) (node (lf 3288637449) (lf 9150539933640156676168) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 8781623065464292442182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584194605)) (node (node (lf 7600842271574581133446) (lf 981902375571374166) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9150666044325327929434) (lf 132503030849709) (lf 132503030849709)) (lf 1761367) (lf 958549)) (node (node (lf 10805764245) (lf 8412679153700431380508) (lf 10805764245) (lf 10805764245)) (node (lf 1581121) (lf 891813890416492552) (lf 1581121) (lf 1581121)) (lf 1810525) (lf 3227925)) (node (node (lf 4228112407) (lf 7896107283534492270646) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 999900282681540634) (lf 127008023044291) (lf 127008023044291)) (lf 125909249589412) (lf 3440987))) (node (node (node (lf 1237127) (lf 1116992771199516683) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 9150639012831959007304) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 7584210991)) (node (node (lf 10805715081) (lf 1080989262411497483) (lf 10805715081) (lf 10805715081)) (node (lf 12349374612) (lf 936845487368699952) (lf 12349374612) (lf 12349374612)) (lf 9076798002144061571270) (lf 2039929)) (node (node (lf 828750302433935496) (lf 8043600165833586163756) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027619828400288) (lf 7969930263337716285448) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 12913148743045081579550) (lf 3244321)) (node (node (lf 35736342732817) (lf 9150611981338590085174) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166964745) (lf 882806693175001126) (lf 48933166964745) (lf 48933166964745)) (lf 1108016365720846502) (lf 3441003)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 8412679173491640680512) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 7969849220534656024624) (lf 119310502109321) (lf 119310502109321)) (lf 827465)) (node (node (lf 81000833945388945089052676) (lf 1035937874518523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 1117021358502264908) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728595) (lf 62129856716849)) (node (node (lf 10537312403) (lf 7379517370382741323804) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 7231799291609604079624) (lf 16711622839) (lf 16711622839)) (lf 16711885015) (lf 17249018097)) (node (node (lf 18143888236557) (lf 1035922479140929580) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 7969876226739257507860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 14564335777) (lf 3211591))) (node (node (node (lf 1597579) (lf 963856091224653852) (lf 1597579) (lf 1597579)) (node (lf 100617059360931) (lf 954873077803089992) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053955576127045770) (lf 999907981276201030) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1071986469458690250)) (node (node (lf 1187975) (lf 136347495530503) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8486529212276024311894) (lf 12819226791) (lf 12819226791)) (lf 102762974726248130400632900) (lf 958563)) (node (node (lf 10256632915856606773254) (lf 8412616103305648078876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 8781388844198808289288) (lf 1564735) (lf 1564735)) (lf 12765561280206010400794) (lf 3195149)) (node (node (lf 720662262378037388) (lf 8634103141776224976940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 909828289865531414) (lf 56630687899719) (lf 56630687899719)) (lf 15772475619) (lf 3375445))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8855401035659521736776) (lf 1400875) (lf 1400875)) (lf 5436465223) (lf 16175177963)) (node (node (lf 3288473613) (lf 1080981565829988363) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 8855491123045232099428) (lf 132503030833297) (lf 132503030833297)) (lf 52232641372183) (lf 8121147447)) (node (node (lf 10805764233) (lf 8412697168098940895260) (lf 10805764233) (lf 10805764233)) (node (lf 1441187618913386528) (lf 999900281473581064) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6241820749) (lf 3277079)) (node (node (lf 10805829783) (lf 1026920777310109750) (lf 10805829783) (lf 10805829783)) (node (lf 8486466154191170060422) (lf 6494001601647080685604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927751) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 954868683179196480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90671650296583557193433100) (lf 1080980466318344268) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16040714439) (lf 132507192090855)) (node (node (lf 14027071633) (lf 1053968763756265483) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 828739306377019400) (lf 34638307581975) (lf 34638307581975)) (lf 9076798002144061472918) (lf 140754200477880)) (node (node (lf 972878685320429704) (lf 7822284272944942678060) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033746499) (lf 6272586616372495335436) (lf 5033746499) (lf 5033746499)) (lf 14967038159) (lf 3375405)) (node (node (lf 106113677910173) (lf 9150666024534118629430) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 972878685722574886) (lf 44535120437257) (lf 44535120437257)) (lf 9076870067985174806694) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 1017906985415508131) (lf 8412697187890150195264) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 972888033719779464) (lf 8781541988576371720240) (lf 972888033719779464) (lf 972888033719779464)) (lf 991305)) (node (node (lf 95118293082253) (lf 1080973869248479243) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 9150548947436481200212) (lf 3288719399) (lf 3288719399)) (lf 14430150867) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581241) (lf 828747002958528520) (lf 1581241) (lf 1581241)) (lf 136903762026697) (lf 17248952513)) (node (node (lf 51129505521677) (lf 8043735273822407524396) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182403) (lf 7969930269934786052116) (lf 125908377182403) (lf 125908377182403)) (lf 999920078052524192) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 1080949681536499740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1035937872303718472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 7453367415764194721854) (lf 44535388921869) (lf 44535388921869)) (lf 1071985919098699946)) (node (node (lf 1433739) (lf 981901276059746388) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 9150621006130030886998) (lf 4362477615) (lf 4362477615)) (lf 117112149942421) (lf 974899)) (node (node (lf 12282159251) (lf 981870486714155036) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 7305658325498614562824) (lf 12953575607) (lf 12953575607)) (lf 122610245066955) (lf 3162383)) (node (node (lf 990879889489035404) (lf 9150620983040286703660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768226848774) (lf 7969876227838769135638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15772442787) (lf 3490133))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 9150566955237920948296) (lf 11611234467) (lf 11611234467)) (lf 6375989323) (lf 16175177901)) (node (node (lf 5435957257) (lf 1035947767908483083) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026328720) (lf 9150639029324633423974) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122610110881991) (lf 7986798647)) (node (node (lf 12416458901) (lf 9150566931048665137180) (lf 12416458901) (lf 12416458901)) (node (lf 106115691323553) (lf 7674728314962298044424) (lf 106115691323553) (lf 106115691323553)) (lf 14832853205) (lf 3244315)) (node (node (lf 12819095707) (lf 8412679167994082541622) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 8781442902787499622436) (lf 44535120453701) (lf 44535120453701)) (lf 131407143526599) (lf 3342687))) (node (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1117010363385823308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12396576851988690042896) (lf 132507192058031)) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 5534689829625983565832) (lf 105015777091751) (lf 105015777091751)) (lf 66526426882133) (lf 892989)) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 7305631306099873546252) (lf 15235326147) (lf 15235326147)) (lf 14967087321) (lf 3522861)) (node (node (lf 12953329823) (lf 8486403099391829803072) (lf 12953329823) (lf 12953329823)) (node (lf 5973352521) (lf 7453376409769309945894) (lf 5973352521) (lf 5973352521)) (lf 843877) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 9150566950839874437184) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 891820490707484740) (lf 58829979623499) (lf 58829979623499)) (lf 13355938164705535475754)) (node (node (lf 774698310208405636) (lf 116557292929100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 8855464092651374805076) (lf 4228243495) (lf 4228243495)) (lf 14698602707) (lf 141303419117745)) (node (node (lf 1220741) (lf 8412580074508629049372) (lf 1220741) (lf 1220741)) (node (lf 12819194011) (lf 6493974564656153624584) (lf 12819194011) (lf 12819194011)) (lf 1777865) (lf 3482023)) (node (node (lf 88521223397525) (lf 8486466138791496826924) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 828753600967917590) (lf 125908377182341) (lf 125908377182341)) (lf 1153042465383121056) (lf 3440973))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 1409392645) (lf 1409392645)) (node (lf 319525) (lf 7896161336625625464904) (lf 319525) (lf 319525)) (node (lf 59928820162573) (lf 8781560015069509140550) (lf 59928820162573) (lf 59928820162573)) (lf 7315742797)) (node (node (lf 1695879) (lf 1080980467862077524) (lf 1695879) (lf 1695879)) (node (lf 7583703085) (lf 9150612001129799385178) (lf 7583703085) (lf 7583703085)) (lf 990910679573217428) (lf 1859795)) (node (node (lf 14429905047) (lf 8043735265026314502172) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372703) (lf 7231916385199915925512) (lf 106115691372703) (lf 106115691372703)) (lf 999920078253867210) (lf 3293455)) (node (node (lf 6375612447) (lf 7896071254737473241142) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 7969930271034297679894) (lf 127007083520195) (lf 127007083520195)) (lf 125909316706469) (lf 3277145))) (node (node (node (lf 73735) (lf 1035927976698888203) (lf 73735) (lf 73735)) (node (lf 15772016811) (lf 9150611991234194735176) (lf 15772016811) (lf 15772016811)) (lf 14027448523) (lf 62129856929895)) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 101164465954828) (lf 3691405331) (lf 3691405331)) (lf 118211661586583) (lf 16577781975)) (node (node (lf 14564139157) (lf 8855473069064303984668) (lf 14564139157) (lf 14564139157)) (node (lf 869299194036617376) (lf 7674737322161552801800) (lf 869299194036617376) (lf 869299194036617376)) (lf 14832803997) (lf 3490077)) (node (node (lf 14966841503) (lf 8855419040162426601526) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 7305703377987562766374) (lf 48933703852103) (lf 48933703852103)) (lf 135805726941351) (lf 3457381))) (node (node (node (lf 614411) (lf 1116998269764829248) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1035953265466703948) (lf 95119232770189) (lf 95119232770189)) (lf 14027448521) (lf 1080995317913796782)) (node (node (lf 10403094675) (lf 1117024658043895920) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 828743704423596040) (lf 135802505322647) (lf 135802505322647)) (lf 1549304248486510664) (lf 1941725)) (node (node (lf 120407060603027) (lf 7896107278036934131756) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1071957875780075532) (lf 14161633475) (lf 14161633475)) (lf 14967054497) (lf 3408193)) (node (node (lf 12953329821) (lf 963875879145537600) (lf 12953329821) (lf 12953329821)) (node (lf 114912455614661) (lf 7969903258232626429990) (lf 114912455614661) (lf 114912455614661)) (lf 8121016393) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 8486457142587358347328) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 8781623047872106397734) (lf 119310502125705) (lf 119310502125705)) (lf 925797)) (node (node (lf 1155085) (lf 963880280480464968) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1080990361923141708) (lf 130303739076749) (lf 130303739076749)) (lf 132505178546321) (lf 1974385)) (node (node (lf 945840594210685075) (lf 8412490002516081475612) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1107989974220062870) (lf 8191020976244990836744) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1777879) (lf 210014640521278)) (node (node (lf 8043492070650799079562) (lf 9150485875051465343020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 891813891221798932) (lf 55530505183301) (lf 55530505183301)) (lf 14832836769) (lf 3195205))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 9150620994035402981440) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 1071964475802632260) (lf 129207314800843) (lf 129207314800843)) (lf 130307900334251)) (node (node (lf 647199) (lf 125351037075467) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 9150666041026793046100) (lf 11745452199) (lf 11745452199)) (lf 8043744303020015894674) (lf 1153054011731607728)) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 6493992579054663139336) (lf 4362575917) (lf 4362575917)) (lf 12765570287955625001034) (lf 3260681)) (node (node (lf 121506572230797) (lf 8855419034664868462636) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 8191147084731138834454) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772459235) (lf 3211601))) (node (node (node (lf 4630814725) (lf 963864884028997643) (lf 4630814725) (lf 4630814725)) (node (lf 401445) (lf 8412679177889687191624) (lf 401445) (lf 401445)) (lf 100344827939109294114897932) (lf 7315693645)) (node (node (lf 1187857) (lf 1026938369496236043) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 8634112179761805312100) (lf 132504104607919) (lf 132504104607919)) (lf 52232775721031) (lf 2023543)) (node (node (lf 10134659209) (lf 8486466129995403804700) (lf 10134659209) (lf 10134659209)) (node (lf 35738356162593) (lf 909828288926007304) (lf 35738356162593) (lf 35738356162593)) (lf 6241869909) (lf 3162391)) (node (node (lf 6375596055) (lf 8412616117599299239990) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 6494001599448057430048) (lf 127008023109831) (lf 127008023109831)) (lf 1062975421309026468) (lf 3473755))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9150666034429723279432) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 7449960551)) (node (node (lf 11879456905) (lf 1117018060974129252) (lf 11879456905) (lf 11879456905)) (node (lf 1343636) (lf 1071953476190060592) (lf 1343636) (lf 1343636)) (lf 8191327264458147414166) (lf 8121147481)) (node (node (lf 972865490509791368) (lf 8412535047308448284716) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 8191327221019652587528) (lf 1597507) (lf 1597507)) (lf 14967070935) (lf 3277089)) (node (node (lf 1297054836638056464) (lf 8855473083357955145782) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4899528713) (lf 891813892429758502) (lf 4899528713) (lf 4899528713)) (lf 1071983720075411622) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8486466149786613104704) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 8781532981377116962864) (lf 972891882211819716) (lf 972891882211819716)) (lf 8121098313)) (node (node (lf 81000834017446539126980612) (lf 1035937872303685643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1117024657037197388) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5839167571) (lf 7584194609)) (node (node (lf 1220755) (lf 8043600157037493141532) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 7305586267904576503816) (lf 12953526455) (lf 12953526455)) (lf 14564368585) (lf 2105593)) (node (node (lf 15944730714125) (lf 1053936877918847020) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 7674737328758622568468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17248755873) (lf 3227975))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 963880277192048712) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173398212746) (lf 1071965575314260038) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1071986469458690218)) (node (node (lf 1302673) (lf 136348502523980) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8855464093750886432854) (lf 16040452263) (lf 16040452263)) (lf 102762974726248130400632852) (lf 958547)) (node (node (lf 10256777031044682629126) (lf 8486403079600620503068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356211759) (lf 6494001586253917896712) (lf 35738356211759) (lf 35738356211759)) (lf 12765570287405265141786) (lf 3244301)) (node (node (lf 990879889489084564) (lf 8855464070661142249516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98530627489893313900199942) (lf 999900282413105174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504007363) (lf 3391829))) (node (node (node (lf 13221568645) (lf 1053936877918584843) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 9150548940839411433544) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6376005711) (lf 15906726117)) (node (node (lf 5435957261) (lf 1117010364392734806) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 9150639028225121796196) (lf 132504104607889) (lf 132504104607889)) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 14563942551) (lf 8486484144393913319452) (lf 14563942551) (lf 14563942551)) (node (lf 106115691389105) (lf 1071957875511640072) (lf 106115691389105) (lf 106115691389105)) (lf 6241820701) (lf 3326231)) (node (node (lf 12819112095) (lf 1116992771199696950) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489772093574) (lf 828753601907441700) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927719) (lf 3244383))) (node (node (node (lf 13490004101) (lf 963875882433953856) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651620) (lf 1117009263874179148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16040845519) (lf 132507192090831)) (node (node (lf 14027202705) (lf 1080990361923141643) (lf 14027202705) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 7231754255613330292744) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 9076798001593970114710) (lf 1153058410315055288)) (node (node (lf 972878685320413320) (lf 7896071249239915102252) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13356277955) (lf 7305604284502109274124) (lf 13356277955) (lf 13356277955)) (lf 14967038111) (lf 3391789)) (node (node (lf 10805829789) (lf 7822320312737077985344) (lf 10805829789) (lf 10805829789)) (node (lf 5973286981) (lf 999900283486847014) (lf 5973286981) (lf 5973286981)) (lf 7584145509) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8486484164185122619456) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 7969903263730184568880) (lf 972891882211819656) (lf 972891882211819656)) (lf 1925227)) (node (node (lf 95118293049477) (lf 1080973871060746312) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8486484175180238897236) (lf 4228259887) (lf 4228259887)) (lf 14698586323) (lf 132507192107185)) (node (node (lf 14295408787) (lf 7822284264148849655836) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 7305604282303086018568) (lf 16711688377) (lf 16711688377)) (lf 14564368585) (lf 2105537)) (node (node (lf 85837127537679366701088780) (lf 8855392013067104190508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125908377215173) (lf 828747003898052630) (lf 125908377215173) (lf 125908377215173)) (lf 1153043565163249824) (lf 3195211))) (node (node (node (lf 872488965) (lf 1080949679992307723) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1053952271081635912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 7674737355146901635140) (lf 42336231399437) (lf 42336231399437)) (lf 1941613)) (node (node (lf 1695883) (lf 1026937272333533268) (lf 1695883) (lf 1695883)) (node (lf 7583703087) (lf 9150639020528540401750) (lf 7583703087) (lf 7583703087)) (lf 119311307415701) (lf 811091)) (node (node (lf 14429642899) (lf 1026906483658948636) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 8781397851398063046664) (lf 12953575599) (lf 12953575599)) (lf 122610245066907) (lf 3211535)) (node (node (lf 2214846491) (lf 8855491092258906521644) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 7453376400973216923670) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1876069) (lf 3359063))) (node (node (node (lf 11074183301) (lf 900819990092513334) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 8486529204579442917448) (lf 129204227498147) (lf 129204227498147)) (lf 6375989319) (lf 15906676909)) (node (node (lf 3288604689) (lf 1080983764853276683) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 9150666050922397696102) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 135804653084887) (lf 16712130791)) (node (node (lf 14563942549) (lf 8486529180390187106332) (lf 14563942549) (lf 14563942549)) (node (lf 141300197744817) (lf 7969876220142187741192) (lf 141300197744817) (lf 141300197744817)) (lf 14832853149) (lf 3277083)) (node (node (lf 14966579355) (lf 8486466144289054965814) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 7969876235535350530084) (lf 48933166964805) (lf 48933166964805)) (lf 131407143526567) (lf 3514795))) (node (node (node (lf 106507) (lf 1035933474257109003) (lf 106507) (lf 106507)) (node (lf 90673421238059478307602444) (lf 1026940568519524428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 101553901283135817486237712) (lf 131407411994831)) (node (node (lf 1812111379) (lf 1117021359509012586) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 5903624711100845686792) (lf 135802505339063) (lf 135802505339063)) (lf 66526426882121) (lf 1711431637323710524)) (node (node (lf 10671595675) (lf 8855301941074556616748) (lf 10671595675) (lf 10671595675)) (node (lf 13624729795) (lf 6494001588452941152268) (lf 13624729795) (lf 13624729795)) (lf 14967087313) (lf 3359031)) (node (node (lf 10805813393) (lf 8855337980866691924032) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 7674737338654227218470) (lf 48933703852041) (lf 48933703852041)) (lf 8121098343) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8486529200181396406336) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 909834889216999492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13355938164705535279146)) (node (node (lf 774704907479523466) (lf 116553870311435) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 9150611997831264501844) (lf 11879702699) (lf 11879702699)) (lf 14430134467) (lf 1153054011731837136)) (node (node (lf 14295408773) (lf 8486367050803601473564) (lf 14295408773) (lf 14295408773)) (node (lf 1556650) (lf 828750301493461000) (lf 1556650) (lf 1556650)) (lf 2040025) (lf 3514795)) (node (node (lf 88521223397517) (lf 8855401020266358947884) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276696404162) (lf 7231916392896497319958) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1859683) (lf 3457357))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 2483134469) (lf 2483134469)) (node (lf 3288653833) (lf 8412670170690432434248) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114947140) (lf 7969930297422576746566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742765)) (node (node (lf 1433759) (lf 1080980466318344203) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 8855473103149164445786) (lf 62126769446957) (lf 62126769446957)) (lf 972894631594852500) (lf 16510632146)) (node (node (lf 118209782145171) (lf 8412670146501176623132) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (lf 999920078253867162) (lf 3326223)) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 118211393167559) (lf 7305631313796454940698) (lf 118211393167559) (lf 118211393167559)) (lf 130307497435301) (lf 3342681))) (node (node (node (lf 188423) (lf 1080963975187660854) (lf 188423) (lf 188423)) (node (lf 15771984035) (lf 8855473093253559795784) (lf 15771984035) (lf 15771984035)) (lf 14027448519) (lf 7584211051)) (node (node (lf 10805715085) (lf 1035953265466703883) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 101166210785318) (lf 12416491669) (lf 12416491669)) (lf 135804653068487) (lf 16577781943)) (node (node (lf 12416458889) (lf 9150620974244193681436) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231119024) (lf 7969885227341442498568) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1826911) (lf 3522845)) (node (node (lf 8191210140627843104918) (lf 9150566945342316298294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436416071) (lf 7969786164642314584102) (lf 5436416071) (lf 5436416071)) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 1155211) (lf 1116998268757737483) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 1053967664244621388) (lf 130303739125925) (lf 130303739125925)) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 14161191059) (lf 1117024657037197323) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552431766) (lf 7231790284410349322248) (lf 855785096552431766) (lf 855785096552431766)) (lf 14564384981) (lf 17181802716)) (node (node (lf 14698127515) (lf 8412616112101741101100) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 7305793435686459179020) (lf 15235375299) (lf 15235375299)) (lf 17248805073) (lf 3440961)) (node (node (lf 12953329809) (lf 1026926274868248640) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125765) (lf 8781559997477323096102) (lf 119310502125765) (lf 119310502125765)) (lf 991335) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 8855392024062220468288) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 855785096081817648) (lf 119311039013061) (lf 119311039013061)) (lf 8121000009)) (node (node (lf 42334217805837) (lf 963880280748900424) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 1117019159478976588) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16174948497) (lf 7584211025)) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 6493929528659879837704) (lf 12953526455) (lf 12953526455)) (lf 136903762043081) (lf 210014103650366)) (node (node (lf 1286173) (lf 981879282807177260) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 972878684514615316) (lf 55531042054213) (lf 55531042054213)) (lf 14832771233) (lf 3227973))) (node (node (node (lf 1204363) (lf 864776894657298443) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 9150639008433912496192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 936857586492899398) (lf 129207314768067) (lf 129207314768067)) (lf 131407411962027)) (node (node (lf 81605370723245044590002182) (lf 126450682920971) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8486484176279750525014) (lf 12819226795) (lf 12819226795)) (lf 1744981) (lf 1153054011597390000)) (node (node (lf 14295408773) (lf 7896107269240841109532) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 828752500516749320) (lf 4362575901) (lf 4362575901)) (lf 12765570287955625000986) (lf 3326217)) (node (node (lf 88521223348365) (lf 9150566939844758159404) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696404100) (lf 882806692101259286) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15369789635) (lf 3244369))) (node (node (node (lf 9463472261) (lf 981879282806915083) (lf 9463472261) (lf 9463472261)) (node (lf 303113) (lf 8486466154184659615816) (lf 303113) (lf 303113)) (lf 1695823) (lf 7315693613)) (node (node (lf 1140957193) (lf 1035945568885194763) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8855473108646722584676) (lf 106114751766673) (lf 106114751766673)) (lf 52232775720983) (lf 991351)) (node (node (lf 12416376981) (lf 8855401011470265925660) (lf 12416376981) (lf 12416376981)) (node (lf 1441187619047702576) (lf 936849886690279432) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6241869901) (lf 3211543)) (node (node (lf 6375858207) (lf 8855337975369133785142) (lf 6375858207) (lf 6375858207)) (node (lf 7896134315035445444742) (lf 828753601639006240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 129757741613220) (lf 3490139))) (node (node (node (lf 1630343) (lf 105562176585792) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 981901273039798348) (lf 33538124898317) (lf 33538124898317)) (lf 16040714443) (lf 7449960527)) (node (node (lf 14026940553) (lf 1117018059967332363) (lf 14026940553) (lf 14026940553)) (node (lf 12349374612) (lf 6124949611188743929864) (lf 12349374612) (lf 12349374612)) (lf 9076798002144061571222) (lf 1693419988264583256)) (node (node (lf 972878685320429716) (lf 9150404810258172526636) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4765294659) (lf 6493929530858903093260) (lf 4765294659) (lf 4765294659)) (lf 14967070927) (lf 3326241)) (node (node (lf 10625612834976808796176) (lf 9150620988537844842550) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 909828290939273254) (lf 48933703852101) (lf 48933703852101)) (lf 1108012517094375590) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8855401031261475225664) (lf 15235080355) (lf 15235080355)) (node (lf 7969930299079227113608) (lf 7674737344151785357360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 991345)) (node (node (lf 81000834017453136398098442) (lf 1080973869248479239) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 8486466160781729382484) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 7583965233)) (node (node (lf 14295408787) (lf 8412535038512355262492) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 7674521149379438624776) (lf 136902151184567) (lf 136902151184567)) (lf 16711885013) (lf 17249018049)) (node (node (lf 18143888187405) (lf 1080958476085723180) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 7969885233938512265236) (lf 117111478853827) (lf 117111478853827)) (lf 17248690337) (lf 3260743))) (node (node (node (lf 1597587) (lf 1035913685262712860) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 981894675969966152) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 972891881070067792) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1071986469458493610)) (node (node (lf 1433745) (lf 136347495530507) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 9150611998930776129622) (lf 16040583343) (lf 16040583343)) (lf 102762974726246480931749908) (lf 974947)) (node (node (lf 10256777044239291965446) (lf 8855337961075482624028) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592311) (lf 828753600028393480) (lf 4362592311) (lf 4362592311)) (lf 122610379350219) (lf 3260685)) (node (node (lf 990879889489084556) (lf 9150611975841031946284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217785703672605851654) (lf 7305766419586253045782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504007331) (lf 3424597))) (node (node (node (lf 10000375941) (lf 1080958476085461003) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 8412697192288196706376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7449747535) (lf 15906726061)) (node (node (lf 2214731785) (lf 1117010363385823243) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 9150666049822886068324) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610110882003) (lf 974935)) (node (node (lf 12416376969) (lf 8634058096983858167836) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389089) (lf 7305766411889671651336) (lf 106115691389089) (lf 106115691389089)) (lf 6241755165) (lf 3162395)) (node (node (lf 14966595743) (lf 8412670160794827784246) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 8781397866791225835556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 6912794663) (lf 3277151))) (node (node (node (lf 13490069641) (lf 1026926277217255488) (lf 13490069641) (lf 13490069641)) (node (lf 90673421184014633310388236) (lf 1035945568885194828) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1712209) (lf 132507192090799)) (node (node (lf 7674638256168252833928) (lf 1117019160485757030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 7305541231908302716936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1777753) (lf 136905708208312)) (node (node (lf 1269787) (lf 8043645201829859950636) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 7453178237092054122508) (lf 13624713411) (lf 13624713411)) (lf 122610245099727) (lf 3457325)) (node (node (lf 12953329823) (lf 7896107289032050409536) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 1071957877524906022) (lf 48933166948361) (lf 48933166948361)) (lf 8121016421) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 6778363941) (lf 8634058116775067467840) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211803272) (lf 8781623053369664536624) (lf 972891882211803272) (lf 972891882211803272)) (lf 61030076604459)) (node (node (lf 6346382602072256233604) (lf 1117002667811340360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 9150566961834990714964) (lf 7449485359) (lf 7449485359)) (lf 14295916739) (lf 132507191877809)) (node (node (lf 1286293) (lf 7896071240443822080028) (lf 1286293) (lf 1286293)) (node (lf 2039993) (lf 7969687068957837836296) (lf 2039993) (lf 2039993)) (lf 16711885013) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 9150539918246993887276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 6493992586751244533782) (lf 117111478853765) (lf 117111478853765)) (lf 1153043565163184288) (lf 3244363))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 1080973869248512072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 7969885260326791331908) (lf 44535388872717) (lf 44535388872717)) (lf 7584194667)) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 9150666042126304673878) (lf 62126769446959) (lf 62126769446959)) (lf 121510330671253) (lf 2023651)) (node (node (lf 12282224791) (lf 1080949679992700956) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 7305676339897124077576) (lf 12953575583) (lf 12953575583)) (lf 122610245001371) (lf 3244303)) (node (node (lf 2214846487) (lf 9150638997438796218412) (lf 2214846487) (lf 2214846487)) (node (lf 113812943986883) (lf 8191246163922941165590) (lf 113812943986883) (lf 113812943986883)) (lf 107598678076771388835266596) (lf 3178841))) (node (node (node (lf 13221666949) (lf 963870384875814966) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 8634103157169387765832) (lf 15772000427) (lf 15772000427)) (lf 7449731143) (lf 1080994218402152620)) (node (node (lf 5436088337) (lf 1117012563415990362) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880016) (lf 9150666053121420951658) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 119311441649815) (lf 16712130775)) (node (node (lf 12416360585) (lf 8855464061865049227292) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 8191237149027105013768) (lf 106115288670369) (lf 106115288670369)) (lf 1810645) (lf 3326235)) (node (node (lf 12819095703) (lf 9150548930943806783542) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 828755801064947750) (lf 4899528773) (lf 4899528773)) (lf 127008828350631) (lf 3375461))) (node (node (node (lf 221195) (lf 1080969472745799744) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1080983764853276748) (lf 97318390292645) (lf 97318390292645)) (lf 12396716465226540220432) (lf 131407411994799)) (node (node (lf 1812127763) (lf 1117021358502264843) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 6124985639985762959368) (lf 105015642742935) (lf 105015642742935)) (lf 66526426865737) (lf 2105581)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 828753600296828940) (lf 14161600707) (lf 14161600707)) (lf 14967087265) (lf 3350935)) (node (node (lf 1319069) (lf 9150485886046581620800) (lf 1319069) (lf 1319069)) (node (lf 5436416009) (lf 7969885243834116915238) (lf 5436416009) (lf 5436416009)) (lf 7584145481) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 8855464081656258527296) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 936856486981271620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355929156955920744490)) (node (node (lf 774704907278172292) (lf 117656804573260) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 8855473099850629562452) (lf 11879702695) (lf 11879702695)) (lf 14430134419) (lf 1153054011731837104)) (node (node (lf 1745045) (lf 8855301932278463594524) (lf 1745045) (lf 1745045)) (node (lf 1556634) (lf 7231844327605877866504) (lf 1556634) (lf 1556634)) (lf 16711885001) (lf 3178761)) (node (node (lf 121506840682651) (lf 9150548925446248644652) (lf 121506840682651) (lf 121506840682651)) (node (lf 954873085387358340) (lf 7305703369191469744150) (lf 954873085387358340) (lf 954873085387358340)) (lf 7181475939) (lf 3490125))) (node (node (node (lf 4630618117) (lf 900814488306286603) (lf 4630618117) (lf 4630618117)) (node (lf 401447) (lf 8486457146985404858440) (lf 401447) (lf 401447)) (node (lf 100344827885064449117683724) (lf 8781587036667273412678) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7584194661)) (node (node (lf 1695903) (lf 1117009264881107028) (lf 1695903) (lf 1695903)) (node (lf 7583834161) (lf 9150621008329054142554) (lf 7583834161) (lf 7583834161)) (lf 990909030104334484) (lf 991349)) (node (node (lf 118209782210711) (lf 8855392004271011168284) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 8781442887394336833544) (lf 12819292319) (lf 12819292319)) (lf 999920078253801626) (lf 3178773)) (node (node (lf 4228112411) (lf 9150449851752004452406) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 828753601236353050) (lf 127007486189767) (lf 127007486189767)) (lf 129757741859012) (lf 3359067))) (node (node (node (lf 581639) (lf 1080963973643681803) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 9150620998433449492552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966989007) (lf 7584211047)) (node (node (lf 11879456909) (lf 1053967664244621323) (lf 11879456909) (lf 11879456909)) (node (lf 1507492) (lf 101166881873968) (lf 1507492) (lf 1507492)) (lf 122609976533143) (lf 16577650871)) (node (node (lf 14564139169) (lf 9150638988642703196188) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231119008) (lf 8191246156226359771144) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6376087639) (lf 3178785)) (node (node (lf 1318945) (lf 8486529194683838267446) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 8781442903887011250214) (lf 44535120453641) (lf 44535120453641)) (lf 135805189808295) (lf 3359083))) (node (node (node (lf 1269899) (lf 109960223096904) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1080989262411497548) (lf 97318390243469) (lf 97318390243469)) (lf 16174948559) (lf 1080995317913600174)) (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287311014) (lf 7305577260705321746440) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 119311441764553) (lf 7449862207)) (node (node (lf 10671579283) (lf 8486403088396713525292) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 6494001592850987663380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 14966988961) (lf 3473729)) (node (node (lf 1319057) (lf 1035933474257207360) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 7969930279830390702118) (lf 110514274869385) (lf 110514274869385)) (lf 843849) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150539929242110165056) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 1071957878195994672) (lf 114912455598217) (lf 114912455598217)) (lf 991333)) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 1080992560946430028) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1080978823360086160) (lf 7584210993)) (node (node (lf 10182981046450943836164) (lf 9150359765465805717532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 828744803935240200) (lf 1515703) (lf 1515703)) (lf 14564384969) (lf 1720439936224313406)) (node (node (lf 18143888236565) (lf 1026915279751970860) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 7305793440084505690132) (lf 55531042086981) (lf 55531042086981)) (lf 17248755921) (lf 3162439))) (node (node (node (lf 1335435) (lf 900805696441352220) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 9150666030031676768320) (lf 6912663591) (lf 6912663591)) (node (lf 981897982089117834) (lf 972886383511928902) (lf 981897982089117834) (lf 981897982089117834)) (lf 131407411765419)) (node (node (lf 1187979) (lf 131948912148491) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 9150566962934502342742) (lf 16040452267) (lf 16040452267)) (lf 48933972254741) (lf 974965)) (node (node (lf 1237015) (lf 8043681221830785957916) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7305649318299359805448) (lf 4094009373) (lf 4094009373)) (lf 12765570287955624935450) (lf 3178765)) (node (node (lf 121506840682637) (lf 8486529189186280128556) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 891813891356016662) (lf 1630279) (lf 1630279)) (lf 15369789603) (lf 3342673))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 10000343173) (lf 10000343173)) (node (lf 401417) (lf 8634040106774604464200) (lf 401417) (lf 401417)) (lf 5436465227) (lf 7315497005)) (node (node (lf 2214731789) (lf 1080981567373705302) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 9150621013826612281444) (lf 132504104607917) (lf 132504104607917)) (lf 48934106488855) (lf 8121147479)) (node (node (lf 14563860629) (lf 9150548916650155622428) (lf 14563860629) (lf 14563860629)) (node (lf 1441187619047702560) (lf 972878683709308936) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6241869853) (lf 3227927)) (node (node (lf 10805829787) (lf 9150485880549023481910) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 7305658338692754096160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455) (lf 3539291))) (node (node (node (lf 1122313) (lf 105558217064459) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1026937269984591948) (lf 26941055082509) (lf 26941055082509)) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 1117018061242564708) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 6493884492663606050824) (lf 1499191) (lf 1499191)) (lf 9076770979996205891734) (lf 140754200477912)) (node (node (lf 972878684649324680) (lf 7379562415175108132908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 8191029985643268849676) (lf 5033730115) (lf 5033730115)) (lf 14967070879) (lf 3162411)) (node (node (lf 1297071879269629968) (lf 9150639002936354357302) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5436416069) (lf 936849888703545382) (lf 5436416069) (lf 5436416069)) (lf 1108016365720617126) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 9150548936441364922432) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 7969885249331675054128) (lf 936859236700815496) (lf 936859236700815496)) (lf 925769)) (node (node (lf 95117487743109) (lf 1080973870792310856) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 8855401042256591503444) (lf 3288719403) (lf 3288719403)) (lf 6107619411) (lf 13577312605488510795824)) (node (node (lf 10537312403) (lf 9150404801462079504412) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 7969669054559328321544) (lf 16711622839) (lf 16711622839)) (lf 1777877) (lf 2105585)) (node (node (lf 33537319477261) (lf 1116987273641558060) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907571876035) (lf 8191246162823429537812) (lf 125907571876035) (lf 125907571876035)) (lf 1153043565163249872) (lf 3342663))) (node (node (node (lf 1597603) (lf 1035913683047514123) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 1026930672914759752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1071975470918910040) (lf 44535388921925) (lf 44535388921925)) (lf 1062978719843958954)) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8855473100950141190230) (lf 1450033) (lf 1450033)) (lf 102762974726248130400518164) (lf 974931)) (node (node (lf 10671546515) (lf 9150485866255372320796) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 7231871349203642138632) (lf 4362592303) (lf 4362592303)) (lf 122610379350171) (lf 3326221)) (node (node (lf 990878240020267148) (lf 8855473077860397006892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 7674728322658879438870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15772442819) (lf 3473749))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8855419050058031251528) (lf 11745468587) (lf 11745468587)) (lf 5302214727) (lf 16175177957)) (node (node (lf 3288473609) (lf 1026940568519524363) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880044) (lf 8855491124144743727206) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 119311441748167) (lf 974903)) (node (node (lf 10805747849) (lf 8855419025868775440412) (lf 10805747849) (lf 10805747849)) (node (lf 141300197744825) (lf 7305793433487435923464) (lf 141300197744825) (lf 141300197744825)) (lf 1810651) (lf 3195163)) (node (node (lf 10671579287) (lf 9150539923744552026166) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 828759099465662500) (lf 1646665) (lf 1646665)) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 900799099506311300) (lf 1026926274868150283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 1080981565829988428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 1204243) (lf 1117019159478976523) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 7969624018563054534664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 48934106603593) (lf 140754200232120)) (node (node (lf 10404098780955983101962) (lf 8412580083304722071596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161584323) (lf 8781343810401557757964) (lf 14161584323) (lf 14161584323)) (lf 1004422578034032798) (lf 3506477)) (node (node (lf 1319071) (lf 8412616123096857378880) (lf 1319071) (lf 1319071)) (node (lf 4899512329) (lf 7969876236634862157862) (lf 4899512329) (lf 4899512329)) (lf 6913040457) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 8855419045659984740416) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 891817192172601406) (lf 1663051) (lf 1663051)) (lf 13355938164705535475786)) (node (node (lf 702640716170477700) (lf 1117002666804314123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243499) (lf 8486529211176512684116) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 132507057660081)) (node (node (lf 14295474325) (lf 8043645193033766928412) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 6125039683181291503624) (lf 16711688377) (lf 16711688377)) (lf 16711885001) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 8043744281021662281772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 6494001593950499291158) (lf 125907571875973) (lf 125907571875973)) (lf 1153043564894748832) (lf 3375437))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 4630585349) (lf 4630585349)) (node (lf 2617548809) (lf 1117002666804346952) (lf 2617548809) (lf 2617548809)) (node (lf 51132727140365) (lf 7969930296323065118788) (lf 51132727140365) (lf 51132727140365)) (lf 7315742821)) (node (node (lf 1433735) (lf 1035944469373550603) (lf 1433735) (lf 1433735)) (node (lf 4362477613) (lf 8855464095949909688410) (lf 4362477613) (lf 4362477613)) (lf 990910679573217476) (lf 2023635)) (node (node (lf 14429708439) (lf 1116978477548535836) (lf 14429708439) (lf 14429708439)) (node (lf 106115691372719) (lf 828759097586614280) (lf 106115691372719) (lf 106115691372719)) (lf 120410684874907) (lf 3260687)) (node (node (lf 4228128799) (lf 9150666019036560490540) (lf 4228128799) (lf 4228128799)) (node (lf 118210990497987) (lf 8191264178321450680342) (lf 118210990497987) (lf 118210990497987)) (lf 130307497681061) (lf 3227993))) (node (node (node (lf 13221798021) (lf 1026920777309929483) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 8855464086054305038408) (lf 11745452195) (lf 11745452195)) (lf 7449862223) (lf 1957999)) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863632) (lf 792710508083281932) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 122609976631495) (lf 16712130743)) (node (node (lf 14563844233) (lf 9150611967044938924060) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695665) (lf 7453376393276635529224) (lf 141300197695665) (lf 141300197695665)) (lf 1810589) (lf 3375389)) (node (node (lf 14966579351) (lf 8412697182392592056374) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 828759099599880230) (lf 40136939708425) (lf 40136939708425)) (lf 135805726941383) (lf 3424613))) (node (node (node (lf 352267) (lf 1080969471201902603) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1117012562409111628) (lf 97318390292621) (lf 97318390292621)) (lf 12396716465226540187664) (lf 1080995317913796814)) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 6493920521460625080328) (lf 135802505322663) (lf 135802505322663)) (lf 1549287205854937160) (lf 2105565)) (node (node (lf 10537361555) (lf 900814488574951468) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 8781397853597086302220) (lf 15235342531) (lf 15235342531)) (lf 14967054545) (lf 3375425)) (node (node (lf 10805813393) (lf 954868679756578880) (lf 10805813393) (lf 10805813393)) (node (lf 5973286921) (lf 8191246172719034187814) (lf 5973286921) (lf 5973286921)) (lf 925799) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 9150611986836148224064) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 972885284000301124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407546245347)) (node (node (lf 253969) (lf 119852807847947) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 9150621005030519259220) (lf 12819243183) (lf 12819243183)) (lf 14698569923) (lf 1085498367919390896)) (node (node (lf 10537312389) (lf 9150449837458353291292) (lf 10537312389) (lf 10537312389)) (node (lf 12752076954) (lf 7305631303900850290696) (lf 12752076954) (lf 12752076954)) (lf 1794139) (lf 3211529)) (node (node (lf 86322065875085) (lf 8486484153190006341676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 7453277321781414592534) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7181492323) (lf 3539277))) (node (node (node (lf 2483200005) (lf 94563100622859) (lf 2483200005) (lf 2483200005)) (node (lf 319497) (lf 8855392028460266979400) (lf 319497) (lf 319497)) (node (lf 100344827939109294114947084) (lf 8191327255104513048646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194637)) (node (node (lf 1695919) (lf 1117009263874179083) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 9150639022727563657306) (lf 106114751783085) (lf 106114751783085)) (lf 990910679573102740) (lf 958565)) (node (node (lf 7896026205551422750854) (lf 9150539909450900865052) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 882806691161735176) (lf 864796144030826654) (lf 864796144030826654)) (lf 990912328639266970) (lf 3195157)) (node (node (lf 6375596059) (lf 900819986133090358) (lf 6375596059) (lf 6375596059)) (node (lf 127008023060679) (lf 882806692369694746) (lf 127008023060679) (lf 127008023060679)) (lf 129757741858980) (lf 3391835))) (node (node (node (lf 1122439) (lf 1116992772206690358) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8855491107652069310536) (lf 1417261) (lf 1417261)) (lf 16040730831) (lf 62129856897071)) (node (node (lf 14026940557) (lf 1080989263955099748) (lf 14026940557) (lf 14026940557)) (node (lf 1507476) (lf 855780694075883568) (lf 1507476) (lf 1507476)) (lf 135804653068439) (lf 1117028512710705334)) (node (node (lf 14564139145) (lf 9150666010240467468316) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231053472) (lf 7969903241739952013320) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6376054863) (lf 3211553)) (node (node (lf 35736342749213) (lf 8855464076158700388406) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973286983) (lf 855785095410728998) (lf 5973286983) (lf 5973286983)) (lf 1108016365720846534) (lf 3391851))) (node (node (node (lf 1400971) (lf 954873081225707592) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1117018059967332428) (lf 130304007577765) (lf 130304007577765)) (lf 16174948553) (lf 1080995317645164718)) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287310998) (lf 7674512142180183867400) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564384981) (lf 210014640652382)) (node (node (lf 14698143899) (lf 8633977040986658373676) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 828753600833699860) (lf 1613893) (lf 1613893)) (lf 17248805025) (lf 3522881)) (node (node (lf 1581217) (lf 1116998268757835840) (lf 1581217) (lf 1581217)) (node (lf 119311039013063) (lf 8781587019075087368230) (lf 119311039013063) (lf 119311039013063)) (lf 8121098341) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p28022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1a640c1a501b6025a621c77f0de5247623f86a4920b1e842384817992616d2409c0db0131204606f809890171bcc3bf83469013013c1418098900b0ab419f4803823232023fec0d11a591fd62258476876711441d947f380ca34f23f5c1b51a451fa60398d2480d3016403445b58d7e16d20b7c07502dd022e039808a82e301d40b843af80ba0eba1d6c05d0759021e0398086883b01e420e43ab80ba0eaa1d8c05d076104ae02d812a825b016c096412980b604a220dc079083502260398088811b01cc04644af8d8212ba256c6c1095912ae36084aa849b01dc126441f80f2107a254c6c109511f8e48e89048faf0c8c62147d38ffa1f5a3dbc80b10111dae405876a8f231fd43db47418fea1d02398c8030e611e0640187908eff1e043bf47718f021dc23adc7810eb51f163e987c48f631f4c3d8479d8fa61e723acc7d30eb11f763f987e28f371fcc3cd47d98fe61f623e8c8170fb91dd63ba87d08f771dd43dd47a78eea1e9a3e7c7cf0fd51f363f487cc8f731fa43dc47638fd21d8a009c80500251e0e40287828de7204c379480f90221bca404c8090de5201e40386f2901b203c3794715901a1bca009c715002532be03f8cae995b01fc6564c7180ca31c2213c081084d027603d809c813301ec04c422f80c608ba214c081085110b6040842c8467018c119423180c608c211ac0630469097603f825c878f01941e3413f80c204fa04bc07b012d025603d8094813701ec04d406f80be01ba624c07d1891060e03e8182879301941e443cb80ca0f2a1e2c065078932461b98c90990b01246424d578b5e00c23b6c7f30ed935562828d538daa1b9a1e6c065079935460e6856e9a9f19341434d4d81d2121a6a5c14305bd1d36401874c9a9300b41d14d47839203026a2c2050449350e1df84e69a83017c024806e8e6f119c2f440a58e6e029269fc5030b3134f6075845b018134ee075845d018134e63c3871c885702042154d378f121e4e40287929a6b01fc14d80c09a670b240604d3180b234c2675c0a519d604aa698c069000e0eaa697c063053a0302696c3e908e134ae07385989a5311742b74d27815e0b52215c45908553496019808a8e771cec0524d2380b204aa690c7210f491cc639880a49a3f0c1c17f4d1d80b200dc1f780688ea31d1c3a84d1b85421a023c2c7f50f091e3e3ba878e8e671ccc0524c83814a11dc64187309a330a8434d4d179a160d22674c20519d13456390872a99bb018c66e424b80ee092a689c323056e0d22688c30705bd343e3d387750e5d34360ff85989a171fec3bd47178e2e1e9a684c21305c5341e37987f910162022682c31105bd1c6e38d87b099bb0a7466e4d0386220b72680c8190f7f202c3df4cff857a0d12176c6c905da08f41a247fb8ffa1fea39cc73901491eae40587aa99fb045416f4cfb86220d72669c1f906bd205640b881519a533e622f80c08ecf200c3b34cf78ec21c863fa872099eb02042154729900a1ca2679cc650e0533c635e8cd318cb1bcc632881499df011402381ae8e2f029438b873a8e6b1cd4052478b8fea1e2a1d9c36909920eca676c08108b203023a3c7f50e8d33ae3a387f50e691d0e401874299d30aa403182f1045d1d4e3f4875299cf0fe41cf474f900a1d3a3c3c8030f0d33963ae81e299c702ac166473f900a1cfa670c8190fbf202c3ef4cdf80c60aa466ec205045d1fc603182a9040a08c238cc7190fe131d60258c7499b70e4c25b4cd988ce15ba106c20d0d751c6e38d87fe99af04e41804cd5822a058a669c6c50e05334636b8ccf86121baa666c2090061332e15e89aa9993081c0278224998f1b3c3814cc5822a33023b9c8170ee5330e0828cc1862a0b7a27fc49109fe32fe2ac8117097132f61888cbb823a0b7a372c6bd0dc91eb63fe87ac9973014c1124cb78f521ef640b87bc996b039c1664cb383f216623d9c8170f6532c616582c3018132be10782a704b932b6151825c9957205440b87ec995316f437c84b6994f1b04277848b0951329600c802d0739328e02a83a49943081c1904c9f863a0c8403f8207054a0972274c37309d1327664e85eb0bfe2a1264eca8b0bda2a0a64dca6b0c0e299a64ccc9916c20f6c5ad46ef8e161bba64cc3f107be2d6264bc065078e1b641e247498fd21d2264ac0b3017200c2649c6f30fae1ff4406420984121aea648c06508c20f12647c69b0d4a0a84646c46b0181128e07d84a299171ad435c84e499131c34377437186de0dc435d47c990061f22643c5170ddd321602f80e300dd320e40187a09903042c10b803098ff0a8433f44e98102118421344e389d21adc271458d8b1a161437d4c7d8af631ee2b986fa98f3139427186d918ed31ce040836d18e531de22d806507f20dac1e34c7580be0394203806e98e711642134c7188b610041e24c6f8936127463582dc98db1bcc1a2880910161de2635c223043600c2634c545083218e42918c678de61ef4632c817100d318e2a2864718c309ac62fc6f30eda1fcc4074c5d8d6e073c0e882fe98b7151420c852898b303ec08081aa98af11e424080c098ab1c04629c7f718a3205c40a4c4f8d6e31363858c4b861e146c3754c498202060a623c6b90d6e17942ef82ab045d25ce35e86c90dc92476192832712e5241648e83231209311624a84970061310e15d864104d5) (q (ReplayFast.packedGroup 6 0x392e1a6880c9c8f1c2c37d4de78b1623bc3858c4f116e39243608e4711a238843e187dd0f8a162c477870b00f201dc6f388eb1bda1bec47486330c9a203c1a688489bcf162c477870b1bcd391e3e187dd1c92391c1c28cdb11b5391e2a187c10f5a162c72388ee9c93162c47786f70a8237843e088a50f5a0e04723cca71aa62312627c5551c8a234425c84911c7223143e286cd0aba207435b858b11de1c2c62786eb10b20c5c439832d0e0539162a884930971162e2c5860711b5390e31b8dce9c83095471fc17b064138e603a80790912124c24888d1118a38762ae852a8b17162c4524ded8c6a387266dce1f0df5162e6f687f90fbe387c3df8de119b638e42a2854d0a92234441788b7092612e40bd86fb0b1606aa70fc07900ee18cc327864b1c3e23aa71ccded0ff21efc6f087fb19b61af470d87150df61c4c4398323109238d610f82e2869b0c8c1938873105e05ec16f81ab069a0c72719c63b100e1f4430d44eb8dba13aa716c6dd05fd37b666d88a51c5a38d46f68e3d116e15247198e39105d38f61c984be9c7307d471c4ded8d8a37b2719ce2d1c6a229435e8e3903fe38cc4398759064a203c71dc6331c3718fc70d4e399c6e18344754e378e1e11fc2cc4e359c5a229437c86f70a82155c6f0882f0f861f1c3e2879b0fba1d6c40e8e0109da38cc03c807300ee38d4475863f1c3a1104474837f1b0d38d6362847f0d36165c32b855b0dfd38ce03a807303ba07fc0ca832510e538b6362888b1c5a1b92718c80d0fba1872717c6b90b7e16f402b836f073938b666d84ed09ea13cc45b88c50aaa38ae24884b89c331f443b44cdb99b63864714c8b71c4315244524e1999b6048c704c82f0a9a229266dc10500ea01cc70486f119b6065c7154def8dba04e417f4cdb8eae382403a8def11a201e43de85291b8222dc2448de10c661bec3878cdb11d538266f788d1020a382470c8e2110920454417832510e61c4c37d85551bc2229445b87c1091a1eb425683870622389e46d8e23843e0b7270ccdef11a2041435e807500f201cc403880f0f7a1d646e081971c4d38266f788d10d7a01d403c86f91c1223ac70c88491c42201c3de8dc10a5222dc2448cda9c430c9c7154e198ca63882704cdef11a21af403a80791b8e19443f287dd10921f1440683271b82389a6f7c6bd00f201cc70c8e091bde23ac3278dc70ca2236c3f287dd114a21243ce8e29101938267048e190a9e041471186fb0e2621cc1928e2b822a20ba712c2550641388e35e880f0eb2153c03a8073032e20bc70a817b19e2156c29d4def9c321af403c80771bde201c3e88e229bdf382470c854f0d8a01e403b8e250f3a38ac474865b1c3a1f7440d86ff0ab614ec2ff88db0ca637bc4244e2b80f201cc325864d114a236c4248e2988820c9c1c38e27905e048c45b4e2580f201dc3f28e239c3a23a43258e218bfe236a704c1050d8a12242498499116e23142788e090955387e4748e1d8cb6186a70cc6330a9e386470dc8eb0e1e1bea70cc63f1149385e2d186289c2b0ca4709c17b0639384638981f906b9383e2d285bc9c1b1f443cb4ca9872632a2705c117105d38263d887ff0dc9381e3d684aa9c0b18744744e0386520c72700c6c50dc937fe2a98dfd82f614ea6fdc7110df537e62d385a5006137de3e888069beb124c29c4d33858234ca6e0c5431b8137ce36386e51a17342c1a34df183ee07ac0604def864e05ec4174ded89da1b926f5c2131bd3048c1714de78df6371e3198dc69bcb0aec1374de38a8a229266dc60b0bfe222c46d850b19b5378603a80790a82153c2aa88d11b8222da6efc2550c55377616386a49bb71d6c3794dd98b4616fa6ebc3271092375612a831a9ba7081c12e4dd191d2236c6e7c07900ee37126e6c21504e1372e3fd86e49b93117424280c09b8f01e403b864f0c92236c4748dc58b3a18726e1c7130df5370624685289b7f0dac1fd83c49b7b014404b4dbb8b5218a26dcc0c9086600f40454db78aae06c26dacd3900d136ce150869508be19ea299c533189136c62d4867c9ad714642cbc5970dee16420e0c0871ad6078a094c1c105d204a26d7c4990a9e158c29c4d6186d613746b04dad819600f421a808a9acb192c6b24dab85a202fc2434da98b0e1bea6abc5b11aad369e01680fb079a36962e885d70d75368e28f856e9b430ddc1ba86ba990301346404d9f86e20e726cec45b078d366e14080989b330a7c0738351059935f606e8d7c9b2f0b44388835c9b2b119c1e64d9388961cc26c8c06103aa03026c7c03307d210d46c6c0691b1734540444d89809a02626a5c14d1a95361e2d185bc9b0b0a841664d4780c2351a6c1c045012d1a6634c86970df5360607384870d2e16326bec04f1af9093600a809682df1134398400f852e1d343b3816f001e09320dec04d012d05be0de816e9aff0cd40604d3b853e076469d4d7d84fa02626bdc1d9191935e633f867d1aef16a43174d7586ca0eaa6b9c66b018135c607b813e9adf015c1ce4d6d83c602246b5c7290ebd35a61b883a09acf152437942f985f21aea646c2ad191935962d1862e9ac719243174d6188ce0f126afc0f502dd357621a80889ab7116c1e24d5986d60e7269ec02f073d34b609587430e7933963988ce49a4b0ab433f475182561d440b84d2386d60f32649c46906d6) (ReplayFast.packedGroup 6 0x1f4430b4e91871e0e5c0184d4980323522747c6450646085415b82729bc70cb46f14e8d8a1e3912745c051013935de040807f1aed18565ea8be50c2a2fb2744c6d31d0f1c343744e8587261042741c10509553a06040807d0aa614f273fc1ff06c139f60ff835c9cf715247344e798c9e1bea73bc6570e0139d6334869c9ce701ec03f8e5d8ca63972738c50b096d39be03d807d0ab2048c0d74e6780f601f47334e6d820a06ba735c5550f9f13ec71547398f9e1ce2734cdcb0e29399e2ab81f90359399620c85229cc712342554e618832187272fc7dd0c31397610f82889cb737dc30c4e599af218b272bcc650e01395640687190d1d394e64283609a2b1ec43ff89728fd300cc0348d150fd1394605880a705a1381e70387149bcf379c2544e4f8546082c1184e4d853a3922725c0510131083e35d820f06413926102823086ab039c1aa82cc9c8f03d44774e3b80f211443984e3982320b92714c04d04ef037413b80989c4f1b2c3804e1f83960302705c0e7039a0302704c4690795381630285ff14b537f62f985f90bda295a40ac8150fed378e191834685df01841774de1893237f26ebc59d0b69228666180c100fa0c8243ecdd710fa0e144504dd7870e0e044434dd18d7a25cc1918d069b6b0c8c15d8c6c9a0336d41d547bb9a021492358c4f90f761c92177c06509c50bae17586b105dd373e01984310111371e290841a9abf06ec6af4d55853e0b32675c29f067d330e03f82a5018123be02d8cea91d7015c018424b8406098c12548e98b56236e36d86ba91a3073c07e813e918b119c1e5443d88c210f245bc619114b0ca4439c249063521663e2881d0f861f7432d86170d5a1bfa16bc4fb0a020e72140c28101ba0262167c2d7015a0b3a424c331063520be2c985950a32121a410c3611a7616623ccc22717bd162e28d85570b2514ae2aa86fa874b15546e1434d8aaa12da0c9c07300ea162c477834d105e23141d287e70fba1d6c40d852b064a0c9c43988490e1a0c4c16e82df020a064c0ee835d06c20ca4198827f058e21643cc88eb0d9e23a4378c65b0e0114ae1d2852b0fc90e961d2834d105e1bc419388d11092387c3268dd0874b0e94295c75911490e96462852b074a22dc360882111a2203a410c52b10412296462834d105e162c477807500e62292410c6f1118a0d34417858b11de01d403988210f8e1d6c452ccc3032d20862c588ef0e16378437d43a58b1623bc28a88210a560e9445286430c72236c47485a3072616f2410c52b118a2344407852b0ede01e403b86a910423812468c34d105e162c4778325064e1e64439884911d20c4c6e78e26918b0d3470448218f3201cc03b86bf11b6168c2df8213043e09c44244799869a20bc2c588ef104201c4192832710e621241898dd704aa0b7c16e83350642014c10b80f90062060c2d784250c5d14ae1a6882f0c66387c46d88a50d7e373c2a688e9101e19341938848869b23146aa87e5069a371c475434d9aaa1f9446286330a56236c35f85570b1623bc3858e0b069a2344410807100f201dc6f688e91bc61934407884906461e626aac8c50c66155c705834d11a201d403c80730f3a1f146e088b71c7212dc452837f0a8a110266dc5571c8d23162ab8e4c8a57155c2c588ef0e16382c1d2834d11a201d403c8d55118a123c2ae852b0f861f7466d4e21896e386e35c85bc9c17162c28d88ee869b04541a6488b854a0cfa21fc493096d0d361a6858b11de222c714434d8aa6162c477843f11d61c2437d86330ca2193c6e3884911b61f741a686bf101910fe2a98e4d1c1618cc2c588ef00f201cc03b843f11d237b43ee888b116e1b0440688a5069a110442483870ca6236a445c50d1c8910fe319858b11de01e4039864b11b6229421f844108de0e1c44588b70a2e3912705c63300f201dc3cb879b0fa237b470f88e911b6193435f8e4b1091313e32486fa874b162c477870b074910f61b983c6874b222c2c588ef104201c4705843d10920e941938323105e1e6643981f9062616642c983611a760d7221ec88b1c1610f446d86eb8ca61bea21ec88b1c1601e403986fb0c66194432688a511d623a41c1843c874b222c70583a50b1623bc62788db0d7e19143cc88b71c420e1470d8de70dd51e6625b8e390f861db43cc4e1b8b160c544774c4f8b1623bc373888b1c160e9435b8c4f0df612dc70f88b70fba1b04710880c9c17155472488b6989f191c45246eb994e1bac36a88c48f33191403980771b990e9662788a50f320e942a68e0a9c1b193c352443d88de373c706843c874b313c45287991c3612d41bf807900e611043cb879f0fa21d6c1d2839111b6373c4748e3b109219347264e3b820a01d40398e3a874b0dfc4528c4f0f3212d402a839f074a393271dce3b064e382a726c6fb0b161c2c4774e3b832e382a70dc4b51c75328e38486fa8f332294627805506fe222c03c8073116e328c1ce8e490a920db41d287991c3611023ccc07500f21e643cb87ad0f7a329c6e088c51b5e23421d2c07900e618cc70f8e0d08810e6e1cd801d074935361b6839c989f222c62788b71c92162c477870b1a9a1bea6f3c7b1101d35364458c4f116e392403c80751bce37044688e210b1623bc38580730c6622941c084410f321e5c3d687d1194e371c46285631b5e163c2c984591a99))) (q (q (ReplayFast.packedGroup 6 0xd5c2bd487d830a063404b8aec8af70f3c0118015073a2c221abc05f00ca01845858237020a0f3c05c8023002a0d5c58f81b50af616042c3850f0a362bec1ce8ef5169e2bb40208af310fa063406385bd03c6168c3af84290e522d5c219808895f7184430788f88af70d5c02f806102c50d5e02f806500c22c2c2be858916ba13145ad423780ca017c11b83570af62c0457d815915f92c062bd835700ca017c5804b0980ca017c460c8c1169e0f9c5ac4afb80be0f540ac8afa96033bc45a04aff8b0e02e40548ef5090d2be603280630db21792579c3cf017202a4243864f10f92bc6030805f16120f4458648c187b63baa43ec3cf10f922c6030805f07aa2c2238bc5870b021bea2bdc3ef0af51646133808a8af70f8c1ab823700ca30640ac8b8686af08dc2bd835707c6017c1e78023002a0e74259806115e2132416b850d0c22232a23ac71708e90d5e032859106ae2e2c032805f07ea2bf21abc35702b208da42ac65d065a389a2c8c237079e16042c84357879e008c00a8357073916466008da886af017c11b806509662be41f18b82846f0f3c011801506ae08dc2c888550aaa0e7242ac06500be1ffe3ff8b4107da30623ffc3e107a62cfa2c8c23706ae0f3c032805f170a2d1c6138e6307ae307a11bc3570a8215ec2ad82ef0a9e15545798315060e215411b855d116108de2bd855b05de0d5c2a0854f0aaa0f3c0118015073a2bcc2c88315060e215416d806300be122c25587b10ffe2274455838116a62fbc11b8bd2913b1b1c3724855915e23044658855113a12344b983810e3612a2579c31517ee22bc27a88ca8b23019402f8b01171a0f5c5c443578af60d5c5dd8aff0ab605442c8435795e60f8c579806500c60d5c1fb8bf486af0d5c57980651722303e1fb8c0e972308ec579c06500be2bcc5a083df168d2bce2bd8af3172130361ef83eb169d2bce2ad8bfd0e1e2bca5c8c06500be30321abc06500be0d5c5c88c0d95fa0f7c5804b9186ae0f8c03283f717192bfe0328aff17222e341f98b8a97230f841ee8b9095ff019402f8aff15f90d5e1e7806500c2017c1ab8bbb185a2d045a383d3181a2cfa616c0651dc93036600858d02d12eee0328eef17760f841ee8c2c9777309c1f98c2486af019402f83570bce2e3c64c43578af62eec1ab80b701521a6416a4bf387de0fdc61a4bbb8ab62bce0a885928bcf0f8c032805f193115ee5dd83e315e6179c5dd857b079e01945f98c0d07da0fcc6198ef71849303603283cf184e30ec1f48ef718692fce2f38bbb17e615ec1e780650ae630fc1f78c0d186930fe1fb8bba981b1bec600c0b901523b8c2434bfd879e02e4054848697ef13cc27788bc97e701945fe457b80ca1c4c3878bf307c62fdc2bd8bfd87ee30fa5fbc065113230341f98c0e97e7018c5f983dd07c208ec600857b17f92fce032806304762fdc2bd8bf29777179c032805f1776326277bce6302a21662777c06500be2d045a383d916892eee2f38bbb079e02e4054806500be121c77783df07d62d3c7718c7c9ddf02a41e780b9090e15cc2bd805f00ca2d6c1e786fb1dc63bba77ac01510223bce32886fa9d9b06d40f34e638046005425a839c9777017c0328b5d07be2d8a2f3caf300be2eec2f3857702b22d2244cc0b701520b522f3caf31776398c1e7805f0bce0f440ac850f1dbe2cfa2f3cbbb00be179c579487d90fa22641c188b29cc72eec7668af29853150c7314bbb95e63bcc1eb83e906fe01945dd857718512eee0328bba9de72bcc1e780651de615dc0ac850f1dbe3a1c60e4ef380ca0f8c614c15918513bc61ea8b3e977705645dd4eef87aa2d4a776c6dd06053b36032805f02b22d025f9c06500c62fd47668bf2971f0fd41fb8c3a95e7019402f8af315fa2e3c1fa8b8a971f2bcc02f806515fa2e3c1fb857717192bce1f18af29db339142b74b0380460054287839c95ff2c041ec8afe95e7017c5818af91db22bcc0ae8b0107b215f457f4ed980be2c0c03081dd02c615dc76c8afe80171e343c587490e6a002c0954eeb87aa2d42774c5a10b7d3b9e35c86b509cd179e0ac8b448bc7179c35a85e29dcb0fdc1f18c26977730945b8c3d718392dae5b58bbb03162dc25b5c18d030e2daa75dc6d91d753b8e01180150c9e0e7a69bcd3708353b861b4841a9c8f06ec7234edf804600541ce4edd8aa21bea76dce8716813b66032805f07b62bf276bc64f0b793b5616383609d0f0f741f48c18861b1b5c1868e869da7122c2544ebd8dae0c2475e4ed1857a0d22767c86b057a231a766c06500c6017c1ec83f3166136c62f28db10bcd3b2e1968cc71d930d14763c77f103d3b162a9817b03552c66032806307c608fc5f94b17962e08f458c4ec3847e091c5e14ec184ea0b3275fc5530df52bde57b823f16f93af6031806106013aee03280631d7316842f24d318e461e341ee8d309d6f0d941e983aa9d6b11a41e34eb3815e02b43404eb186da109a757c37b0d751a8e29a84e88d3f1a7c37a86a28e73036403746678e72199a756c80d0fba185a755c7dd0f853aa62488ea78dba1aea752c495073d3a8e2ab85949d431bd46694e9f8396330a74bc3271d2d3a7637c8d89835a36240d54e9b8b4216f274cc79d0fb535362df85bd00ae353274bc647010a110e406879b08853a5636e84e09d27196c6eb859d0faa) (ReplayFast.packedGroup 6 0x25a77dc93f0a9a29aa77cc32d068d3bde31c863714fd3bd606f80969de30ca41a24eef88b210a2775c6d90bbd3b961b9846108513b8e0c183209dbf0cf418d4ead8b3a18dc7564ed98282138a751c55d0a453a5e366855d19e53a4e05e833e9ce317fc3008a609cc7007c44a4863803e218a657c32d195d38760b681ac9c2f1ae42ef4e05893600c268bcd170dc9371631b8dc49bfb04e45974b6b8d9e0cb438047db8f621f6a30ecb6b0d521aac30e8eab0a512dae4038e310f7a2daa6fbc49d0061378628184e09bb31ae435a84e09baf073c07e81829b5313c47344da782da0c726c7c5a11b1d366e19e82fe9b1f1b4c2ef4d838062360624e86ba9abb12346e08cb7996e12a2698c77f068934b63878594963f2c7c0b44815902a1b92685cded0cb633663ee881b0e0132be6858972995b071c0604c998c6a2b32646cded0c6a37da643c2a70d3d209e00f8826987f007c43f4c2d8d7e18dc2ce8e3098331b147344c0f95aa18f45654c01854e19f25fec54d1d2d070606381c08cf3119433c4bf781a234c25fac6371d252fce06681e2963311a46d34aed8c6e2c622c8c07b15d9066e326819a807700ec2c84bef87c62fca42cc63510b1162e0fa858a97a717b47024bc7819635725ddc48f1c392476387891c9773032c6c747f581aa1fd21d9c05d07652ec62aa8e70969b15445a6473d888e1cf2083c1d301e100e601c8106975f1c4476a4b918c6e375a5c7c32d198d2e362a98de09717193c6ec4b8981be366a5c3c70b190d2e163258e16970704546884739808a1ce2299c1d30a652dee3128cae96c72d8c04c801b003a097405f842896d71acc2944b63815a02bc12e802f08512d7623384d11b7d1e7e22087710f3d212e5ae88470c96212a5aec6530c9a23725abc50b0b1d2d560fc8ea2969b05ec43e4b39840a08ba59acc5f04dd2cbe28384e2846b0a7411a4233840a08ca593c5a30c9616fa58fcd7102d52c7606f809a9263150c4984b19870e375a58acb15163218fc31e8a7a96332c545648643150d2c5631a86390c6e29f2498c54b0a9224c2589c55509712c3e07580e70b2d2c3636e86db079117d630085f50c162b1a585c6db0b42177a584c60d0bee297257fcaff19312c0e07182d496030c8413a8c9e95ff0f8c5c74afd8c1e183452c4afb953e0e1c5424af38bd618042ff8a5c95e329646fe8a5295df135c66c4aed80be03646464aeb81b2360a458c207044921f6249853a901316b4018474186d6356a39fc7110d411cf61b3842f083519e631384288cef082c65645e78e120c543744587859a194416a457b8aae0d5e3878ef28523075419f42378cee02fc33c419b84aa0a1201fc29d0461007e0cd801f007e08dc030805f020a058c1e7829107c201841ee8bb907ae2ec4600858c8523018402f83df161d066e01f83e30336007c01f8717079e3004458419b879e00fc00f8b0300c22bc41eb83dd175d04a62a1848d0951027e37f8c530dc9007e04f801f079e2c0a078c5350305027e1ab801f033608dc01f809f0af60574094858701e215dc287829115e61c5a148c1b500c6017c5978b3916aa0a4406984c908a623ba2c3c05f07aa2c72094c587079e04a22c3c07300be0f54575457b86ae2c2204fc357003e2c242c0869917f9007e1ab801f07be00fa00fc237020a018402f8163007e179c11b803f01e202d4054805f003e00542be82ef16c6070c22984c9013e1d2c0fa87751052158428f8183162a062c04b8aee83370d5c02f803f03360f6c5a2435787c600fa0cdc19b0b12017c11b8105034f01840b3409f83861324095403f86ae00fc03281a7013e0fd42c48c2486af08dc03081a700be04140b341a7813e00fc03281a706ae303c1ab803f07ee0194031823b17e90d5e0ae809e86930aec1918348849b0fbc1fa8c32834f01941e780b902ba36045c7409f807e027c0318065047e2f1a04fc1a7013e2c6401f41a787ea00fa0cdc237020a0586030805f02c1027e11b809f00be04141e7806102c604a62c08afe813f08dc082806100be36dc04f81630a36184441a409f816a061400f8065046e00fc04f8b6b0306153c0c68105079e04a460083ef16f504a6030805f0df6161c0b1409f830a02a4126403f80ca017c11b83cf00c22d0458580f106ae00fc5ad809f163e06d409587470ec204a45ac8581034e031c0cd41a78b02017c0328061161606d40f1818d03372bfc576412980be01940308b0b036a03c409587470ec202a400a80d510fa078a083c18d018e022204fc06500be00fc0ae8b5a807f017c03283cf0046005401f84a5094e0e745a7403f80be019403084ed020a02d400f857b013e2bb401f8b130306066c0b1403f80be0194082857b013e2bb40548015012e017c0328061161603c40dd812b0e8a1cfc3a7809f15da13b408280b9030a041c0b88041007e2d3c5938eb116ae14845ae8163015220240d3857f0df5027e02f806500c22c2c078809f162606ec6968afc813f00e402f806500c22c2c0788063166202dc05a801f03060614083873d0e821d0c395812902562d3404f81b50632021c58f8b3504be09841aa8b3a8af713b403280611c8a22bc2b184e286af08dc02f806500c22c2c1e784c106ae2d642bd8b5b098a0f945ae8afb169d2bf601c818b020d2bee08280b9016a3b6476f457b8a1e)) (q (ReplayFast.packedGroup 6 0x2e365358aa116aa40542ab8b8d03f21c4c69f4b8d96aa2a5420c859d0d7e281c1918b8d14820e0c4068e310fb21e6c7d78b90971b2d5454a84190b3a22f435f85570a0232347568e311546195c33182490e1e38dc54f831b0b1e07dc0f583bf0bc615a4060822d20052d562b18b8c8a131c2c284456d83ea1662269c56d157e12342a1871303f2155c5aa85990ab613342698501041e29840b68cb69ff33fe40944fd78d9e0cb48104f039352331467e90091fae405478190110d7e408c6ae8f2b1369408e4c78a7113fe0c8c8114f03a00a3c0a804c6bf1522265450383231fae40548048a949f7f3efc4034e838f563a0a811c5432011407e387901ea043196c15d8ec8a03f155c37d501d9c3209ba80dc7930f4540663699018996f0e1465b85249fc30c8c7f050198e16145c37347bb8d9a157424787bb0dfd405e057856ea02b40542a1854514d5405654a854914ed404e1c28a369e572a845128a8906463caa781caa71e0629da808c48d091e2a42804c55d20113aae7558c5aa01f22941a2500d8e2232c41b04f758a8a3dd2805c6d90d7620262d58808a013123c4078e970f8a0ca46d38524a00f3d440184e2b8cee178a27ec4911c5612f427e8057073e00bc11248158d8a20522b6c17b0ada3d327d6c3231f59401650c83231349400e19f82ad0552178a2b6c17b005e154c5c684990ada10a429f5001877e102a7efcfdf06893ffe24d85ab1e853ff624d88e89ff7191431b89b49fd31e043934fd984263f4a257c3871b8a3fa42574f3786463cda6e2c6bf1b8909ae124826a95db3f645c847db8fb62bb27fcc7db17213c6e196865b1e353fde1948fee972b08545ca4ff5814a1f342b04ff3877e178a7f8cf4f05f93fbe366848f0aba1eec3814fed88323a8a7bfc02b1efd33862ae8b8e8e0b3f9467087049fd71c24625c6d718953fa60828d089fcf084c16e45058a0a1bb2399c7330f261cf266cccd91fcb167430c420f841e3d327f1c2bb16693f861c28f289cbf20342ce8e5e9fbf1de43b5826a9fbb37047edceab0c2d3c1620c843a9b8b3c1438a4d5d88320e1c0948d5d0f5e05b43ee8dc506413c0e1c38f8693533c0c4d44fd98f7a1f52793c63b1e4d3f5e0bd8fd5993e3f4e08a82e298ab31543724fd1856e1bcc6368771065221cc1354fcf893631aa7e6c49b076e0df273bcc511ced3f2e08282e29cab0aec1918e5499fb0c4467e4d139a261bca7e4c49b0d753f1e0828d049f8b314445b4fc186463f027e1c30905bd3f0632d82bb1ca93efe3de85249f0319640188f81016e385a7dec11f1f77088c1714fb98a3a0c5e18b8c889f6f01440d74fb58cb62daa7d9c30f0dd9222e190888b06393ec63658a449eb3072c7ac4faf84c611027d6c2b71d953eae10285e49f530a6c18d4fa7846e301a7d2c4630851329e1c08ca69f4716847cc4f918db23e427d0c2ab045d3e7e1df84129f3b081c7bc4f9b8b4217027ccc3bf1dd536a63638da89f2f10c43474f958c9e3ba27c9c64f0b893e461df85e4902706ac40981ae9ddb04e47764f8f891a316a7c6c01b005e0e727c5c5a111b528f62fd8611147931e60a08c789f130adc1a24f878916379a6aec5431ab93e067c38f808cb301f40138f4c8b3f167c32c86189cd31af47344f87816e09727c2c1cb03553e0e03e807f063d3e060188f7f82ee3d320f9c1f3036203640b14f7d8dca1b2436389b89ef702fc05782d09ef30a6c12e4f7786362dec35d4f75900e1ef462d4f7386da10a27b8c5a70d75262e4c586390c7618d44c648b78b3e198c45b8e26936726cc31d8635136d3dbe7b786390c76263a7b7c9b50c8e2a227b6c559022e144c25f4ec99d921c02646c4190a8a3234406880704921f74628831b06523d7a7b5c5e50bc23da623483c49ecf076418e4f4984923d227b2c55d0dfd3d8e155867c9d47123c7514f618d9a1c027afc65b0c2e1ab43804e6d810639b27aec6fd0d1d2a1e1948c6c86f70dec2de49b395aa19044da498b93162a1c32389b2931718fc320898a8c173d742ff860b14a93d76564860514bd025602680949eb7195c34e4f5980de05a27abc29d0d393d562cf8ac69ea7276c1968a189ea31b6c2d686ba9e9f19dc18d4f4b8d721adc7a54f259e4a03e41904f4d86420c74152825c9e9708ac2f44f4986520c7a1efc3f107d60f7c6194f478aa2124c25b8e4506da01541cf4f458c9e3a6a7a1c6d90d753d0619d831a9e7f144c25c4f3d868e3b1c6634f3b8aa2124c02b805309793ce61968c6c9e6f0adc6364f098cc63c246708e268b0f1a6c2c3869e9c2f0cfc18d44e19c2e138279ac6450f6d3cce2ab8ee29e6312342458aa69e5f08bc2f44f2d8c863cae1c38de69e5312346f34f278646203a792c3211dbe060a791c16d06413c8623f869e9b8b09246e24f1f88fe35aa78ec5491019346668c86a49e373b245b54d1b9a361a926a9c6db0601344e3bf8d128a1314246a94e9589323a5278cc5370d75379e3608de69e2f0ccc4504f15914a1c02789c32906353c4636c83bf09c13a662208e990b693c3e027809c9e1b07fc2c94eaf86f23aba785c80d0fba3c22781c6371e053c262cf86630c2d3c1e23f869a9e0b1f4c5764a7b86620c724d4c9a90c8a190c4c549a99352191c53d4f038c7618e44c34f0198be09c277fc085101e1e742204efd809e) (ReplayFast.packedGroup 6 0x1a9c380510388b60f2a880d101048608e45eb5101979e08f45e54c398b1e03a42c94bfb8d82152c3db4bf198722fc42e48bfa987317342e58c38a1fb43f487fc5fb0c0e183456250fda1f243ee56685f7158d43e62f8860315a543de3048acca1eb0b6c1b04035806a01a2879c2ad0cf943c60198086a1df03d409550ed81ea05c2875c4630a6a3ac2874c4631d61439e28f8182a1cb143c2c950e3898e13da3a0c3f90e81438601980689ee71b2436389c088b311647b950dd8aaa437286fcd35063543762878598a1b7194c2de42a381aa078a105c20b054608ba86cc46106e60f3286bcd4521ab0c14869c05305bd4346200806ea19f0a846938c7ea19b0f64238509f8c96427a865c54b1cd1432609c81688dab111c23945058daa1412861d0c30061431e2ad90c58aaa11fc3878b56a0c316ac1e085e49c5b0c1c8308e2ca187042c16f50c188c6109a77cc3251df139160918e44a17f04540f950bd988a12da85dc1ed06720d6285cc30505bd230e10f88c2a16f0c1416e50b5858e1c441af504b80ae412a716c3071c59397e35f8e5ea16719446fd506989e241a470050b180c20c7407e8030a15f2b2c3218a889d6f114c75b50ad8892131c75b50ab80fe0a8c06050a9889e0da41d550a781e606cc0b84d8d87da10cc6c64bf383722fca852c0fd020d428e1b283d3094e0e22850c6271801427e2d1862a90fb154443e509d8c4210a284dc5a91bbd42663c6874902553cfe2ac81171e7d425e32b809ea12b0ca46ea50938ca21c44163869c9da7152476950698ff21eac7694fe18b4201940318fe09bbf19346ef50578bb6409a5fbc44917ed3f9632490569a6318dc69845918c6e3f92064c1d90b2100ee064803a8b171c2c2c54d018ca641a221fc551087d313636b8c4c8017016c00547eb87d200dc034400597ee0f743a487eb0022001468050918092333279ac6bf1e69423e1df8507082542362a28714a1170af46364ca78a92329a844c0550739421e0748cf8a10b143c58950838542382a68dcd1b0d3542068408ad50c7e2a22840c6350c722a2a83fc05100aa06a283ec0bb017a19f281ecbef207a2d4a83dc13b06014196018810902ee1274832507981b2026283bc5a5072216f283ac5c50b7e16941ce4f298a863ca270bc6c51c2d41ce2ec86baa0e307e46db506f891a12b2836c55b0b2541ae36d85e4a0d3169c10c85bea0cf00c40bb831c86fb126c1be50658266040a7e4c6dd1f91418e18e81cb111541861028cd6a0bf17ec4f8505d80de058a82dc1171d1941661c884950979415e334862a9b031b646c050498492412282ac07d00fe0c82825c0812095414e0bb810f035d414605480b70599413e2f18f0319212f1e05f8bc6a09b0a6c150862a9ceb35345c24ce38c9e39d25c6c323171a207a609c0bb19c52fe67598d84978f02bc1664b5f807a2f1a11dcbf916be08ec609504b86da00c2809c3112025411634e847d20893f3e1bc84269d4f3f3c7535031864640c27e7d0251f9d3e261918f88a02f02ac80b50498cae18aa70bc6cd1c2d38b609c8cd71c5a411e1548230a08b0ab4340504388ce0f1a723c4c91c8d41062128b84a07f087c7e9503d87aa2d6a7d2cfa50a7d05d60ba853aa077193c80f50398bf625f281bc13503b540d6635810f05bd40ce3238272a0630adc134502f8b7e16942d382e3205b043c0184c198d7a3062815c051102140a60eb8168a04f0aac1184c558d8a315204fc6c5013d409636e8d80a04715646228031022212e2810c21f0515335e36e8cd6a0270454172501183ea165a804c0fb0d753f8636985e4966f3f845eb823f166d40065848a5b0bf6298a7fcc09103593f8611e8fc1848e2cb27d7c5671ad539ee35e84f11cf53e0612a8e3f0b46193412a862b0c5e1194213836d043e170a6bfc3331afd3dfe2ab8dc2858b024416282869e570054011805f00ca0e8c2084f17891a150c7df4f038db21782756c8d102c53a866e9831a9077007c41d4e31829e1032576caed18b5385e3658ab09abb02b4055833e87930dac1e44d3f88fa12144504d318b3a185a257ccfd095d17be2f78ad2996f15147f74c8d88fe104a257c4af1706048c1718c9f02f605cc7bf84ff0aae143c58984bf196e125402b8c8c996f048c1718c9f09fe23442ab84bf03ea058c63a8596991b15bc7c080bf040e385a5c6c2b71a6123ce23f88f2895f181c25748f38a02400246ac32d068919661c3901289a7146471b44af8aae3c0c4d4850916aa196425789b511e62afc24688d50e2632dc69f84d291ab2d5480a8f2a895f19647818509171a12bc6ae898f146e0e1410a8ff8895f1964781850916aa405425787130aae23546468cb71a7f121423e871303f2155c37d86991d3a3a840b98f16991b3c0c2848b550cb24054257871303f2155c69f4b8d9e0614245aa90150cb212bc38981f90aae140471b8cb6895f2d544d486bf191a2e34236847f095e35744c789ff1f822a2a646cb55135212bc6ae898f13fe3f8451b4b8d8d7e14042578d5d131e27fc19187b7100e3ca440c87d106fe22dc8008a84895f1afc8028a770e2a1eb425746599e0614245aa9015135219642ab8995154229ac5c68c8d0e2638c43048a409c6311fc65bc6550df532362368b55152a106435f8a07064632344068aa30f3611fc21d83831481)))) (q (q (q (ReplayFast.packedGroup 6 0x381a09fcc4d027d20863898557104238428f6c38d096d47ae2878cbe9967155c65944e18db20efc2704cab8e0232ac34751338aae44ca763cec716d547a619386410e29364e22f8d92a1170c948454c7998f20d328f3c46b1a353b1e7638ef89877152483443e987d230ea5adc71116b547968f28ad30cc62b528f2c65b0cba2b4262fc3072186046416f4273864e02142a68c5f04e5478e2a9817b1025478635f86c11475477e3178629054e19fa897d12f0d49426602a909898f3163c63c8592a3bb16847a151db84b608428ecc17b1e99083617f8301055208328ebc20b06360c8415481d1067d475618482dca3a70c4c16e4eab88323aac30b45c38c96170a8e8c2131a05473e0a08358a39b082c66f831aa397355c6b151c98e22313a002c4490009471e0da81e2a38b36841e251c381b6026a2c8c65b0b2147060718d051d8133de1f68bf319ee46126e3c4511b8d46fe0d6804d035546f6029804f035d381607d8e04a37715a42cb845b09c53b56387831103fe3b52803c8e9200d46e66fc90da9a8703e40c141c781f2071c0c14af18942127c6354ac58e1e313a302c5071a8517e653b8647134917d62328eb08bdf2bc42fa85ef0c0a17e456245ef8bea17bc56651b782f63b1471481ac82eb159c0ba45ef8b6617d42f74e5f805600641124bcd8c9a09541444b338c6e397a57bcaf7166609145e64ddd8a3a1b5c3764d9b826a366a6b9c7110ca23772336c66d1ae5435686a90b69c730c1c71c51b5843a46ce08f82e29bdf0c1c6f751ad8272140c8d4822b236246b424d83c109cd46c618382dca35b0c1c8d691aaa35f16ac1e085dea35b014c0248166a35700c40858d10a3530c1c66b51a7877e3ae28d2c1fd1ad5468e37a835aa343409c3154b5b858e0d6a1f4c4e507d22d6a8cfc651090d2c960318b24a33b043c71a4eff864e191c77f4f01864e191c042854d1e01167e31a859ea33705dc8c74ff786420c6c0b68ff6a333192c12d8e911b0d1d4607a8750a32f0cb47c444a989e212a28cac32918a9464e12a8fe4a323156425c84051ebd06a604c81a88953122c1c3854909513cd61918f34a31f00640878812a31b193412a862e869f0bcc1a7833e9e77049479d82e29e2f087409282e29c3f1b0478b41c5889607143984d93855a387a5e9c2a10d2a0b4a579c0d51b252bc65788bd315e6298a8c5c2370cfe11943175183815a08ba297c52f030545de14d91769d830a6c7604235a16e08d2106c20d04612c9610288ea801b11240da83d9098e460c0068b24a3070f648c1518988ca0a848b85183836a131c8c145c38b46170a8c3c1b91c7533e60758cf8a0e7118c29a84269c8f114c72345dd820217562ea85dd0d753d462e99072990706e46414f4b9e963d4226dc4db0d7533e61508cf8a30b0334034518380160eaa8c0c70f22ff1e3c2cc517d8f4e11c28bdc3d11ae91e3e37c86a48e971d2c3c783b0a2f31a0c63f517784ea0b428bac1d5027d351e0738d46a2e70d9c20e4c838896320a8b8c05f01c60302638c37318e123ae1b888eaa2df11ac33e516d81ae1a3423b516b854e11943138680a2d30ff48b0516784fa40aa272c4e516a60f7461b44e587a20f5c5b0413d827a1b7427241758aa605d2096c1b5098e04b28a5c44907b211da761c05707451fa606287e88dab10bc36a4b7d81a20fcc23b8d2100d12dce3038ab0825f04bc0814b2591de002c00883aa84732dcc11f823916492dce5e5824516592c8e19081d106352b9e0f7859695cb2c8c573823d15c92c8e11f824716e52c5e7618b1695ef08e411f8b2895eb2bdc5be823d15e92c868b3914b1642459c8a58b22a2cf090c122823916552c8611e8b2084e3191c1384fb18d9a3ec28b2c64312ed23fe191832511fd458e0e9831ca2c3012c037515f87ce30ea8aecd4d073514b629690e89eeb18e47ba515b8aae07d426951598d7a31b2170c30705c139ee3638e7aa2af122c27884aaa2ab1c3c29551538a1638da70dc3931c362ec27edc50b1625148e20c86391fb6148a282c3150a092df611f824716f945462a786faa29f19346bb4f6198a23d826dac6411b6909361f1824ca29b1c5c352514b847e091c1228bc89823123c2924bdd97ba173460851498a9e14fa69bc369089e0f542198d370759451e0c481e2a13312cc1d043b3837603d426490990765328e3288ca2a28b168c01682551bbe359419084650302109a8a1c07f010235928a0c25503360a2489fc0dd012d44f616e82df00a6448a89dc58f0df21a6a692c4651a4944e628085630b1d44de69785e0a26b093c18d4d399a7242a2899c1f90b2544a620891291b791fae06887eaa26311a4209512fa1061a6a896c4830d4944ae338869ca253037c06c8412a1471ce40b140418082428a893c64d224b16a4315512384aa096c112512181f2041a88fc4d1192144768048030a23709441904d3d803634f288cc04d0139445e329821f1dd1445632985bea2274094018508388d6420a7b3c1d31ecd033e02c80cf051e0292888c50f097d42f62a78557030541e62ac90bc808b011483c510f809e2042886ce6b0aaa13ec885c055096d44262478e64a20f196c30c4f199e320c82882c46b21e53f962d48fe49ebf156425e4c658cd236ea60bcc170b9a2f7a354c635220a1f7430b8f5f0d523192882c81b101a) (ReplayFast.packedGroup 6 0x21e436286e50ff21eac431806500be17fc208886d06fe0e4c4328ed310d1145e3418863017202dc03280632032145c438867f0cba31042e68c029ce33edc73888789f6f21d4276850910d6218c032805f09e221a42ff8411072621b27b8c11d1d1939c643a8863203217dc438450980ca01847738e710a1221e2738caf90be621c243ac87510c611fc02f85192311391e2aa91529c73488c710c25b064136e602a8fb69af307ec1b04d379a6e2b1c6a5c60914b934de2fe85f114b1069e02f81a69a1f32445c245118726144437386f50dee388228ac6d70a2933a62ac84be995b1ad435b8511195131767b88d82896340242588ccc976f169c10285be976b011c037460b8c162b2c7388ad4976701f46564ba59c7201ba5b6c5d305b92bae0aa82e2905f20bc3038afd0c22295a417c82f21ee298a417c60315f9174e0248205007e01bc8c180ad1c92174c36d80a700be368462f45d3840a012401f918300de02b472486db01ca029c8ff805f105e174c183922516ca405c16f81570b2d0f561ea915e905f0814024803f230601bc0568e49014e017c90e474b80e601e45b645318a62118c7e743ad80fa31749128d4282bf1d2c095403fa43e0eb40aa803f01762ce436d8d9a807f01244178d4502be19441d68205007e0454085806d174a017c82a80310772102c23d90ab1a5e2bac143415f82be049c102803f239a48ac36d8049105e35141d6810b174a017c82a880917662e9c8c64bb3901200c41dc840b0bbe117c879482f807e20bc74d8cdf0c96087c7a746a98cb61aa2417c03f040a0eb40a7806d174a057c093922b105e415c82a911c905f3a6c37c86f50c963d142058b0b08be44144174ba9a02e165a5d2c1570759107e2788aae875b107c16f8ce902be049c1d64ac995922aac55b90f914f92e8e5648ab715323e3c53e4b9f856e0af44db4b9d8d7e1b0454d408b888e10c42388d0f01152e6e328891c96cf142c2aa84be96cb3f2488945db80ea391a0afcd4b02be487a20fcd110465057e0af83ada45648a20afc15f040a012402f8ce919be0eb41dc905521850eb682a921c82bf057c01f922700da012402f82ab0bb22ce41838d1f05be053c1d68e9b1b0e1bd437c91050b250eb62ec8d1f0bb6102c22f82ab040a35141d6917704fe2e9c6bc43ad84be0c1c205845f0b8e0f3c82a8d7b235603041b181d10cfa184c3268ba71af2332420f83ad1725107e20f8bb308a22ed220fc453089e2eda1d6c3ad173a2e6c5b28ba3173e148469b43ad875a2e943c48ba90e521e4c6dc841f0a422d9a913d22702bf055c0af82dea44f11fc913522b8db6347a914c20b0635489e01f82050092017c20590570d3e393466e83b920aa46aa5d3c0812442317a1d6c3ad174d489635d92238942488a6fbc605093637da911c49f006148861bc88e88bbb0ee42ee8030a433247437c8d2c807f00fc0a79218a43f0814909d04723e100fe102805f20aa487c119830f18ea409c01f869f21fa3a446a5810b0812484a90fc05f07fa41548e6921d0ba61b6c102830701f5487636d82050bbe16ac62f521b865a0c9440552199a22473290bca1d0c0e289a90ac44d0d1211da909c30702c90bde36d82f723e1447636d8b0b0b42368488e4e378b3207342c744a38962128a718ce3708fe38c2908d18d08ca377a907c1fd01d9483632685b104a618aa6a7c2551a9d482e2508102a35f13146614c5392e6314c5b54c8ba35e322a8c1d18300dd447602f80472239248e2a6854912454826517854d12513bee77d92078a96152449b4d97829e056c16f41c9817602ac0ea81c91b2e304a07dc6bb05be03ec475456d8df21bd42b651a58ca646946808e90a40b095484f4bad898613145d65203a40629fc32389aca4071914321898e9ff73fec4d6863b1595480631f88068bd347142f451ff81c235028fec5fb125547ee2328426a3f3007c79e8852827b15ac09e51f7857a257a8d2d1a50b7947d6303861113dd46be8218ee6a34b37e411085c4a297452c3b0518980ca104c4314f3d865a3cf28a5c747198541b6248834c85330774836429782663b9a08dc299052e2f52086c10d023600c276dc1b31db5364e0748d928c0b1b643024cf7806e33da006c0d50019442606a914aa20f18d488350f98a8a4422067c077019d16ce30390f8895f16cc2574ee1889e3b82899c7132265377624091a4861f0c3c6ee517b889245ea8a3c6d9235d332613c8cc8a21b02048c44bd381d62f4a853c0c521c1418636c9060a14311948504eb789863ada0c3c187214d42ae03190aaa1770c2c85d4df58aa237d20e3c199038d361e3258d8698cb192463250f18922443206fc0df1b79424602f90909b531b046d44cd98c6e3362382c6370e0937163218dc49cab190472a4e998c863a62799c54f1e6543be06d8dbc999b014c6664edb818e451a661c1bb21dd30ce13090f0984b018403e81cf18ad2d660e88cc28a5f074c07c81a10a5d2d3e15386271ba5139635b830087d30fa427283e107b20f4c5a843e987d22d3c1f683e516b12d3e61983f3169d0fa61f48c3482433b6c6124111824204444044ce786d6339a3e7c11d0f9d38f62898e3c999f156c5a645158a2a333a896c7110596193c89651f3882a348c20951f19c9e0c6a8b7c5a11d72177c155916ea3df08ac1084e078d82)) (q (ReplayFast.packedGroup 6 0xa141448cd581ba0b522f4c6b90bd133360e88f84998f060c6a18e5f05c5005600a8e38896300542584bb3802a2eca1d6c015075932c600a92248bbb00542ee4caf802a488a5b2c01516c92e9e00a8ba6991f00546fb4c5d802a3172646c015199903ee00a80fa821b00540864c6f802a4692088c015022131ae00a8d9296b300545ac4c5f802a317a410c0151041315e00a912e988f00548e54c45802a4662620c01523592bc600a8af0987f00548dc4c17802a3812404c0151011302600a900a98070054803466d802a19b25edc01519d923ae00a88ea979300548254bc3802a33e25d6c0151bf12e8600a8d82972f005486f4b57802a41e2595c015210d2c5e00a90c2960b00548414af9802a419a4f8c01520c9259e00a902e9223005481a48ff802a3a9a47cc0151afd23b600a902291c7005469f48df802a4032465c0151d21231e00a8e9e917b005469a48b9802a382a450c015114122ce00a8d32915f00546f848ab802a372244ec0151af5226600a8d3a912b0054658488f802a323a401c0151005222600a8c6a910f005463740c1802a0302441c01518ad00c600a803090ff00546224879802a311a43ac5570af62b1425748718a12377a436c6c709e2372a434c8ff12220c9c4b3485b8c8a4592429c6430c6e28ca41dc54b0a922482357cde70d5e39a241ac6450c6e25fa418c4ed0b31027604e8e8b009e170a416c09d009a013c17148279e76048c72091e2823f154c08f45f384260ba208fc01502f617cc6ff811f1c711966520865914b117ce171817b237a389440945eb8d76142600a8d56871346d4177c0151c7e37fc1289222834f07fc4f8415d85e2082a030c015023e40b202fc70f1e0d005600a805f0626018402f40b986ca0e2205bc48b1c0d02a618887131cf9017e02f8e63016e017c00a81ff187e02a42f540b7997a005205ac15302ba0b7a02fc05f01530c4400a405f8a32017a030c51b00bf0054030805f03fe05a2032c54f1589018e3878e78804738bc27540218a3e109a00fc64d0df5005601183070046007c0548015062a225200ac0a9002a414400f86070bf6221c88b8888802b007c05488530a1202dc05a806500c6018402f8015004202e441d8b21044a17ec4448ebb0bc60cfc4418657065a31545d68fac817302a400f806300be2c8410f8607110d02a601180b905de069c2f982db043e02a4413839316cd02a605480b7059a1c6e327891c8be702e401185f30e36069e17780b9004600540108225062a069c45e88e31052180c47c41a7802a008417782250172069c4148607116520a63289154834f18340d348278c1a22e238dc06500be144c74242ef85de02dc054806300be20d2358c15105c517ce18a88bc85d3047417141a78c0e237a05cc519034e018402f80b8834f1c6c032806105de069c358882705d220c441485071dce2be42f9882c85d302dc05482d500be019417484ed0046216c209806110d2058c2be8b2f0c1a231a434c06300be054458b485b89da008c05b80a900c6018402f81dd02c60b6c41ac2d516410ba62848325016e02a4031806112e620043bf83450a320b545ed82e91741209e0d3871b09e21ac41778519113202dc05a806300c22f6c5d082e9067e3022358c1a705de1c6c011850900c2017c35883250a32152c41381dd0686058c08282db106a13c468a9156906b3b3c0328061165e3b9c2ad8af919e243fc31985be904f1c6c0d3850905de1ac4192806500c2209c2788835068e1ddc6288b6b198e1a1c2ad8b2f118d20d61968508904f14241928cae8d630af441841a785de1c6c01181a7062a008c2848835064a209c35881dd02ba216c46580b701520194031806105aa089c5cb8bd9098e2f6a358c8270a1220d4011801f016e02a4032806300c2017c16a822717862e5c5ec8b2b03c221a40ac82db17b62f2426386b1006921a628c8162904f23e415e8508834f0bbc28481a711f20af4177871b004602dc054806300be0b5441382db1641217e3bc88d4904f02dc05482d5104e13b40d38509106a0c94031806100be058c0ee885b1196217c582823f172d217e28481dd098a3cf242dc50900ca0184597855b1e79209e0118827062a23b2413c4a50a12019402f851908220dfc80c88ab240e3cac41a88f90c7e16841928af91f0e232a177c51905dd1c6e28c81a710be0bbc306885a85df019402f8c8c834f0c5401140b983ea3352011c05f00c202e428c8169034e008c16e41a78172144c08e81a68047019402f8023002a104c208858d0b760e8a0b0c1b903c502e605c82ef02c2047461f8e630bd70584082801f00c2017c0b4811509da140c41388830a96227438d915685df018403182ef05f60ca443681dd0a1202e4731801f03ea21a441388830bd60c946f942ef90da077405c8e63003e142442981f5104e0c9465784ed05dd21b608e850f034d21ae2a5906885df17ac177855b23f117ae2f584f509e622ba2f5c88309e221fa05ccebd170e02dc05a833f0a12007c05c806500c6214c443832d1fc217aa05cc06500c602e400f8853111e0cb438486e90da617ae60b888881731a0c05c801f0bd6222205cc0b9016e019403186d31b6121a60318cd690cb448c18d48638d2a104a2ffc55516ad145e2aa858e8a1321d4431851710d61404284451790c6146473888750a2e) (ReplayFast.packedGroup 6 0x139c352869b09d6324c0118b27200e345a011c4e70e1e193c68d8569004513ae36e864f0b7a361c7c98dfd15863aec5fc84ed1e15139e36e864f08fa38bc273857709d60f1c63b8e0e9ffb3ff42d08d6ea00f168c8124fe19c9e4682643c25d0536321a7e7d05511963f265d685bc9f6f19ac7584f578462409c7ab4f879d360e3c7ca8f4fa0aa32e27a3c6db0ce208b42f04f4387fa174c75c4167a012059a273c64f1c5e2b0c2738ed706d635be3278ed71ade16fa77ecefd050d044e85b90b90226222275dc64f1d753c2e388832906963d6c62a4eed86620bea75dc5a70606409c726869c9bfb1ad454b4d179112169447f413182622222689cc6b175d32e610d8c5e98d741548498d7318d62d6a54bc301152e0bfa645c5a702192b0e2d28c8a952f2edc8234a799c5e3e2a207cf6b0456103a4d3cf451f2a015c32790551c5e3294601490386460c9448148ed8c72106478548eb871a23b2074c0e91972181c50d8dfd0e1e0cdc35e915b14f23bb40ee81fd0bf6254c192854d1a2e23ac55484f1152e15548aa8ef30c66344c4d348eba2b6254c2a6832520aa1c3c75d832906763a9c40588eb0cd618e45614d178d8a345c60c82af0c662472776c51920aa11fc38784d31ad61be46958f67111e11ac68c8b6d00da0c1c8644ebba3e23bb250dc5fb143539c6017801d044932e66fe83311971299e2a68a6691d7017c37c847f0a02163c71b856911d534ee0ff84d299730c2c3888b5b197129e62fd8a7899730c1485b90b906ba435c2c3c14105f50cde30386111a75052e3038a4281d3161c6fe814b06164154074845f0d2a19c485d8b2b11bd03a60a58dfd21260c2c2c38cb9066e0ce407485e321ae42da074d05508b603a40604cb99bfa052c84986db1971161e6fe814b061639c419b83391af219bc6b990d5216e35142c34d798e22415444a8d79018139c636d814b1bfa35cc65cc305216e435c17e46058c9219a434d45ff8e1e17fa2efc4930d75044635c81112321103e43f88da8297052c6fe8605081e32e40ec90550bbe19bc73845df9972076475d83bd0bbe3a5275dd05516da08b42c34cb9860e1b6c82a8d1f05fa075c1168cb916da19bc2ef4e718ce22db62b780c10e1e14640fe8e7e881f37f40a58ebb1e860ca45b68e70807f00fc2074e719bfa052c75d8f43065239c42c34b6d997239c42efc22b0db62db42ef4f43860e1b6c82a8d1f05fa04d41168f0719723d0c2e9814305c132e611583b919713d0e0989055081e104c592814705c13c1e23d848301813af60aa91289d3f1c3c28c8e9e9d7713b4387847f1d3f3a7c337913a9d3f4154387847f0a32377489d8ae71d3d3a9e19d833d018134f617e83010676364265cd05518bd161e36d90550bc617846d085ad18bd052e75d814b1972161c2ad86571bfa19bc82a809f09da3a9c7a38f429973052c2ad8ebb1e56425c2c3cdfd0e1e3aec36d8f07045a161c65c91c50bbd34ae38786f90ae61a6a475c70f20aa22ac0608d2b0d3d052e36d90550296155408e850f210a0b8425f84971a7a23aa0b2cef31e9d052e75d86db1e56052c18381650cae0b7c0a3919505fd059675d814b060e37f438786db1e0e3b3c1158164997308ac5b6d0550b56317a0b2c2df05ba3bcc65c414b9bfa1b6c82a8c39029619bc33880c1060e04d40f7830116da05a20a5cdfd0e1e3aec36d8f07045a0c1c0a5816490a73af44298a549f0b156435c81110971161e38780af08fa161a7a3cf510926405c2b7889d22c53d0e36d8f6b20d612541b5834c9d4f155435c85ab1d4e0e7c1a64d2d818242f42428d2c9e5718443038a4309e228ea0b2c70f20aa30e489d847d018207bc0b28bb502d1052e82a814b026a121423e80c09e0f178c2f085ab238a356c05f80af0b0d3b4e03081b09d9f1c3c37c85810d353af64298639145d3aee36d905518813a9e88584b8868f1c3c1a3834503ba0abc8bf4c398e1e2c3c242878f18713a9637c86f70d39052e387869b0df244ec0a58d2c9d3f19c40604e958cde0ef42f14e85871a00c26fec6070dc243f43708dfd1d093a462b18e949bfb20bc302c13920aa18141df86b91bfa41ac2b58569045a0304441806d211d3a2e32382729d0b18345558b831a7e255454c84f10a9638043fc87ab22ae04146884e8386620d7273fc54f0b32164c2b388829cfb08ac8354e718cae3152731c64714f938e668883071c17200c16e4e058c1a2a624dfcf71124124264df8908982f0c945fd4a2d82da3fba493cc171e85248e24d8c08924328b44908926907720ec491492b92560c9c4be4dff884a46326fcd1b51c4a05dc4384df782f6384c1c481d911150a66405829919e537d62ad8c798922155463c4df389f641b263cce6b09f631e26f8c54f1b85379e287870f0aaa164a6e5c70f0d7a1edc6368cf110320abc2ad8b6b0b26195c37c869c937f15344df4dc98416413a669c71319a536c63898e7e9453152451b4923924628a26c9c549145d360e2768311104135fe7418818904307e47338821226535ee3398675018103a607488de9aaf331c64f4d3f860e32ea69dc5fb14a51b1e4f78a59148625ec36383231cd128b62a3854d145924862a289209a6b12f41718497092a087410b80309a670a3c5ea4d159022166267cc1231bd233a458980571d4933b67a38df499af))) (q (q (ReplayFast.packedGroup 6 0x248479d843f19da0e7c2ad856706d63cf480181dd02ca166434885e290bf0cb414c48358c22084439c802301fa20d4257897b138627bc5178dd1065a151440a8ccf149920d630882110e72008c07e8869106a1b244df8e68906b242460c48018046181c4e14739906a25ec31d8a548d5f13ec49a8545129d13ee2a6854714e912462d086d9092213ec878906d07223172126c24d118104be0be812e89cf25242a2893289370c9c4b743c38a8e29ca1e0c1ef02c5084665e80fd8422445c40080fd0c22183451f40fd9002084482a86110786217c49384e709da13c407e860d14921b6424d83c10d5d03f62ab821b111201840fa81b103561ce407e816289cf139c46f80230c1a27144c08a350a923742493cfd310bf200430883c311be008c43484e70c1a27144c0892d17f60adc42f46afa2de37821e1c60d0046200430889c504221abc10d86c91302237c1e18d8314be1b943fc87bf146a3d340bd816d1f1e293a1e1c0230446086c82a892d10760c9c6d48a49062202a41e18b168d5f20043088211146a3e6c7c6837f1302237c2d090550d5e24b4572801d05c6249c58446af8a92297c35e83271dfe1abc20b841909e2293c6d78a4895cb0e74844805120e1237e46f8a5f0c76260246fc6350c8225fa41dc54b0a9224d2400c211222e008c108883b10023e5410d8f450c9e1c3c46f8ae5161619c42eb8dd3165520067ca821b20aa3e547a280570b421b644004b2b8636327c0e8900295cb1a7466e8ae4907708447ca8f4520aa193c01187110436237c41d8ae50cde2bd618882571a2d2b9634d87410bc527c605d83351d41237e66e912b045d20ee36c80570b42415410d880186e22e821e1ccdf20c10846370882f04223cac01182110d8a0f0c32886070c22290c4e188df13de1b941968801102a1dfc2ae8b2b149a1c3c1928ebf12511b1e38791508787084436286e10c0e184451d897b14aa18ec1e1892919fa364c36343c3864e432a108c21113e213b401186e10d7a181c5728611105e194480f8853107624a476a8af5064a486c19683c293e3084401186e120aa181c308882f1386194446f89ef1c02314c40086570efe451c595832513e224a2595cc530cae23541578b218e1e1a724f8c115236a0b8c10b89f095eb280427a89ee95cb270c27a89cc91bf194482a90931ae6344c16387110ce23c2c1af81ed16550f0e0ee8dca842332e4370882f0046084472f8cdf20c20f0c46f84ed0e1e10a464f8daf03a242f466386fb022a07d42b68c3b102206c246fc6e1105e008c1088cdf0786418472f83290db241543088257193e47d46ae81d11a82380462a833f1002195c14f877f0bc23a9435c85ad101232340278af515c9095e188833511f207ec46f4211804641546818d5d05ba0b8c0aa810b022a04644048c09124e1264664821104ae0b345904cc984160c840e88ee2997332e4370882f0046415418d831d041633246e9820720c20f0c05d867105363a9457a8cc7085236ba57ac1f51da52b96011860715ca2bd44e1897b125206346f14cb999720b8a1e1c66f0786178a68bc711196a0d6a65cc02320aa042c08a81191a060c6c18e82dd1812082c0aa84991892304c5904cb586ba07b444a4c8b82a605641ae42319c9e08c263bc5fb153930ee027805303612c2e2d08eb906d63daa540c60d0bf6288209cc5fb02722b3c31c8a829313190431f8988897b194c6e1430b9b5e3b9474841398c6a18fc54040239a7e008a074c87f0271008e01184bd146203a482a91b11706146410f8e2d161618cc185860d0bf62a743f18aaf1cf62a0a585c4bd01d246c4111821b004628c482a8fcf005a317a25ec0e90db6008c82a83072362086c11184bd0dea1be43258f8b05be2c5c1ba8b0b1d7245bc155867d013e16540a9858e961328fc5248c3b14690c2e37c86f5061607fc6d88ac386ba164c44c8598952f3e6c54b840509d73ba437c86f51f362c9c2cc84eb0b292a5e77486f90dea3e6c59385990b260fe48b74a5b8ca640822e0c5fb135d0a7682a85c105c61694645423184620a741424a3da0aa2222518c6110dc22c242fd8a5a934f415465c91b0807f00fc2e044eb96ba45ba273c60d13e512f607485a10db6415477485bd06e232e204fc45b08be2c2a011c0e920aa008c04f8c6f005a38e204fc0e90c9e008c273805f123a1c3c23f8d19013e0b347598b27097a361a273c0e90c9e3e1c01144bd871e3d3a04fc0e90c9e008c86a90b9216e086c0858fce804703a43279055004641dc04f840f9a02043471a4139821a4212089c46b0a1e145a04fc70f01d2193c09c869b0cae34643529055004641dc2aa8113196a16542cc855b09da027a170c5670b2904e6074903b08da193c01190770aaa415409c82e106fe16f435c85a7021a12f2170c6bd0c2247f409e8bfd207104f62fd8a30827311f4242864f20ee415436d8f451f2a168402b8f470182103c24884fb0279008e01180e9043e008c074864f0263171483a80551c69008e074903b0046269c27381310b4a3b5c1bf8a3d0c2217ec8348a44826303a46b78131211216e4170413181d2269c6b7813920aa04c47c944e78c2220ea181c48508fa364209cc64f0e1e169c7ab85a30d6a2a5c1818139208a383209cc70f06960a7c1668bc7090a346a011c13901d21c3c32790551ffa) (ReplayFast.packedGroup 6 0x1bd4203874110f2104241ac08f0c0e2b2233eccbd1289107e01186c501fa146482a8139083e04540fa8557106a06ac6db887311a207cc33e9117013119f604788df18ee39ec401441f811e1af409c867d0226107c2738c770dca152c683494581fa146404786e10622208408990fc90bf048c6f48f5f0446217a49ec08f162a39ec1554873987646ca401c5fb150519f607e84d387260a7410d822320aa21fc5d844bb872612ec65485a50219120e04785fb159d04e60478139222e262a155c60714f905363038aaa8227183401180fd011e053411782c9222e1b14089898b0d7a1bcc734877f0ee2120a117c6d91f460844155822f040a0b741718151152d120e4c584d309e224f45028a690906264a269c98b128a2834537899b09070214439414d8c1a053209ec9770279053601180fd011e0b240a6883b0a962562164c51920aa0c440ff80a91b620a7c164816902fe04dc441908e859302a41888db1053e07fc82a82df1a06174c164806d0772200c16842c98bc644140888d6a82ff05a41649174829b03f40118483029a04f41df84d302fe24ca09ec0fd0a32415409e82dd05be01ac10b8143191d053607e83bf0db2023c28c89770822056c0a68ee723763bac7b185e48823023c07e86bd08261044236837f0c0e19f24bbc0fd0a32415409e806b029a0554647866f842e0b8a09ec02301fa0efc0478413090211e409e4483811e1b1433784831cd125663038a988cdf023c58a44e78c1a19ba1e1c4e70a9a0f0a46fc5fb155d23063898d0c9077181c4aa41139076044a0b5c1ff02d51bde7d182110556044233eca7d12aa2ff44d5466f8bf625621dac0230769125e011860713bd120e303845e883f17ec20f8a9c88bf2a642788aaa876b17ec4f142c982d603dc0b4413d827a41f446f413da0aa400c89a80c0822729a42a6893c8223117c33e408f81fa415409e808f022215640918d35072a120c17141118222023c09e865101fa0ed4387805f02262302088c13d0222415407e808f092e19bc17489a9011e04f407e811105d2087482a821710fe194435286f70591125e32890550d361bdc78b82e90907085c43f82c888f707444024111811e04f407e9055076a156408881231a6a46441fc86b7092e0b8c59285e4876b04f407e808f1e2e11ec241865120aa0ba410b89a902ca093c7838cbb10fe0ba416d812f1d0a2ec2164c5130972144c8f6810c85170c6c591833e82b305dc01840b584f206b2047c0fd076a120c09e82c9015e02ac056869f0d0235cc4318023067e1944047831b02b209e40368977016a03b20acc08f05160b7417180d902b225da047c21d011e0a2a4bbc413082a0ee41d14863a0aa25da1dac13d01fa218c011847b1ae602f405f833f17360c6c18e8ec104a20b8c16e815501f224ac0ac8c95076a104a4d4c8b304ea2c8a4bfc31b063a093c0be80c090c7008c09e865101fa2e6c460892b1daa41544598b2304a23b0416e82e302b2042c0aa80310772218c46f497d9ece222a4bbcc6f043e042c171492b843a046417149039c160b7a43cc6b910f2179410b820b05c60b7475e828891bf178c1058b22918311fc2ffc70f1a35134e09b8f67165d0e7e10d8fce86b7134c481434791963b5a137c48d1cc904f6495813c83fb3b9422c8410827b03f40fe870f08fe04f4706864f00be25dc5fc413d81fa04f423f850b0e1e155471b8e470bfe142c7b8811d1fb60b7c0ad8aef082504f646f80fd0a3225f40fe893506b626a423f86bd0f6e1bcc3bc8771068e0ca4196831b027a23041cf8249010a3c04121826e92fb07f407e89778e1e11fc69d81ff0df235ac8f3805e9207299c49d449b9206126c48c49358c0e286a499cd5705b924ae8ad80fc924f0184171492183b2075427149098b5a179246fc6e10c0e134c64d854d1275134e2a5854912650b860f882e082ff1b641df8499041e05fc801831b1eee38aa1adc607120507f607e905506b611fc387891d0a321a7c37c866f0ce2134c71b81fd01810d6e1ad80fd20aa2f1c609847f1d3e237c5b6829f1f51237e82a83bf211e038c8b88d2f0ce2178a460c0230c0e24321adc0fd00462304188835a91832304681435b8e220b741ad8cdf066a0ccc74a8d7891830b0c82a8cdd1ba63a54359889490033eac43c46b3866a0c6a2dac6b30b690e7e01186071391084636c91a6834f27ec2a68918827b008c303896281fb03f451880fd042217ec30880fd10020e7c8fe813d100225f4042892b0a9a1af43db86f30ef21dc40d3905f10e73e2415b832910e609ba0d3c6bd100247f409e897d0e1e0d040d3831106c20b74157821304e521a640388190fa222da400d055066e1ce610f8d01222a3e4c2d28e3500aa042c0184211a0760cda0b2cefd050903f637080fd02ca445c414882e82cb03f4370905502ca20bc1088559024637a482c8223111205dc40942118c22059439c80fd0c220594108905500461b8441787cf11be21a47b98e6909da04742aa8b1320b2200417147cf8aaa1f3a42fc21b10fd20d62ac812320b237a425c8801892e222239cc60d0dc728d42a6892c82cb03f482a81650c9e3d147ca90770732086c074439f873e25dc31c897e873f18ec3238a3282cb03f441a84ed19f203f441a84ed0dc6084438785550c221ce401186bd10d2455440091f510be)) (q (ReplayFast.packedGroup 6 0x14c10486bb191a1694112460b86221c441ae81d1217a37ea19cc3510635044608882e5862236c464280e3176a0b92088c97f02220c443898db1015207fc4cd829f06720b4405380af161e2b0c2a7856e8223340c4bf83170222087c305497f9a0601ac18884ed022225fc28d895d15662a844d989b509160c9c4d482de92ff044410f851b0c1520ee1888db0822301ac08841c982fe07241ac480184ea3e720e4c16903922c7a3f9cbc906da086c1d0470d8e1a474c3d9d1ff1ca50d86255858906c1079e06681e68f5f015402b82e48f5311742c944cb8d721adc40044ab81d636aa1ebc97f07ea0f9c59f43d1955a157455c412182420f445b88b4487930f5c60f4111862207fc6d880a9055e0ca452f83c90222292c531865b0d9a0b7c31a8cab08da23042cb852f146504460ff80a9062236c414f811114be0ca415784ab09961ea453984ef128e196c16f8119227e29c45bc808f010a26723d4c31103fe36c405484ab053e04444c544cb8fe629bc2778a68895707fc05483111b620a7c0888a5f12be2ad455182df091613bc2a58105021620ec25587af0f521f643d98a6709962b32088d1050222165a1e4ca5f01520ca418884ed079229f4525892f1482196c366848b05be152c6bf870094fb183c1e44a738c6a2a44535865b0d9a11bc6554a6f8fe629bc300895694df0ca416f854b020a29bc30084ab155a1ea432d8f6094df122c534c60115591fce3008a9a8e0f152c2a18950879313b452f80a906520c446d8871303fe298c4af88fd156a2a8c16f848b0a960414085815709561ebc3d487d918a21ecc36683c914ce2b34265865720fa2f0c88287070b2a15742a78ac0899723f438983111b6202a43668aa309160a7c0ff808f1d0629a41d384cb05ba327c4f8855b217a1fcc2ca4a6986220b748e685e294cf0e148e88b9087932ad453191e5046e2b4c5a583a907de0f2252fc3111b62313428d82dd190a266a4c5c65b185d0f2661183c918550f4674383d1167d24ce16f82dd1a86262c499467b854219ea519cb0105b920ee8f2883a935304144d44a1b8c062b524dfce8b151126a665e8aa10a96381a4cdc31103fe05fc05449938622146c64443d7968e0f5c613498b84f60c824bfcb4507de3072119c23305b90c2e280830a9023392c4088ba8897f155425f834d0e1e11fc8628e311c6e2bba4bbc8af237d23be24988ef06da14fa0f9c4ff03e5259e0c0832082c707d408a8db7035623440b190a2808b07d42ab81151b6e01140d5485f95f2217c0184045808a3ab24acca8f09e628fa4a2cddd1cfe405a49ec41908812446128890986422c8c6a14163822a155c0fa81b10a32058c71a804483e7155c0fa81170a1e38f40d58ce911a20e640f9905c91df124c7d2887c91bf153c1ab487980a622c2135c2dd0636084c1354873856e266a436c2b912d5217e0bb8ccd111520ee11b8c2e906b39cc8ce8c6e881f39cc3299077081d125e0628496900700944bf42e18a9e0b823e0c6e1105d1dce82a8df885df3a04177411f9d02047a1c4ce8107110cde19b8d3681af035c90a474b818a30ca1c6c0d50719001606680048e8339bc42f467d8e2632ca251c36f0945199603a874a8bd31af45ce45c191f22e5a291c6d9188113ee2a991b68953153477f4497807a3632241c6391d55107e03f8c44882306e457943b58a8a148a1cac64d22810e3622490cc85db3e0c85842eb8a92371216cc91105b90b2635b85e8855701541d1413d82262ec209cc65b19b1044e1ca838d021a21fc7ed40fd896e12fc24a810c80d704f4089806b011f0c44711406b822601ac04780fd05620c9c67e84e681fb008c07e8113011e0b22089c13d00d6023c07e81130ca6415488b821f1502171419283970272139a089c13d00d6023c07e80230556044c5408323056318342e042ab8c1a1f8a01fc883007d04f6370808f21fa04f401182c901f909ce47c8cd2827b008c047860d0d8a01ac07e90550dc243f490b83251076155c08a851903ea06ac0b6813d029a23440b18fd30ba609cc4ac84f110da1b943e087f90f563b145d184a9055509ce65f8f6d1f0a1adc1fe85e4827b023c306806b0dc2485c192883b03ea155c87e813d01f908be2808f1080d7183403541399a0246744658c3e8227155c0fa8115035636dc4398519045e445c04c88d1217d01ae035808f092e01ac04780fd00460ed4117841e80d701ac3e7806b011e03f43708273022607d42ab813921fa04f636c83bf027a3f4c61d82251a8a242209cc08f022607d40358557004609cc07e8519045e21cc09c8c7715020cb40fa81151b6e155c36290550d7a200c2a48cf30532156c37a901112ce087c408411384e601ac260808f0dc2044c87e8113011e04e463b8a8109ce152c35e84830de61dfc403877318a20cb490d88d516d607840ef823d0562198c33282ed05d6064c16c88ee84e703f428c808f0dc21c4c0ff831110420d8408990fd055e023c35e8e230272200c27385c11fce09ca035c0fd0a32008c82a8411022a07d42ab8db70356234485f816300d63f4c27d8f6d1e7e21fc10b8e4a89f7107c047814d127a2562208c41f0cfa03f404786e10d7a485c41d90fd022604747b88555162a2d9c84284fb100e1ef441a855b0822077490d44118d6e1b8404790fd01fa146401185930b2e) (ReplayFast.packedGroup 6 0x2f42cb81d90e263e0c65a4c1d890201b49074c0f8e26140c7864bc191f22f02606c47f0a9e44e2106d017161d04ee09d820c8117032c04547a98f5216625fec64714e925162d1864b0c5e3edc84f45959ca2251416844cd8b2a13342cc4af98d7a1b1472b4229845228ca0bac397071e2be200acf7f0aae05ec6dc801502ea222a5f7c1ff1e3d0806100866c872b0e540288bcc979315342204bc396860b8a5e0c5c119a52ec6280867c975f3de41a5831a97532c9c0354ba394d602144ca4b9d83f620ba5cbc6490cd2017a5bcc1dd055e1fca5b8c6691fca319410584e90bc52db65568ab9159643e453f4b618602051c6884b53a28622242e14b5186e20aaa5a5cf51204d2d268e18b1d0b31299e53382e295e72e7c5138b9f15e52d1e53f8ab908322b2a5a2c3231fbd2d0e085811900612cfe15c826c963f2c7c7a64b2b9e9a09746244b1f84ba331a58ac3211646331a0bcc55302f2463a589c60315152c2e3018ac0961302640278de8960f3bdc85742ab85563b0c1714aff8d822032579c2b912e90b0632880ad05820a940b24a5b94b625442a2893694b715342a38a768b8b0b1c3288027043e44b452d8dbd0b892bbe2aa905895db26740428a70868f086c5d6834695cb0ae47454acf90fe4212564cd8700d52b0e537898f0c7e26da54ec25512112a66607863719312a5e550854b12b92a3e79884ac8cb3256c2a68a84870b0e1432c48178d7e205a181c30315152a0620c861c94fb0e1c5764a738c5618b42d7842694df191c3208a8a94d340240184a67872a01345e64a5f8a122d92518c031084a311a4acc95909e213d452449ab88d6477a4d4c2af1eb5266e32186f2931716a47cc47b3940e0c8c4ca467f8cfe1ecc4ba49879e9a09746a147b38cfe1eca12ec0bb04ba2c8a4bec17b12fa047a297cf670a5e222a4bfc5491e59248e6e9828a920715340428b34887b10f46498628910f2894192895c90b705ac4db863d13590496092813c867316c419c47ffa0522c7a19cc509067201fc34b469382f6154c24f84250a7d19ce05f8e928c4b18fc31e8a2e8c3f19cc3498acc867308dc28486250c3e02c419c47f38e1e395c67986570ab63a942c947b3864a241a1efcf6715cd0f561ef83d48e23216c517864712f50f561ea8c3707b630d2386c65b15451a4e31e864315150e16349838515351c1e3838a950a8e24fa1c2c381070a29fa349c383070a29aa33fc3270646247a339c63f0c7a29fa09ec87f02790b4e05d80ab05a5185e4db832712bd17266bd85e28b0f0ab48c544df83862f021f7c0c111060ef420943599a623d5430b43518b0e0d6219cc5af0d2e325433f4303870e2a8a161c173041109fe13f86410c7e18f44c3427f84fe398c4d5427f8c8619144c64209866a0c720b5c6410c8a2b32013c311004d03ee2e991a8804f009c07d816a804f05ac01382090e1a0b740248d410436029c58b802d1246400451885c8841305ac386882e82d733f41888db103fe05ac82a82cb05861c4c188802706ba140c0b483031b2215a42cb416b862236c4681816b04ea09fc6e1854f06720c44013850302d2375c190416b862236c418880270412140c0b542099a064154188802700a602a414f835105a203ac1f788870a06042c0b48b0f09be08221f7c8b11cbe1c4c28183ef064118c66bb83168bb30cc46f745cba0aa240a2e4c60f0bfa2b4a2b8c23715ed12ae35f81ec87df16642cb856b21790f7619383c9810a40ca1d9c56b0ad222521b0caff1ab2093612683f707d60fc45a84353a07a2fbc60643178b520b966c08257924600c2013ccfd004d093634983e707de2d82013ccbd004d07ee3348c651b923f920f6c2151d15054e0a98b2c83931ffc1e4417f99223da431841118222172c2e68c2a82232f8c2e48bec81f71c44188898a804f0b9468180fb1a0a042c08c8311022219240e481fb03da31ac0bf866d004e450c11241c981f63414085811906221c440888649175e0d740bf866b049a07240408256849b01fc12b41c99ac635942d8822482ff1a5c03f88b10a1239d207dc0fb1a05054e5f183dd17cd03ee0bf905502220c440fd81ed05be014c085814102a6142418b81c90436361c07d87f30f662e1412c80c10ce6392477686de839305fc18882df02a60c5c417417fa0aa044418882df00a6042c284817f0392361c1b588888393324489e8631133638220bfc83b20aa044418882df00a6042c284817f0436087c3258d87111203ec3f98d65170a09644d482d10956171c4bf85d9015607246b880a91b860c642b8800516222d0c5a48b0707662d020bfca5f02220c4416f82130bd244f418d86b3064221240bf8d4310760abc1a9854f07361bec3268361049a1f044978a371d16260a519d18b0c5526a610f864b1b0e0b443f980af23bd25fe16f88e90db60eb453d49338d2e31fc8c585af19291ece2d1864b1a9a359234bc62b0c5a02042844693986e0fd45a9460b84f20c82088c1110622182c16e83110e221eca305c31105ba34140ff831102221c445d7897f02221c4487a8311175e042c30581110e2243d41888baf06ba1a5c0298ecf0d36165432781d9044a009c44a85651265182e349860b193d266e7b485d71b411a5e34b8716800b08fc5f18bc517322fac5f384c90009262e3d982dc92ff0d7419881c88413))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1489e884904b6192c53d8027217242dc07c88cb18ad07ce016802f03bf407c439412980520b9200ac79914c61f04035801503e625648008b271b0e015c325821b0c6100560f98a3f0f32298c01187c100d6192c0ef892d1b0e0dfc4e286c911261b943fc87ab0252005452741f38f32298c01187c103be07cc49641df8f32298c01389f3064a0614448888d110a008c03585fb138a184c37181de910b24ec4428a5692771e6453184a31302191c51a49258aba052a08bc117198122163218a348f33146c18a86ee8e6f051c16f46e9862a32ea1cacf81072a170a251c21f1751052e0a58a4502fe17c4521417f8946388c013897902fe1ba48eb873682ff052c52285f714923fac0bf4737804e27b44bc82b70946052c52289c11aba089c6aa8bd68dd3052c25182dd0436484c16f86e9004e27b415b83231f622914442831d01f2222439b879913811cde18d831d05be0b7417d8ec9180a073c5c18657100241046a146e9804e27b415b84a3065a270416e8213170632ec4928a390d823a2c51544a38296291418a817f8bf6292a0a5c17f1486052c5258c1f044b1b4c2f3414b829605fe442817f044a1b6c2d0830905ba1ba410d82231f161bd465885bd09463f0a0bfc17f149607ee36983150e161ba20bfc17f0c1a29220bfd11702fe19a47ca8671004e248a0bfc02713da05fc4e08bd912f207ec3698737148e179c524832d171a3ed239bc17f004e27b45ec897903f627045348a430c8a08541968b4504923f9460f41fb949601ac2d4860d03f629220bfc17f044b008c525417f9872009c44283091fd624ec4bc8737059e29a45218215179e05fc869822494d3343c6c7417f8b5200bc7a5820702fd24ee18485a90db60b7c906893b23aa014c5344c39948e30e40358a4a98bb084c8d84c39804e27b41848feb14920af432d8c07059e180c88b8a4297b32f640358a4b0da6445c52185e7183f180c5244bd98c9a16a48938dc91b752dee62e8a1d057225ba59dc2b713452cc632786c6847f08fc123823d166108fe59d823f17b10dee777845906f52c7e7a18e9a8c0b415460144db80ae0e4c458420d9952081c387820d189e3de438d8b1e841b1be423f8207123a017c6438b7b0a3219ac387847f0c0a01fc10681f11d82038c61c841309ae136a0f8c66b112a07c410481d30b2d083623f820d23e63b0445e91c102aa307a654c5570e1e39e445881f518751a6e75a8d9d0d35329e8de88b09937167431a8c5b09061f0c3cd86851e0923b62a288ec99331b0478e4c95822e07d46db4c93822e4442647c86d20361cf2141d10f050631f2114ce4f04523f82468cc85071e081c5a191c090db111c21787fc85ab137446840bb817602ac16a47378e6e21b45064b45856e2d12297c54f0a5e165c0e39062991702fc69344279d5e109a644c31b053e0a2a641c0e705a921ce12e81831e991cde15e887288d711ac39b445397c6114c5f5413b85be014c10d813b11fd317615b8cca98af088c0858fc8983328dc606c92f13062f1e15b8e8a9757156c4d54b9384a2317209dc6b90b4a1b7409d803094531b7483d44b794522902074c5550a1e03a443f8391096d2d6e6098bc70add2d5e2a68a7e95eb192c7bf4aab94ba2ac454f8ca71509277e7828abc93a3168c5194941845632ba499d04d126516be2d78dff15390d7623f870f12810b2e38981ff0a3211fc69d8f1f230234ac1ae82cb113925064a08e468fe31fc468f49ab9c2e1c0a3edc7db18fd250662b90c485a303ac060847d05a124ee32692211b7524d69108c648fe31fc41804135815604d47ac4681817602f434048eb91d62d5a482c3370c5316a40fd45eb935618a2084c177021206aa26fc87f0bd506fe0df84df172506fe0dd81bf17550b1616288f88ccf095414544f386222d6a25fc7811209126e1178321084a060401843c3a0aa2dc4632842315e9080612a909b0cea0a2a0f8c1f104010c5e157883a84ff142c25f422f84aa38946158b23005a060a0d3c2df227a24220a8c1511a062ea4303822f0935054603580230c0e2ea40a8835b1ee20f0a0a8cba90c0e054413f81a70cce13cc6d4831705d23812333c4f31b520ba449d44f393a225020d3cd031752181c13f8151034e008c03586bd0f6e1fe45048f7d0c1a13cc49a8a1d172e27ba18bcc190d06199c324831693a31af43db88190ef2274433388d516d61a1c555427fa36209fa4e6c417049218ba13fc06b1752299c13f806518190c5e4e889df09e245544e6422f94ce01aa0a8c06b2362299c3708d03175241541178b1505c6096c08c831721fa0cdc3878150981b1b846818ba904fe1c3c5b88151066d08be24c8563181a16a41178b9c981b43f4606833698ff0e1c2564c77810a3a3a46dc5a911b5054616e82e3189e05442978f1e8ccf1b2473484ed0d7a1edc3bc921b065a2de446a41df8d7a486c1968c6d03be078457c8cf1052a115c33341ed857207b2432c21f10c931ae2d891da91df15444774c0d8e1e303262ec5ad23dd314e3278e1a85c31c4c1704511995a1442275cf9509d5311603e8d2c8bbb01f42ee4c41a0aa37da61fc0d5190530de23f9218986b19f46459070876b16741da4c33891e0ed2617d2110a1205dc7124c2ba31a4844213410f821e0b8a5cdc2c71735309e32683a4897f10fc25f4c1f83e2) (ReplayFast.packedGroup 6 0xf3c0758be7015e0f6c1fa83e7165a2f8407180d901c20dac6df8b5d17ae2dd45e283c7098213542678beb0d1a06e45cc805b08ea0a546d28bec88eb03ac5f3844b00e6030c23a8ff50862147c358c4e917c90f6e0758be707b62f8a354c03902ae2dfa32ccfc117ad182e259836b211103c60c28189177a03e407845e58fd200ec12f826117962d3c5ea45b386322ef22c3d0a71659145e3518be481d7039459680eb048e2f5a279c03916fd11a65db8fa088871b44196865d1d910f261898e8886b317842f2846918010c2e36986e683b718d472d4137836e1cc2092c35903b6256c1858a9f0a961b041e4812514460c9409b8ad3043e0e5415e8ad10c6a3ce48d889e486b3110c1e4430b87920c2c35f8863158d0c2e1e4813703b60c2c56882550c9a43f427985a3015a41340b2430b950a0f2409b8ad303b619640928a2312b60c94900840f024a288c1e4813715a631447da89e50cb6184c3e88a850c7e2b1c1ac85910c0210641248a5d157a0c6c18583291c2e1c021e4c1db0cb20f2221dc55522210f264d881251446076c4ad8325056e2a14042864708762b4c1678517153e161c3bc876b0f6e0f2456b821322320b8a2c3c1251446465c69f89e48a2f049451182b703b6256c19286c11e72161c23e443b93622a14323843b158e049451182b703b6256c1928517153e1b0479c86b10b0f31744f245178c9e455223ec6411b6a2294630443b824a288c15b81db12b61afc10a851683df15640918d34821f05dc829860b021d076e21d903f13622a142ab843b00c62b4c32081251446076c124831b06420ca40bd8f89157a1ddc2a28c511e6e07bc36084ff153d076e2ab843b00c62b4c3208125144611f47c48b450eee084c6288de903b62a7c3608f3688fb155c21d806315a623c41948e15063a2af40b6817708fa1b0454f81231bd22bbc444447d8a8a19040928a2306460af48468c630de6201c3d682130ee21ef41718de91bca041454f888520dd10ee0928a23158e1afc54286430876092422189b10646085415b8b4518c6385455e4443826e43f221dcac7150a190c35f8125144623c418d8321065205b40bd8177157a15147f78ab109fe1e3c54f848d1e6e26c48da813715a6326c56887730c9a14242c3438188321aa20f7cab10aba26aa0edc5450a922af454f8b5517562d3209bc6510e1e04dc194843b22aa2a7c3608dd5063a2b440b68a850a9218e440387bd1f1e454455e41378e1e194409b852b153d04de25281370ca2076c5638131843e04c20edcd4b026f15ec4ad8829153e152c09b8ac70af6256c35f812514460c94328891d055e31b43218a84826f15ec4ad8c53153e152c36088f118de1c6c157812514460c9409b8657150a04945118ec918da1b3c70b863913ca401c56841378e1e19448aa8a9f0d8210ec09b847d0d420abc37d9151150a150455e848d0b660494511880f0f8a2a1c6ea8ad11b4e316a09bc6510876455454f86c10e1e049451188f107020abc45986fb22a22a142a08abd0b66123440787c503de2a1c6ea8ad118b631a40b6855b0aba076c09b8ab08703194421d91550e1e1a84236847f150a16cc1c0443b824a288c192901f12b50e0654f8a5d150a0e042a486c10e2a203c22187ad0f3a020c555843b1a9e105c5688daf13bd16ce3218639158e481456844f38ca609544e84125906a2b1c09287af09e616ca3d7c125004e23c419983350f5e2242449c1811461224641a85b3158d20d604781248b8b009c41a85c4910b10cc6e048638d82103c54f47af9e0e35ca14ec213053907b635f81ec824b1ebc55881250597153c2b18c0e824b0b2c5638cfd1a060c4410d82df024a261a165ccfd059626c23d7c4c106220b7c16e8125193e27c407c90bd004e1c4c054883b0a3207fc69d83330b2904960138125042633f44ad89b1150a2b945698065041a2422092c8f10d7e1b045638a9f0436049220ac0270a022ec4899845d08291e3e1bf8df315f50d463718331109242e418290b71c9e20041a842cb92b62a1410a86bf004e23c45728ad306220b2a358c2b70a2f3a2c5424415804e0b0c2408bc086c3199c6ea82ad0ee50d566548fe4849b1b3432d8f6482b71c3c2c7824d02b63344013852f1981056e126802702b62214387858f0aae165c0ee865713ea24bc1aa8ec7138d0d563878517110a09340ad8a410d82009c4fa858f0aae24bc192854f146e15042cb81dd060e0b7416f8213038e3034190831d1c4609541948b0710150936126859706c21ac4150835508261054234836b0b2e1c3c2c7855721de2c3c37c851715ce218c45e8ec305111ac6387878f0b1d0d86387858f0df20d8438786a486c309343878517161e2fbc20984151b0a0dac3d78e23074509366cb859682b71c3c28b8597079e0d8412691ff02b50d862cb83610d61056e0ad82dc8d631ac416e4361879e1c3c28b859723fe088c1b0424d879e0e6c12648858e1e163c37c86a50e1e163c2ab8151161e22140138ec1111b008c6444885961e165c387858f0aae05442a7851717de361476084a3043a22146a48ec30bea00a4623806a910b365c20a418b8e42429a079c18b01e601d402e8455052a02943a9802102e121ce1b384331b8e3fa404441a9a0fe06a23d5c68508e5173e6ba83b11846173c5f046e59b0e22c2371c84920aa)) (q (ReplayFast.packedGroup 6 0x2f140e0825f17a62f5c130916b17a90a4e85380c51b150a3e0a38be884cf10c45ba426596062f5a008c7870e860eac008812a81bb0354853871f0e461ca43b18dcf1db603720f2cbcb1afa2cda0c8c14f1659063e5ba80010379063603381688317000421a8187837a2dd208dc7211a3903ce5da8b2c81e313241f1814a81d7222416e40e1a2c205a206dc4c1098a0f142338bea81b3050c59640c382822f12001d0a70e461c943b187a70186130c2638beb173205045e28edb071a2ef4218800281872fdc3dc84f681431004596404187c234e48534039829e2f12004c2a717a9001e226844b17da2c145f54003a0e62f92000c003014e02bc00080ad00122f1445c8bd7000e3f02004c007165a00cc00083db01d62f9c8c2871f0e461c9439487630f4e3b6c5de800917c200e421880da80730f6c0758be7018602ac01c808908e22dfc22383e68013001c596803307b6461439287a70e3e1ca40758be7000202ac21a8b5f10da00e423a400780020f6c0758be7018602ac06c80e116ea2f140038be1086a00240c2818d03122dfc5de80f11a862f9428f8447097e1cf2004c0d916ea03ac5f3800717c210d40708bc507b6030c5af872d0e5e1d8c3d3847101460a8a003c00717c6038c5eb800107b603ac5f380af06d60ff482183c509ae3694346869f0029001e06c8b7500e603845e280e317ae00245f4800101d62f9c061804117c2001c2188be506da43a4839851f177a06240d980a1030e05c45bf80a581ea02e2050c44900ba1d543a9874d0f4e02943ae9109056a0792003c0eb17ce11240708bc501b22dd40048be900020f6c1c687a50f461e2c3c9872900722dfc05080070756035e26380b982862e62050c0d916ea03845e2803916fe030c055808901720614046c1890a3e021e6a18bbc808303845e280d916ea03ac5f38435071a1e943c58785215a01045cc814316fd00260048be3010e2dd404680a117c203ac5f3843501ad028604680e1178a038c5eb808716ea01cc0758be700122f8c224805d0002030c057804b0812046c2188be506da43a4839839d0a3e2ef425981b316fe061c079875317da02940508d32823702340438b7500122f8c06bc0e1178a03ac5f3844907b6030c23887a30e521aa2046c0a7015e0004056800917c6021c0468bc511721962046cb75165a03ac5f3844909da0f6c06180d70e561d843d2808d17c211c476d843101bb2ef406dd0eb17c902e606180ab007202247708474811b429c38f87830e3a1e1c0198449086a2ee46d6917b007211cc05c818f0322190405b408781b2037432c4069898242a2004c0090007000c5ba4009815e00045ae8be109a20f6c0758be7018610d40048bd701c62cb40c5808717da01a486c8be522f21b52043c44d0f5501a65f080eb17ce10d400083db018636942988be5088e11c2004c00101d62f9c05784d107b60abc346800908062cda004c8c5238a00542eb869e80032fac0008be300062dd40048bc501ce2f5c0708fc0807705045cc400980e601740758be708960f6c06181b9001230fc39a80d7165a038c3468bd6801301a40758be70896021c59680e317ae0a4c1478bdf17aa00243d187930e5200ec5f283690862371c2d9403b81d62f9c06180ad0c4e028401d8bcb1ba6097c18c80db0119028621a867906da2f82043c1b900d2195c0758be708960f6c06180af15b600cc06b872b0f4a1f2c2388431086e10e421a8be517c20db475886790a3e2f5408d85610d9a395c132818f010d01a65f6806917ae038c59680e7178a01741ed80eb17ce028433087f503171e9406bc3db031502865968bc500e603ac5f383db08221c74853406980e601740758be707b60a5434480d7187e1e945e2872101c2161a001c0dd01b22cda000cbeb0002000c5f2837300d22dd406e80a080d32fac000800317ca0dcc0348b2d01c602860508bd680d3000c5f2826717ae039c034426786e6028614a828f17da19e45ea406980062f9405080eb17ce112c1ed80c3178a01a438e87230e4a1f243b187a708ee13a428f85610982198486c8bed1b4a14dc5f980db83122ef2034c3db214d000e0758be708960f6c00187a50f461c843c9872900d22f5c06e80e30b0e2dd2034c0eb17ce0a4c14a828f17be2fb45ea806916ea10c401d8bcb040e099c5f08057048e2cb407080db09e62f12133c73d0a4216ca06dc0af014e0dac1fe8031078e325c2e8900880d303647e0400387b603ac5f380c308e210c45ba80dd22da2f5a000c0eb17ce2fac225800116ea036406e80db17ae00245968bc501d62f9c1ed80c300b21e943d087210822000c034400987b603ac8b68be6800303ac5f38beb08960f6c06180af00e600045cc805b03861cc439d87a10eea11c421a843117c22f94274851f0ac213042628dbf17d1000605780ad014e00045e280e11a8e1962000c07301d62f9c5f5844b07b602b426784c109aa1e0420880590002002459680e317ae1ac45f284310116107412f826704c2184c5e58dd317a91ac602c8b2d00da324226ac3db01d62f9c061871d0f4211c421a843117c22f9464883fd21c22cb2267cbeb037201cc0758be708960f6c06184cf0e623fd43d0851f08e210c435844cf83ba0f6c0758059165a01b444084d50b2d0f6e0758be707b60fc45f4447596fe0f9e0788be487b7) (ReplayFast.packedGroup 6 0x10e2528be3006a2fa41ec846d098213dc3da878721522f9402185632181010e76c8596806700cc0218b2c806700cc5f383f908b601540008ce700c6121a019c03916ea00cc01d836b006a2fa41f990a70e4a1e9c003843117ca020423084e91dca02245be868301161a145f6408b88da00048b68bd70542030417080ba81130004225844d17d62fb42b185671af60f32003c03517d20fcc85387250f4e1c8c3b1871f0e5203140078471089611342238beb17da2f9408380810bca2ef45eb8edb000e2f12021c05500020ff4037403b801e00040c380f7173203e45de81bb00ea016c012836b006a2fa4000803b079e0ff41fc8b2d17ce031485380a30e3a06243a18bc5235e330c5f584c1039a119c58c80c117da0a340b7403b81ee2e6407c8bbd037603bc01a8be901b604ac3a387490ec21c8c76d8bc5029e2cb41fb90a6806b00d428c80430076055c596803916ea00cc062808917ce16242c08577178a2fac0dc808b17ca11441b38433014a2ef405c81e70186046c3ca40c386822f94007841b0a3e350c0e88bdf06862f5c34c82d28173031406140a5831221ca045c0350a32022a044c519006a055c59680130896111c5f5911f17c900ee01c8b75006a055c596825f00762f9c04483cf07f61fa421a8be0811302245f280350117140c648408980762f9c12f8157165a00e45ba8033006a111c0458013079e010e3058be08077000401a845b07fe467c38b40398002003c0de403582ae2cb45f18519006a2f9c0a9844900262f84259801317c2034400780011b7a42245ba836d214e2f94392843122f900d628c8be302ae2cb42bb8beb028e140c0788b988027003c0c587eb1a421ff2007c18500722dd40d2819f178a2ef40d9803517c2004c5f380d503c61d8439087eb165a003c0ab8be8801f00e45ba8001009a02642bd803517c2004c5f381a5178a067c5de81b3030a03540f187610e421fac59687650f4e1e2c3ae84ed07ca165c01d800f17c6035c8bd400f801e13a4238842f17c900ee01a8be100262f9c01c8b75034a2f140cf8bbd0366061406a81e30ec21c843f58b2d0ebe1d3c28f90ed0171003e226844717da2f9406490a11dca2f7c5ea8613001d004e01a8be100722dd40d28bc5033e2ef40d9818500262cb406680c303c5004e01c8b75009a0004009845b080202642bd848680272f8c01a8be106ca055c5f4805d00722dd40d28bc5033e2ef40d98075009a0614000809900762e2413e827718fa2f2c5ea8beb0086080c75b8789014a004a01dcbd701a6078c3b0878b1d6e2fac1419100806b00e45ba81a5178a067c5de81b3009a0614000803b01c200d4033cc75165900d65f180cd03c61d843b1872100ce2f2c01a824107c22f5c5f48b890e2d019e815916704f20a0c5eb8bd508a6033a01dc03916ea06945e2819f177a06cc03a818517ce03540f187610eca1c843d3803b17c601742248ce500ce2cb40a9803508ee0acc5e58d7d17ad019e5f3803b17c6112401c8b75034a2f140c280d502ae2fa41ec81c08077000401d9169165900ee01c8b75034a2f140cf8bbd036606145f380d503c61d843908067007600d40f2403b86d62f9c1e783f317d212cc8444039830a02245f08039165a00ec5e280d9177a01f40cc8be701ba0f3c0a983f306d62fa416c909881bb031485380dd0e462fac3b18160833303645de803b178a00e4596808917c201540cc8be90966101438b839b0b7608e20ccc07d018a061400080e117c60f84853871f0e461ca43b181e317e606dc5f58bdf08ba2d6444c8bd50e962f5a070c3f908b6339c81d848681b300ec04185571c3900ee01c808917c201540c28199177a00ec0dd80d90afa16245f58be9235e1d143a790ed0a3e14846398be481b303645f38b2d018a1c9c38e8dcf214e2f941e783f302a60db45f482d7192103663a68d5e814706ec01980c507ea0a4c85384310e3a1c945f2874d0f4e43b428f8eb10bea11145f6868508ed00e601c80d917ce02245f080a30002055c5f4818503ba165c0708be307b211240e0c0b902e306d48e384c700221d72070c3fd1ac2038206cc08917c200040ab84070286053c07040a3818e07d45e24089811203140638039165902260448be901462e640ab8185165a2ee45f38589178a471c061c11b0ec1028e147808982e22e6404480d901432ef41f690a70e461d8c76d80c2811305c45cc837f030a00040e78199178a02245f183d3014210d42198be717ca2f6c0a18b2d19ee429c5f5871d0e4631f429a87870ec610ac0f182590c42028c7a085cf098235c2050c03d05260362044c199178a01f401e81850002028404487270e5a1e043b181e3014606e40db8beb17be119c3518b59113a2f9430a9172814310d42198be701422f920b8c4ed007a06140e084c1098e13145f18beb02e206645e291c70ebe1ca404484330a2d05c65de80f50376119c01e818504c20224393872d0e9a1d8c0b891c70a3e35445e24261824e10d42198be717ca31c42be8168838313b4410803d030a09843c6872d03822d7c0448be317ce10cc5f284e90a3e02845de81bb0ea1028677284e908b6061400086a303322fac5e2806519ee02842434261830a1d243b18cc3238e2ef40cc8bc483830d941e9803d215a3adc1d783ab21522f9c5f585c7014611545f2857d17da))) (q (q (ReplayFast.packedGroup 6 0xac092806b02662cbc2f58033a0e6118c7588b432415002e8f2800b00662f74218823d16ed00d6024801186220042019cbff0b9a30f2009c00907fa101c099806d165e04cc2dd849d004a004c16d810303a61c3c44740098012004e0248011805a00940158b16801f2d0c16f400b8bee2a2a004c507001210041dd8d870ba60844005800d8c9e17fa005c21f0ba608446c38237093a0094015850505b612ec035812523ca0c441678af3182a302c5c084a70bee2a8a004cd870ba60844282815502663b9c76b8e35046e0c44167806b024a2bcc8f28bdc800f02b4150913680072ea48f2400185be0004007803500062f840058be300122e6407b800d17ce062c0a18b2d000e004c5ba844b088e01ec04a8beb17ca050426e83731c721ffa006c01100122e640018be1006a2fa40a18b2d07da0032008c00b17c6116c0048b9901ee004401983c5192e13640a19055191a08e2019c011006a1bbc0018be117d2003c0048b9900162f8c1ba834d02862cb41f6837317ca0ddc22d8001037a121c5ba8ed7070a10cc3038a2e80231c7c3c1800b17c6000c5f08035001e00041e7840108fe2cb40de86ef006e2dd4008836306e60ee45f28433193a0e2a008c00b17c610045968001001e06f45ba80c520aa016439187630e421c7422d8009173205045e28edb177a375c612828d00662fac00891870a6e2f92019c4dd05aa365436d8d3c802300245cc8c25051a03dc0e790bd001e375c000803500162f8c0a08bc508022cb40de8b75018a01cc02c8beb0b2614e40dc871303fa1cd412c84571e820c6c23d8bec8013042c0018be1006a2fa40008009079e0fb40794009824e00245de81bb002200cc5968047178a002c5f1800317c2003c000806f08022f9c0c580d5037a2dd401e81891ad900ce01a818c8023000c5f0800f000200445f5857d17ce062c0a78b2d000e061a008c009177a00d45f491af0e921c8c0c8800d801e010a004c05b00062f8401a8be9001a2fac26281c30022053c596800917ce112c0094009801e071c0a78b2d0a3e002c5f1800108b62ecc14680091dea16345ba8073214e031438e8e3b1fea2f9422b8373213a2fb2004c28d009a014c5ba8bcb00e6429c062871d1fea1d9c22b824b00122fb2008c00d006a049c0058be30002165c0b4804721a1003603e812700b6002c5f1800317c200d4007800108ce074c0838d4301822f9428f828d00f200345e28169036a011c037840117ce111c06a8732801b000c5f0857d029e2f9c6478b2c801700d45f4800317c20f4c0078001037a2dd40058be5086600345cc8143165a125c85380410e3a130c3c0814117d63b845e281d7011900360058be5089e000400781bd16ea000c5f08433007a0d9401a8be907a6131c6ba87890f1a1e0c3dc838b0c0e13e2005c001001e06f45ba800b17ce0e9c01a8be900222e64263800d08a615f45e2803322422ef2019d14b1db5004601a8be900062f841e9800f02862cb4853871d0f0e3adc5f590a501410036007803517d2000c5f083d3098e35d43c687490f721f3466184f9177a03e40838beb03861584035851f1b0e069a005c03517d2000c5f083d3001e11240c580cb002611c459687a502861e2c8568b98800700d45f4800f0002000c6de854f16ea00345f1803300162f94639852d0bea2f9c5f5859708a62fb406584c3038e05045de81bf1732176c07a801102be1e8432f8476806700345f1803517d20f641f0806717cd003600184b500aa0dac01d83a3147a0b72005c00f0002000c6de8b750a9e00d45f4844f06d2003459681431732053c2638bc5075606d406381710f1a002c0c487490ec62ef40968ecd1a860cac0e88bde801b113c0078001000636f45ba803517d2429c020872509861e9c5f580390ae62f9a001c03517d2003c000803317c601740018be701be2dd4039800d17ca113c0348087165a429c06280410e3a1c8c26084c3098e1d8c5f58b9908ba15f40eb8bc50ffe3b6c5de807d01823a9c146813717bd021e034803317c600345f2844f001e000c5f380df16ea00d45f484070286053c5cc8bc5098e031c0b8814b031236bc271856b010d01a60198be300062f9c01a8be907c2019a006c00317ce00cc5f1803517d231d459683e1006a000c5f38c75165a0db422c8081001e037c5ba803317c601545f490a70e3a1c8c3a187630f72003425283a3164e222407b80f917322ef42638cc2801b00d45f4800f21c613dc5cc84c301ee05045f581070111000e0198be3006a2fa4007800108920f6400187a50f421c840de8b75214e2cb40a1814f17322f1426381b50021000e0198be3000601a401a846d001a104c8444089977a3b6c5e2400d80662f8c01a8be907b211242368143029e2e644608bc50b32131c00681b501aa4424387828d00221d7476682b504c901a601a8be907b21124007800106da2f9403487a500722cb40a78bc51b7a099c1c6403981a200e4133847080d300d45f483d9001e1e2c39090a901ae2cb4021d0a7031d000e5f1803517d20f64224800f0002000c016836d17ca36f45ba80cb0862001c2388b2d0f4a02243c58068800712945f1804301122cb401a8be907b200e40018b74811312945f1803517d20f64224846d01ae052c27b87b50f221e1c3d2916d21520ec45eb8be5022244342fa814f1f5d) (ReplayFast.packedGroup 6 0x44f440040f19cde07ba077c555022603f2073c17b11de10fa071c13b0b4223fa066cb83019903862a2826e808f450c02340138d9e004a06ec61300d5036e58f8ee881b3152463f409b9612026a063c323018d035e10e886481ab16b473e40d38a8641ba068c559192501460288810819f1c3c8a640cd8aae058a022cb830089032e3898c34818f19046f240c584460d1a061c5a9067102ee482882e814741540ac8f4c81431f747e24095812a028c05089c28147028c05d80c50c66030a051c0a31b2628ea05dc32d017625ec05191e11e6d031619680a323c228ec05d897b1252152c3888f368147009c4f780c513860cb436780bb12f60c8c0518a2f018e24a490480850196296438487110aaa143414c8b49062a2b62065c0c7241202ec388802713de03144e1832d0d9e25ec19180a30d7a37448ac880b019313b45bc40c78146156408b8a59158a01aa062c0a3004629643848514817702ec04a40c3a03e028a05dc0a1017629640518341014a01aa05dc0a10682028c05280a30ca202ec66d89288177214c0518ca30a821c2405089c3065a1b3c328832522aa478472b89a918d902e6157869c814b0d846ea82c10ccd028e04a80a113860cb400a80a31252029451d91e10a96189484540a58f821ba452c40a38f82296408b91e1147602844e1832d002a17dc52980a312f6364c6da40a393860cb436783410402310452a8a2f149a3ed420c88191a161efc1248f231b810286626802314b1025601389ee811b18e4730408b9e0227342544089871e3a6a020c0410249021e29986ba808f011c1ca405d864e017203ec311000101be119804080db1b0479c406392821392025caed128d01260028486802f167440b400d8726361a003d04d19a9001632786c7001a001432780070a1e005c35a85bd1f1a329409881de802f193c00b80070a1e003471786ba802f003400380270a1e193c2d080050e1e04c48a686fb17f23b3a003c007003a005c00d82231785001e327870f000e01b42c98555001a01242de8005026207cc1ce404980da0034024870f000e164c2aa864f20ea1ad42d285a70dce168434d85b906a637640bf859b000a165c1bd8f5700d604945288a61146e10645f886571b6630cc11d84c3047d0126006800700da193c38780490b7e3e4c35a804b1b3e15548724049801a193c3878c8500921a94242806e801b001c0368f1e800f001c82a864f0e1e003403180050c9e1c3c05e807d010e445c68d408783b201b403190b5010d01f603180050c9e1c3c34e91170d01018e003806316b6193c3878c7b0d49018e03e800720aa405c44e870f00da33ea006d0171a52223a003c00520aa001c2b480630019001e2b4856b0c9e1c3c2d086d9011222ac33880070d39022636c8f450b423e542b5864f0e1e223c35280e3211e022473590770961022602b85a1073a3e3409440878ae61c3c3758c1280fb009c327805e80c715cc031406d8c9e01b438780630b0a160c2ba815b0d420014400821f1b320c6a036c64f0e1e1bec0ff85850b0646c429782e280d31b2c7644005800a088c5c5405d8a9a191c38a4055946e260c49789f5010a0adc56b8c0c800b0014387871b19c60174562855500aa193c2d18e2f0d760c1c18a86de80ab001438d864f0b4616f456285551f1a38bc2a789450e1e1a942c0855719c6017437780551bae0c6435d86df1fc20bea02ac70f0c9e00143528485158a160438d85730b0a1a748a1866d00aa04d481b40558e1e001432785a30b7a2b1435285810e361bbc2aa839d19c6017436f8370807b006400e8b5300aa3eea002c0050b46193c2de803d00be2cc42fa403d800a193c2d185bd0e1e14ac8ae40058b46193c826805d22861c3c632862f170a19ac34a8b270b7a39346be827511a232a402b8d2300d2030444a80e7189e153c2aa820d0ade38bc6528d9f188a0c7444582f91fd60bcc0118125000a00f2034cb270c9e168c2de80570c5e09d4826914301560b34104802702fa0d1a033c33506bd017632785a300ce01742df4067a286193c013805f0e36140423f81f080bb086c8a185a304460b9447f864f203e1c3c37d854f045e16f44a2820d00ba10f418e888b1aba35548a6892080bb009c327870f0df6153c80f8dd70b4608bc2aa85bd194a10f40c18c1303a64534271403d96362c445748b41031200f202dcd7b2135016629b8c48808f168c8c6821904424514212803080870dfc5644041844e000201ec947075224ba01dc6d71f6500e67608c88806f024c143403584660002019c315004b0aec191834104be0b74167821315ba11f2009c323056e002e1968ec8801300240018f95164e3e4c3278397071e11fc16b870f00be44c468d4003964e000c00486f7211d000e0058b270a0a000a005cb270012002c11b801280172c9c0058009059e3dec33d823515ed004e009824704862ca2009cb3d048a2f42005c5050012194c68091150b4208c45d48b2723ca15c2004c00915d60b74004d05500160e3c0048888801741546c38507001201245d685bd0dea1be4005840111120df4215856309c605242c9400b8012141c20583b71111002628285d3042200242dc85bb002600d401b83fd080e04cc0368b2f004a17ac11b8bf1046e01ac2e9821f059e392c0054025826600b4012802b006500de1fe802d004a)) (q (ReplayFast.packedGroup 6 0x844464412d8182011c2fd819300462dc40354127808e008c02385fb00d618a40c940c1808e049c0118047018217ec03583c30325049e023806b027a030408d88e10c9637c208dc60d008d017606087f90ff6046c0968135024e017409ec607008d01763ef805d00ca237202ec0471146009c35e807900ee18e430d86572126211c02e882b1c7e07e427d8f20824f1fe43df804700ea01e430388cf1b82049a09ac0470c0e2382096c7f90f7e011c01384a31752084c10d8223000a04b409a88d2827705e43498888826b213402386bd00ee37c4453864b1e024764419412d80e201d403c8dc1027a22ea08dc0c1022e1fe408d812d008e181c09a885711ba1fdc6288255008e1b246ea8329026f1c042fb8657224e064a09ac0470946046a096c7df00f201dc6f6411b8ff21f7c03c80771bda011c303811b109637c4422807900ea1fe43df8dc1074a210208dc7f90ed6190468182130235049e65e88b4823701cc03b8b3e822f008c02340c1808e0304306887681e32ea402340df80d6011a060c04701be030481d88248183030441c80470946037e303886e8183011c0c281510426219c35e80771e01011e3cc804681631afc4cd4047818220dc023854d1159011e058811710f6037c47d80c1106e0c9403a807300ee011c4278641018e1dbc3b68759032e04147468aff117d011e058811b008e03c208dc6bf0d82239420788be81e3045c43d80c1106e0c946ed811710f6037c47d80c1106e0c9403a8073032e04146888861057a3ce2058c11710f6037c47d80c1106e0c9403a807900ee235c2a380f1109e02c447a86350c3903c60398077018e046c3de87688163030441b811710f601d403988d70a8e0c940788197020a049c45f90850d7202c2093c0c1106e045c43d80750a8e0c9406f88fb00f21b046e087bd240222b2078c0c1106e151c03a80790eae1ef46e08529117e123c3e788cc81bf030441b800511ca037c46b854f01e223d40938357109d03c632480df0d8e235a06fc00511ca1c3c08b887b018220dc192807500e6147c2a380f10f861f1c3b687dd0eb6390c0cb819511ea04140ee80df117e04b4747884e81bf155486e850f0876421406f8c730b2614cc33240f1818220dc2a3807500f237042938529117e156c2478c7911990306662807900ea03c43b487bd0182235c09b8cc50182235c07887690f7a01e403a8dc109fe22fa08dc07500f204d43558528818303c43b6877d022e331443d80c1109e0c8c08d88fb05763bc4709411b998a03c43b487d1000a2394721806511e903c666280c1109e045c43d807300ee031c47d80051d1e2392060ccc500ea01cc03b80f102f6390447a80c116d219942bd88fb2142196c5b740c1998a045c0788e4111ea046c3ee881b10f601c4049809105de156c2b28567171e0304430824f1e8103c666288ad00e201e403988d7027615143e1879b0fba046c47a8f8104aa044c47280f10c86024c2208383070e225c45f850b11d5046e662807900ee390c47280051bda23ea078c13b0f861e6c66288ad0a8a01e4039857b11f618fc220837f01e2397408d88be8277331403a80791b8222fc3e781379776233209ac32300e601dc3208fe2826701840d741318186463202dc091012639040b9817704aa066c02d8113018624ca095cc811a29045e4c9807900ee04c447a81170266239400288fb026a22fc09587e51bd904d608b83a48267045c09888f51c861f9409583a5117d049e72187e70ee218dc09941178df218cc09888f5024e20dc03c807300ee045c47284bd000a213c47d83271bda0ae480e41178c6604c447a8127106e390c3f387710266213c3288116826701cc03b83271b9904c609388370262213c45681330c92192c47d81ed11c904ce098884f115a191c09388370a9a0c9c03a80791b8637c42aa88d7117e37043608c668263049c3898c270c9a22fc8a8812d915a20dc2a5807900e608bc533859b0b46084c47283871d3104ae389807500f21f146e0915111ad04a6908864d04aa0b12093c1270aae1c4c03c8073197a007c45f88ad11ea04b42a486390f2e11041c384bd11c9049e093832903f201e40398077109e04ac47a863b197a22fc09687690fda04c447d82b90cb6342c13681291e121a3c361821311ca064c23684ea8263009c2ab8d3a825b01d403c80770f7a1f446e08ded1c86235c47d8b3111c904ae57a88e50aae1c4c6278116824f155c03c807300ee334c1578cbd117e049c427812b11ea2bd456288e502d622b410a8549070e1e7c136412b80ea01e403b812911ca001447d8ded0fca1f146e08e1311ad04a631d807300ee08547218e1904d9049e65e88bf0aae07e4389807900e601dc85a801f11f622b447a90810a9237b42fb87e503261e7488b844102370e1c47241178c0623ea023c8ad0c72190c47a804711c903de39b87f081c7008c09280e30dae475410b8fc30612484c07b40e381c6008c09291d51f86014c36b83091a8a03de18081470dd9038e011812523aa3f0c36b830920aa086c071921306020bf40ea80f7027d02ce3238989135d02c624a8c2a8103192c3298b2a80ff01fc04080b101663962089c02f0c9a16c412981068223446c01841078c5647ec3174103893a175451440a98e2607fc41d80a9053e165207ec92514a103d62aa82aa81e7) (ReplayFast.packedGroup 6 0x162c4a140b98c062abc031865113a6020450586c7154a2dac32b80a700d6049438486bf064a151c05c8f38814f018c3018aaf0102029204fc0630102282c2bd88291286305c546406380c62aa404f8603155d027e04f899900c62aa432286bf0102282c1918feb13a60adc7658f390ab618240a58a6d0a924314546409f80c62dcc55440638102282c4cc8323000a2abc15d864100c60b3c62689d30a36020450583150dd2033456e8a8d1286152c79c4081932604940408607155102060028aaf00c71834092405d80ba27ac024860f1409017602e8a070e160174503851d0092281418585f714050176024860d1409015628c80cc8087010c0454049800a280402485f114050126112804914023e541098f4506fe281c25189690b42193c35e806b06aa244c04589f68093181c503404784aa48448c68f19084d00fe0078307003900ee002800f005f2d444794029808e071200ec5a1003a361c76b90db0db63fc401482f51d7217841de90f28053168400e82dd0db6436c6c38ff1193e0cec19e9055060208ac16f80530bba00fa00ec029072e1b6c2d080d505ba16ec00e8fce80531b6c16e8f43071e41547c585a107f6222407f8166803b402416f400f860e0b74014800f0076084c5c18307003a009c011882f1c460b3c7878054805300a41838d3f001e00ec1098b83003a009c011833713ea290471186c1183100a6007803b04262e0c00e80271a7e008c4fa8a410d82306400e8b83004624bc69f8a41004e27d419290550426087c71c8095126a29841758a36801f0124183802900ba08140178b8305be2e9c029810b18ca41540078c03164a0eb47a28d450ca22c040674049803a00a402e802f002a012462586e90c061bd453c809480bb0c1c5b04049860e00bc116820500522e0c16f8053021641540078127164a366c77180f1043e20ba017c029060e03da014c2f7060e0b7c36d86d7060e009c0ab8b3700520b3c10f85ee80531b6c36b8005066d00761838d11005e007402e81c90242313416e80530e2e00a400286510d2235142f1833680532e0c62682dd00a6042c017801d00ba07240a38063024200a4417809f0091018e02e802f003a04840e4871705ba029c05580291806354c031820503060c8404080e680bb00bc00e80e505be055c1ea402fa36200bc02b8d11023a35a436b86db066d00be01789a706e21b5c014402f8db60dc44d34029804617f4092401d803a41541b58c5f06d600ac00d9055060e32ec07583a0803b03ec1bb8375003a00b4014802f060e2d9460183cb220602bc02e83d681f70c1c58680fb1ab63674081905505ba0b7c64680530d7213645d0820506010396072805c81f70f5c02e80af078a03ec16e400f8b56003a09ad125024902a60548026825b141c7c883bf052e2022054c519015100e66ae8038824f08140298cb08023006400840c5818a088c008411b85720af44b64035862a00d208bc313079200d2078c6e51ba5039e13d88b080cf0cd40b98067035606b4714831e81bf399c0fc8713004e0b0c240847911f217041af40d78e1e155c0fc8e670cfa44cc3d483b3090a09ca063cb07000a420203cc16d1cd901de70a8ec880eb13b407340738d82359a038cb35193238cc38c8f9680bb35045d24047808e008c023805d00e201cc308811b01be17ec0c985a910321de45b591970cae377c41e8b97109901ce08d80470bf6064c06f885d172e049a038c117008e01c402e834101be08040964071808e01c41098fd302a101c603880730ed6011c03a8135027e05045d4407581be011c02e8341108217ec0118e010326475c27884f50b52210c7c8883c80e703c406b80718f7e1dac06f805d00ea01e403980770aaa2b1403888271bd213fc1098137018e21145dd8842826f0174039807720622132038c0df0aaa2b1402e8341008e01cc03b813d00e21f8c42688e117520adc109826880e3011c02e807100e601dc06388471752086c11180e881e3035c17480df04aa2c8c06b8f171baa01c410b80f105be04dc2ac8773021e007c156834f09bd04de06b821700e23c5c43f80df1c4a011c12a864d0f7e04dc016818102761aec2d481930f9e17b402384a300ea01e44618bbb119d04ee06f86b5020d04de07882df01be09545918f171c4a3754326807110e2137c0c182ad069e3b72078c0df00e2048c2d7810c81af04ec44d87f718a204ec078814300f201d43df8dc1113e037c0238071042e0874362825501ae0c841948893026e229a0a1c07900ea1efc6e080df008e0544720889e81e304fc078883f0283084c3b5805d00e601dc818413f91461dac02e80731d1e20fa09dc7f718a2011c02e86bd027a04fc2a4814102762ea442383230c8e1eda09dc76b042604d4423807900ea1efc6e0876b042604d4422805d0276208c60b863f000a213209dc0df00e204ea0a0c07900ea1efc09f8dc10282037c0238ba902a23904467414180f201d43df813f1b82037c02380710946085c10e88cf0d8a09546ea8e250652224c09b88e0827f1dac02388b51752084c09a84a3108104d602e807300ee0c8c13840c18c6a1eda02ec04700d601740608047022e2dc4096c5fb0325017602e811b026901760238023008e017408d812d0bf6064c2d080c110ba25cc03586111592192c00a8393071e22ec08384f10416)))) (q (q (q (ReplayFast.packedGroup 6 0xc81f80f71582269446c800301f62afc32d80cb19fa286480282bb00d23b2409286a70d9a36d455384912029032e00180fb065203fc0fc8e1119a62ebc00d800319a63dfc140800319a60c6c14d87130aae019c46c82d1019503fe19480f7158203ec55f865b134a17e453b8a19200a3d4c15d831b0492039454a90150d8238cc59a84311ca903ee07b8ac101d6192c00180f711b203ec12d80ff1d3605d446583190aae463a07fc0f7158203f62fb812481f7168c3258d65213e041c0448d25063503de81d800281df2e0c001407d8cae197409a403988de0052006c3870b6a0362001c00301de0c545c340038072003450c83170072003450c8003157203bc03e8b9b161501f601c80031572269410a86bf12a23a2c53b400d8072000c55c86bf12a200344d28215178e29da006c3410072000c55c85f1024a0034194807d1ea5003601c8003157203bc58585f1024a464c55f86370ca21afc46c800d123a0d74157870718d903c636684c50e0503be00a80390f32000c3048ab881ab182400a4003800600ce7398653013d000e01c800d000a03bc01989a512a22b04269864105721c1c54a86c10e2a17dc3d6812514ee3a2c10980031f360dfc7e58a8e806703bc288800501e23ee4019830f01a900ce07780330bee40645094033823603bc28880f1000a003407b89850c8200ca07bc11b01de0014006863f0067144407b86c11e720c3c01940f78bee406454940f1926229942a6893881df001407780eb0d5d03be013800f002a001430780d5859e268c53a894f13b2285c59d80d5010a0cb406e8f3681d7183c00a40dd905a2b5a019c03312c103565fe89a28073181c01c407d863a375c915403980d6183401c405f8c22005201cc6bd00722ea4251864b0b46084c00289a3129e010c53a4039834e0354005830713ad0036006805f064a01f4508803901ab0c440d3403980fa003401c806b157101f602f8325064e00e430389a5143201f46898b0a80fb181c01c805f064a0c4450c405f807225440068607129100e601c86d300be01f42f3894e80fb003402f86031291017e4c9800d064a284402f8603142d017e11280398072264c4a58325142500e600680390be2252201cc993001a0c942f88a10801b0374075800d1202253419189170dc6242c03e805f12a200e4113811680fb0034002860d129d003607580dd064e0c944d0896d0dc6192c013896101aa26945d491cd00fa00e40068e9b042226441bf886b132d01f6113807c81ab0c9c192896d0dc20f2406a803881d70374251821f1c460e544a68abf064a0c4c50a40dd81de445c07780dd01d60c940788a19024a17142fb8ac081e3388c0028313142e17dc50940eb81d6252a077c0dd00be00e406a80eb800a17dc4a740d5864e0c944d2896d061a045c113896080bf017c1938325134a0f244b6405f9202254419183c9122d00e64cf83271295002e173806b00be19240a882130016181c4fd89190d7a00e44b78f010492039a01ccdd504aa357401c816480bf181c005860d1439002e2fd832d05ce01ac30386e101e20c9400582af00be205407590fd16f616a4326825501aa4492075c0eb1209017e03585fb00160abc02f80ef0c922c82077c05f00d6181c2fd800b0dc243f484d8b7a80bf0b9c0358607065a17ec078805f1df207742ad800b055e0c94370865718aa03dc87e8b7b0b52035633a86e1105e43f42769055065a0b9c303815116723e4410b80ef08be0d6c06a40f78cd230dc19b405f865a1b243bb8e7700bd002e17380f1064a1b2446a8ecb0016195c02fc77b0ff625cc30386e10c1a03ec32480f700be0cda07bc2e701ee18a207dc55b09da1b8487e882f09c2053422f855d1ee22ada07bc64900bd03c630386e112a616a43068b9d172e2552075c6491239039e00286c7203e2c52072c4d3001d038e105912481ab1a1c3458af8819f1c3455040a78c963a6c044841f02ea018404ac1771aba19cc46381a8802b1e6400a4093842a2f1a048c091012637546178ea6802b00540678094802b02543068005002902560718015004e27d400789c7057a1b3c19685f7024a039449783251e36002c67f8a610cae16a404a909f049203546ef8983168a084c053409581c6003c4e38015004e27d419680e5125e0c9467f8779012a1afc31e80b9182e29447b88a4081cb009c4fa80e3002a039419189831fa6087c301809481cb038c00789c7002a009c4fa85f7024a1b3c15e8f1b1d96002c530855b0cae16a408f91d71e0603f206ac0d501c7003c4e38005004e27d419680e50ca2025435f8829203e02945208a3701c624bc53080c7064a0bac1218c6c81cb271c00280950d7e260c322802713ea0cb40728a51146e151479b40e581ca24bc46f8983001e271c01389f5232e1de43b5877f06460adc51b864700e60f742f98a4081cb237c4c1800f138e009c4fa91970ef240ec04a8f3520b612da071d155096d035600a863f146d033e3038094803f155c00f40cd880e361a05cc5470f6d029e3bb8c51014e2dac32b8855024a450c32585c3224a2e141b682e304b62d0a053c00f0c1e271a04fcd01043e38d42df85a51685020614882ec80c7020455480630946049418a8e22810302043218a6c8103038c3018aaf0102027c40c40818102029c03581251416274c5c7855b0172) (ReplayFast.packedGroup 6 0x307406683c107dd033628c864b1d36450c06683fd07be172208bc0f700d6450c325805f01122ea410d803115e2045c4b386270302452208bc05f00d603dc8a1864b01122ea410d8031007e029c74d80050bc60ff4008806b22862ea457884a3059e2cdc16d8116823700444654119a362148c7164117911234140c0812f1115044e13c892681ef088c5d440078c9a0a14003828881a32e4c7ff8926819f14e400140a590fa000a028c4ff03ea416c28780d100a2325204ac0f7068901861c785a32286192c10d888900c205e4083809502e901de303800b137501be7f78ab280832a8453580cf076900ee2778014803f0b9c0374001803e287c473803b0002126403b89e1002234141888d0302324734604804080ef00ec00f85d9143d01be0378124800300ec00f8a1f11ce17644f08cfd002234141888d03121204648e68207000200c4113811280e70ca46d38c10807701dc01d801f143e33f46828d0310f22c5201dc01f143e009c556807719fa000c1e88a5b014a2b2c5b68b4710b22e6c566401f80e6000c08f811b003e2ab401d80a5a12a28b4712403b80e6007c1e88aad014a255c2ab811f06ae2b340018acb022e093200fc0a512ae0d0400f803a823f049c4d680a512ae01cc001834105c6084c08d810b0bd2048455683d11f5a27840078b67023e136c789411b80e6046c0014127814a04544ab410b8646480c7e840a5830a0d04039812702162c1c54e8d11014a080487d410b91ce049c0c28073125604ec2f48a9b0006151c1928bfb100e20643de87d1027a042c4888a9d00622b2c45b81251ffe0f445b6413d864a239c0938073125604ec54d8bfb10321de42f480030a8e34444f0832d0d9e3ce490d8b8f19fe0abc0ee83d1159a140c3f9413b823a19bc567412780e626b490181270bd234fc3e789e107a23eb2093c0730006151c1928c43027501de0398a1f00ee009c2a780731a76287a03bc8e700e6287c38981ff00ee26b401385191cfe0ccc15f835e80ef01cc50f82cb04be02a2039c12700e6255c1928f71153617a42a58c170ef204ec4d688df159a0af467f8f39065201da09dcfd1232e084c8d889e080e733f44738073026f154c0bd8e3f1c2631041c4824f0aca22bc7fc8ea680e729fc67e8a1f0aa626b49018323056e05ec71f8e13194e0ca46f4834515361dfc0394135994e3f4a093c54f0c3e0d5c90141139ffe049200fc127159a2d5453f808702261bd409b84ff003e2a6c5658b47026904de08986f516aa000c53f8545010e049c5668a1f02da04842ab89ad0caa36d415d832306521edc3bc87ef065a0d244f081dd0dba0c6c3118ea90d762a6c2668e1f08da3d72093cb55000604842ab83570e1e2b144d68a7f15962d1c2a28127143e00ec191816d1e4e3dd43e2848d0a4e37d454d41278a06035a01dc11314fe049c56686510076222c05581eb1d3900ee53f85570226049c5668ac515962d540018a1f0ca226b4191812111da049436c8d3f0075049e50f8b55000615140908321063a0ca46da89ad04f63f4a089cb550006044c70181268227155c6e1901f159a287c53f8b5500061514043812102da05dc09b84ff1536123408985251b82105c09d89ad064636d415d83290dfa395418d843104922cd209dc17704aa04c48c6862d006e16a48674113943e29fc001854511ce1f144078323135a46d41b0811314bd04de80f8acd14fe2d540438acb168e04d427f8a9a826b196c0b680031f1e3f743e187c50d5a1f7440e8f151bd9049e80f8acd0aae370c50f8a7f0a8a021c08f8aad024236d44d6851f11ce38945658b471e12049408791b51ffe0442090c4ff0bd1047e53f85450a3e287c26086cd0aba3fbc381816d1032207c3df877f16da38947c489ac810f18cc80f861e80ef278456682bd00ee255c18d8dd5063a09245658a990cb617dc09286db023e1de43f78ed10d1e077457e846d16ae35ac0ed859b010d047e3ef8bfb220e2a6c2cd85de80ef2d547208aad15961b3432d80768237151453f411790321efc5b641039e82335a07fcc21183614845df406387d2103400a4035811603fc506810301fe28340458035044a018a01ac2270b8e0b9c01a808a82073fac4dc40ff81fe180c50440ff8116001450685f703f6018a045ca0f00d603fc4b5860714122ea410986bd0c96168c3068ac90bf627e4506837f00c6022c1aa891481ff128c3038a0881f71ae45b240f7856e0af44c640ef80d61b8405d40e3865a004c8248b44814f192c23480e280af0c6c1458673055a29ca001c003198a000c053805700d6192480f40a780ae01ac02b860d01fe450c07780f700ae000c50b89d901f6268c00986571752184484f85fb043600540538aba81ff015c07f8607156d03fe306805681f7128c02b40cb858e42cc12a8d4f03460c82034c37f070609fc00a4057800633f406580fb152a000c0918de900d2156427e8aa70d9a2ae44d28a1900ae0c6c1948f890eee31443048b0b0e06431c00a4057800603ec54a81231bd2032c0348ca911622b0402b8b6701d503ee0348ab90196269410a8a770c861afc2a480f7143240147e840f799fa000a065c0031fa6000c5c1800319fa276c367821300d22ae453b80cb152a0e1c00183611ea62afc5c887d518a21bc42bd8ac08197000c8da88d91bd2085c43f91ea80d3)) (q (ReplayFast.packedGroup 6 0xa08cc54f0005045e24c8002801b190c006410d84460e7a048c545070101ee03d809080cf07a40334107a0aa105207ec5490fb502e605c886880e3152403840f79be2000a079c5451501032e19386c102860adc7e88f39042646c40a640c983323dc40b740c78012375205ac383002902c62468a7c813f17c4092407386fe0dc45a88b91021a3422004c0730012194480f870f0582238c352407582862dac0a6407380e600260ec80050002002478f80d480e71944363901f0582001476a8073067d002676a81cb001233ac0048651000a407c3638073a3620c1c68880f31e49002638786511de616342ba858302b61a82003c00700e6103c00440738046045c0048829000d008e30180008013008c0938147019601d400480eb022d008e004811701d6008c00084d3000d008e004811700e6008c09080cb05760c8c1a2877f028e001c05885450006180400a850b1c8901ce0a380cb00460484004811705760c8c00383291c260c6c001824900e6000435f8deb18c501ce0118121065a041c07280068013002409380cb00e6051a03ac007004604842698001056e12aa039c54d004604841918005000202c43b88c768013002400180072076000435f817d004604840658323028e151440387bd09fe01bc07b4009800e40ec000807510e9001e0038161000e18cc07e809f0339001e0038003023e1b0401181210012049c0ca8073019602d4083832d11be422c08b40b580e6032c003800311be01cc06580230242047c0048127182e1de40c38007000603f408b8cff057a0ca418d8e3923620c1c24f88e9100205a47d34073823e1b040118009030e06540908127182e1de403981070046048462e8fd080e7008c8cb81208013002406580070006047c3608023024201cc70983291e6d01ce08f8549028d00260038003004603f409b4007800e05840118121000e032c191811f0a861b043db88070ef21ef48cb8107001e3f440378213042a03dc0048000800f047c03980c7020e1b3c0118121065a12342a186c101fa001c39c857b0002049c0c38147243631b4064897e800f041c0118121065a03f408b908b0bee049c0928557236a043c7e98809042e0b94003816d0642418c05a4073818e047c2a186c1004603f45c18187100e1ef4037811901ed01be2ae80731d2d001e003806e8083001c02041a1800e2c4a00fc007003d042e003810a8003001c0004087800e021a03ec00700f9031e00380c68097001c0254125800e04920cfc007174506760038b068337001c5cf4199800e296a0cac007152d064e00387b28323001c33f418f800e29ba0c6c0070605062e00383848313001c5614187800e221a0c2c0070c3d060e003870c82ff001c42d417d800e3fea0bcc0070c2d05d60038af282e3001c8fb416f800e3bea0b5c007240505a600391e482cf001c8404163800e26ca0b0c0071edd057e0038a9882b3001c47e4157800e2a420aac0071569054e00389d482a3001c513414f800e29aa0a6c0071395052e003898e8293001c5384147800e2a220a1c00713fd05060038a8a827f001c454413d800e24da097c00712bd04a60038906824f001c4ae4121800e289208fc0071541045e0038ad4820f001c4f340fd800e23da07bc007156503be00389bc81db001c4e740e7800e265206fc007136d033600389748197001c4da40c5800e2142059c00712c9027600389e880ef001c48f406b800e2672032c007128d017e003890e80af001c49f4043800e2a8a011c0070086000401183111a26286a021c023222e001c01185c501fa2b52011c0070e26008c000804303f2155c25780df1061010e003895d136a008c00082150d7e001c41d82af137d008e0038027136a134c0028aa115aa2a243608cfd12ba4744572400b8926000a003c00700d6017c5d4800b1f02450c10d85570046466c46540239592001e00380430046017c005806b00ca01dc324897d1fa632a402b407780d6192400590552392340c2a98e5f1ce232a4359810706360c8435c86b5066606740d190911e0e03b4336873e80cb010c005806b00ca47246818ca906360c841a581a105bd0196021800b111a32a47e940438046002c035800701960d82003c00721fd002e01185fb00ca002c5d4806b2286017c062800700861834541404380ee002c5d4821300d6168c32586bd0086001c27340778016128c00382b080cb002c25180070bf601dc032860d135d019603b80650016128c00385fb1752084c35e809d0166246c74589fc816701ac2d1864b000e038c059864115050276003860d13c501de002800a80cb17ec00584a3000e001403289af057a25c2032c2b705722882005c5fb0c0e001c4ee800b00ca3b5487f406580be001c03586e102a243f401fc64901ce01941064007807e01ac01180ef00ee027400340779fa601da003c03f004603bc0038077014f14640224077807e008c003806b01de2e5c03b81510b5247347c880a880ef054410986070d7a002c03b896313922f1c486409d877e16a44c58f9109963d42003c06b213619d412a85a9231a464c8a78023000e3754145821d042e04a424d400780d6340c00340818db6011a01fc06b0c96017c04484a31752045c2d4810704b2450c07b821b007e00c40028011014e450c32580891d36086c16780610102027458b82db0a32) (ReplayFast.packedGroup 6 0x20e0a8824d011501e601b8f7f000e407c018805100b6150c00d804506463ef47e981510436327c32d85f7014605b409287bb1ffe00d2033c17518d901462ac905500363ef43a08de901ca134c09183910436009c42f404185761dfc3b88050804302ac0f581731d39006e01086f50aae006c0fa81150a0615b47e98593050606c200dc01b006e2e0c05380ba8043006c01b804102ee05cc7bf901f0062155c7e981f50041014680787d6804330ec45880c30d2e0c6c31782ad2316201423288db06f20082024c387028501062ab8037026a0c8200dc001006e12bc276804100621bd432a81470aae415418e83211e9a0a9400d8813025606b40f588af11c605bc2c74041800200dc25784ed008a191435f80490082050c19182151fa2150c028814e808300dc00084af09da0104024cf7f0e26019c32a40418112001c20c8545000200dc25780450082012432a8083042a01e2041c37f070e37cc02d40798b3a191440b8bf506460542024c4190a8a16742ab808309fe012410a848d070e02c407e80791d31020e20c85450c8a1afc1918f2711da1c54616879d024a1f4c041826308820dfc47980b481072e441bf88f30345010600086bf008a00dc020803480cf155c0fc913301ae019c0414089800e10642a280010b3a3a8c3e187dd011a09247fb40838f52368a022c037029600dc04180df000a000443a84ed008a02240a3816d000a00042ab8ac5000e00dc27f80e71fb202c2044c557158a00dc7ea4083970633f42ab80370106222c83180ab1b11020e01b8cfd019a2e0c059832d1fa6020c09280c502da051c0bb85451fde01ac7ff88890045021e0108e58810700dc0418b830165020e01b8cfd0aae0b9c7e981f5022a30ec0d885f70132037c0568ac51245016e80f804300b601ee2fb812480b7010c01b90550aae3dfc0c9805d00b63f4c03d81f518760424404407b806e039c15c8641001e3f4c07682131e36038c003405b9efe01742ab803701ce00c482a814f0a8a016c0448ee92336222202dc0010bd2010610a810a8063051c82a81210df601ec0418e210082016c093831d064200c4152897680b704840208e21000615fc02d4083806e020c35c86b5041d020e03d901f024200dc0418195030e0c741908c9f220a00dc33b82490652058480f85bf0266029c164408382421bec01b8083000615fc0d68b630641020e03d8137085101ee7bf901f006e02f40b78195082e06042308465063a222c00381671e9a0ca47a58f090249016e8df81090061010609b817d030d00de2bd8cfd0aae4154020817302ee020c18c8087000e193402d8037067601ec6a78c83187602062848081146500de326905519d6201401b4087a07e0004301804119fa020c0b980d1067e0aa4309857b0ce643cc81f80010c6e0ca40bb814702da41540a0808708323c2409291b510123c0a068d03f0002167431b86130082051c0b6857b20aa034c3e780e10282010c20c80b11fba084c068816881c340fc000859d0c6e020c194804102ee051c0b6865b01c210642418f09091204948da860481c340fc000857b0341034e81f800101060ca4020814702da15ec301808782aa32dc0a040838106021c24491ea810f020c18d87cf0082051c0b6857b207e00041248255000e057c2ce81390fca1f743e2881b18b605241268140810701040a3816d0af640fc0008dd50636001c0af82490b3a020c09c87e50f8a316c0d04083891a06d203ac11f00e9016e326905500b62f32020c0410639018e7da81528083020c031903f000233f471280070b3a15ec0af81d9220a156c194817b20aa021c24486b70d720c84445824904a203ec09c887f1b4604cc3f2804108d61f14070815d023e322c0dd8c06810f020c0318557021e021a031c1d919fa41542ab91bf19de36e40fb85790afa222c753846700c5021e2bd903f19fa020c71281d90ab60ca4000888b000e1814190824902d21c12041c0ff23d607d40898cfd0aae06b40d581050222222c041903f010e05ec2bd800100f60c8400382490b3a04e43f087e50f5a1e74069814f0a8a24f209cc619011a047a088c557035604140d68113065205ec2bd9055207e00040c5818d027201ec19d8321000e220c12485910b2e04443f084ed0a021b343d68c2902ad04e60898cfd1115044e0f58557035a0c8413c8fd2822304e40c640ff865215ec82a8557207e1adc35c83211c4a0924127825101fe41f40f5833d237e316408881331b423cba07fce250642092435c86b7065205ec2bd8cfd207e222c0df811306de1254099800101fe180c0c640ff81fe0bc41ac4133800e000409281690d963362089d055064209440898557026506fe1bc819882f741542ab831d236a043c1908111049e04dc0c3800302f607644578ff9114106f6004831c806f00dc43841bb82820af40a141b98c66407c0b34195828e04840ca41b7811e43f201dc03b016d06d63018042836702cc042814c823f196c0a040cf823e033a0d7c00b023e12e20d4c6db09d5069e20b8c65024906961e78470802b0fc400a41a387d600520cec51f19e9066628f842c800714ec00141958a7a000a0c3c53f00050606211800282fb1094001417b8842000a0b7c565000505862b1800282b70604001414782f6000a09bc49f0005049e25080028243154c001411f8aa2))) (q (q (ReplayFast.packedGroup 6 0x254768832f03c200a2023c14f0083001c023805d0062060c00a80e7057600dc02b819f019200f416781b50026000407680dd0081011e0238031006e1b0400380c9002a000c0c880c11032012437886cd1b6a01aa024c047000e00f401880370cb6032436080150322030440c8b6b19321f74194831b02ea0b3c124867700c2441c038859b01661b6c1ac4047800e00f401880370cb61b0406480150006064401a86cd1cae0ca418d824919321f7432d86c10b22167c0008125222e03340ba80708083196c19186f30f6e203472a877f008220643ee846d0692084c45b81dd03520492014c6cd0dfe157c01487a1034900de5c1803700aa006c7e98fbd124604540fa80ad013236da018c009007a00c40648191000a00042f480470092050c0668077070e005e10a85f10952069c00b4049807a00c40c880c9000a17a440787b10002011c045814b0092084c001806b09163f2c06c4049807a0e1c2f88125002e2e5c06a4047829e039c02e809300ad0116183826a806300c480f801b0dea39e201ec03d031200140b5403d807a3b54004403d8012023c0c2402b80560052019c015007900be58e8ae0805b0364000402b8dc60cc442490b706a20c1485c88010db6473c17f40199a06002600a800902320d5a004c01500120c6c124802b02da00cc000802d000e167401b80c900320134192813d011a1f943e28fed1f1e012200cc0150012006418d8249005605b40198001005a001c02380010d7e18dc01b80c9027a02e409286db101a1f6440387bd00120c6c1288f83001e01bc03988f302910066015816d003200b400380150066475c0178044808f18dc079404580120c6c12480010c6e1afc01b80c901e6201c59987bd0cc601bc09281491fe60352017c01500120c6c124802b02da00cc000802d000e167401b80c9008e0134192832d0be204f47f7812510520d5c20c80451ffe00bc07a8199186101360648143011a1f943e28fed1f1e01143e7805c809301143e78056808f017c19280ee805706f400a4019802a002418e8657005a001c00a80091f0600cc0008037019205b402390e700560064080831b04922ccc2f88b4b0f760494022812d01a9011e05580bd02da00b400a8009006e200c87386810cae00b4003801500123e0c0198001006e032418d824904a22ccc49582570f760112016c0c7002b00dc00a80491c4a00b45e6804701f2014c0264047802a00b46a7825500923d046ea864d00fe0b7c1798c8b1cb23abc71c402d802a0124016804705bd013671282551e823b7c326807f0a1204c4519805911b5011e71282551e82193403f80f9009a0202016c0150092389412a8f410c9a01fc01b8047003200b40ad8097015e021a023c2551baa0bcc32680470a12013c08140498092357401b801504aa19340b2801504aa3222024cdd50029011601a832500c900be017832500920172017c057070e04f2011c0330045005601980010c0600cc0af80010d7e00dc064812f02a20c9440687d9002a001c69f818d18ba2e4200ac03302be00dc06480010d7e05440978325101a1f640ac8007013a3ce4495813b031a090c5c84003805e041c01780150df2000c03c801b002a193c02280750646016c0a840758036005432785430d82015400381b90de61edc40388190fa2020c03d808900e901ee24686c11eea05b403d408380360054327804502a2020c044c021001d01ee20c80911e9237b203cc02f002a006c32787cf0086016e01080ea8007045c0b08147000500be017805b007a01ec031c351013a0c4400f403d80b604940179055019206440ba82cf00c2018c2f880010b46192c01e807911fe08a46358b6480f31f3c02186c102a2037c0ba809d031e3ce2031c05b00f50186092800702c605a411b8ae300c5016e03085a123ba360408b805b00f2192c01e825b0c6101e601780610b4236048ee811700b61b640444061805e03243e780010bd205fc03081910c06027a030c0791ffe1b6482a80610d7616b45a18d0480c3127408b80611a0501e6017817f0f9e17a47ff86d90b52360435d811700b6092489e825b06224154064819102ea02840668f3900f10286064819118c2084c5e1409f81be0544045c2151fa101e662f80b2805f0014000806d005e027a036c0d50001018664f806104ba439a031c80d0142201a017c6d90f9e00ba00bc017000d01860158ca1040e2c8c873405b9646439c19040558036192c00a40318df20052010cb8319fa006c7de8037002a192c0108fd3111616ec2db89230436051c05f80a3033a3f3402a401599fa006c00a85a3203e2e0c022803700620c8c7e9815101d601842de40318062014402d86c10a86011480f806302a2190440387bd002a006c2fb81251f7a3f4c037821b0c62022a031d01f008a063c80f8b8300da027401b81750062014402d85430d82018c022406da03e00dc0ba803100a2016c2a1806c80c73f4c109847c802b00c4028805b0a861b0401b8f7f037201e440387d118a2001c80f8b830036018c00a815101de1b3c3788329116e04942d086d90636022633b8358802b006c018805100b6150c80f8b83000e06e47bf80790d82201c62880630de60114041865b1caa01ec23685a10db216f41bf8f2909da005406d8f9e81071dfc8cb809c80c7020c031809d19c20552031c24d00c5) (ReplayFast.packedGroup 5 0x34004400b802200540b5800d0322032400086bf00061f3c406879b003200d403b81430d9a3a5c0428cf30ab601a4005841717910066064816b00021afc79b401582d600340c880c900021afc00187cf019a01ac40586cd03ba33cc2ad8de6802305ac00681910192000435f801100ce0332008c6bf019220343b6800d002205040a88c77025d004606486bf001a36d403b81ed0285003e06f8141010a04ba005c00b019d003665e800380220034341800f000602a2008c023001b00440068005001e009c76a82dd05be00fc02988b11cbe27c47998d3a801b003c188800d003205e42e5800d003205e4711800105be041416e82130056027400f80430b5e3ffc0038155091603f40a040118622003a006c04302821524360803d101e1ec4008800d0c9a0504021800f1f8e06dc07b9117091a00b2006c00f0022037c006801500c500660078021004d0056325802702b23ba474d821b0235003600780430d8200f40a08549101e1ec440687d9000208547e3800c8023050400380430022000417582131a06003a008c0430d8200f40a08549001e004400a80df003a240c630812f0426404a00ac21f0031004615780150652004200ec24906360ca400a4011801e009c1888011234604346814015801e009c003804302821524360803d0f6e206400a91170b42007432b8f990151007602181410a921b04007803d1cae1ab43678e5b013a09244244015824a05a4713400f801200f401880370192003c021812f01be054419286c103363ce463686f3013a0ca43b88044801f003c02e82bd006e015c19280c9006200540738025003a0494221830701d900760148037019200c4007805d00ae0c9400a80e700660b3c15e801d042611f40cf80dc806700f400085e90115003e0188029006e0324360800f00ee05c400a8191025211f42fb8213042a0494000801d8c963ba2007c029006e00c401e800f0d82032400a8033019a06441678175006a17dc8f486f3024a1eb43b8801d020a0104171401d8d82201c3de806f091600ec05b84ad06fe0074194831b063a09240ad8c61083e0854000401d8d821edc40c86f30ee203c400e804184260f74065401d85ba0b8c7cd8145172a0002007c6c1006e032401e804120aa422c194831d02da00a418d825b006200540ba8037019200f419286c11e721bcc3ad85f7032e04940d9800f2362317c183801d1ce1010608283250d8200dc0648031007a005417182df02ea084c183847d18da0cb40594029805201040a14029800e196c01b8041027a00c401b80c9008e1b040038015032203043f78819007a000c0ba868f01d61de4020813f0292)) (q (ReplayFast.packedGroup 3 0xb3c0ba800903220324001800109a6039400a80390016004403b8f3900bd00560c4800d059e05d400481910192000c00080e502a202741968f3915be2b5c6ae809a8017002c00682cf02ea0024001800109a600e4008829d1d1500460178ad680170004001839920aa0474074821b05c5002602880028003006c0088009002e000435f800d019206440058329002a123c2ae8da71f7d005600a8011001a064400086bf00120324379877100061f3c035804b1d1d002e008800a80130034004816a802f01b40018513023a06ba00ac00d0012006c00680cd0002050c32180030d7e032403b819103da054403480168023) (ReplayFast.packedGroup 2 0xf32000c000840f00020014001800109a6001c07580de800f062400682cf02ea00240c880c90006000407287cf0016050c0a4814d02823eb47eb832d00263ce42ad855d000e2b7c052864b063201f2005c00900060004269800b01d6003a005c189001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28022 : (runProg 6 (evenMask 217) (s28022,get4 s28022 0) p28022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h84 h90 h93 h94 h102 h112 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z804 112),Z5611,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1851,Z7627,Z1851,Z1851⟩,(R u52 Z2678 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4477,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5743 u102 102),Z1118,Z1118⟩,(R u112 Z2074 112),(R Z2877 u127 127)⟩,⟨⟨(R u65 Z431 65),Z4929,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1391 u89 89),Z6744,(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R u112 Z2273 112),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u93 Z644 93),Z5255,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1723,Z7127,Z1723,Z1723⟩,(R u112 Z2491 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5644,Z909,Z909⟩,⟨Z1908,(R Z7745 u28 28),Z1908,Z1908⟩,Z2748⟩,⟨⟨(R u7 Z314 7),(R Z4530 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2128 121),Z2928⟩,⟨⟨Z484,(R Z4991 u102 102),Z484,Z484⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6793,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2310,Z3353⟩,⟨⟨Z685,Z5288,Z685,Z685⟩,⟨Z1762,Z7244,Z1762,Z1762⟩,(R u121 Z2535 121),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4215,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),Z5670,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1949,Z7829,Z1949,Z1949⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z333 71),Z4590,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5835,Z1212,Z1212⟩,Z2189,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u76 Z573 76),Z5023,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1606,(R Z6841 u28 28),Z1606,Z1606⟩,Z2348,Z3415⟩,⟨⟨(R u7 Z722 7),Z5445,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z7359 u28 28),Z1805,Z1805⟩,(R (R Z2610 u116 116) u122 122),Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5703,Z1079,Z1079⟩,(R u71 Z2016 71),(R u63 Z2834 63)⟩,⟨⟨(R u71 Z365 71),Z4683,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z6513,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,Z2236,Z3071⟩,⟨⟨(R u76 Z593 76),Z5214,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1658 u94 94),Z6874,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2423 u48 48),Z3471⟩,⟨⟨Z772,Z5497,Z772,Z772⟩,⟨Z1827,(R Z7589 u28 28),Z1827,Z1827⟩,(R Z2661 u116 116),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5619,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,Z7701,Z1859,Z1859⟩,(R u52 (R u20 Z2682 20) 52)⟩,⟨⟨Z269,Z4494,Z269,Z269⟩,⟨(R Z1127 u94 94),(R Z5748 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2083,Z2888⟩,⟨⟨(R u76 Z467 76),Z4954,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1424 90),Z6756,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u76 Z2278 76),(R u126 Z3301 126)⟩,⟨⟨Z654,(R Z5263 u102 102),Z654,Z654⟩,⟨Z1734,Z7148,Z1734,Z1734⟩,(R u112 Z2498 112),Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z954,(R Z5653 u102 102),Z954,Z954⟩,⟨(R Z1920 u102 102),(R Z7751 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4545 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2157,(R u57 Z2935 57)⟩,⟨⟨(R Z514 u12 12),Z4996,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z6805,Z1553,Z1553⟩,(R Z2320 u61 61),Z3373⟩,⟨⟨(R Z699 u94 94),Z5299,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1773,(R Z7251 u28 28),Z1773,Z1773⟩,(R u121 Z2544 121),Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5677,Z1023,Z1023⟩,(R u7 Z1984 7),(R u126 Z2800 126)⟩,⟨⟨(R u7 Z337 7),Z4611,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,Z5857,Z1224,Z1224⟩,Z2207,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z577 76),Z5030,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6845 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2365 62),Z3427⟩,⟨⟨(R u71 Z736 71),(R Z5458 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1815,Z7490,Z1815,Z1815⟩,(R u52 Z2619 52),Z3750⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4430,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1097,(R Z5714 u102 102),Z1097,Z1097⟩,(R u71 Z2022 71),Z2852⟩,⟨⟨(R u71 Z369 71),Z4695,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R Z6721 u28 28),Z1358,Z1358⟩,Z2240,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u76 Z597 76),Z5237,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1672 1),Z6920,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u112 Z2432 112),Z3527⟩,⟨⟨Z787,Z5506,Z787,Z787⟩,⟨Z1831,(R Z7593 u28 28),Z1831,Z1831⟩,Z2665,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z859 u89 89),Z5626,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1868 u116 116),Z7717,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u52 (R u20 Z2686 20) 52)⟩,⟨⟨Z287,Z4503,Z287,Z287⟩,⟨(R u7 Z1135 7),Z5759,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2112 121),Z2907⟩,⟨⟨Z473,Z4979,Z473,Z473⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6769 u28 28),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2282,(R u126 Z3305 126)⟩,⟨⟨Z667,Z5269,Z667,Z667⟩,⟨Z1746,Z7163,Z1746,Z1746⟩,(R u112 Z2502 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4110,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5658 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z7770,Z1928,Z1928⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z325 71),Z4558,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1187 20),Z5809,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2171,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z522 76),(R Z5004 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1580 93),Z6811,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2332,Z3382⟩,⟨⟨(R Z704 u94 94),Z5305,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1790,Z7268,Z1790,Z1790⟩,(R u121 Z2551 121),Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),Z5685,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u7 Z1992 7),(R u126 Z2813 126)⟩,⟨⟨(R u7 Z341 7),Z4631,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),Z5864,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2220,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z584 76),Z5034,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1640,Z6858,Z1640,Z1640⟩,(R u126 Z2380 126),Z3445⟩,⟨⟨(R u71 Z745 71),Z5475,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z7521,Z1819,Z1819⟩,Z2651,Z3757⟩⟩,⟨⟨⟨Z194,Z4450,Z194,Z194⟩,⟨Z1101,(R Z5723 u102 102),Z1101,Z1101⟩,(R Z2052 u48 48),Z2858⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6731,Z1372,Z1372⟩,Z2245,(R u62 Z3192 62)⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨(R u65 Z1695 65),Z6939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u112 Z2481 112),Z3534⟩,⟨⟨(R u112 Z794 112),Z5593,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u52 Z1835 52),Z7612,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u52 (R u20 Z2670 20) 52),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5630,Z897,Z897⟩,⟨Z1879,(R Z7741 u28 28),Z1879,Z1879⟩,(R Z2741 u61 61)⟩,⟨⟨(R Z296 u102 102),(R Z4514 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),Z5776,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2121 121),Z2924⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4985,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u93 Z1487 93),Z6782,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u112 (R u76 Z2286 76) 112),Z3335⟩,⟨⟨Z679,Z5280,Z679,Z679⟩,⟨Z1758,(R Z7217 u28 28),Z1758,Z1758⟩,(R u112 Z2506 112),Z3674⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5663,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1940,Z7822,Z1940,Z1940⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z329 71),Z4578,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1195 20),Z5826,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R Z2185 u122 122),(R u121 Z2961 121)⟩,⟨⟨(R u76 Z529 76),Z5013,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1585,Z6831,Z1585,Z1585⟩,(R Z2342 u125 125),Z3388⟩,⟨⟨(R u7 Z714 7),Z5434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,Z7283,Z1794,Z1794⟩,Z2596,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1064 93),Z5696,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2007 71),Z2826⟩,⟨⟨(R u71 Z361 71),Z4644,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R Z6061 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2230,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z588 76),Z5048,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1653 u94 94),Z6864,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u126 Z2393 126),Z3456⟩,⟨⟨(R u71 Z751 71),Z5485,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z7581,Z1823,Z1823⟩,Z2657,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5738 u102 102),Z1108,Z1108⟩,(R u112 Z2061 112),(R Z2873 u127 127)⟩,⟨⟨(R u65 Z418 65),Z4722,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z6738 u28 28),Z1386,Z1386⟩,(R (R Z2267 u12 12) u48 48),(R u126 Z3207 126)⟩,⟨⟨Z632,Z5249,Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z7000 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u112 Z2487 112),Z3615⟩,⟨⟨(R u112 Z800 112),(R Z5599 u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1845,Z7619,Z1845,Z1845⟩,(R u52 Z2674 52),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5612,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,Z7629,Z1853,Z1853⟩,(R u52 (R u20 Z2679 20) 52)⟩,⟨⟨Z247,Z4478,Z247,Z247⟩,⟨Z1121,(R Z5744 u102 102),Z1121,Z1121⟩,Z2075,Z2878⟩,⟨⟨(R Z436 u89 89),Z4931,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1393 u89 89),Z6745,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u112 (R u76 Z2275 76) 112),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z647,Z5256,Z647,Z647⟩,⟨Z1724,(R Z7130 u28 28),Z1724,Z1724⟩,(R u112 Z2493 112),Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z910 90),Z5645,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1911,(R Z7747 u28 28),Z1911,Z1911⟩,Z2752⟩,⟨⟨(R u7 Z315 7),(R Z4531 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2131,(R Z2929 u116 116)⟩,⟨⟨(R u90 Z485 90),Z4992,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),Z6795,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2316 u61 61),Z3355⟩,⟨⟨Z687,Z5289,Z687,Z687⟩,⟨(R Z1763 u102 102),Z7245,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2538 121),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4219,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5674,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,Z1950,(R u62 Z2789 62)⟩,⟨⟨Z334,Z4599,Z334,Z334⟩,⟨Z1217,Z5853,Z1217,Z1217⟩,Z2194,Z3018⟩,⟨⟨(R u76 Z574 76),Z5024,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1614,(R Z6842 u28 28),Z1614,Z1614⟩,(R u62 Z2354 62),Z3422⟩,⟨⟨(R u7 Z723 7),Z5448,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,Z7412,Z1808,Z1808⟩,(R Z2611 u122 122),Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5705,Z1082,Z1082⟩,(R u71 Z2018 71),(R u63 Z2836 63)⟩,⟨⟨(R u71 Z366 71),Z4686,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z6529,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,Z2237,(R u52 Z3079 52)⟩,⟨⟨(R u76 Z594 76),Z5216,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,Z6878,Z1659,Z1659⟩,(R u112 Z2428 112),Z3472⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5500,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u52 Z1828 52),(R Z7590 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z2662 u116 116),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5620,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u116 116),Z7711,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u52 Z2683 52)⟩,⟨⟨Z270,Z4495,Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z5750 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2086 57),(R u52 Z2891 52)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4958,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1426 76),Z6757,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u112 Z2279 112),(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z657,(R Z5264 u102 102),Z657,Z657⟩,⟨Z1735,Z7153,Z1735,Z1735⟩,(R u112 Z2499 112),Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5654 u102 102),Z958,Z958⟩,⟨(R Z1921 u102 102),(R Z7753 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4546 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5804,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2159,(R u57 Z2936 57)⟩,⟨⟨(R Z515 u12 12),Z4997,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1558,Z6807,Z1558,Z1558⟩,(R Z2321 u61 61),Z3375⟩,⟨⟨(R Z701 u94 94),Z5300,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1787,(R Z7254 u28 28),Z1787,Z1787⟩,(R u121 Z2547 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4239,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),Z5678,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u7 Z1986 7),(R u126 Z2803 126)⟩,⟨⟨(R u7 Z338 7),Z4614,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,Z5858,Z1228,Z1228⟩,Z2210,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 Z579 76),Z5031,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1637,(R Z6847 u28 28),Z1637,Z1637⟩,(R u62 Z2367 62),Z3430⟩,⟨⟨(R u71 Z739 71),(R Z5462 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1816,(R Z7491 u28 28),Z1816,Z1816⟩,(R u52 Z2620 52),Z3753⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4434,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1098,(R Z5715 u102 102),Z1098,Z1098⟩,(R u71 Z2023 71),Z2854⟩,⟨⟨(R u71 Z370 71),Z4699,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),Z6723,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2241,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z598 76),Z5238,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1689 65),Z6925,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u112 Z2434 112),Z3528⟩,⟨⟨(R u112 Z788 112),Z5588,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u52 Z1832 52),(R Z7594 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u52 Z2667 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5627,Z864,Z864⟩,⟨(R Z1869 u116 116),Z7719,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2719⟩,⟨⟨Z290,Z4504,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5763,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2115 121),Z2908⟩,⟨⟨(R u90 Z476 90),Z4981,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1433 90),Z6772,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u76 Z2283 76),(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z674,Z5274,Z674,Z674⟩,⟨Z1752,(R Z7178 u28 28),Z1752,Z1752⟩,(R u112 Z2503 112),Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4111,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5659 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z7798,Z1931,Z1931⟩,Z2772⟩,⟨⟨(R u71 Z326 71),Z4566,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1189 20),Z5812,(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2177,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z523 76),(R Z5006 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1581 93),Z6817,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2334,Z3384⟩,⟨⟨(R u7 Z707 7),Z5307,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z7272,Z1791,Z1791⟩,Z2560,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,Z5693,Z1056,Z1056⟩,(R u7 Z1995 7),(R u126 Z2816 126)⟩,⟨⟨(R u7 Z342 7),Z4639,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,Z5866,Z1232,Z1232⟩,Z2221,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z585 76),Z5042,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1641,Z6859,Z1641,Z1641⟩,(R u126 Z2384 126),Z3446⟩,⟨⟨(R u71 Z746 71),Z5476,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z7542,Z1820,Z1820⟩,Z2652,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4451,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,(R Z5726 u102 102),Z1102,Z1102⟩,Z2053,Z2863⟩,⟨⟨(R u1 Z392 1),Z4714,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z6733,Z1374,Z1374⟩,Z2250,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u93 Z628 93),Z5244,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1698 65),Z6960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u112 Z2482 112),Z3572⟩,⟨⟨(R u76 Z795 76),Z5595,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1836,Z7613,Z1836,Z1836⟩,(R u52 Z2671 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z899 90),Z5638,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1893,(R Z7742 u28 28),Z1893,Z1893⟩,(R Z2743 u61 61)⟩,⟨⟨(R Z297 u102 102),(R Z4515 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),Z5777,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2123 121),(R Z2925 u116 116)⟩,⟨⟨(R u76 Z481 76),Z4986,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6783 u28 28),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u112 (R u76 Z2287 76) 112),Z3337⟩,⟨⟨Z680,Z5282,Z680,Z680⟩,⟨(R Z1759 u102 102),Z7240,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2507,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z5666,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1945,Z7823,Z1945,Z1945⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z330 71),Z4579,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z5829,Z1197,Z1197⟩,(R Z2186 u122 122),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z535,Z5015,Z535,Z535⟩,⟨(R u93 Z1590 93),Z6832,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2344 u125 125),Z3390⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1796,Z7300,Z1796,Z1796⟩,Z2605,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4358,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1067 93),Z5699,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u71 Z2010 71),(R u63 Z2827 63)⟩,⟨⟨(R u71 Z362 71),Z4675,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R Z6409 u28 28),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2232,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z589 76),Z5049,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1654 u94 94),Z6865,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2401,Z3458⟩,⟨⟨Z754,Z5486,Z754,Z754⟩,⟨(R u52 Z1824 52),Z7584,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2658,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4463,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z5739 u102 102),Z1109,Z1109⟩,Z2062,Z2874⟩,⟨⟨(R u65 Z422 65),Z4723,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u89 89),Z6740,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u112 Z2269 112),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u93 Z635 93),Z5252,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),Z7009,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u112 Z2488 112),Z3616⟩,⟨⟨(R u76 Z801 76),(R Z5602 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1846,Z7622,Z1846,Z1846⟩,(R u52 (R u20 Z2675 20) 52),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z5614,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,(R Z7688 u28 28),Z1855,Z1855⟩,(R u52 Z2680 52)⟩,⟨⟨Z267,Z4480,Z267,Z267⟩,⟨(R Z1124 u94 94),(R Z5745 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u112 Z2076 112),(R u52 Z2884 52)⟩,⟨⟨Z440,Z4934,Z440,Z440⟩,⟨(R u90 Z1421 90),Z6753,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2276,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z652,(R Z5260 u102 102),Z652,Z652⟩,⟨Z1726,(R Z7133 u28 28),Z1726,Z1726⟩,(R u112 Z2495 112),Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),Z5648,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,(R Z7749 u28 28),Z1914,Z1914⟩,Z2758⟩,⟨⟨(R u7 Z317 7),(R Z4535 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5791,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2136,(R Z2930 u116 116)⟩,⟨⟨(R u90 Z486 90),Z4993,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),(R Z6796 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2318 u61 61),Z3359⟩,⟨⟨Z689,Z5290,Z689,Z689⟩,⟨(R Z1764 u102 102),(R Z7249 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2541 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5675,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,Z1977,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z335 7),Z4603,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5854,Z1222,Z1222⟩,Z2196,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 Z575 76),Z5026,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6843 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u62 Z2356 62),Z3424⟩,⟨⟨(R u7 Z725 7),Z5451,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1813,(R Z7413 u28 28),Z1813,Z1813⟩,(R (R Z2612 u116 116) u122 122),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4426 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,(R Z5709 u102 102),Z1084,Z1084⟩,(R u71 Z2019 71),(R u63 Z2839 63)⟩,⟨⟨(R u71 Z367 71),Z4687,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6718,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2238,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z595 76),Z5220,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u112 Z2429 112),Z3475⟩,⟨⟨(R Z782 u48 48),Z5501,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1829,(R Z7591 u28 28),Z1829,Z1829⟩,(R Z2663 u116 116),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5622,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1866,Z7713,Z1866,Z1866⟩,(R u52 (R u20 Z2684 20) 52)⟩,⟨⟨Z271,Z4501,Z271,Z271⟩,⟨Z1129,Z5756,Z1129,Z1129⟩,(R u57 Z2089 57),(R u52 Z2897 52)⟩,⟨⟨(R u76 Z470 76),Z4960,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1427,Z6759,Z1427,Z1427⟩,(R u112 Z2280 112),(R u126 Z3303 126)⟩,⟨⟨Z663,(R Z5265 u102 102),Z663,Z663⟩,⟨Z1740,Z7154,Z1740,Z1740⟩,(R u112 Z2500 112),Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5655 u102 102),Z961,Z961⟩,⟨(R Z1922 u102 102),(R Z7759 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4547 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5805,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2161,(R u57 Z2939 57)⟩,⟨⟨(R Z518 u12 12),Z4999,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1560 63),(R Z6808 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2323,Z3376⟩,⟨⟨(R Z702 u94 94),Z5301,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1788,Z7258,Z1788,Z1788⟩,(R u121 Z2548 121),Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4243,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),Z5681,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u7 Z1987 7),(R u126 Z2807 126)⟩,⟨⟨(R u7 Z339 7),Z4615,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5860,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2216,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z580 76),Z5032,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1638,Z6849,Z1638,Z1638⟩,(R u62 Z2368 62),Z3441⟩,⟨⟨(R u71 Z740 71),Z5467,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,Z7500,Z1817,Z1817⟩,(R u52 Z2623 52),Z3754⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4446,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1099,(R Z5720 u102 102),Z1099,Z1099⟩,Z2030,Z2855⟩,⟨⟨Z386,Z4702,Z386,Z386⟩,⟨(R Z1363 u28 28),Z6724,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2242,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z599,Z5239,Z599,Z599⟩,⟨(R u65 Z1692 65),Z6926,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2438,Z3531⟩,⟨⟨(R u76 Z790 76),Z5589,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1833,(R Z7596 u28 28),Z1833,Z1833⟩,(R u52 Z2668 52),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),Z5628,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1870 u116 116),Z7729,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2735⟩,⟨⟨Z294,Z4506,Z294,Z294⟩,⟨(R u7 Z1139 7),Z5766,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2117 121),Z2914⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4982,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6775,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u76 Z2284 76),Z3319⟩,⟨⟨Z676,Z5275,Z676,Z676⟩,⟨Z1753,Z7204,Z1753,Z1753⟩,(R u112 Z2504 112),Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z5660 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z7799,Z1937,Z1937⟩,(R u62 Z2774 62)⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,Z5814,Z1191,Z1191⟩,Z2180,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z525 76),(R Z5009 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1582 93),Z6822,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2336,Z3385⟩,⟨⟨(R u7 Z710 7),Z5308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1792,Z7275,Z1792,Z1792⟩,Z2585,Z3725⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1058 93),Z5694,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u7 Z1996 7),(R Z2821 u102 102)⟩,⟨⟨(R u7 Z343 7),Z4642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),Z5869,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2224,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z586 76),Z5044,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,Z6860,Z1649,Z1649⟩,(R u126 (R u112 Z2386 112) 126),Z3449⟩,⟨⟨(R u71 Z748 71),Z5479,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1821 52),(R Z7568 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2655,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4458,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5729 u102 102),Z1103,Z1103⟩,(R Z2054 u48 48),Z2864⟩,⟨⟨(R u1 Z398 1),Z4715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z6735,Z1384,Z1384⟩,Z2256,(R u126 Z3201 126)⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z6961 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u112 Z2484 112),Z3613⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z5596,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u52 Z1837 52),Z7614,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 Z2672 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z907 90),Z5640,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1894,(R Z7743 u28 28),Z1894,Z1894⟩,(R Z2744 u61 61)⟩,⟨⟨(R Z298 u102 102),(R Z4518 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),Z5780,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2125 121),(R Z2926 u116 116)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4988,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6785,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u76 Z2288 76),Z3351⟩,⟨⟨Z682,Z5283,Z682,Z682⟩,⟨(R Z1760 u102 102),Z7241,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2512 57),Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4207,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5667,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1947,Z7826,Z1947,Z1947⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 Z331 71),Z4582,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1200 20),Z5830,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R Z2187 u122 122),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z538,Z5018,Z538,Z538⟩,⟨(R u93 Z1591 93),Z6838,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2345 u125 125),Z3412⟩,⟨⟨(R u7 Z719 7),Z5441,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z7322 u28 28),Z1797,Z1797⟩,(R (R Z2607 u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5700,Z1072,Z1072⟩,(R u71 Z2012 71),(R u63 Z2830 63)⟩,⟨⟨(R u71 Z363 71),Z4679,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z6493 u28 28),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2233,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z591 76),Z5052,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1655 u94 94),Z6866,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z2413 63),Z3469⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨Z1825,Z7587,Z1825,Z1825⟩,Z2659,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4470 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5740 u102 102),Z1114,Z1114⟩,(R u112 Z2064 112),(R Z2875 u127 127)⟩,⟨⟨(R u65 Z424 65),Z4724,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u89 89),Z6741,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2270,(R u63 Z3231 63)⟩,⟨⟨(R u93 Z637 93),Z5253,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1706,Z7096,Z1706,Z1706⟩,(R u112 Z2489 112),Z3617⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R Z5603 u102 102),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1848,Z7623,Z1848,Z1848⟩,(R u52 (R u20 Z2676 20) 52),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5615,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R Z7696 u28 28),Z1857,Z1857⟩,(R u52 (R u20 Z2681 20) 52)⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R Z1126 u94 94),(R Z5747 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2079 u102 102),(R u52 Z2885 52)⟩,⟨⟨(R Z462 u12 12),Z4935,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6754 u28 28),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u76 Z2277 76),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z653,(R Z5262 u102 102),Z653,Z653⟩,⟨Z1729,Z7145,Z1729,Z1729⟩,(R u112 Z2497 112),Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z5650,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1919 u102 102),(R Z7750 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2761⟩,⟨⟨(R u71 Z318 71),(R Z4543 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5794,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2151,(R u57 Z2933 57)⟩,⟨⟨Z493,Z4994,Z493,Z493⟩,⟨(R u62 Z1520 62),Z6799,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2319 u61 61),Z3372⟩,⟨⟨Z693,Z5298,Z693,Z693⟩,⟨Z1765,(R Z7250 u28 28),Z1765,Z1765⟩,(R u121 Z2542 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5676,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R u7 Z1981 7),(R u62 Z2792 62)⟩,⟨⟨(R u7 Z336 7),Z4610,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5855,Z1223,Z1223⟩,Z2198,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z576 76),Z5027,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6844 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u62 Z2358 62),Z3425⟩,⟨⟨(R u71 Z733 71),Z5452,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z7416,Z1814,Z1814⟩,Z2613,Z3741⟩⟩,⟨⟨⟨Z141,(R Z4427 u102 102),Z141,Z141⟩,⟨Z1088,(R Z5711 u102 102),Z1088,Z1088⟩,(R u71 Z2021 71),Z2848⟩,⟨⟨(R u71 Z368 71),Z4688,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z6720,Z1341,Z1341⟩,Z2239,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u76 Z596 76),Z5235,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),Z6914,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u112 Z2431 112),Z3517⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5504,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u52 Z1830 52),(R Z7592 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2664 u116 116),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5623,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u116 116),Z7714,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u52 (R u20 Z2685 20) 52)⟩,⟨⟨Z285,Z4502,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5758,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2095 57),(R Z2902 u64 64)⟩,⟨⟨(R u90 Z472 90),Z4964,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1430 76),Z6760,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u112 (R u76 Z2281 76) 112),(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z666,(R Z5266 u102 102),Z666,Z666⟩,⟨Z1741,Z7155,Z1741,Z1741⟩,(R u112 Z2501 112),Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5657 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z7765 u28 28),Z1925,Z1925⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5808,Z1182,Z1182⟩,Z2162,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z520 76),Z5000,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u63 Z1562 63),Z6810,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2325,Z3380⟩,⟨⟨(R Z703 u94 94),Z5304,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1789,Z7267,Z1789,Z1789⟩,(R u121 Z2550 121),Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),Z5684,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u7 Z1990 7),(R u126 Z2809 126)⟩,⟨⟨(R u7 Z340 7),Z4627,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),Z5863,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2217,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z583 76),Z5033,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1639,Z6856,Z1639,Z1639⟩,(R u126 (R u112 Z2377 112) 126),Z3443⟩,⟨⟨(R u71 Z742 71),Z5471,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z7512 u28 28),Z1818,Z1818⟩,Z2632,Z3756⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4447,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1100,(R Z5722 u102 102),Z1100,Z1100⟩,Z2042,Z2857⟩,⟨⟨Z387,Z4703,Z387,Z387⟩,⟨(R Z1366 u28 28),Z6727,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2244,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z620 u29 29),Z5241,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1694 65),Z6931,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2453 u127 127),Z3533⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5592,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u52 Z1834 52),Z7608,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u52 Z2669 52),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z895 90),Z5629,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z7734 u28 28),Z1871,Z1871⟩,(R Z2740 u61 61)⟩,⟨⟨(R Z295 u102 102),Z4507,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),Z5774,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),Z2920⟩,⟨⟨(R u76 Z479 76),Z4983,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),Z6780,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u112 Z2285 112),Z3328⟩,⟨⟨Z677,Z5277,Z677,Z677⟩,⟨Z1754,Z7216,Z1754,Z1754⟩,(R u112 Z2505 112),Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R Z5661 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1939,Z7808,Z1939,Z1939⟩,(R u62 Z2777 62)⟩,⟨⟨(R u71 Z328 71),Z4571,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1193 20),Z5825,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2183 u122 122),(R u121 Z2956 121)⟩,⟨⟨(R u76 Z526 76),(R Z5010 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1584,(R Z6829 u28 28),Z1584,Z1584⟩,Z2339,Z3386⟩,⟨⟨(R u7 Z713 7),Z5310,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1793,Z7280,Z1793,Z1793⟩,Z2593,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1060 93),Z5695,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u7 Z1997 7),Z2825⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u84 84),Z6057,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2226,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z587 76),Z5045,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1650,Z6863,Z1650,Z1650⟩,(R u126 (R u112 Z2390 112) 126),Z3451⟩,⟨⟨(R u71 Z749 71),Z5482,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z7578 u28 28),Z1822,Z1822⟩,Z2656,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4459,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5730 u102 102),Z1105,Z1105⟩,(R Z2055 u48 48),(R Z2872 u127 127)⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z6737,Z1385,Z1385⟩,(R (R Z2264 u12 12) u48 48),(R u126 Z3202 126)⟩,⟨⟨(R u93 Z631 93),(R Z5247 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),Z6970,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u112 Z2485 112),Z3614⟩,⟨⟨(R u112 Z799 112),(R Z5598 u102 102),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u52 Z1838 52),Z7615,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 (R u20 Z2673 20) 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z5641,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,(R Z7744 u28 28),Z1897,Z1897⟩,Z2746⟩,⟨⟨(R u7 Z304 7),(R Z4523 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5781,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2126 121),(R Z2927 u116 116)⟩,⟨⟨(R u90 Z483 90),Z4989,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6786,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2295,Z3352⟩,⟨⟨Z683,Z5287,Z683,Z683⟩,⟨(R Z1761 u102 102),Z7242,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2518 57),Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4211 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5669,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1948,Z7827,Z1948,Z1948⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z332 71),Z4583,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5833,Z1210,Z1210⟩,(R Z2188 u122 122),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z545,Z5019,Z545,Z545⟩,⟨(R Z1604 u127 127),(R Z6840 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2346 u125 125),Z3413⟩,⟨⟨(R u7 Z720 7),(R Z5443 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1799,(R Z7354 u28 28),Z1799,Z1799⟩,(R (R Z2608 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4362,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5702,Z1076,Z1076⟩,(R u71 Z2013 71),Z2832⟩,⟨⟨(R u71 Z364 71),Z4682,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z6497,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2234,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z592 76),Z5054,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1656 u94 94),Z6870,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u63 Z2418 63),Z3470⟩,⟨⟨Z761,Z5496,Z761,Z761⟩,⟨(R u52 Z1826 52),(R Z7588 u28 28),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R Z2660 u116 116),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5741 u102 102),Z1115,Z1115⟩,(R u112 Z2073 112),(R Z2876 u127 127)⟩,⟨⟨(R u65 Z428 65),Z4925,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u89 89),Z6743,(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u76 Z2272 76),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u93 Z641 93),Z5254,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1712,(R Z7097 u28 28),Z1712,Z1712⟩,(R u112 Z2490 112),Z3619⟩,⟨⟨(R u112 (R u76 Z803 76) 112),(R Z5606 u102 102),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1849,Z7626,Z1849,Z1849⟩,(R u52 Z2677 52),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28022 ok28022)
