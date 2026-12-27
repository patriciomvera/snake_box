import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 1071957876316946452) (lf 90117)) (node (lf 6375596055) (lf 1080990363735162982) (lf 6375596055) (lf 6375596055)) (node (lf 17114325175) (lf 126450683117620) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 134702926594110) (lf 7047258149) (lf 7047258149))) (node (node (lf 1269899) (lf 3375461) (lf 7969732114849716273178) (lf 1269899)) (node (lf 11611185315) (lf 1008889886126374936) (lf 11611185315) (lf 11611185315)) (node (lf 7047159817) (lf 1144019866924908608) (lf 7047159817) (lf 7047159817)) (node (lf 131407411765419) (lf 7674521149379438624776) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 864776899690758172) (lf 828755801064947750) (lf 1812111379)) (node (lf 97318390292645) (lf 8855446047466539712540) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 1080983764853358682) (lf 1794259) (lf 1794259)) (node (lf 132507057660081) (lf 7674755336560062316552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307817394327) (lf 105558753935371) (lf 8560226107782356140102) (lf 119307817394327)) (node (lf 34638307680279) (lf 8855446056262632734764) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 1103512760522489876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388927) (lf 7674638245168773726220) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1204359) (lf 3408183) (lf 7969687076654419230742) (lf 1204359)) (node (lf 53328528744465) (lf 8855139800492854706200) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115624272032) (lf 981884780365316150) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407277777063) (lf 1103496271471706186) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139271) (lf 3342703) (lf 7453277323980437848090) (lf 139271)) (node (lf 11208532105) (lf 774704902915325980) (lf 11208532105) (lf 11208532105)) (node (lf 5436448843) (lf 1080983764853276748) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574823) (lf 828750301493461000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004497941) (lf 864785690750451723) (lf 8781623047872106397734) (lf 29139004497941)) (node (lf 3154468903) (lf 1116987273641361452) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 1144046255204073572) (lf 14967005335) (lf 14967005335)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 6711508999) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 1103492969715548186) (lf 123710025195679) (lf 123710025195679)) (node (lf 3514795) (lf 8781587004781436207116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7674593214670058078230) (lf 2483134469)) (node (lf 106113677861009) (lf 83569595023384) (lf 106113677861009) (lf 106113677861009)) (node (lf 696397) (lf 1053942375477182518) (lf 696397) (lf 696397)) (node (lf 1908841) (lf 5682227753418909384712) (lf 1908841) (lf 1908841))) (node (node (lf 1302667) (lf 3473785) (lf 8560289133987883630618) (lf 1302667)) (node (lf 15637815433) (lf 1080949679992504348) (lf 15637815433) (lf 15637815433)) (node (lf 14027448523) (lf 1080992560946430028) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058063) (lf 7305658325498614562824) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85772108734596) (lf 1144008872412823596) (lf 891813893100847152) (lf 85772108734596)) (node (lf 1450033) (lf 864785693166534700) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1103492968507588616) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 8559964867118130970636) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 123154362794068) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 1053947873035026484) (lf 12819259547) (lf 12819259547)) (node (lf 53332689952801) (lf 1103486373316771876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3391835) (lf 7674755344256643710998) (lf 1237127)) (node (lf 11476967587) (lf 981868287690899480) (lf 11476967587) (lf 11476967587)) (node (lf 581641) (lf 981890277923520576) (lf 581641) (lf 581641)) (node (lf 136355549880550) (lf 828743704423596040) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288604689) (lf 774702708119928856) (lf 828755800930730020) (lf 3288604689)) (node (lf 11611234467) (lf 1035913683047907356) (lf 11611234467) (lf 11611234467)) (node (lf 7584096337) (lf 126450683117652) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 7969786148149640167432) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13745439023113) (lf 136347495333899) (lf 972886383511928902) (lf 13745439023113)) (node (lf 12953460881) (lf 1008900880974118956) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224275530) (lf 1103500665357533196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136904835801273) (lf 7969732107153134878732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682645) (lf 1117012562409111563) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823216672815) (lf 126450682986548) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714698912) (lf 1103512761730449446) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522841) (lf 6494019607249497178132) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 8560199058696801173524) (lf 155659)) (node (lf 12819112095) (lf 1144042956669141003) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 139646433263668) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 134705074077790) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 7453232287984164061210) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 9371954879332323426328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 119852807913548) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071986469458493610) (lf 6051225685288554807304) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 85767544340487) (lf 7674638259462424887334) (lf 10403094675)) (node (lf 130304007577741) (lf 1144000075715608604) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1080987063388242016) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 8781587002582412951560) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954912905) (lf 105559827677195) (lf 8560289158177139441734) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 1053936877919043628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1103478675795738646) (lf 1826911) (lf 1826911)) (node (lf 140204243140798) (lf 909828289194442764) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335435) (lf 3244351) (lf 828750302432985110) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 6715389545532692463640) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 581699) (lf 981884780365381686) (lf 581699) (lf 581699)) (node (lf 131407143526567) (lf 1103512764146368586) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 3457393) (lf 8781442897289941483546) (lf 253963)) (node (lf 15637815463) (lf 774704904525938716) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104460) (lf 1053965465221333068) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076833871) (lf 6125057697579801018376) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801187861) (lf 94563637493771) (lf 8560081977201117233194) (lf 46732801187861)) (node (lf 7449468967) (lf 819749695819005996) (lf 7449468967) (lf 7449468967)) (node (lf 16577716375) (lf 1103458883646619656) (lf 16577716375) (lf 16577716375)) (node (lf 2023603) (lf 7969660049559096819724) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 126450682920971) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 100062269456436) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 1103478676466827296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3244363) (lf 6494019608349008805910) (lf 303109)) (node (lf 7084274890716363292816) (lf 1116976278525083672) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6778691661) (lf 9371981917422762115126) (lf 6778691661) (lf 6778691661)) (node (lf 66528037642343) (lf 828739306377019400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 3219847) (lf 6494019613846566944800) (lf 1433759)) (node (lf 1044931881714614408) (lf 8486322014807327686684) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893198023) (lf 1144050653250650188) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485287) (lf 8781397851398063046664) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10256524826167014998022) (lf 9328754740) (lf 1071957878195994672) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 9150449846254446313516) (lf 11879702701) (lf 11879702701)) (node (lf 6510288921) (lf 1103509461182251016) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 6711574539) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752142490) (lf 5637767220) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401054597152) (lf 1103503965503078436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 7674539170375017906196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3162463) (lf 8191291199919214952470) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 1053925882802569240) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 1080969471202066496) (lf 7047159879) (lf 7047159879)) (node (lf 58830516477995) (lf 7969660047360073564168) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715085) (lf 83568521052171) (lf 7453277329477995986980) (lf 10805715085)) (node (lf 15771984035) (lf 1144000075715411996) (lf 15771984035) (lf 15771984035)) (node (lf 132506252353681) (lf 139646433263700) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 936849886690279432) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346057) (lf 100061195714567) (lf 936859785516154954) (lf 48929945346057)) (node (lf 8855301943827497320592) (lf 1080958476085788716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287405265141786) (lf 1103464382010146836) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9187586568371679461560) (lf 7453232280287582666764) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990879889489084556) (lf 1053965465221333003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96114251527134608588390430) (lf 139646433132596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 1103500667370799146) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 8781415872393642328084) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 8781623037976501747732) (lf 548883)) (node (lf 14966579355) (lf 1144050653250650123) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 1080992560946430004) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 1103500668712976446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136196747268) (lf 3359083) (lf 8781397861293667696666) (lf 81000834017453136196747268)) (node (lf 88859811120685952352403462) (lf 1116976278525476888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 128649974677580) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 828747002958528520) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 85768618082311) (lf 909828290939273254) (lf 12013723795)) (node (lf 1062946280693907596) (lf 94563100688428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967054547) (lf 1053968763756265572) (lf 14967054547) (lf 14967054547)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 119307280490633) (lf 1080969471201902603) (lf 8781623070961850581072) (lf 119307280490633)) (node (lf 105015777091751) (lf 8634112148975479734316) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 1103500666028621846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227907) (lf 1071957875780075532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3440961) (lf 6272631657866327261206) (lf 1597603)) (node (lf 106113677910169) (lf 774702705502683160) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 1080963973643927606) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1103503968992739416) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 3424627) (lf 8560181047596826542106) (lf 647199)) (node (lf 12416589989) (lf 9371720694350722990108) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 126450683117644) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 7305649318299359805448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840614172431630340) (lf 94564711235595) (lf 1071957877793341482) (lf 83418980840614172431630340)) (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060246) (lf 1103469878763061256) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1108019663920054450) (lf 5682272791614206427148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87421711769747) (lf 136347495530507) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622839) (lf 1116992771199516724) (lf 16711622839) (lf 16711622839)) (node (lf 14967070879) (lf 1103500666699710496) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 828744804740546580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 7305703369191469744150) (lf 10000375941)) (node (lf 8265006124671624741008) (lf 819738700702728216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 105558754033728) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161893) (lf 8190984947447971807240) (lf 7584161893) (lf 7584161893))) (node (node (lf 1187857) (lf 3408255) (lf 891813892027105312) (lf 1187857)) (node (lf 58826892337187) (lf 8265006121918684200988) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 1080983764853276756) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 7674611221371986198536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 9328820276) (lf 7674755358550294872112) (lf 100615582834835)) (node (lf 16174686383) (lf 1008900880974053420) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 1103469879031496716) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 7674539165976971395084) (lf 2023655) (lf 2023655))) (node (node (lf 2214830101) (lf 136347495596043) (lf 2214830101) (lf 2214830101)) (node (lf 532533) (lf 126450682921012) (lf 532533) (lf 532533)) (node (lf 123710025179297) (lf 134702523793446) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293461) (lf 7305631310497920057364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268844169) (lf 3342687) (lf 8781623039076013375510) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 1008889885857841176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860241) (lf 981890278594658368) (lf 860241) (lf 860241)) (node (lf 1630361895557480490) (lf 5903633718300100444168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 83569594793991) (lf 909828290805055524) (lf 11879456905)) (node (lf 3288703019) (lf 1053928081825890332) (lf 3288703019) (lf 3288703019)) (node (lf 1080987069898670224) (lf 1080992560946430036) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792259289136) (lf 1071957875511640072) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48930482233353) (lf 100062269456395) (lf 1044949475108126800) (lf 48930482233353)) (node (lf 12282388643) (lf 981879283478380588) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1103478675661520916) (lf 122610245066955) (lf 122610245066955)) (node (lf 16376496348) (lf 7453250294686092181516) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214846491) (lf 126450683117579) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1080983764853276724) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 1103486374122078256) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 7674638249566820237332) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 6272586621870053474326) (lf 1138821)) (node (lf 1318945) (lf 702645110390882328) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 1144046255204073524) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 1103500669249847366) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 702640716170477700) (lf 3506539) (lf 7969759136447480545306) (lf 702640716170477700)) (node (lf 127005875298467) (lf 9371981900930087698456) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576127045770) (lf 1008926169741606988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929895) (lf 7969687068957837836296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 1044936279760633894) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 94564711301164) (lf 3288719403) (lf 3288719403)) (node (lf 14967054487) (lf 1080992560946430052) (lf 14967054487) (lf 14967054487)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 119309428072601) (lf 9060384844) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642841239) (lf 9150638997438796218412) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913288357382577569822) (lf 1103469879971020826) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3318163) (lf 7674755338759085572108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 6272640665065582018582) (lf 1409359877)) (node (lf 123705863938201) (lf 864774695634239512) (lf 123705863938201) (lf 123705863938201)) (node (lf 696387) (lf 1008906378800791606) (lf 696387) (lf 696387)) (node (lf 8781695141208057757862) (lf 1103512765488545886) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 3375481) (lf 7969930273233320935450) (lf 1187975)) (node (lf 15637880997) (lf 1008892084880834588) (lf 15637880997) (lf 15637880997)) (node (lf 7449731147) (lf 139646433263692) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 8781388844198808289288) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 702645114753925252) (lf 1053936877918584843) (lf 7969903260431649685546) (lf 702645114753925252)) (node (lf 16040452267) (lf 864785691555921964) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1103478674856214536) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 6493929530858903093260) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 139647305891916) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184537) (lf 981890277923356724) (lf 136902151184537) (lf 136902151184537)) (node (lf 17114587295) (lf 1103473179177041956) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3391829) (lf 8191147084731138834454) (lf 188423)) (node (lf 2885984291) (lf 864774696976515096) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1053947873035124800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 5903624711100845686792) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 9328820231) (lf 8560226086891635212320) (lf 5435957261)) (node (lf 10994736873683535806474) (lf 9150449837458353291292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223439) (lf 1053965465221333076) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017710) (lf 828759097586614280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282224791) (lf 9328951348) (lf 8781623053369664536624) (lf 12282224791)) (node (lf 16174686381) (lf 1080958476085723180) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 1103478675124649996) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484952) (lf 6272613637970259607564) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86322065875085) (lf 1008926169741606923) (lf 86322065875085) (lf 86322065875085)) (node (lf 434205) (lf 139646433067060) (lf 434205) (lf 434205)) (node (lf 123709890896033) (lf 1103496269055787046) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 8781388850795878055956) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3473761) (lf 7453205266386399789082) (lf 221195)) (node (lf 55528894341157) (lf 1116976278525345816) (lf 55528894341157) (lf 55528894341157)) (node (lf 860169) (lf 1035933474257403968) (lf 860169) (lf 860169)) (node (lf 131407546245291) (lf 6493929528659879837704) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027202705) (lf 774704907143184412) (lf 1071957877390688292) (lf 14027202705)) (node (lf 3020251149) (lf 8486484144393913319452) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 1144050653250650196) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074449) (lf 7674737322161552801800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 1116992771199516683) (lf 7969903271426765963326) (lf 84122774184073)) (node (lf 3557187605) (lf 9371927868729675431980) (lf 3557187605) (lf 3557187605)) (node (lf 999920078253867210) (lf 1103496267847827476) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1720444884563640382) (lf 8560054939110678544396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 131948912345099) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 1053965465221333044) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 1103500667773452336) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 909828289731313684) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7674755343157132083220) (lf 155653)) (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 128649974808628) (lf 17114325167) (lf 17114325167)) (node (lf 1603338648727339044) (lf 134703463465030) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1400971) (lf 3391845) (lf 6272640667264605274138) (lf 1400971)) (node (lf 11611185285) (lf 8486511163792654336024) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098593296392) (lf 9150620994035402981440) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 129207851638955) (lf 7969669054559328321544) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 85767007469575) (lf 7305676356389798494246) (lf 1812127763)) (node (lf 97318390292621) (lf 1035913683048103964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1144034160576069722) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 7969903241739952013320) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 981890277923356683) (lf 8781587036667273412678) (lf 101715094462601)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1103469879702585366) (lf 15101305051) (lf 15101305051)) (node (lf 140203773386943) (lf 7969786150348663422988) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3424567) (lf 8559982887014198624278) (lf 1335431)) (node (lf 53330676293657) (lf 9150287705672744402968) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624206496) (lf 1008906378532192310) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805324288199) (lf 1103500669518282826) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253969) (lf 3375473) (lf 7674638252865355120666) (lf 253969)) (node (lf 15637733541) (lf 774704903452196892) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921869) (lf 1144034160575987788) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 7305631303900850290696) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 94567328743468) (lf 828759099868315690) (lf 46731190542357)) (node (lf 4228243499) (lf 1144008871808237612) (lf 4228243499) (lf 4228243499)) (node (lf 14161600663) (lf 1144050653250650212) (lf 14161600663) (lf 14161600663)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219))) (node (node (lf 7969822186296669536392) (lf 9060515916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 100060658843700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 1103500666297057306) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 8560262104693537964044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3490121) (lf 7969741119849947774998) (lf 106501)) (node (lf 123705863905425) (lf 1035911484024455192) (lf 123705863905425) (lf 123705863905425)) (node (lf 827469) (lf 1080963973644058678) (lf 827469) (lf 827469)) (node (lf 62129454243941) (lf 5903588682303826657288) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433739) (lf 3506553) (lf 7969732118148251156512) (lf 1433739)) (node (lf 15637880969) (lf 1116978477548339228) (lf 15637880969) (lf 15637880969)) (node (lf 14027448519) (lf 1144042956669141068) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 7453232278088559411208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 105557411659787) (lf 909828291610361904) (lf 1237015)) (node (lf 11215908654132681342992) (lf 8486367059599694495788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385241) (lf 1103496267042521096) (lf 5973385241) (lf 5973385241)) (node (lf 17114800375) (lf 8781325796003048243212) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043492070650799079562) (lf 123151745449995) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819194011) (lf 1080969471201902644) (lf 12819194011) (lf 12819194011)) (node (lf 53332287299617) (lf 1103490771363348516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3440987) (lf 7969903249436533407766) (lf 1368199)) (node (lf 12013838499) (lf 1008889885857775640) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 1008911876090396736) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 83572212269080) (lf 7674611236765148987428) (lf 5436088337)) (node (lf 129204227498147) (lf 1053928081825824796) (lf 129204227498147) (lf 129204227498147)) (node (lf 7583965201) (lf 128649974808660) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 8781442887394336833544) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 136348770959412) (lf 999907981276201030) (lf 48929945346069)) (node (lf 16174817457) (lf 94564711563308) (lf 16174817457) (lf 16174817457)) (node (lf 1558297154224275482) (lf 1103503963892465676) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1121531563521933528) (lf 8560027917512914272268) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682637) (lf 1144034160575987723) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823216672799) (lf 128649974677556) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976446263456) (lf 1103478677137915946) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162395) (lf 7674611227969055965204) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 8781559987581718446100) (lf 286731)) (node (lf 14966595743) (lf 1117024657037197323) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 1080990361923141684) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 134705745166440) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 7674593216869081333786) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 1035911484024848408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 123151745450060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 6125012661583527231496) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 85767544340491) (lf 7969786164642314584102) (lf 12013707411)) (node (lf 130303739076749) (lf 9371999917527620468764) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 1144037459110953056) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367650955440) (lf 8560262102494514708488) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101715631349909) (lf 105562445217856) (lf 8191327257303536304202) (lf 101715631349909)) (node (lf 11437512780695877238806) (lf 1080958476085919788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 134702523662358) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203706269886) (lf 936849886958714892) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597579) (lf 3309887) (lf 7969714098252183502870) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 7084324427007554584600) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 614467) (lf 1008906378532257846) (lf 614467) (lf 614467)) (node (lf 127008828350631) (lf 1103500669920936016) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 3482023) (lf 936849887898239002) (lf 385035)) (node (lf 12416508041) (lf 8633850931400998748188) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 1080987063388209228) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 6272631650169745866760) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801122309) (lf 94567328809004) (lf 891813892698193962) (lf 46732801122309)) (node (lf 7449600047) (lf 8043600165833586163756) (lf 7449600047) (lf 7449600047)) (node (lf 16577519767) (lf 1103463281693196296) (lf 16577519767) (lf 16577519767)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 128649974611979) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 1035927976698888244) (lf 106115288719513) (lf 106115288719513)) (node (lf 140202833862815) (lf 134702523744288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 7674611229068567592982) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 1143997876691959832) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6778691589) (lf 9371999931821271629878) (lf 6778691589) (lf 6778691589)) (node (lf 7584161895) (lf 7305541231908302716936) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695903) (lf 3416479) (lf 7969759139746015428640) (lf 1695903)) (node (lf 1044936280432230536) (lf 864776895462899740) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14966972619) (lf 1008926169741606996) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 6494019600652427411464) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256632912558071889926) (lf 5637570567) (lf 7453376415266868084784) (lf 10256632912558071889926)) (node (lf 106114751783085) (lf 9371810775139363586092) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1103512759717183496) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 6493947545257412608012) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830107) (lf 126450682986507) (lf 2214830107) (lf 2214830107)) (node (lf 12752076954) (lf 119852807847988) (lf 12752076954) (lf 12752076954)) (node (lf 123710025212113) (lf 1103509463061299236) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 7969687075554907602964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 84122371432581) (lf 3211615) (lf 8560226081394077073430) (lf 84122371432581)) (node (lf 15235080355) (lf 1080947480969445400) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 1116998268757901376) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098570) (lf 8559955857719852957704) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 83572212531224) (lf 7969786163542802956324) (lf 11879456909)) (node (lf 8633859947400709554314) (lf 1008892084881096732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429430990) (lf 1053968763756265556) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129454063665) (lf 972878683709308936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619751945) (lf 100061195714571) (lf 1044946176573243466) (lf 18143619751945)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 1103469879568367636) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007277) (lf 7674593209172499939340) (lf 2007277) (lf 2007277))) (node (node (lf 990878240020267148) (lf 1080987063388209163) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732696719070564040734) (lf 1008926169741606964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 1103503965905731626) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 828759098391920660) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 8781695095570539806740) (lf 548899)) (node (lf 12819095703) (lf 6346382606463792283672) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047604256) (lf 1117021358502264884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 1103509464806129726) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293082253) (lf 3391851) (lf 6494019610548032061466) (lf 95118293082253)) (node (lf 15503515811) (lf 1143997876692353048) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 131948912214092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 7305604282303086018568) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 85768618082315) (lf 936849888703545382) (lf 14161207443)) (node (lf 1062944631225090188) (lf 94563637559340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352199) (lf 1080990361923141732) (lf 14564352199) (lf 14564352199)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 119309428007061) (lf 1116998268757737483) (lf 8781650092559614853200) (lf 119309428007061)) (node (lf 105015777091735) (lf 8855473077860397006892) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451359) (lf 1103503964563554326) (lf 69825364451359) (lf 69825364451359)) (node (lf 3252619) (lf 7453340366678639755276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 6493992586751244533782) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 9150359763266782461976) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 1116992771199762486) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1103509466550960216) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 3506547) (lf 7674755346455666966554) (lf 647215)) (node (lf 11879620745) (lf 85767007666204) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 128649974808652) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 7453223270889304653832) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321931657363) (lf 94567328940076) (lf 7453376411968333201450) (lf 86321931657363)) (node (lf 16040468655) (lf 8855256905078282829868) (lf 16040468655) (lf 16040468655)) (node (lf 1108004269683425430) (lf 1103472077786349576) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2040053) (lf 6051207673089068548108) (lf 2040053) (lf 2040053))) (node (node (lf 10671595675) (lf 136348770959436) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297241) (lf 1144014369366392884) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612367) (lf 1103503965234642976) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 7305586274501646270484) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 7453277321781414592534) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 8264961083723387158552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893165251) (lf 981890277923455040) (lf 13893165251) (lf 13893165251)) (node (lf 8121032805) (lf 8781280757807751200776) (lf 8121032805) (lf 8121032805))) (node (node (lf 1140957193) (lf 3441023) (lf 936849888300892192) (lf 1140957193)) (node (lf 10994466657705893576714) (lf 864776897073512476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 1144034160575987796) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 7969759126551875895304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 119852807651339) (lf 7969903263730184568880) (lf 10268893331)) (node (lf 132504104607919) (lf 94564711497772) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711884953) (lf 1103472078054785036) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 136348770959444) (lf 88521223397525) (lf 88521223397525)) (node (lf 532525) (lf 128649974612020) (lf 532525) (lf 532525)) (node (lf 123710025113761) (lf 1103486373450989606) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 7969714097152671875092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 684626317392527492) (lf 3375457) (lf 8560289131788860375062) (lf 684626317392527492)) (node (lf 1351717) (lf 83569595285528) (lf 1351717) (lf 1351717)) (node (lf 663561) (lf 9150566950839874437184) (lf 663561) (lf 663561)) (node (lf 13355938164155175485482) (lf 6051207670890045292552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 1035911486507892760) (lf 936849888569327652) (lf 14026940553)) (node (lf 26941055131661) (lf 1080949679992766492) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 1144042956669141076) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107241) (lf 7305766411889671651336) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573015638421454856) (lf 1035927979182309430) (lf 1044953873154637912) (lf 10330573015638421454856)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 134702523645972) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 7674611223571009454092) (lf 2089087) (lf 2089087))) (node (node (lf 2214846487) (lf 126453166162020) (lf 2214846487) (lf 2214846487)) (node (lf 17114341567) (lf 1144034160575987764) (lf 17114341567) (lf 17114341567)) (node (lf 7181459491) (lf 1103490772168654896) (lf 7181459491) (lf 7181459491)) (node (lf 3244321) (lf 7969786154746709934100) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 6493947550754970746902) (lf 1204357)) (node (lf 53328528793625) (lf 8264843990133075312664) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288670369) (lf 864791190724673590) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 1103503967784779846) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 774698310208405636) (lf 3162479) (lf 8191120065332397817882) (lf 774698310208405636)) (node (lf 8486322024707295297670) (lf 9371999915328597213208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212746) (lf 119853479051340) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574827) (lf 8781343808202534502408) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 94561490010123) (lf 1071957877524906022) (lf 1220629)) (node (lf 3288719399) (lf 1035922479140732972) (lf 3288719399) (lf 3288719399)) (node (lf 14564253847) (lf 1117021358502264932) (lf 14564253847) (lf 14564253847)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119309428007049) (lf 5637767179) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322647) (lf 9371999926323713490988) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321435) (lf 1103473178505953306) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 6494001593950499291158) (lf 2483101701)) (node (lf 106113677893777) (lf 83567984410648) (lf 106113677893777) (lf 106113677893777)) (node (lf 827459) (lf 8855446061760190873654) (lf 827459) (lf 827459)) (node (lf 9076843046387410583718) (lf 1103512766159634536) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 3408249) (lf 8560226083593100328986) (lf 1302673)) (node (lf 15637717129) (lf 85768618278940) (lf 15637717129) (lf 15637717129)) (node (lf 6375989319) (lf 1053968763756265548) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 6272640657369000624136) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85772108734610) (lf 1053936880133685292) (lf 7969930282029413957674) (lf 85772108734610)) (node (lf 12819226791) (lf 864785692092792876) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 134702523547656) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 119852807913479) (lf 14698127515) (lf 14698127515)) (node (lf 16711622809) (lf 1008911876090232884) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 1103475378200330276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 8191029990041315360788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3424597) (lf 8781442895090918227990) (lf 319495)) (node (lf 3422855203) (lf 864774698050256920) (lf 3422855203) (lf 3422855203)) (node (lf 663623) (lf 1080969471202000960) (lf 663623) (lf 663623)) (node (lf 16175145191) (lf 6124985639985762959368) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731785) (lf 9328951303) (lf 8560262115688654241824) (lf 2214731785)) (node (lf 10994736874783047434250) (lf 85767544733724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223437) (lf 1080987063388209236) (lf 6510223437) (lf 6510223437)) (node (lf 8855513644349823500462) (lf 7305703361494888349704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6715326495144419672198) (lf 128649974415367) (lf 936853188446388286) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 1116987273641558060) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905995) (lf 134702523580428) (lf 52232909905995) (lf 52232909905995)) (node (lf 206716307161192) (lf 7305631306099873546252) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 121506572230805) (lf 119853479051275) (lf 121506572230805) (lf 121506572230805)) (node (lf 368669) (lf 119852807913524) (lf 368669) (lf 368669)) (node (lf 123709622460577) (lf 1103500667102363686) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3490145) (lf 6125057707475405668378) (lf 352267)) (node (lf 55528894275589) (lf 1143997876692221976) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159889) (lf 1053947873035321408) (lf 7047159889) (lf 7047159889)) (node (lf 130307900137643) (lf 828744803935240200) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7674638256168252833928) (lf 85765396856843) (lf 7453376408669798318116) (lf 7674638256168252833928)) (node (lf 3288703013) (lf 1008892085149630492) (lf 3288703013) (lf 3288703013)) (node (lf 5704933395) (lf 1008926170010091610) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 7969885227341442498568) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462613) (lf 1144014369366392843) (lf 8560262132181328658494) (lf 101715094462613)) (node (lf 3557072917) (lf 1008900881242652716) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867162) (lf 1103500665894404116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1720444884563509310) (lf 8781415867995595816972) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 131950724382820) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 1080987063388209204) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442819) (lf 1103503966308384816) (lf 15772442819) (lf 15772442819)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 7969903248337021779988) (lf 286725)) (node (lf 10805829787) (lf 1080992560946429963) (lf 10805829787) (lf 10805829787)) (node (lf 17114325151) (lf 131948912345140) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3424613) (lf 6494001596149522546714) (lf 1663115)) (node (lf 94569074278532) (lf 8855446045267516456984) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9371981922920320254016) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 8559964864919107715080) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570256915) (lf 85767007469579) (lf 7969759143044550311974) (lf 5570256915)) (node (lf 95119232770189) (lf 1053928081826021404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1035951066443448416) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 7969930263337716285448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119307280507017) (lf 1008911876090232843) (lf 8560262136579375169606) (lf 119307280507017)) (node (lf 11437260579116744491030) (lf 9371954890327439704108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853149) (lf 1103472078725873686) (lf 14832853149) (lf 14832853149)) (node (lf 140204243271902) (lf 8560081960708442816524) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597575) (lf 3522871) (lf 8781343815899115896854) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 9371648634557661675544) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115221553312) (lf 100062269636662) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608413863) (lf 1103503968053215306) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 3408241) (lf 7969786158045244817434) (lf 385041)) (node (lf 12416589991) (lf 8043555121041219354652) (lf 12416589991) (lf 12416589991)) (node (lf 5167996941) (lf 123152013983820) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574767) (lf 7969714090555602108424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29138736029701) (lf 94563637493767) (lf 7674638261661448142890) (lf 29138736029701)) (node (lf 7449468971) (lf 7084369473998944649260) (lf 7449468971) (lf 7449468971)) (node (lf 16577716423) (lf 9150666050922397696102) (lf 16577716423) (lf 16577716423)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576584) (lf 6711509003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651826838) (lf 100061195714612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 1103472079396962336) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 5682272796012252938260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 8560036930209727168534) (lf 2483200005)) (node (lf 123708011454617) (lf 1053925882802372632) (lf 123708011454617) (lf 123708011454617)) (node (lf 630789) (lf 1116992771199893558) (lf 630789) (lf 630789)) (node (lf 66527500755045) (lf 6272523563778688778248) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695883) (lf 3539321) (lf 6272640670563140157472) (lf 1695883)) (node (lf 828759099600830600) (lf 1144000075715215388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 1117024657037197388) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735759) (lf 7674593206973476683784) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 5100699655) (lf 936849889374634032) (lf 30238650343447)) (node (lf 11216124826914795126800) (lf 8633941012189639344172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 1103500665089097736) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 123154631229524) (lf 1286173) (lf 1286173)) (node (lf 12013887643) (lf 1116998268757737524) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457315920) (lf 1103496268921569316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3473755) (lf 8560199059796312801302) (lf 1630343)) (node (lf 15235063971) (lf 83569595219992) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 105559827841088) (lf 7047094343) (lf 7047094343)) (node (lf 61030076801099) (lf 7453151213295266594824) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436219409) (lf 864774695634010123) (lf 7969759141945038684196) (lf 5436219409)) (node (lf 15772000427) (lf 1080949679992700956) (lf 15772000427) (lf 15772000427)) (node (lf 101553901350691461298487312) (lf 131948912345172) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913489) (lf 891813890416492552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768329) (lf 139646432870411) (lf 1044943977549987910) (lf 18143619768329)) (node (lf 16174686353) (lf 1035922479140995116) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224209946) (lf 1103509461450686476) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1121531563521933496) (lf 6272640659568023879692) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 720662262378037388) (lf 123152013983755) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 131948912214068) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013430876934635680) (lf 134702523826218) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195163) (lf 7969759133148945661972) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3260715) (lf 8781587009179482718228) (lf 548875)) (node (lf 10671579287) (lf 1117024658312331376) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 1117019159478976564) (lf 4362592289) (lf 4362592289)) (node (lf 61029808365607) (lf 134706147819630) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 7969741122048971030554) (lf 81000834017446539126980612)) (node (lf 10847144912192639614982) (lf 1053925882802765848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 6711574604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 6272586614173472079880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 85771235786780) (lf 855785095410728998) (lf 14161191059)) (node (lf 792728653582860428) (lf 819749693805723692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385237) (lf 8855473106447699329120) (lf 5973385237) (lf 5973385237)) (node (lf 1085497268139327664) (lf 8781623031379431981064) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 119307817394325) (lf 1053947873035026443) (lf 8781623067663315697738) (lf 119307817394325)) (node (lf 11437512784544503480342) (lf 1116987273641754668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 1103490770423824406) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 972878683977744396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3326271) (lf 8560009908611962896406) (lf 1335443)) (node (lf 106113677910173) (lf 774702704428941336) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 100062269702198) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1103503968455868496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 3359091) (lf 7674701303260138422298) (lf 385031)) (node (lf 15637880999) (lf 8855211860285916020764) (lf 15637880999) (lf 15637880999)) (node (lf 5436465227) (lf 1117015860944044108) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 6493992579054663139336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83417800140907063963435012) (lf 981879282806915079) (lf 972878685991010346) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 8264961094718503436332) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060294) (lf 1103464381204840456) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763))) (node (node (lf 10404368996933625331722) (lf 131948912148491) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136902151184567) (lf 1053942375476805684) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070927) (lf 1103490771094913056) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 6272568606372032331796) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 7969759134248457289750) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 7084369463003828371480) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940565911115677700) (lf 9150666024534118629430) (lf 11953940565911115677700) (lf 11953940565911115677700)) (node (lf 8121032807) (lf 7674476113383164837896) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695919) (lf 3359103) (lf 7305703374689027883040) (lf 1695919)) (node (lf 1044936280432214152) (lf 864776895999770652) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16040714443) (lf 119853479051348) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 7305676339897124077576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256632915856673923078) (lf 9060384820) (lf 7674737344151785357360) (lf 10256632915856673923078)) (node (lf 132503030849709) (lf 94563637755948) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901657) (lf 1103463281961631756) (lf 8120901657) (lf 8120901657)) (node (lf 2089207) (lf 7305604284502109274124) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 128649974677511) (lf 15944730714125) (lf 15944730714125)) (node (lf 11946770586) (lf 123151745384500) (lf 11946770586) (lf 11946770586)) (node (lf 123710025212065) (lf 1103512761596231716) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 6493974571253223391252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9731907717) (lf 3277151) (lf 8781587010278994346006) (lf 9731907717)) (node (lf 12013887651) (lf 1116976278525280280) (lf 12013887651) (lf 12013887651)) (node (lf 7047012361) (lf 1144019866924777536) (lf 7047012361) (lf 7047012361)) (node (lf 1630363545429098538) (lf 8781316786604770230280) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 981868287690473483) (lf 8560081973902582349860) (lf 14026940557)) (node (lf 1417261) (lf 85768618541084) (lf 1417261) (lf 1417261)) (node (lf 123159329751184) (lf 1080990361923141716) (lf 123159329751184) (lf 123159329751184)) (node (lf 1657386792662138960) (lf 999900281473581064) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48930482233365) (lf 981884780365135883) (lf 972891881070067792) (lf 48930482233365)) (node (lf 3691421747) (lf 1144008871808499756) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 1103472078591655956) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007261) (lf 7969741114352389636108) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489035404) (lf 1117015860944044043) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575607) (lf 119853479051316) (lf 12953575607) (lf 12953575607)) (node (lf 6778806339) (lf 1103509463463952426) (lf 6778806339) (lf 6778806339)) (node (lf 3326235) (lf 7305703368091958116372) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 6051225692985136201750) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 702645108243398680) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 1144042956669141044) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 1103492972668338246) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 3441003) (lf 7453250302382673575962) (lf 95118293049477)) (node (lf 15503581351) (lf 8634112137980363456536) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 136347495596108) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957302050988) (lf 7453178234893030866952) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013756563) (lf 1053928081825431563) (lf 972878685722574886) (lf 12013756563)) (node (lf 1062946280693858444) (lf 981879282806980652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564352151) (lf 1117019159478976612) (lf 14564352151) (lf 14564352151)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091))) (node (node (lf 101715631349897) (lf 1116998270033264704) (lf 8560289168072744091736) (lf 101715631349897)) (node (lf 101717107859607) (lf 9150620983040286703660) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 1103509462121775126) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7453223278585886048278) (lf 1089541)) (node (lf 123708011454623) (lf 9371720692151699734552) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1144014369366638646) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1103512765085892696) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590002182) (lf 3539315) (lf 7969903251635556663322) (lf 81605370723245044590002182)) (node (lf 15637815461) (lf 85767544537116) (lf 15637815461) (lf 15637815461)) (node (lf 5302214727) (lf 131948912345164) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 7674584199774221926408) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657349) (lf 1035922481624170540) (lf 7674737340853250474026) (lf 86321931657349)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568620961942) (lf 1103473177297993736) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 139646433067015) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 105558217064500) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 1103509462792863776) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 7453160227091591118868) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 7674638250666331865110) (lf 11074183301)) (node (lf 1335331) (lf 819738701776470040) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 1008911876090331200) (lf 15503777987) (lf 15503777987)) (node (lf 8121098345) (lf 5534689829625983565832) (lf 8121098345) (lf 8121098345))) (node (node (lf 2214731789) (lf 3473791) (lf 999900283084193824) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 8486367050803601473564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 123152013983828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452463) (lf 8560054936911655288840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 123154362794036) (lf 7969930285327948841008) (lf 10671562903)) (node (lf 12953460909) (lf 1035922479140929580) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930329) (lf 1103473177566429196) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023607) (lf 8559982881516640485388) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397517) (lf 139646433132551) (lf 88521223397517) (lf 88521223397517)) (node (lf 532509) (lf 131948912148532) (lf 532509) (lf 532509)) (node (lf 123709890961617) (lf 1103490771497566246) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 8560009907512451268628) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3408225) (lf 6272613645666841002010) (lf 1138699)) (node (lf 29140078338083) (lf 1035911484024717336) (lf 29140078338083) (lf 29140078338083)) (node (lf 860249) (lf 1008911876358930496) (lf 860249) (lf 860249)) (node (lf 131407546245347) (lf 6124994647185017716744) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879587985) (lf 1053925882802143243) (lf 972878685588357156) (lf 11879587985)) (node (lf 3020251173) (lf 1116978477548601372) (lf 3020251173) (lf 3020251173)) (node (lf 131956429430928) (lf 1117024657037197396) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 8560145008904202862600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573015638421438472) (lf 1053942375476805643) (lf 1071984267011932264) (lf 10330573015638421438472)) (node (lf 1466531) (lf 8634058105779951190060) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 1103486372243030036) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 7969759128750899150860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 128649974808583) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 123152013983796) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772475619) (lf 1103492971191943216) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 8191147083631627206676) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 7453178242589612261398) (lf 1335429)) (node (lf 18143888220177) (lf 702645111464624152) (lf 18143888220177) (lf 18143888220177)) (node (lf 869299194036617376) (lf 8633941017687197483062) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726957799) (lf 1103509465343000646) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 774704907479523466) (lf 3285391) (lf 8560054946807259938842) (lf 774704907479523466)) (node (lf 11879637157) (lf 9150666008041444212760) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173196812426) (lf 1035947767908483148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929871) (lf 6051252706886319079432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29138736029715) (lf 94567328546860) (lf 7453376409769309945894) (lf 29138736029715)) (node (lf 4228259887) (lf 1053936877918650412) (lf 4228259887) (lf 4228259887)) (node (lf 16577667223) (lf 1144042956669141092) (lf 16577667223) (lf 16577667223)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 6789122479188201341064) (lf 119852807847947) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 1103475377529241626) (lf 123710025195727) (lf 123710025195727)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73733) (lf 3260743) (lf 828753600967917590) (lf 73733)) (node (lf 123705863938193) (lf 83568521281560) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778626115) (lf 9150593966940080570422) (lf 6778626115) (lf 6778626115)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433745) (lf 3424633) (lf 8781587012478017601562) (lf 1433745)) (node (lf 12416589961) (lf 1035913683047710748) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 1080990361923141708) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 6494001586253917896712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83572884127876) (lf 1116987273641295883) (lf 8560262121186212380714) (lf 83572884127876)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1103486371437723656) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 119852807913483) (lf 10671579283) (lf 10671579283)) (node (lf 1116998273120780440) (lf 105559827677236) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 1103478676735262756) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 8559964871516177481748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3490133) (lf 936849887629803542) (lf 581639)) (node (lf 2886000675) (lf 8633941001194523066392) (lf 2886000675) (lf 2886000675)) (node (lf 729159) (lf 1116998268757835840) (lf 729159) (lf 729159)) (node (lf 16712016103) (lf 6272559592575707807752) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 702645106632753163) (lf 828753601907441700) (lf 3288473609)) (node (lf 11745468587) (lf 1008892084881031196) (lf 11745468587) (lf 11745468587)) (node (lf 7583965261) (lf 1117015860944044116) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762365821102) (lf 7453277314084833198088) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253401) (lf 128649974415371) (lf 909835988728627270) (lf 1253401)) (node (lf 132504104607917) (lf 1144008871808434220) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 1103490769752735756) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161176) (lf 7453205258689818394636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506572230797) (lf 1053962166686400523) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 123151745450036) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1103503965637296166) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326231) (lf 7674593213570546450452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3514795) (lf 6272631660065350516762) (lf 614411)) (node (lf 10773132750418740527108) (lf 8486484142194890063896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352457) (lf 1080969471202197568) (lf 5973352457) (lf 5973352457)) (node (lf 131407411962059) (lf 7305586267904576503816) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 85771235524636) (lf 7969885242734605287460) (lf 1204243)) (node (lf 26941055082509) (lf 8486511165991677591580) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1035947767908565082) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 8560181037701221892104) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954929289) (lf 105558217064459) (lf 7969903275824812474438) (lf 88520954929289)) (node (lf 1387137825643986964) (lf 8486511174787770613804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 1103503964429336596) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884026638398) (lf 828759097855049740) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596059) (lf 136348770959460) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 1117015860944044084) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 1103509463866605616) (lf 15772442787) (lf 15772442787)) (node (lf 3211559) (lf 972878684514615316) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 8191264177221939052564) (lf 548869)) (node (lf 10805829783) (lf 1117021358502264843) (lf 10805829783) (lf 10805829783)) (node (lf 9371810785588483047582) (lf 136347495727156) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616135) (lf 134704671424600) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3457381) (lf 828753601236353050) (lf 1155085)) (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9371999937318829768768) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 8781325793804024987656) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 85771235721244) (lf 828759099599880230) (lf 10134659219)) (node (lf 130303739125901) (lf 1080949679992897564) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1053965465221365856) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 8560226073697495678984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119309428007063) (lf 105559827677191) (lf 8781623065464292442182) (lf 119309428007063)) (node (lf 11437512784544503578662) (lf 1035922479141126188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 1103473178237517846) (lf 15101304989) (lf 15101304989)) (node (lf 140204243271870) (lf 891813890684928012) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1204363) (lf 3162431) (lf 6051252714582900473878) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 774702702281457688) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 1144014369366573110) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1103509465611436106) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 3441009) (lf 8560081968405024210970) (lf 647185)) (node (lf 11879637129) (lf 8264916049926136627228) (lf 11879637129) (lf 11879637129)) (node (lf 5436448781) (lf 1035951066443415628) (lf 5436448781) (lf 5436448781)) (node (lf 69826438324327) (lf 8560009900915381501960) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801155093) (lf 94567060373548) (lf 7969786166841337839658) (lf 46732801155093)) (node (lf 4228243495) (lf 819749695282135084) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 9150666053121420951658) (lf 14966907031) (lf 14966907031)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 9328951372) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 1103473178908606496) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3195211) (lf 8781397859094644441110) (lf 172037)) (node (lf 123708011454609) (lf 1080947480969248792) (lf 123708011454609) (lf 123708011454609)) (node (lf 827477) (lf 1144014369366769718) (lf 827477) (lf 827477)) (node (lf 7047274597) (lf 6493884492663606050824) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 3187075) (lf 828753601639006240) (lf 1695879)) (node (lf 1044936280432230564) (lf 819740899189112860) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040730831) (lf 1144046255204073548) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 7969741112153366380552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84022336846697872777953286) (lf 5100699659) (lf 972878686393663536) (lf 84022336846697872777953286)) (node (lf 11216124835161333678096) (lf 8855301941074556616748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120967257) (lf 1103503963624030216) (lf 8120967257) (lf 8120967257)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 9060515924) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752142506) (lf 1144019866924613684) (lf 12752142506) (lf 12752142506)) (node (lf 1585320401457315872) (lf 1103500666968145956) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7969930271034297679894) (lf 1122313)) (node (lf 11476983971) (lf 1035911484024651800) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 1053947873035190336) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 7674512142180183867400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 83567984181259) (lf 8560054952304818077732) (lf 9731940489)) (node (lf 15772016811) (lf 1116978477548535836) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353743) (lf 136347495727188) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 909828288926007304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48930482233367) (lf 100060658843659) (lf 1071965575314260038) (lf 48930482233367)) (node (lf 132504104607889) (lf 1053936877918912556) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 1103512759985618956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 990879889489084564) (lf 1035951068926492768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11732696719620923834398) (lf 136347495596084) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859683) (lf 1103490771766001706) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 8560054943508725055508) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 8560262109091584475156) (lf 286739)) (node (lf 12819095707) (lf 1144046255204073483) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1144040757645852724) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780423) (lf 1103490773108179006) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 8560036932408750424090) (lf 81000834017453136398098442)) (node (lf 10847144912193109417990) (lf 1080947480969642008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 126450682986572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 6493947543058389352456) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 981870486713761803) (lf 891813892429758502) (lf 10403111059)) (node (lf 1062946280693907620) (lf 864785690750517292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522515988) (lf 9372063005305799114848) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974947) (lf 8560289124092278980616) (lf 974947) (lf 974947))) (node (node (lf 101715094446217) (lf 1053947875249963072) (lf 8560262142076933308496) (lf 101715094446217)) (node (lf 101717107957911) (lf 1144008871808630828) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701855) (lf 1103496267982045206) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195139) (lf 1044936278015803404) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6125057705276382412822) (lf 1597587)) (node (lf 123705863954589) (lf 8264916047727113371672) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 1035927976699134006) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941351) (lf 1103509466014089296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 3391859) (lf 7674737332057157451802) (lf 385055)) (node (lf 15637733513) (lf 9150359765465805717532) (lf 15637733513) (lf 15637733513)) (node (lf 5436465223) (lf 1144037459110920268) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834670) (lf 828752500516749320) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83418980732527781374738436) (lf 981879285827190828) (lf 1044936280029069354) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 819749696892747820) (lf 11879702695) (lf 11879702695)) (node (lf 999917878626533526) (lf 1103466580228128776) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 131950724382796) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639129) (lf 1080963973643681844) (lf 12416639129) (lf 12416639129)) (node (lf 17114587355) (lf 1103496268653133856) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 6493929535256949604372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 8560054944608236683286) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 819738700165857304) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 9372026953419035902006) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7969624018563054534664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 7969786161343779700768) (lf 7600842271574581133446)) (node (lf 1400875) (lf 8043645193033766928412) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1035947767908483156) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485263) (lf 7453250292487068925960) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256632915856606773254) (lf 5637570571) (lf 7969885249331675054128) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 981879282807177260) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 1103466580496564236) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 7453178237092054122508) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 128649974677515) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465551409306) (lf 6711509044) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025179345) (lf 1103478676869480486) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 828750302298767380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10268778629) (lf 3318163) (lf 8560262110191096102934) (lf 10268778629)) (node (lf 15235113123) (lf 1143997876692156440) (lf 15235113123) (lf 15235113123)) (node (lf 729169) (lf 8265123235300205346880) (lf 729169) (lf 729169)) (node (lf 1630363545428901930) (lf 5682272789415183171592) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 1008889885857349643) (lf 891813892295540772) (lf 10805715081)) (node (lf 26941055131685) (lf 1035913683047972892) (lf 26941055131685) (lf 26941055131685)) (node (lf 131955422773392) (lf 1144040757645852756) (lf 131955422773392) (lf 131955422773392)) (node (lf 1657386792662138928) (lf 1044936277747367944) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945329673) (lf 1008906378532012043) (lf 999913478834339920) (lf 48929945329673)) (node (lf 1499315) (lf 8265123224305089069100) (lf 1499315) (lf 1499315)) (node (lf 121510733373595) (lf 1103473178103300116) (lf 121510733373595) (lf 121510733373595)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1144037459110920203) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1053962166686400564) (lf 12953575599) (lf 12953575599)) (node (lf 6778806307) (lf 134702523875376) (lf 6778806307) (lf 6778806307)) (node (lf 3178785) (lf 7453277320681902964756) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 6125012669280108625942) (lf 1106053)) (node (lf 14966841503) (lf 702645109854011416) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 1117024657037197364) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 1103496271203270726) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 3457387) (lf 7674611231267590848538) (lf 6346382602072256233604)) (node (lf 15503646887) (lf 8855473066865280729112) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 139646433132620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7674539163777948139528) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1116978477548142603) (lf 999900283486847014) (lf 14161240211)) (node (lf 1433647) (lf 1008900880973856812) (lf 1433647) (lf 1433647)) (node (lf 14967054535) (lf 1144040757645852772) (lf 14967054535) (lf 14967054535)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 119307817394313) (lf 1144019866924613643) (lf 8781695132953935151192) (lf 119307817394313)) (node (lf 135802102669463) (lf 8855491092258906521644) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913288357932668928030) (lf 1103512760656707606) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293443) (lf 7969885229540465754124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293509) (lf 7969732112650693017622) (lf 872488965)) (node (lf 106113677893785) (lf 819738698689445912) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 981884781036519478) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 1103509466953613406) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 3252619) (lf 8781559990880253329434) (lf 1187979)) (node (lf 12416491657) (lf 981870486713958428) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 136347495727180) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 7969732104954111623176) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702645114753925252) (lf 1053936877918584839) (lf 7969885246033140170794) (lf 702645114753925252)) (node (lf 12819226795) (lf 9371765739143089799212) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568218308758) (lf 1103475376321282056) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8523817079) (lf 6272568601973985820684) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537361555) (lf 139646433067019) (lf 10537361555) (lf 10537361555)) (node (lf 16711688377) (lf 105558753935412) (lf 16711688377) (lf 16711688377)) (node (lf 17114587343) (lf 1103512761327796256) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 7674521155976508391444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73735) (lf 3375445) (lf 7969786155846221561878) (lf 73735)) (node (lf 2617548835) (lf 8633895965198249279512) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 105559827775552) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 5682263782215928414216) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3288473613) (lf 3506559) (lf 7969903254934091546656) (lf 3288473613)) (node (lf 10994736874783114616842) (lf 8633941003393546321948) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1712209) (lf 1035951066443415636) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 8781415865796572561416) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 6711312395) (lf 8781587024572645507120) (lf 12282175639)) (node (lf 11879686289) (lf 1053936877918847020) (lf 11879686289) (lf 11879686289)) (node (lf 136354476007576) (lf 1103475376589717516) (lf 136354476007576) (lf 136354476007576)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 139646433132555) (lf 121506840682651) (lf 121506840682651)) (node (lf 434221) (lf 136347495530548) (lf 434221) (lf 434221)) (node (lf 123709890961569) (lf 1103492970520854566) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 7969732111551181389844) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3440993) (lf 7305631313796454940698) (lf 106507)) (node (lf 55528894275619) (lf 1080947480969510936) (lf 55528894275619) (lf 55528894275619)) (node (lf 729097) (lf 9150593972437638709312) (lf 729097) (lf 729097)) (node (lf 131407546245323) (lf 6272568599774962565128) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027071633) (lf 1116976278524854283) (lf 1044936279626416164) (lf 14027071633)) (node (lf 24741897609229) (lf 1144000075715477532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1144046255204073556) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 7453376393276635529224) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929301) (lf 1080963973643681803) (lf 8560181067388035842110) (lf 88520954929301)) (node (lf 1466515) (lf 9150566939844758159404) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884563640414) (lf 8191120057635816423436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375612447) (lf 128649974808587) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 1035951066443415604) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 1103496269726875696) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 8781442893991406600212) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 7674539171474529533974) (lf 1597573)) (node (lf 53328528777241) (lf 8486204919017992585240) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272048) (lf 100061195894838) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407277777095) (lf 1103512763877933126) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774704907278172292) (lf 3309935) (lf 8781415875692177211418) (lf 774704907278172292)) (node (lf 12416508069) (lf 9372062965723380514840) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 1053962166686400588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929839) (lf 6272613635771236352008) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801122323) (lf 819749699241558060) (lf 7969903258232626429990) (lf 46732801122323)) (node (lf 7449485359) (lf 1080958476085526572) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 1117024657037197412) (lf 14967005383) (lf 14967005383)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267))) (node (node (lf 7969714099905612644488) (lf 123151745384459) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925158) (lf 9372026947921477763116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 1103478676064174106) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 8781559983183671934988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7453232285785140805654) (lf 1409392645)) (node (lf 123708011454621) (lf 1008889885857579032) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691651) (lf 1035927976699265078) (lf 6778691651) (lf 6778691651)) (node (lf 9076870067985174806694) (lf 5534653800828964536328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 3449251) (lf 8781623041275036631066) (lf 1695889)) (node (lf 15637881009) (lf 1053928081825628188) (lf 15637881009) (lf 15637881009)) (node (lf 7449862223) (lf 1144040757645852748) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 828753600028393480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85771907383428) (lf 1116987274916986924) (lf 8781623050071129653290) (lf 85771907383428)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 1103490769484300296) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800631) (lf 7969669056758351577100) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698143899) (lf 123151745449991) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 1035933474257109044) (lf 12819259563) (lf 12819259563)) (node (lf 53332690018385) (lf 134702523777060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 8781325800401094754324) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3359067) (lf 999900282413105174) (lf 1122439)) (node (lf 11208532131) (lf 83568521478168) (lf 11208532131) (lf 11208532131)) (node (lf 860231) (lf 1144019866924712000) (lf 860231) (lf 860231)) (node (lf 16712081641) (lf 6493920521460625080328) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957257) (lf 702645114081869848) (lf 7969741127546529169444) (lf 5435957257)) (node (lf 129204361732267) (lf 85768618475548) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192781) (lf 1144037459110920276) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 7674638242969750470664) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619768341) (lf 128652189450292) (lf 936857586492899398) (lf 18143619768341)) (node (lf 132503030833297) (lf 981879282807242796) (lf 132503030833297) (lf 132503030833297)) (node (lf 50033349713947) (lf 1103496267310956556) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307046488) (lf 7969714092754625363980) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88521223348365) (lf 1080983764853276683) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 6711574580) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 1103509463195516966) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490073) (lf 7969741118750436147220) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155211) (lf 3539297) (lf 6493992588950267789338) (lf 1155211)) (node (lf 10773348923200854310916) (lf 8634058094784834912280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094281) (lf 1116998268758032448) (lf 7047094281) (lf 7047094281)) (node (lf 131407411962027) (lf 7453160220494521352200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 864776894657298443) (lf 7969903257133114802212) (lf 1543675923)) (node (lf 3288702989) (lf 8634085118581622439964) (lf 3288702989) (lf 3288702989)) (node (lf 6107586579) (lf 1053962166686482522) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 8781541966586139164680) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349911) (lf 105562445021248) (lf 7969930297422576746566) (lf 101715631349911)) (node (lf 1499191) (lf 8634085127377715462188) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 1103509461987557396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204310388959) (lf 7453277316283856453644) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112407) (lf 139646433263627) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 1144037459110920244) (lf 12819292319) (lf 12819292319)) (node (lf 1053968771877191842) (lf 1103512762401538096) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227943) (lf 1044936278552674324) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5a982c68f0e194c0e074809980fe0262931c061040e05f40ad4809a4c62022980c15d245f012c02f922ea5ff00840178458a5fb1be497dc5db09e54be62eb8770a5ef082c2e8824aa5eb03dc27952f3a4ba20a2978c5bb25df14042bf52998d220c423f4d2990fd14bb607b84ee905721bc415484b905e212a975c7b10fc7231c3f1529380ee035c17e80410111200e00a929310054ba607f815f028d4b9e040821125b54b9610380cea5c70ce4370428b80b60a2a039c05f00e51f0e02f92e2816b1f0c05a52e38aa201ca970c05b0706496295bc015256e022296fc0f925bb130c06752db81f24b6626280cea56f4adc3da5275a4ea023296bc34f019d4b561a880ce8f9f22743e752d3881e0892968c07b0f254b3e3f28838911722bc445529ba53608aa92cd259016948d61909234a59b03e496548479192211a965c083065a033a24dc08509350d7e1af80cea59303d4125449f810a127a963c063065e033a960c1fb00f24b02962c27d07a20d0a961c38324894b0608183830f254afe01b808ca57b16f42cb52bb8f56202a95cc03705e649d4044529580ae00ec12c929505b51f1e3e380b4a56f22dc3c843eb8eea0faa95ac05702ca05223dec7bd01694ace1b18422a46f48dc14548af919622bc38d52af80ae4aba958c7ab10294abe01d8068a55b059406d831b24894aae02b88a8a55318c429b5269881e0d1a922c05724d221bc4018289001e0014922526980ae1ebc3ed9268a4b3496414752a780ae05940a652a5a4ba1f9a407c86f101d4a8e0839282908320bc4205275a4ea02d23dfc7bf0169494605a925103514a861998704a53f49f4112529d8f561ed2169c07b05a54a6e92e87f2a533227440647bb90aa20bc3dd5297901e21bc3dc479b8f36215294ac80f002a4a4e43787968f4313e42a287a0a52313d42e3528f8e6e1d6a946c8d110c3232c43048bd917e22f23e2c7c5016921664658858a3d3196c3864807900e47a41a1528b847e108a944c645235d233646788cd24514a1e26380cea50b134c2dd527181ce49c2941c06104260e4c0ad5281918e201a3ffc8b70ffd49f63f987ab916e1eaa3ebc05b24f91e4e02c87928f8303dc2ed82508f2702d43e087930fae053a93fc80924c60d1293ec03900d11ece46487b2a46348c41a24881a3422202936c07b00b6097493682d50ffa49ee4648808a4b349643ff5279847e109293bc05b24d949d63de88c70f6149ce06b82fd068949c603f804b012d1e6e05a879b0f8d49be3e080b4907722dc41d526d84ba0a2a935c42d08a1478e02691e2a4d301a40018146a4cf02241a192658f66498e4648812a4c3021492fc4c1019d496e92d80b49033206405a525d916e1f5a92dc7d724b322dc3e048198f86477c0a347998f3220623e9c8c70fa5492e02c924aa4af016401d80db02ca22a603480b511521e9a920c89d0fd11fee92087faa4ab07e40a35253918e1fea3f2c8c90fc949463f288c90f7d493e3f78226a49b038411280b511521fba925c103249302d43e087930fae0522923c10702b51f663ec889d100149160a3806924871f4c920c8c70f4d48fe3f887cb91921f2a91ec0e1246548ee3cc8802a4732344449c8cb112548de40180b50f321f1291ac25d051148ce1a19231816a2044454c8c70f791e7e3cf88a8a45f039c03951fd8e6e1de48d3d1a30eb128c639b91a690bb091451848258d7e1e1a3d1c54709c219548fe426b8f462092134c26904d61cc23d0c50f10ba1d743d088c28f4b1e94466522d843e171a915c157074548a639b877a903b232c40e47a58f4a22e43ae52278e921ccc1d68766a44b1ccc32f8764a4471cdc3ae522190b6143a90fc73f0ef5207e467881ea43b171490dc859119621d290cc3d9155122c6458871a90b722fc42d52178e861e1a90ac117022a1cc2909c5a906cd1f7e3d087de90bf233c42f521190be233c45c520f847e17923cec79d10460e22906c56324171c6c43188bf116148261e483cb06ea0baa903c42306cf0d9c1a980cea40b1bcc3b8520384de0ce41755201866a0baa8ffc7770dda233446788a2a3fb1d648fdc5c509eb22f445f887689d713ac05f84f4a3f30f241e691f78106098419b82eaa3eb0fcc1e451f38a4e147c08c51bd886246f28f8c085099210c424f51ef82ee041c09b51eda3da3c142328efaa3db11ec78384691df147ae1a287fb23d3231c4084827918e209a8f3c0bf0196092a23dc47b08c63bf28f2c0650ea211628f1c05f01de062403951e1907a477e44e87d8a3bb116430c86230e61476e04183cc818f0314063803284cb098c13287308a5f1d442978065099211628ecc7470ec5475e3b091d58332155a8e1c05f01ee470a8e9c0ef040e05f412451d18e0a1c3419991cf89a6033a8e6c7250e5614c28e5c7450ed1472625684e4a38f03bc103817d04954716077805f2387065c0394869831a155a129c8c710d1093612980bb049947062e991bf898a13ca8dec0850992125a29ac5350e4e14ba8ddc5d90ee1172e2e58770a373082c2e984c50b7546de02f84c308b146d602f80f300e546ce39d854b0eb946c6243866ea35f1d6c30191ad9176220e4658882a357121c2b351a98c62466a8d3c75b234b1de48d1c8b92343233c466519f822e070a8cec73b0eb9466e13383350535466626e84e11959) (ReplayFast.packedGroup 6 0xd7e1a6835ea7e71c743b853f18d8e1b1406793ed09d217829f7c6c7019d4fb611e822f019d4fae32a875aa7c7226442993e2a7d34edc2f053e78e9a1e229f2c07d00ee4f8e26e84a8a7c31c7c34253df85ca1a1a9eec2e5078d4f6e26d84a8a7b3214443253d786ba1c229eac33927a7098417553d180fa01dc9e453cf80fa01ec9df53cd917a22529e5c355083d4f2626f84a8a78f218c9e2c8bd0eb94f0e26293c189d2033a9dfc5eb0ce14ef627c8566a777016c41f883b247649bc005828aa77301f425c87bca76f01fc07480ce9117222c30a53b5833211f4810536f81ee4dba9d9c0df01a603747c053b1841603dc96c51e180b222fc8f0814ea75f073c04443e5863a103c1f253ad8bea1a129d5c31d081e4ea63e2882b07c948de06b84a5008648da9d3c58703d94e967cf86111f294e8e0258098a74316b428085788ae715cc8cf539f817e02f499f85f50db94d16190825d26894c0e06e832104ba4c0a9cec5010b06166c2bc52df8642097496f531d8f6649ec98e532385de0964991539b8baa1dc29ccc6fd09e54c1e2fe9306a72f189c3168730a72b014404c5393a72605840b79062a7273ed40b49004a72301ec1919250a71f078c04c5235870603fc91a87d9028d4e364368596a717078c3b853898986116299bc209266d4e1e3628784a70b0dec096538380ca033a3fdc257255e1fec144538189621ef29bfc0610426033a9bec74d0b4a1e229bdc21502b54de60bf8248a49f1f4c92753778d721a22972c06125c91c063808770a6eb034c01b8068a6e70334276537181ea13b4277870123754dbe2e9824ea6db101c1b783cca6d70fc406753698662085c96d51cf842e473a9b3c6df0dba4d962fa868aa6c71aec067530d8426018498653618c0a11629abc4d326ad0e661cd83990e614d7e18d86090dce1ac28e7c33f239d4d763e687b4a6b71f64147515d8a36457293ed27d044d4d668c684bf23154d5e3c1933ea5d30bdc9745355894e022a9a9c2f325bd4d4603487a70fa64c9a9a7c5c3044d4d360a491df0f294d269a39348a697130c276534981d213ba9a3c6ff0ee14c5698a87a6a68b1f5c3d3928126714d0e3998770a3d70c6c30486e723d60a2a9a0c7bd249d4cfe19f86dea67b00b4142533b887204ba98fc50d025d401e2559003096212cc803900b042e4c7a99cc2f105a91f3e09787cf0f294cde0ef818b04914cd606e87d700d200dc792530385e600dc98147e983521fa416d430b86161dc2999c26505094c4606e831905de4c42998c73307794cbe027807284fb097418c82ef008a0b5440587f904f94cb63a68784a657084c994c10702b54c9e0fc810302914c9619f84d1019d4c8e18c927f05a94c863c1833f080d4c7e19f80ce84fb0dec13e531d8112001416a531b800a4c663d58068a62f07c40e38039253d4c563e988a0a62703b404d531184b200ec981c2d5257601a2403c2f3063201ec92b8005100d4ba6020825925bf0224960d29705a94afe92e8148a56b014c185809aa55b07f43de5295a50604441e652758e9a16943c2526d90f61712935c31b24d3035c02082fd24ad499e07b84eca3a7035c18d804104ae0bf414487fd24a61ecc40880890686071420491d2a4b320048ef814e874b01440ef9302873b0e7439483a4900f0c64403525780ee499a91bc07724e947b602d9236a3bb016c92c51db80ca47728ecc04d00e5233e03d9294919707cc92b452f8a5e14c2464c31d24d1231e19392c0917f12dc93548b78e66476245ac64123d922ce04091da916307cc97448ab80ca4b7a450c1f32569227e0f992ac913b01dc95f489b864249b223dc47d08f501a602b8068835301e40d4428980b60a22046c0770119024603b809085b301ec16c42d580f60b520d5c079035506be03c81ae811301dc044448d80fa1232228c05d08a10a3602d828c8523016c148428f80b60a3a0a7c059029d052602c8148829701640a5414d80b205320a3c059028d122e03e848a811701dc045408f80ee023a16dc07b05b5123e03e848e85af01ec16b41ad80f206b2442c8bf1161208e45f882290fb22fc442484f9196213a3c8c8b70f211fe645b87f88f9b22dc3e647bd918e1ef23c6c8c70f192116463889a9067231c42247e190661f8243dc87d10f5219e43e886690a721f4429484390fa210a44bc8ab112d2236455888c90a322ac42848879156221a3cbc8cf0f2d224646788909113233c444482f905e2282447c82f111d21c6417887090ab20bc42a486f90de227a436c89d10d91fd644e87f48f1f23243c747f791921fda38dc8b50e3522b6459871a8f2f22b438d40158f2e00523cac79500291e463c880148f1f1e3c00a478d8f1a005294fc0db00ae4a7a987c1fb06460f9291ac05b24694956081805924a94c260f89308a407020c9015201810648028e5c7332395470607b91c0892f021424b409f80fe027a04dc07f013546a603191a88933021424c449d810a127214dc06305350bae04182ea8ec71ccc3b1445980ca11620adc06102b5025e03f8096813b01fc04e47658e661d923b4c7330ed11d9e3998766a33f02048cf41c38102070a951c17b2545466e031919aa61b0cfc9434807900e0b52985c061040e05fc0ad529fa53e01a2923c20700c205dc923530980f204040e381a8a60f17ec01947d781ba)) (q (ReplayFast.packedGroup 6 0x3eac23b8fca9f5703fc01c8fc90fae1ea43e58fab211b04bc28690989f5703fc7e487d70f4e00e402c807b04ba4d147d5878d085642da7e4c47721193eae01c80ff0cce422485a87d70f521f2c98f4f7b9e923d2c7898e411eae3d1c89d93448ad70dfc10493210e5a101c06785a5077e0f04042824f0d1a07142b58f4381fe040c789456b810a4afc7a48f5712be3d3a082c37f0412105c39781990e5205fc2989321113a14cc03284cf0e5a04142b58f431e720cc406783bf1ef515ae394872f033205fc29980650a62133c0ca8209276e0cc473c847720ad0c2e104856b0e46014c18593128e37014c391872f0e52099403f820906ee4942306c1010a1515ae2e681e3049d142e03d825d00b601a43d392530f1a49dc213936084fb08247d78f1106624eda082c37f0412105c39781990e5205fc2989321113a14cc03284cf031606540ae872306d60f742b5831706760cdc13e8fab1e223eb472a8fbf01ba142c12785cd07820412285c37f0412105c9908fbf099e1c8c1b583dd03aa078c082cfa5020a142c3b8410580d204143d4450b80764ad47d4410580f6097402d80690f4e494c93b86050e8218341c48821115e04143c7842708b109f61bf889d04f910be01c80570fae09743d387a92502494c3e592770e820e24135933900f6198c2f891f10a16199c812871b020210bc3c6450ba03a418c38d81010a1604ba13ec17f0e5e066439485310412105c990827c8ad7082420b93210e5a0efc7e4427d86ea0ddc1e083bf0e521cbc0cc817f0a66019429884cf031606540ae872d082e08247e480c3062e0cec201856b04fa39dc80c9039020240d43eb824f0b761e9c0e285590fc606b281ad04d0ba611f4825427d8e5e1ca4298853324a2057481a827ca4a3019426780330862419c11c809884fb1ca439785330a62133c396805324a2202c40687ab24824aec83385d3208639d413e8e72a577133c80586870d221a3c8de809d0ab2166c0e284f1208639bc08081aca0871f5c820847d2085494616d943f04ba40ba81ac7290e5e14cc29884cf02ba198c80590670472026404e803500a60bb49288e7f206a40fc12c92baa4a301ec3338e87208e409402b87d704ba0404215878f0f51419e12781e325e1402e2679003886212622b5ce3f1e863cdc79a87d704ba1e9c94082db0cc6199c79d91f10ad6166c0f5824e9f93105c10493b7019e3d0c7bdcf37010a1a3479d895f8cce263c1e8895e913b1cbc0cc872902fe14c42c48533031606540ae841704120dfc05e80d101ee03a407a84070ee616bc3c183bf078249447bd889d1e223cdc71f8f3d1e860c64a2486e909661e9c42286b30cc6199c8f88f3a913b113c7e4889d1d0211dc833489d913a413423e8e76913b00fc18c82f3113a0b5c405880f0f561ee40348089039a39ba44ec2f30cc647c444e8e870cce39fa44ec03f00d21ea43d9889d0112128c0e6901c9f933ecc7db847d1ca93dee7bd927f00ee402c7f18fc9201a0c6417981f90206052492487d5097249eca279002a01701dc8058fc31fd207e4081831f2171402e03b831905e6402c7e5847d1cad402e0fc8103029249243ea84b3095a49ec805944f85ae198c8f8527f9e363cbc7898f2700f60c640fc8103217312cc9244f7b81fe42e493f8f7b1ee63d2418f84b300f207e4924527f81fe01ec18c927f03f2052492491df0f5a512472684b31ca5512601c8068a4ff0c647208f511eae00e403486e909661e9c42286b32277198c33391f11e9d42e685c913b289a3a3474d831905e61ba493f92eba8960b4c744825d053e3a2a924c059249144ee01f80ff1da24bac74b50b9807e03fca24944f217244ec975c1cd03f20bcc0d492eb0111513ea2690bd212e513c18f82f304ba4aee3eb92bb05a5513e84582ad090242eaa24c03f01fe01a43d387af0fa61e640a480af03f211f485fd0bf21321ba41798344a4a35124a288057289e456482b91271f06455485284b3064a03fc03d81cd03f24942a28ce8f1c8e3b7c73c8ee31d9601e40e6810103f20164259832524a1513e23e8f8120aa428ca26c0ff039a4afe0fc92bf0fce06a2a25c25905ee0b4aa24ce5f1fe611f47f85447882e0654a224fcd8a7205740b381691fd63f3472f8417288b0ef43a382c30ec5510e2fb87530e61510605f80bd0f061b72404c31906862024169543f8632096417782d4a87b128c17e808d287749941a2541f8dd20d1a7ddc4c9283d3ece7dc8fbb0a2e3eca92dc1f324b60532a1cc66d286f0f7416783c6a86b219c46b8865112e1a6c33594338e1e1dda184c30901d6026aa18c3ed0d5b0dbc1e345918b221ab43bb542f884a4da42f2542d8432171aa15c5e90c0550a643d88d6a84f0d5421241418a0215ea09dc141003604eaa12c69b0ef1508e19b8406a7cb226442993e4a8431a3c3b8541f88621162a0ec7470ecd21f643e889493e3162c2e349cb9176488a4d4c9f1135211244e5541b837607aaa0cc7550a6d505e3aa83a0a82b0d8c3835407a80e503aa09c75502ae0e82a08c2e50799503e34d866ea81b1c8c3b8540b847e1082a04c3dd0791501e448884ca80b162c2b2540380f201f49de84f92443488443154018d221dc29ffc36308494ff645d875ca7f716149fcc1bb0af54fde43a887710b222f428787110eb94fd603e807b0cdd) (ReplayFast.packedGroup 6 0x9442a783bc85f31ca4397841705f2062e0c583bf07824a541de854f0a650be620b820904a2093406880f5038a0efc1e08e8d1d1e0bcc18c808f252e4baa0c5c7290e5e105c10483bf07823a3494a83bd0a9e14c43b193210b36174c15f82b91d3646f474b8e8f1d120c9474a80d90dd20104a1e41058e521cbc20b820906fe06540cc818b02fe14c429984cf00ca227499083c11eda04140438489237a0be42098e951cae3a3474d803f064a199c185895f06760cc47458e8f04ba035c17992c101190c2e26784a306163a5a209c15d032a06640c5817f0e5e1ca42988533113a0dfc104841726420f040828087091246f417c860d0412133c0328f6d06fe105c990871b082651347324413a89a07e408181490faa211c93d8e5d1cda0c9433384b908251c6e267944d1cca128c1858e668c1b082426780651eda39fc72a8e871cee39bc01f81cd0ad60c2c740456b8972199c19280d90946022c3d892811066104e246801305b50be6394872f033205fc299837f082e14c444e818b078204140438489237a113c2c4815d006e034c38d856b05f21834251841300d1183623e906288271ea43d980d3006e022c0e6847d1f650be61bf889d020a1c6c2b58209082e1cbc0cc872902fe14c429984cf00ca3db40c583c1010e122430684070b4a0be43fc824e85f3082444e872f03321ca40bf85310a661c6c03284cf1eda1c8c17c904926e2412a17cc209113a105c39781990e5205fc298837f0a660f04082818b010e122438d856b0c1a101c2d2824f038a019426780cf26423db439691bd0d1a0dac10c83dd05f20e144118831082625fc3339053054a40fa4bfd05b054a411a209c413131d0be617c87290e5e14cc29884cf0e4625fc829937120c125fe391866720b64dc483642f981a600dc17c92de8c1b034c01b837f0412105c99084cf00ca3db40bf818b033205741b583dd062e0cec198897f1f5e40ec306904892ff05744bf87f926dd25fe7db904b2082073421747f981a600dc0ae81c50ff24c643da47f981a600dc267808905e60c2c825456b8e521cbc0cc817f0a66082420b8531099e01947b6818b0782021c24491bd02ba15ac0bf83c127691c6e08280d3006e0824394872f033205fc2998531099e019444e8f6d06fe105c1e093210316057421d871b0ff2128c4af8317066201a43d7879908fa42fc852495f882e1cbc0cc872902fe14c4104853300ca133c067897f07a225223fcc43b082e0f040438489237a11f485a471b86fe05740cc818b0e5e1ca40bf85310a662274082843b0412105c26780651eda0f040438489237a15ae2b5871a8faf4a74044471b84124c84127936f0b4a42cc84b90bd080e199c19d833121164c0c851456b8412105c99084cf00ca3db439691bd0d1a08e42dd8403019e13b4859909712be42f2244c2090ff110ee01b80d326a10c2e2e984ec820b0824394872f033205fc2998531099e019444e8f6d06fe105c1e09321031606540ae8105087601e40fc810302921f543ed927b0fca21bc2b593b7062e06bc2ac8eb30e363ae43eb8ec301ba492425c84891fd24034a1f830b1fb13b0e0328209099e4edc19883171eda4c847fb8fe11fe212e433385d323721dcc3598eb58dc613c23ebc15d00ca082426793b7062e3ae4198814923be1eb475a87d71f8211dc8aa4eb981be12b49244eb580ca082426793b706620cec18b815d264211dc885912101ba12e4924471b9d661ca4397819902fe14cc1bf8209082e14c42678065113a3db421d810503f2040c0ae81490faa1f940d78559031606541e0856b0412133c03291bd276e0cc419d831700fe057408181f90292477c3d6807908061c6c8dc8eb501ba492480387d708ee447a75ad0e922a2037c9574eb386fe082420b872f03321ca40bf85310a66133c032889d1eda10ec08281f9020605740a487d50fca06bc2ac91bd031606541e0856b276e0cc419d83170fb621bc93d925d1d6a3b747678ec304ba100c169871b05de3aca75ac0650412133c9db833106760c5c0fc807900b23db41bf84172642065475a8ebd1d963b8c12e866705b53ad60328209099e4edc19d83171eda105c99081951d7249bc0728fc11d8a3b447848667287e4d7c75a82b91e0d3f060328209099e4edc20191b89d73082426780651eda4c8425c8489095a3c2476b943f06163ae27bdc047263d3db60418337019d15ae0ae810303f201e42b581c5257d15ae1049321049e4dbc2d28407062e0cec198856b1f063e0423e8e468ad705248ef87ad0ad6394c72680e5217115ae9d9927f0fae3db423e8f6a8877041410484170e5e0664394817f0a6222742998065099e062c0ca815d08760cec9db856a88770efc1bf820907824c8403284cf02ba10ec3fc8f7b066215aa3fcc59b049e16140f5443b86ea0ddc1df820907824c8403284cf00fe4edc18b833108061c6c9288035216e3f0402c8e571d1a3a2c74480ff00f6097417782d310161fe43c8843b04fd3f0603284cf276e0c5c0ae80dd1f82419c11c8fc300d21e9c9408fc904ba0b4c176809c9f9311dc84c4fc3a1064244844907b0cce4c427e0d1bd2016166c331824f038a3f248468fc326223f02846c0dd00d21ea43e580ff268a423285bce8f08ee42923e7c0591cae3a547468e991d1603fc03e825d008e143421587ce9f57))) (q (q (ReplayFast.packedGroup 6 0x3c4416b8fac89133ca416b8fe4886705840b7905685af035c1798089252e0b5a217ce3d1cba396c06b825d26a50e3612887470a9e1d8c2e985310a06197422c43859c9e3b1c7868ed31e06035c01f82f30cce4b7a17cc4030b4a1e142ee8535098e4e0a13ec20904a2153c3a382490b0e020c19b84070b4a1e142ee930d04fa019429a427d8e8e08241288f6d0a9e169429a84d10f09093607b80e91e4d06b61c28713071904163a387330e6214cc3b1843323b5023e20b820906fe0f74397836b0e5204141df83c106ee0ef498581ad011e0be4126824904a207142c3854f0a6214cc3b184cf264216942cd85d3237a0ae4156865d080e116418b801f084e04f40f5808704fa10bc0818489257e1c6c3f581691fca3f7c7eb880f04ba142e17782d2885f03742e9842f1f6e3eb47df8fa91f6a1ba43339322885f01e4080842f272605bc8269071206e199c467442f8072174c02b9043206a1e9c217878d08770964817427d80ca10ec06f856b209209f481d9057007204040b7850a8ad7040c95f871b02d23fca21dd0550e363fc2126c07900ae105c3978729077a0ddc98581ad06ea0f041df830b0e5a082405e80bf01a203dc07484070ff21f3c21d93210b4a16bc12681c50ad641548849157224a07e40818489064209743f39241016a1fa43ff86a924ed15ae2b5810309124afc38d924102d21edc4118517237a3e0c8a980370946022a411c5330ec20b2420984671fd915ae8248f3920b600dc2b59053237a119c828443b80f214c429b87850a9e1d8412682c9038a104c0f5876f0b0a1c348de868b0db6181421d8823209240ec82990590642097425681fd23d9208e244871b0fda3c747f78ff51096129c21584ad101b1574245443b9f02415421d8ff08ff3101c394872f05360ab43b187f90a6e18c43c247f98e5a1ca499085170c691f3e20b8209017a101c07480f701a24c2c3fc93210b4a09340e284730f9e07e440647cfa0823cf4825831b0f9d203602b84890e3649043db880d006e208a406c4890fce1ffc920810300f23e847b58f73101a097493b80b50d521fa2411c08905e60bf47f1841321c5203618c831b1ec91c6e080871a8ff3105c1de8209017a101c07480f7017e4c2c0d685310a6e1e142a78761049a0b240e2841303d61dbc2c2870d237a1a2c36d86050ff211fc4068f411e861c6c796480d80ae208c21d907320ca411482781fd09620c6c4064823a0123ef47f384ad03f20c6440647f980ae1fe4411848908761f9c7f18fdd0ffe0c6493b4823a08241a4830904b063607f425b880d85e648da21dc16108751fe679e8f431e4e1c6e0b092be8827015409e42f9811e0dfc20b872f0e5204141de8377261606b41ba83c1077e082417c8251049a02f406880f701d2071420384130a6214dc3c287610c1a1c6c3fc908b08fe423a3fcc05706361fe423f90c11eaa408c84e8201096201dc95c47f986363d4484b87cf806e0bcc12e8089252e0b4a306c6310535104e20393210b5e104c3b085170c191c6e851847f214d183630690b108ce42ea306c47f08da42ba209c5330ec646f415c82ad0c1a104c7a590a121264214854907f0642199c974441388260c6418d908288271c6c7a4909f212e41f484a803708251c6e3e780370e351f3e7ab8f531e9e3d14333816926211c6e17980890f6a1ec43d5928100d2512c0b490808c1b3cc480e90252032406c80f9015006e0c94209c6e928790be6047837f082e1cbc3948105077a0ddc98581ad07820efc185836b04120f742a785310a661d8c26793210b4a166c156865d237a101c22c80bd062e007c12481c5027a0be48108fa52032406c80b816f085d0be617c8fcb1f8a05a47d542f982c23eac85b408f86fe105c3978729020a0ef41bb930b035a0f041df830b0412023c0c58e411cde03a499b824904a2395c0e2854f1d3214c4299876302c6166c15691bd0f9d06b610480f506620944203854f0b4a14c20c5c07906161ca4397841704120efc1bb818b04a2093406880f701d2071471f8e471c8a393402c81f909120c6492080b5096212cc72893211ca5062e20b83bd034e08242a785310ec614cc26793210b4a166c2e985cd057219748de840708b202f418b801f0492071409e81eb03160be408192bf09121fac407809b035a0bb40b18e5d1cda399433382d685f33a042378e82835b3c3475b8ed31e06199ca1f418b9cf23b8472f810302c64afa047c1050e5a1ca4391872f082e08241bf80870316069c04783bf252a0ef42a785310ec614cc990859b0b9a0afc15c865f237a1a343b8830d0d29023e1bf810503160c2c394872f082e0824128824d017a034407b80f5038a101c1df837706ea4c2c0d68413011e39e4244804324821edc045408f81a20bcc18c808f05f20b4ca2587b104ba1f8c2448e73053e39d2244c1f9020606a2209ce771d9607e408181a924821edc047808b05da0bf401a82851d5506b60e281ad094e3b420d6c0bd082606b418c8321064a3af4771829b0f064aa2209c2f3094e3b7a0d6c0d1017e0be416982d7001e001433180890f621f8c0d681a90ab2121c0fc849b1cfd0be6068880d101e49043dc8089006a000c01f81a903f204f472a418b8616105c10482f90316094407b83c1094e3a5a0c5c30b0e521cbc20b818a8617105c10480ef288e) (ReplayFast.packedGroup 6 0x73c06a808aa0871f343f3412f807e035409750418c160c6c07093bb08a200340098f6ea07f062c376503b8706227a81ac16524fa01a2046c2fd0119023e20b808e8f371e6c272487190e21652817c257051140a63508612a04b1cac3928536a0471ca429b502188ba11dc772501f81ba0c6c001c7bd24921e9c0018068a03311dc80c501d88d6119c236918ea03709748f6501988f2461280bc32124ed40560ff92c2a02311bc77c500d89124a3a805c2fd2461402622e8efc9d971a4c3b84ead88ba34fa723c7430ec5271e17982fd1d5526667238ead05ee3b2a16bc2d71332110c4e34fa58eaa3e92803d00708fa11fc8c25007a2fe12048c04ff7a68e13ba7fad315255d3fc63cb88b89fdf1cac39285329087210c461463d864e4b0a31cc63d0e4a18e27f6d1fb0ebd3fa678a81f31e213f9e89582f322813f8e19493b8825f073c0974f4d9e9a41dc0e68f5a9e9b073c0e38f4c9fc31cdc3bb4fdf84ae3dba7d6c74b1f593f76948875e9fb30fcc3c34fd7885a122a7e7c1f9249504be045935d025d3f3634784989f9711cc7724fb387623eca7e4c7430ec93f161ae84249f871d241d687649cf7057c73d4fb19f8605940b58fb09f873f3c0b090289f8349641484fbf82ca43527dacfb50ef53ede3a387649f6b49b446b4fb38e921d927d7c5850376079a7d6c06500c61afc31e4fab87e6108a7d4c5850ee13e961b783a69f4311848af43e583ea0f927c0d24302993dbe18d91ec84e31cac39782709ed70dbc1e44f6584ae3d5e194828a9eab031c22c4f5389a211627a8c5f50d193d2e06580bf030209427a2c6cb0bea18d27a0c0bf017a1e0c3704f3d8e9e1e1a798c041064a096417b879110160b52786c55d035d0fae101832b07d53c2628184370e613c0e2ba91bc9e030c841484eff83fe053a771c4cd0cfa10dc24c4edfa7da3b1276ec89710c93b5e1d484209da33b4476b8a1d024e2bb276bc121025229ca768ca411576048c5ef4ecf8d7e1d2c3c24ec98e721d62763c7550e611c5e38b837c9d8b161c2f04ec38e9e0fdc3c44ebd8a0215e47dd85369d7708247b64eb98b163ae438a87110cd648e43bb4eb98b1650d47474eb38e6e1d6274dc3b70ec93a663b78e9783d2079c028809a9d2b1d542964e8f8b161582746c6990be219aa745c08501064d92744c41f1d0f0d043774e819de211848b34e7f9d7e39de230910e9ceb44048888667223520963a588249cdf0bf47b74e6d8e8e489272fc4dd0dd9397604280810b0a15f272dc7450ec9395e37c84f29ca7153ca0e4e51848a0682726c245084939168d087789c83162434b878a92ff1a3c4bf4e3f86c61c3260ec68b0d1a1a3c36f4a9b8d2e1de254cc73b235d263e03f808306ba263a52bc07f0102295a54bc4b9152b1ad453fc86f0f89299e2f5860294af161c11f81e892a314fc475c4f90a1d238e52b895111c604a44754951824604844a84a5791be23f4093890c949b121c3384a3780fe009c00c8081027a07924d1c76f03d1185e30b8730931f1a4c188495f8ede020c03f895e84d709ac3ad497f810a020c9bb495f86aa0c42467c73b119d1e763ce88d2919f0e243ae826b84d62312466c58b0ac52276042808125dd1d9e11b842084df1d1c2a9876684db09b4137873090631cc413783cc904701ec18c87c48ff30c9c101926e8fd701443f4c0eb0606026a3e7c73d0ef11e3607a871b8412033a389c0f50d53082c067456b88e645b2251c4c309dd122646688b8886713e42b143858a024fe2185d19b05910be67b680cf01020f3216bc441088e268a047c08f077909f6377818b8f3e2302082c8bb10b2143a047c209049209442c387470a9e1d8c3b3827d020a1cbc396808f07820ddc94a82bf0cba14c42998fbb099e4c843468459003e04f40f5808705ae062c24482f883170f04185818b1d3239bc0b18e5685f32eb41e88c1c85af29341e88a36820b09f43a3820904a209242c3854f0ece1d8c1e68081034e074c0ea81bb036e4c2c17c8407019a0cec198833f020a14cc29a84f70e56140c2e9863f071a127ca2282d7070a3b6c73c8ecb1d7a3b8c72f8ee11dba18440b1866715290e1629a858907ba0e14389843322b2449c3339152886711ac23e914c870b10cc7d78fcd1fe50b5e10482510ba61624203833f06760c5c12481c507ba0b5c1c284a30d5215ac88f846b223915ae2b5933504ba1e9c940925305a649dc17993a48d531aa4333871b230611f48c3471b88d6119c8c846a98ad6440c23591048ad715ac89a847d226d15ae2b5846b227d15ae3088a990d36197c54b44a3870a1aa42b5871b1c8a3b5c75d8ed11d9a18442518a668e37016403e86671ca63bfc7648e6d01ae00fc179842d04ba03fc95b46a99e023bdc2318f02870b12241c28e651e06058c73f4385891215ac1c28e5d0cce39b21c2c163070915ae73b86671d0d12269c9848902c205bc83886672099122624481691f5a199c7df44899fca199c80842d78e260b5c2448037007210be79481691e210b5e217838502c638fc73b803f05ad10be2178e631c7a39747368e671cb6001c25780d705e61844228931d10711226354848902d215aa354c16102de1aa2389ca9b14fe295c90f928d0ac50e3624b868c820b1d1c128854f0ece4c2c1248587071a177428f81048d533cfc16b904c8ad7)) (q (ReplayFast.packedGroup 6 0x130424c547f8e6e51f6322875aa8f72f3c2208bdea177196485d54798e1a1c1c26092e2a8ef0f542248bb4a8eb1d3c3c45473a8ca2b34a37d46f28ca0f441ec8ad308922b2a9aec65926b951bea328acd28de51c65da8449177951be1ea946d9566112455d546b86de510aa34c43109921262a33c72f079151962c292c183764b02a31c1c326d9518639483cca207440c3c45211a4224ef2811d0230799517e1ac8310a3d347a49eb48fb91f60f544a14915922a257247fc3d111fd51761ec890aa8b704a4a0154598e9a1cc29c9c7510c7d4e469c99390a8af292c8d98bb2a8ab151c2a68a80a8a7032c203545187520e72a27c02f003e04f2634c3d118d1512e1e88c70a8930f446404c7f87a231faa23c36d06f929761e88a5c990f0f44643544587a231929f9c4f927e550fe09387a098e70f44639543d86b20c52a0fc73f07be1de29fcc73b0eb54fce3ae88bb10b2218428793bd0236069c0f553e781ee07a29f2c7510a594f8e2a787470a59159e76e8566a6ef2f6c9bb8be2a76b1cdc29e93b3a78e4d129d7c64927064ad695a88d29d93192476453a58e561c9429643a187424e8e106810f03851c6638c850ea7270f641e88ad8a7232b0c1ea8bc4a53b193c94e538f87da3daa9bbd37717d1435686a8894a4db0f740d383c895af2b5c93653838e7a1a843bb537797ca3ae45ee537187b22bda9b7c3d916114d961ec8b0aa6ab4d54678535d8e8a18d29aac6a119d54d4e1ec8af099db1a6c3538cec944b04a40938a24a6a310d401787330e8e14dc784836f02b54d1627c8e8ea67300cc99bc377266b141439848b58e864e1a23dc8b508f54c8e9f99386a6430f74806531f85761c3298ed1a122d915ae2b58eeaa633217c439531790be4ef298ac4cd0e114c461ad831489eb13d43af53038d3233ba244c4890eb94bae2f886a70ce5423634d864f21194ba61aa8314a58315ec95fc7210ee147f634d91fca577503c34d92b9912e23543bc52b7a346467295ac8bd251d4aa635087cea54b0814067529d91764a3a94ad3f30f11496e02c925aa51b21f4301527f86721c2a93ed3cd281d49de5de83d515752b3693b83d907a22b3293bcab507aa2eda936cabf07aa2f02921c7430f11170e1ec8afe8b7f490c2df85c31b6549661ee842295af0f441ec8ad6a4af0ce436e52518e6e1cec5d9524b9d6646745d952439b62170471851e9a3d21b82798c0771e6148de0fd9390a46b035c92b5089899a4222814c73d2051480e072941e8ff3016c3fc51e184024782900c1ff2469201e06b8806a3f303cc8ec500789ae401a83ec69120f90236020808ca033118480c4eb98d363ae2786c1fd1e1947d606c93548f1b0cc43c651a782064afa8c8c03f275d461e0b593169193038446448bf80ba22fa89ac585226942161089084a0e708448395045807e41128c1c6432855183619e860ca2db0f7c90f5159842e4c821c2c5850709455e105936e916303a49c743b980b222c2137c3b904dd15ce1088572a27f19fc901409f8d261a3c85e809f017e027404d9125003e127204fc6930d1e42f424d8499224a007c04f50bda17a44fc04d515580a60a128a8c65b08b1453624d8499086a4fe289fc01d003e0bac066849891231dbc3c2878b0e4e0f0c2bd467180f201f403d885f11224f3c33889db22771c542b35135837615f2892c76f223f06ec2bd872f079942f605e80bf05d600c424c466f8cde42f485c511d89a6442e19c80cea17b0f5c85e910b088624c2885d0bd0d26110c4fc510989be1712882c3d107ae2482881c729078d43a61a084228cdf19bc85c491587b22452337c66f217a110487450e3a1c624c2874c9cf0d220f5c49450e38d2227da337c66f21c601f403d93cf281e27fa871d3e52179435645e875a8cdf0f4485e807d00ee01ec33793e30ce143061f993e6913308fc76248538e5247d2337c07900fa01ec38a85f10bd626a44c4874b07e61e1c3c486970cde2264429886727a2159c86089e4a17b42f44d250c18b3e276a85fc36f073d42f6223899aa1771d1474d50b9928e110c4ab4fd98e963f6279ec3f71e7942de3a68786a16307cc0b2863ca15f1bc40c5875ea15303b404e50a789a6085c3c185ba9e03097478050a5a2d645d4333912ea1470f641ed8b20a13f04a42a08a48a03b28642a08a229a2b194432586551a29401e233904a916b401c45a4301879a0c048fc447ba00e3c1c23d8f0aa00f407480347d7806e1f5a84ec185245d426612b83270511424e07393a2a1232a8455484491545423e5bd844916c117e62fc8032a11b1cdc8d38776a117187c7a950898d021262133c26724011f5e06987d700d1421626585750b75420e0879282a103161c765507f8ea218d236cc213080d097e12f829a8daf1b5c06686d8a0fb0b94187507ba54a06ba7abc6111ead1e963d28776a0ef074411350738aea070a833c7210e3a14da411c1f320cd0f963ed882b07c9203e169880f10453da603b807d1ed141c618f87bca0db08642e4506990f61722833c0e1249141960f9906381fe0522830d39b09d9416e1008148a0b303fc98a427f85f609fa82ac257063649a482a84090f6a1ffc144837f0779415617e8088a0a7105c1de50158636037480a505183860f22827c5db09d9412e23984792301411e0ff863ca06b07cc06d9034a08b) (q (ReplayFast.packedGroup 6 0x1de2590cc9b194a32c42c5873d16e623446294acf954a111c5fa8bcf17da30042c584db0d4e464a552cc090b27110c5ec412b804a2ddc4c3921906f204ac2c949878982126a095c4850936127406680cb099a42ec018802f084e0bac3828987025619cc44c8aae8ce70f445a4412b8c8219cc1b1812b0a7217742c3914c8ce719cc44c8b7c8ce7196c55285870bba14e43394aa5954a0f4c56749878ce23b1411f93b28ce30f5c558459386f22ddc90c8025090a126c24e80bf09821334017801f0e0a026c32085930ce2261c55bcac316423b141e9823f1789261ea3685871d8a08e42ee813d0a7207ac75981a7242119c655b88992989164e5628899178d0de60128c6e825713e439b83d11d664f1445d88b910c621643388561277a143c2c9812b023e0de40d488af248217cc2f589870f2931be24d8c5d86b242ea5bec3d715491ab624292770d5a31cc6418c5c8d5b121493b86ad18de0f5c39b8b7d16e622ec326928e96e717c427c8861112622bc9de946325d51ab69da853d0ce70f5c39b8b3d16e617c4353875d117622e444991a10ce6507c3bc82cf16560f743565277a98a2eec9a2858b276a219c60688d718a52eeea638bba99074d142c5886711ae314c1e88c8298a71a9c39e877696ef009493b8c52915b2ddc27c88ad07ae52ea456c5eb10ca219c44b93bf07ae0b3ca188b3506da1cfc4564b7787ae2ddaa73c3d717194ff61b688af27f953961eb8b6ea9c753849da83d716f553861eb8b70a8df0a5ca3754df89f217ac39b93450b16218c4328867110a225c46b836b277e50dc91454dd8bd63acc45d88831126180c17a93bea9b72fb49da8bf497430f5c5d054d987ae2e12a6bc3d7171d53461eb8b7898a7314c01284852896535ca684b4987ae2d22a68d4c529a22f149da8bbaa9af53541e883d7167e4ed45a454d587a2534e1eb8b3ca9a3531c9da94cf87a62c82a63c3d3162d53165dc83d31629512e5e393b387a20f5c5a54bc796460f4c5e34c53804a314c1ae90bb0935314e01294c518a6531a62ac3dd06d60f1a629c48518a6315262ec3d118ed315663f83d108923172629cc5327660f442248c54a7670f4463a4c6f87a231ba629c7370a7a4ecca2583d10892314aa63d4c5004a1214a638c07299b11245eb54c7a98e2fd4a65c4491799531e39b853d298e4ecca64c4491795531e29e873727662fb2a62d4c328920f4462fc44918bd530e604844917b1518e1679462a4330f6490c54c1834e0f2aa5dcb77268a2e0a04bc0e9012d521e3a387309497048c52554778e3a1c7c31a5219804a49dc90c5463834e0dac1e65277a90e126a90cd477243145360e1914ca433071493b514da8c60f2a012d14d004a0e1490c94bb0d262a8aa5dc3d9229b009434983852432449658983db156922463b79125229a133444854b387a2112459c5219a9660f5c90c8449004a1a4c1c294bb296548660128693070a4864a5954bf86c61c2aa5ec36f28620fb43a483ad04ce0e7aa5dc3d9154152ce1c294b3296a52e622483db15652ed61e98bb4a96752cc01254b78e920eb41cf54b587b62aeaa59c69315cd1c9e0df84050af61c9c3c44889911222e2944c5e90e724a223cbc36d0e821e5a5d5c739175552c61b1841ea5434a8438654af8ea60e8a45bc553116d52b62808e9498272e641eb8c12a9570f4455d54a987ae2d025e0c3d31781529e1e98b18a94b099c85f549f84ce527aa51c75502ae14c2a50c3630e11196632c8764a93f0ea485f52d586ca4b52a4ec5451481526e3a4865f07621d92a4cc7430f09525e5e98449180551f639c947ca9272d9c1eb8be2a91b135c34b8708955f0f5c557511f8b0a447aa43c36321754fa62f886a70cd5009601293e9290e524ca46549587ae2d9aa49d46515470f5c551549187a2523e1eb8b3aa91b2f242218bdea90f0f6401293e928f30f6c58953e9804a4fa4a32946d21230f5c8484aab87ae2aaa554c3d715514fa601283d927d151be3a990bea8bf0f6c58e53e987b62b9a991c3d716894a561eb8b3908922d028f4c23902792b9e58c8ad988922c4256ac4c1099a197c3824ad180a60262012c08528ca2b9ca438ad1268615bc1e583cd06de2b5456c88b5093200941af80cf062203b432f870c95b3521c8f4840695ab02ec0658499003e0264a2f4ad195a2519456a929515992b56568946515ce47a45664ad1a8ca51bc94a8ad715ce5194a43946f2206101499192951d9e1214a3c93e915b22b4456a853d0be21ce43ae88bb112619ac34b932ca7d35194a3c948ca64702142c1932309320094067835f09d24fa41885479a8de4a54a3c548d87a251b2a44c4c10bc151bea328ae723d251baa43c0bd019a0d3424c8311003e02628f4c35d21760c3c1888053013202f407691e8a8ff03b404c547987aa0f64a385473859a424c18a53e595660f545da53158b061dc285dc4c126292b9e5739489290e51941ec844315b52b9ea39929506ba2b9c85d865f28f12b9ea449473252a521c1ae82cf28d251942428ae708920f645714ae7a77e0f6444a8449117a17ac5738ae90e6e51fc570948d158e0db4442875d09ee14e49f2548d87da107c1d5875d0a8a285aa44d48728ca5224a45c3d915d95226a43946508820f6456f529587e64a543c4856f10a5521ea3d9485888e520e2218bc8a903) (ReplayFast.packedGroup 6 0x536e2208bd4a9af218c43288bd112e1d6c387866ca8b3140ca2c54d18996126aa67c69b1695533624293bca6ef2f245ed8be3090e4dda8c9cb6107a6318a5f7c13d28c52e5e5b6919316512e4626d8b9b16ea2e5c5988b910b161cfc5f754cb87761d92a11c3cd28460f22184c3090849530e2c48be929862f92a64c69b0e7e1ddaa63cb7d172e2d5c26f91faa9871cdc3d154c18caa4a3a637c3f318dd48262039208a97f132c24c54bb8b120e12a5cc8c1111a1852a59c3d3176d529611d8361084525460938950a93f09643c8880b05a5525e1d59412a9070f5c5a654798b1243023b3c3b50ecd51b60d492410f2947ee8fd875ca8d72f245ed8be323fe2f72a31c1e703d603a404d545fa862099c85fc3ed0eaa42fa8d5c4f9235550e626f93f38d361bb29f4c4872769233627c88cc995f110465753e38b5e0e125aec543150d19ce3398b5ca7af31ac1e88be6a78b524455fcabf176d4ece1eb8b60a6bb151c66f535199be152c53d4c3d8a7630f29a2c36d0e760e1a991c54718c5303e39c8c0ea6334bac5fe853b17cd4bae2a3854117b94a462a08c2a950f2a1c29d8a78a4ef0dd41e3526d810200a45aa4c498e6e1cec39c8c48a3ff121c26d91fea473126c90cc4cb099a5262908c487176b2ed4588520b8be21a6433651ff8b8a4c642b251938d361cfc8ff514d89b61bb286acb1f07a62f0a851c20903cd40fe1e483cb01060dd2811c08101060f2a72dc1b716a90dd61ba8377006533fe040807f03d531be1e583c901061ca4637485390a63152643c3f30841320e0f381eb01d20942639c32d05d531be1f992090796317619c878698ab0fcc3c44c538d363f82625d03f1d651f3e2f886a728721f3a60ac71107ba19b42b182cf2981304e11d842297df1a848ff4bd3834e46aa5a5c27d251d2c8635086490dd9203e2708655207e4a3a2f9c3d1169516461678b2087c71a6c39f928f146222ec46088b907c20f8c449879f2342503c33586ef0dda16442f980e5101d2cfe1eb83d1167d2f161f694310eaa527a5e0c65d1cb52efea1883ed29492e1e32a86531a312df639b873b18952316462919c96ef0f449914b738d2e1c1a5b8c3d118f12d76a678bc496ab0f341e4833705d52d3e26d85c496870f5c5a14b41854e1c2a590c3dd07952c2e39683c6959f4a443ae4ab7a1462b0a557c3d9155d2a361eb8aa0910b03847ef412b8b16218c4699405013f49b49144025813e00945469492804b2214012812b09361334260865f297d22d61eb8b6c8257009424d80cd110a22d4065849d086a10dc55a840723e200c409582eb078e1ca442e4ab58e660dbc3a487309563194ca6e4885956e221404f802523e2121424d849d0982133421b8ab1156a2c741eb8b6a956b121426084cd156213042668485159e2c741eb8b6316da2c2c5b24ab1963a2f6c5f49479156a22645ee858b15622b3c5f04b1d8d264f5a55bc025013e2adc58e849b07ae04ac59d4b1d87a22ada58dc407078d2c2e39b864521aa4fa256cc36f079d2b5e1bb83c6959f1d445d04ab7813e2adc5ef4abf87a62c4a55bc09f29052ac69f4923918a52aa65e08b1c910b00941f988850f152a36012812b09352216266849a90bb10d456b467187b22aa204fc09f004a126c3a6938682571a4c62e409f804a47c424e84350ce24f8c0958025093613043b786710bc21a4c04f885d110a2a342248ace951b33fc68d873707a250fc63d82451519221642e83d916152176a2f8abe813f027c012812b0ede1a4c338849b09821784066849d00620bac21a802f019647c442e8885113250c412281c302b6408a442c3d72965217604f802502561dbc3498671093613042f08ab107ae2e345b8873707a250fc42e8b40813f1214012812b0d26126c24e80cd00620bac260876f0ce2027c2f08ab10ed610d458d8ad90196221444c94b8910b2c6c2f5801f005e4534a628885038a08e427c946b156e04f4203873703d60f1c0d3836b24164ef258dcb19180e2fb439b83d3177a22641228ed10f422902558c49b0982530c1eb83d107b22d2c44c8ab08ce304ac3498671115b29744568443159f0f5c5ab48ad87ae2e22338c0250256127421b849b099a47c4338935d0d26033401882eb098212144568acf1636110c1eb8b54963711045904ad587ae2e1a442d4c5110a2a965df83d3163522b63498aa529ae1ab61eb8b488ce300940958693090a19c45b98b7d16ba525a338c485004a04ac349809f0936133424e80cd0ede19c456a80cb0ed62ddc35688ad169e537c1eb8bc788922d425a7c3d708922d3a356c03105d610dc21a91f10d5a51ac20383c70e522e8632d863496ef538ca734ad595aa5334a6494df29952b56a6d8c068ce31214a61849b019a127401882eb15aa512ca1894d129b22e84338853d07ae2cdc39d93f295ab0f641ed8b228257009456a812a95af4d442a9852c94bb300c1bcc44317a504ae90c812b16ee00944c38b0b06f22df452e8c129557049c2874a5d930e1cdc55f943f14ba22645554a5d930e2afc56b8ec50472297255fcabf163a22645e04b0b982a2c2c44c8c8696bb2d745ccc3d716fd2df65ba83d717dd2dce60a83d717352d769da83d7173104ae095802515ab2b5424d4b55969e22145aa4b4988862d72442c4f90be21a9c39e93e916e62254468888518aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21d443b8873112622f48d093bf28ae16462c8922882ef027c0bb895506de0bd45d78be329aa17cc2c58b790a7a52425bcc3d1164a2de25f1c3d7175f2ebc2238b12975f0f4ca214a9995322db25d6c23716ad2e665d28ba3090e537a5cbc64f1831256e3358edd0ac917e63a88731025717dc2fc409f975a027c5cc8bef172e04ac2f5895505ea2eb404f94d90e6e4ecca7284f907ae256c5e28237165a2d5c1b68b81115e4a725cbcbef025617ac4aa8bad013e4ecc1eb8b9709f22f149fe8b2c975b027c5f54b7783760f224adcb610a8a28ba45ac737037616141e483cd07ba0b3c60a412b967e027e4aa809f025614f4a4a8955025614f42a5809f241a22d42c583d7292228b411b8b330c9e4ad4629412b813e48344aa812b116a2ddc1eb858b0e6e1dcc3ae8bc529fe531a095c09f241a255445a858b211a256c1eb812a96672d5c5b4412b8e6e1d742c588bd29fe04ac2438b58948b28b45b4880b1651256e1e8873707ae1d7445e895b025525765ab8b32901753fc8d942d38bd619ac9df82cf064a0f1c1ee934504ba0b4c40587ff0f22405c13d86452855256e2438b38813f25542a3809e85e32d5c5f2421b8d360bc204fd4b3241a25545d788b50b16086c522823718222f8c75984f9013d086e2c5873712b625745d688b9118622f404f91a110f604ac27e92290eee171c2e284ad0656088410d87c710962fe25d6d1b3178a2eb204fc8bb117221848d0809f0ac530463278b5718212ebea59920d12aa0bd445a8bc50b164234a748baf29fe194c92554e98b1653a48ce94ff9172230c8d0887b2452171c1ee8219256553a62c5908d29c3111c5f254b392aa538429e8b1312aa538429e94b2a9c348344aa88b50e6e162ca2183d316264f1e24483dd0792069c9e344898e6e1222a21c447176d48369068bef07ae4dda977c31d256f0394919520d97de2f6a5dfc3a9177d464e1d494b0a11f2d5c5f84c158eba22ec45c889323424efc91484850b1215f25fcc4a109192de659d8b29256e45b245ac44711692a665bc84f916464ff459b48b585ea22d45f44955953225525f7c1bb16aa06ec0188585070a14045bfc5ad093215fa5abc3b527fd2a6622394e0831b06ec1e68b550b0a53a411b81e9217a4bba0bbc58503760bd4397872906de0ddc9fd857f113a16b42d89209017a2d5c24c9469003e518c04d81e9031a05da4e0c50328850bd617a8b7b13820bd454c8c6f034e06ec5bf8c1517f22cbc39d947917dd30565e28a9897fb1b148474bf98e9a31542c48bef0e760f5c5d44bef8a7a4f1c5f64b7f85ea2d165b183d717bd2a6617a8c1505ea0f4c54c4b3d87a22ea254cc3d71779270617a8955915a2e341eb8c0685eb1d349f182f5167a270454c8c6f07e6315485b8081034e06cc2c485b7178a25545bf8b1716de2cb42f584f90e762d124aac95517f12d161b6920c92ab1a5c1788bef211e0f5c4aa4a9985ea2cfa4e0cb3d05ea1d3466c89c1138a2d842f58b4518de0fcc62a90b7036616dc8478cdb0c9e2f745e28279153230aa5a2c2f523252cf617a88ad17f90bd622382f4964b2d1459e8b250bd653f627c93fc85e3193c17854fb8b121e2aa7cc6bf1d9e1c1c9b48704a9e720cc3d853c7a78e10caa78c5b70f090bd63a694e1278a31bc1f98c55010206cc3c385890b6e2f1417a8b29124e1cec84787a316d10bd634b83d729e2193c5f182f185e22294441889314ce0bd4a7654f1929a423c5f2548f87a6523a8d6d1ad0ebd53864568b6b07ae2f9a5fecb8307ae2ff2a6dc3d717b94ff639d93fc957f0f4455f54bd8eb246b68d68a66a9531a543b846598e8a1962847c6c706ce391660980ce915b423c4568b7b96f60f5c5fa48a39c8a228a94acb7f17f30f5c5fc508f915a396e72d908f16a1396e1eb8bea97df0f5c5fd4beb979a2eee2248bdc972f53945f54b91805a396a59fcb3f17752d5e12894e6915b22b4a3d8ae787ae52a45b148ad97de4a543a388ad29c22b9ca7b83d70e8e52f45e08e9b0c824ddc5cb8b9116ad2e5e2c583d7088e2da42708b96a6ef111c5af4ae7a52a1d1ca7b88ad252a2fbca7094f1297a4ddc52e94db29e62b9aa7bc65f1d3553cea7994f5888e2e92a79c7470d36532446a879f28d60bc2a78c58b17b7111c5ed54e1915a1ab6356859297df4a5413787470e6606ec2c283850a0216b42bf883106ee126400f8bee97db53845f654ef971e0f5c604533d80aa4cf25e0c3b71781529e4408a6697270f5c5c94b9f87ae2e7aa19d4330cd94a362238c96982b529c58c42fb8b1617ac34d877d182a1dda178c5eb0dde0bc417d928d29d943561dd876897870f4486a4b47968e2f0a95cd2b929db17ac336417782ee14ca418c83116a9534e1eb8b8aa8d7190474d51ff87a231f25a3c3d7168d21fe0b985c90fc221fa646d21709a6490a456c743252a31bc62a81a70376162413788ad28d651eca548a73191a33342a491fea95311041eb8b52a90711045e7546b888e51ac2219482a94f0f44a545295a52a4f12a38d47107a2529aa38d4a917792aa65bb8aa89f930eec7e44bb997720f4c1e88b149773534c5dc5295a52a1104a765295a52a51c2a47d48f176d53b61e88bb4a9d714c429984cf0b7553a600e802d17dd539e0f381e929c7014409e51a5a34a1d72a6ec0cb09d951ae51e854928d5) (ReplayFast.packedGroup 6 0x2c3e085810d0e612c3605f80cb04a12afe2c285789563024c0f44aa98a1215ea54cc75b251e303a522c4db17a928a695a8fe093974a043f7495d87de4daa4aac1b307952536348892f8b0e1dc2496c09306b60c42493c3b71ca5247e4ae9424915b153451e47018a82153451646658a862a7a2c8c7510c6d156e322864f1815143e0dd857e89fb1ba43cd4353817a02ec2034309a1c243e433390f085f7139c27482f885e3194460b421b8bd619aa0c6c2cb265e0b1a0bbc6471a49008e01184472925008e04f81770cca008c0c6844704350b4e1eb8bda84370ddc2c387230ee21ca411f88ad0dc60bc4599836329ce0f04211418d813e161c01187232951008e2f5809f02ee08fc332818d0436008c17d83091532111c39b85eb16be24944948b1316524ff427e84ff0eba0d8c45d88b90846220c44991a1103e0f74169855b0ef50c2604f8b910046111c17842fb813e08fc17d42f186121cdc3718a57047e161c1eb894d05e2539c1b181b308461d741ee83ef117246843bd85890b222262184c3d717d10bee1f692b28047027c52b823f07e6143c1e384230e3a0d4c184802305d5086e0bb818d0cca1c045e284470bd6086c5af8b69124a2c4c59482fb153122d611f889187da3b5a10dc3d704362f92380c09f0f7605da287c09f14ae08fc2c3850f07e60f1c21183530e020bac44c8023242521de1ee90e882ef4f140bb836f0cca21dc49383d108922ed243bc09f0b0e1c8c3b8872f10ee22420bbc177155116961e88b1082ef111c0bb86650b4a0f4c2218b4c8b4b31b459d8c51116a31842438ab086f30cc4203417792aa19942d28aa9125a143c0bb926d013e17ac4e5892f09f211241e98bb527fa247c1bc492f813e0f4c4978378939724b40bb8927924e2c94587492788920f5c5da45a592aa143c936809f291e249c1bcc5a50e9a0de24aed43729d9086e10d8be892ab25544ae8447157d257633284470c9e2edc6338b3b04f246b24aacbc3168d24e634d827d1d6524b604f88cd88024df2456c3f308461bdc3c3489d8b4a3b3a448c36f06ee1cbc04f858703764fec2bf85a10b3a02149048499017a007c74c91e928c521de2cf93fa90170f445f44665888e19923ddc3f326f91a561eb8bd68ccb19942218c948cd3166c1c24665813e161c9a1854f0e8e1a5432f87628be71eec272459189ce4f02287c40503660f221bcc58727e21e121b5c40318ba0f1a0bbc09f0b0e167c89a88912581027e04f8b7b013e05dc5c483d718050bd6a698c0482ef143c1b58955013e0bd4a77837902ee2fb45a2858b09f216421bcc955013e05dc04f895505ea143ca7783850b121cdc3ae872f0b0a06ec2bf88b91186468443d83790ef5164639b875d276a22ec45c8893115e468433486652865143e5f782f512aa027ca77817717da162c39b93c716890f8e1eb8b2e82ef14f45a2409f82ee027c94a430987e631bc3c381b317f90bee2f593fd0c9e42342ad83e2813f027c0bb83d7178e2d8204fc09f12aa0bd40bb8b1717ba2ffc2a28a3f04362fec5d68b3e813f25540bb809f06de0bec18485eb07ae2d8459694fd16dd0c2617d895505ea05dc04f836f0e5e06ec2c293fb0afe162424283d7165a2e1439d85f285f72fac0bbc17712aa0bec29e949285f7027c1b7895502ee0bd45be81c505f616441eb8b75173624e449b8b67166213e42c593fd0eba17b42f788bb1172216443091a10a1e2334914844b023e0c222c8c09f02ee255417a82fb0e5e4fec2c481bb0b0a15fc1b78b7d07ae2e6c3ae88b91186468443d922906f3171c1ee8219079642f40f4430983f651b217dc37902ef1644184817712aa027c1b782f505f6152c29e83d716da28b45af8b29046e162c599864f256a532217dc2f50b220c240bb89550bd6027c1b783d715321cdc17d8b2b10ee162c11b895c85f717ac20493fd10160bec11b8b3309f24dda43bcb2b165250fc514480b8bd610249fe82fb26ee162c27c8a4485f71cdc3ae88bb11264f3c45c91a111821e7c430864f0d36423417d91fd16961bb42c6858f125a0f8495b459182ee255417a85910a9614f45898be9147a086c11b82f08b230bd4184817712aa027c1b7836b0b22202c58a8b231626537c2438b10901708dc2f5880b0e6e086c84782f109f222bc4e5480b8bd62fcc5d98be909f21cec45788bb16ae2e5c925459185ea0c240bb89550bd6027c1b7836b10ee164458a8b0d144e162c8d9908d1015164604f836f06120bd41bb87290e5e22b42c881b31139202e39b88bb29fe22bc5f284f917e116464aa8309013e0dac1b785eb05ea21dc10d817717b62e642c58591090e28ec4058bd48b23162ca6f8591236628f243bcbb30e7621da44ec15b0aae53aa43bcbf317d2515c27c8ff08613161404f83850b5a16c42c4889d27c605dc4aa83090a8e21da4a0c367084921de0dd85850e5e15fc242836f06ee21dc11b83d71282257659b908d12b925060dd85850e5e15fc242873b0eba16445a44877a9ce086411d83d70b8e21d4439889323424efc16783cb07ba0fbc9148941019d17ce2c8875c86134f8c1c2817712aa0c242a5853d147a08dc5ab94c28613027c1bb836f12aa06ec2c293e3070a1624397857f090a1c8c0bb85f3046e079c09a81e9076a0c243b84591917622e444991a10b224efa2f9d4e7285a)) (q (ReplayFast.packedGroup 6 0x2a765488651153953f61d4839ea9d71c74390820b040e14c2a74ccd70a9629d2a72c73317ce29e40908af4950714f42a28a82a9bf2bd40938ac2a9bb14f42a28a84a9b31c7439081550a62082c0cf479d87be1e72a6ac7231165532638e872100c2019429954c78d861c1aa61c2430bc946c622b853492b71d4c1d3456792b6121c8d887150acd256e243895aa94f529ca1254bf8d2217d434352c9840a4b22429c20b040a214a909c3b727953a3634c92131d192c3e5878032a9670fdc9e554a987e6107aa4aca8114c61124538549385c20f32a48c6971e79523e06e92aea8db03bc125471389a61c4aa33c74d0b721e225f1c21117c5518e2808434a8af17041145443879a0ddc09e5437881e0c7493452b1a5624abaa19c1570a6550b62c58fe0a7e3160c2c381c298db012c63653ef80a64c4a336c69b0cd94f7e34882e507960f1c396811520e61a2a9e3c4d31dc12fe62fa8bf8800f0bf406b8013000e4b163fe87ff0fee205496253c18d6e4eb29d9c08306723b5a7a3c1cf038e3d1a9d5c327051d4ea636b86db09a61e229b5c3a9052e0b1a832ce830f113f462ee80f70bbd36667e88d99039e353a7e8c1cd038e35427e3cf231fa207247e35057a0ca1bc249fc9fd127e09e44b14fe39fc61fba81bc03724693b8619f86dc9d6f08a440bc7f5102d39e673c817102ca415a73cceb71cf139ce7398171206d3ade0b38ee09ce73adc0b38e729dab3b4c76684691da9403e235846d201d4ac69588342a6bb02ec06584eea69f01ec03c8f48a66b1f943f8532384b20bbc404529b83e64a6c0a3531182be3c7a978c0e3269d4bbe026813ca5b3006c03952c1801a4ade00991eca56b12fc25985c48717016402d838aa56748bc162529d8d260c3a94ac3b529612d6e351858d0eed06960ab81a496a70f645884b3996722d6c3298b52a52308fc1de4acf8b122b3a59cd291076e16962d28b38a52319047db526d852a033a92fc5f708aa18ea21bc72b0af615fc21b94bea49716149a14a2f8e9a1e142d78a2d8996125a435c86b145e14f45164b8396d62e0c29f8a3290d7152c2a28b608b2b16540d587e510d522063508880a4531a6c10d921389421bb2906c5f50c6d482610184b1275142ee85d86bb0d09480e258820325dd0fd611883f508392b7656e8afa9d130d5483e4add88862b72440d1831102220c1ee88a51d112ae6324928e954f2a9c1eb8ab8a3eb0f2c21182051dad220695488812305415607284b12465221e2f58887112e415430151e98d362ebc2118341169546ce1ae84228f3b1cfc3ce921ea35b4ec48d2c4c30a59464617382dd013d4636102808101ee497a8c5c42b00921e5240dc8551035451e1009062a25b03cc02f821725b1449e08081f10355448e0879072a1f313048548099003e014c83e8498a1eb08040a750f181e643ae2e78b3aa1d31a0492b50e18d721c1a81bc165206d427e2fa8fd2a11b06eca33505fa11a0e9a7dfd05f1f7e3bb2847c4850d0942361ee8488959f086429e8acea0cb062c3ad4ea782c2057c7534105820a1d6282ad4ed04e60b3c187502b8d260d74383501f81320c527f8cfd305ca2c2a7e9c69127bd200e12b880321313f3e18f92029f73057c83247638e8e1d8a5fcc68f17f1143e2c2850e811b035c0464f8d81aa46425ffc58317fd2aa62c28aa89eeb034c82a4a9780fa2a5a40cc05910313d860fa93aa9dbb048c84f400590021eb4034800505150d6e03c8fce86970d6c1a580ce8ec7153c3b146d58e961b543c34ed781ee4a1a763c78706720dac1e5811503853a9636293ee9d333a0c3c387890842107c389c3330e253a0e1fd83f9019d39ee12384229cdf162c90f4e6981264c42730c0c901961b72692d14721ea3e34935911496f740645bd8f0a98ef05441d14c6f8e5253aa605c375006604cc0db8505181531b6073809a98d708fc9ff4c6792c631861e889948f531f943d44c5d8c5e1cc261ec23f274d30ce0c981910595306626084ec982b4c645c2c3d116492cae5c28b2a982307b40f481090825303e10481e49817054c08c4b2d86de2cb2601c54b19150e5e1cb873097ff166c0a04bfd9f623a8473d8e6097f31adc3434bf38ea24cd25f8d1231cde43825f7d12d228e0bcc7c64be3842e0f225ebcbd7224e3e0c17b90ea97af2f5c17782fd1ee92f5e7b082f321c92f1e8c5918d0eea45e2554c1b915512f162808ec697874bc42be4bb7865a0ccc3434bb5817653725d9cb5d168d2ebe1ee8a309737010c8fa4b99841a043c0ad485f90be50125c8cb911fa639a40b28fb8905b1acc417882c972f0d7418a4b9197123a0c0b5902a9713057c0b08ea4886b10d424b4b858a8e4a425bfc33f0dc106c60d881e7040e04625bec5390a692dee22f8efa957f4e247a9870a818f161428481b916fe161455f857b093206e40634b79836a15ea5a3c70d168e1c1a5bad14721ea0bbc8964b6f88ca11fc7724b458eaa4cd21b8c37116892d9e1c787308a772e0c29d8b6a96bf147428a873096bb02f405f86e09693465c8bd877523292d1e26384ec968b0dcc0194b3b898a13b259bc73723491e9639b87a49667016c80f4b3189b61722543cb5d150e152466e4b15962a2cbe2a0935c965b1d549154b2b987a30ca592cb2518d614ec63b4b258a824c8a58accf90a76343a589c5872685) (q (ReplayFast.packedGroup 6 0x4ffc4d1842506aa0fcc04f89d3a6ce1a2246fc1a90ed2258c46f899587b2246246fc1a90ed2319c0e281a900fe020c2049023146e105c20c88df225645047c3831905e640da46fc46d03511da632088b70ed228dc32088df018202dc3b1825092031904236904a8ed3190446f80c1016e09243b448df81060204a308e9a8ed30064013813700fe020446f846d0ed1237e00c8027026e190446f88fd132a0f4448049958182009c7e183b702b63ec2479cfe71f0d1da67a68fc6835302dc00c81a9132a01cc3b489fd010602043238a030ca2283481189d30e961afc4798ba093a7030c06080270106020420383cd0e5e1ca45ab9263032e14ca4d7c0b7003201ca300c6011e2d1da63a386410ed21d924d3c9a70ca226ba3b4c769016e00640cd80728ed3190405b80190ed20eec039499593a6279c0418081132a2b6420480c30182020c040936c932b02049c7899493cf020c040840115b1274e3208fb293670dbc4594973818a030c0428083183906a622f81a88393072411343b193a611044d9410382060ec249fc753052e18ec396839e91c3173c8df43b1917e4b3c78641a98c8206a41d88ee50ea201fc04188b30e5a18ec14f82a51d620c3449f43b18c821d143b2874501063b3403f864117820eec4b982a5053e0ec476d830d1d620bbc47049738102020c31d88f38e5a0f321d8c0c1004e0ec41dd815b1cfa02dc320876312e6094475141a991e606a24b9c0270032057c09e8e6291e701fc72580851dee129432389a68353280c4f980811d26020c76680c3018202dc01380290c821944500949b053625cc76090170ffa1f9477283bb11e6056c73e8383020607e4779808f0ec63a8c4f3821f035149de3499342a07f40fc1709276a07f00cc0e0903ea54316bc99652918bba1dbc382522b8eda15442f24ac39a922b0c717520181de4cba8e8c733052e1982722c63f0cc12b0e2338e1c8ab7156c60086491809152606f80dd1bed0a3612b828c834706ec9c7412586963912003c50d000d047607684c109dd001e0d18733000e28f42a68be6800f001c0d18733023a151c53c411d8a92001e00381a30e6633742a68a70800f068c8e88ac3034611d408d872302c605b40b7811d024a001c9178d3b1a6234b490081d507260f22003c76d0e6630f40f5800706fe48aa003c76d03da07ac94892a11a9234b469482ad05720afc84180771a6a34cc69c8d3d00b60c9c401800721314a8615e82b705860aac6ca91d39bfa372c6b291d31bbd4a467058d8b1a76356c16082bb055e37bc6df91d31ba148ae1de8b991b1548063998d3b252234c28e8ca73235b110c52f501d847e177a76ec2e528612b0e0d18733235a2b0c76e812920393b7656187331dba2852561c7330a8a049c0918ac2a35b068ca7291ad07b222b28d6d4e50a9a28625b1c3d70e01068e5b18071034611d48d682c308ba11bc70e84a31c5d46b623a8e0b0e66068c5b180710cc211742378e031c0a115c27751a586520c6c6ff4e3f84ae366618d828a99ff004c145490d8a72243480c4b6388ee33fc69d850d1a66068c39984751a921984302876b055a0afc69a8d390636095c14587fd0f6624342378d431b3234a418a82fd011a110c5b14d998986540267fc4751a922e1615c8d3a89e316f427847978bd21e5a3cec1ff20c5068e3ce81a3048a2d5a119c76d04660d462d385de834714e4a6481a30f3a2e1408d87230ed622cc1e483c706a2169c2d180cf25960ce438387090ba633fc59243518e4622cc3b6871d0e4214c42ef85dd02aa054c11c91ad03860b9c17cc0250af1068e3ce8b850a72068c1d783510e3a1c8c39094c9294648ac2d1833b05f1068e29c879d06a25354a6481a286a31db411982170bbd068e3ce8b850a72046c3b583511b32473c71f87050e120afc16081a29c7f1dac2e99369164a1c1a6ccc3510a72241e38e87210a610d463ce8b850a721db41a885df0472241a1a8cb850ed6473c67f87070e0a0d4496d4cff8a4e243622e84771c060b0c69f49078e3e1c74391876b0e42241c203942307860d4419f86870e12174c2988025273a4e8a483cea524e91e7623a8b850a72046c38e87212992241ca6a879d0a6214cc2678b2529d6033c4869502964b067c16181a08f3b1ccc29c871d0ed61c840a18157164a1e7429684c309a21c241b18c148f3b1c74595876b0b12134c26294a10f392cae2db9386964b1ccc60a8b850a7253540aa94c9121a033a3cec7330f3a2caa486c3b507de52c23cec733164a4c641b6879d1629241e3998b850a72046c3b68e3f16ae36d459291a5010201fc67f8d99121a110448351a5a402532438e876b0e424694a6c81551bfa1c1c298840f239e384a8d2d4c923a2469406752018ed60d446fe8707081e530a71fc15d02361daca758e3f23a246b41a895050e0e05f419c833d067e36546f68ddf2402384a8d6d4eb29921c7439091ad019d38fe3b6876b19fe4a8471f824eaa0b05743b583510e0e0ce419e833f1bda377c1658e13240205fc6ca54c3867e384a5c2c539170a1db427494c2970b1ccc98c8b8504822d5aa81c73318294696a64871d0e42540c8d252a1816e031427651d18ed61c1495094c90e3a1c848e880cf09a214b2a6cc15529b253ac15e81a0aa07032c3b584c523a1540607684eea9ff15042a6865314e5) (ReplayFast.packedGroup 6 0x11e479681cb1e42085c795951f041e082478a80db051e3c8c1148f1300f2548478c805b03de1eb49578f170c7a02d2114c4bf096e3cbc1148f248c7b548478c831b2a450a3e0e58f21041e3c4c03c82091e2a036c10b8f2b04263c447a1951f08f23cb4a908f1903de12ec82d8b3323be3c743d692af2a51072e23c8f2d0396541a114c4312115072e0e5863d1e22081c78a80db041a3c4c03c82151e5611e479681ef019602ec2078229045616f427995211e320c9c02d81ef0dc61be44648f2f143e2042114c1cb0c7a3c441038f1501b608347898079042a3caca908f19064e016c0f787ef0fea1ef400284bb0c0a4d7c79141cb8c7a3c441038f1501b608347898079042a3caca908f19064e11e4796805b03de032c05d828f0d6a3cbc78f86f909e616f428d8f23097602d43fa82bf1e3a103c0e582288c7b11e479680cb017618f414786b502ca3cbc97e8f148c7b548478c8383064e11e4796863d19fe3c5406d903b0ff65492a94c2b51e2d18f63ed923b2a423c641c184791e5a07bc31e909901ba549678b9523856a3c72a8fc20904263c540b28f10a6bf12dc92acfbb1e493f9e07080dd1e9b3c54a848e3c9d6b0c7c9af4cff840e081478892551e25231e7a68f20905f3f9c796428f851e1ad6794842f02e2081c78a428f8d6a0a3c796882f1e2a081c10282091e223c4c79095211e3e3c6415f951f118d20be35a828f1e5a3c7c41782ad1e3120be35a81651e22146c79180db03de015c1098f2106560834789807924de1ffc41d882f19fe1142417c6112a451ad625f95271e560854217428f83de032c05d95211e320ca430495251e2210bc0b28f15040a082c1048f131e563c8403c877507060a3c8ee880501be20bc79386b50bb63ad2a92c2071e2a05c4a928f28aa4f12f425f8f230a2e3caaa92c46d2a47146c7915521aa1a38f478f82ad08f23cb2a8fc0dd1e395476a8b8f1caa3738f4790840f063a036c7498f1725620bbc78d91a908da3c8aa8cd2af1e2d545e1528f1ea6bf1b9c1a34ef7aa2e4aaa148c0650272033c7b6831706760cc478d8f191e3a0974148828b100a20bc9af86671dee3c92a8bc03b28c1545618e832b1e3a3cbc07c84c7258d544e07a92e4aa2312b4215848caa1f0abc2328f2caa1b0aac78f550998ce3cb4a84950b88ea3ca2a84cc671e5a03bc22f84711e463c9c261904eaa0f3c74a82c2bf1e3d4d6e9ad814ca64b0cfc84584d10056033a148c1390c16182479193251e5d003e0ff805907063f0493787930ffe003c1484fc18012002c7e0550380f609747b754e59e5e033405e84b3097a12fc25c8f271e463cac792845528d217d45fc838d0b3613caa6cc47d1c79532ea61822aa993119c79354c382ba05940ad8f108a170c6428554a388da3cb2a50c6e90689518678f829f1e2d4e1e28b8f28a59f3b3478b483f907a20fc8ef923b02924b36007828aa587017c07880cea57b07d418e87bca4430c6c1908f1d259a3c6a906c1f31e6547c628c8f28a37f1194825cc671e5940de0c28f28a0670bbc78d501b88b609327f3c2c11e393f1e18e8f209f633c747d3c2bd1e3d3d461ca8f1e9e9b0e4478f4f3980f6406a799c5191e213be6177889a96ab15d48f8486f8dce18241df86b180f601e478d83c31e250efe18d805b23da1f14918825504ba21bc1768f1b0d620f0c33183bf16a93bde26480650dce182418d8f6d1e36405c402882f0d62198ca344ecd856e3c7a760cf111d6f149c7954eb19e2210bc9614e93853e3c7a73ec2ad1e3d399e1098e6502b6146400d8f2908c611ac79391b51c79399678f8183030e38f4731c46b1e51392e7258f15261605fc088810f1e2607f40fd8f2b1e4247cc28c808f1e463ca4231824c9c9707c40fb8f131e562e640c181870a4e38f4794846b1e45391e7ab8f2298cf0b0c78f4c618c2210a425e8450983b149c8a88f2b09e612fc3ba82032579187620781f51d6d185e30e86169787024c0f64ba188b611847824a87950e29c62a0854d0a8e29c250dca19143614f45114b838a3e14941344b7982d205bc0b88fa696af2d5c17b82ef1e712d5e79982f3206521ae4358b8295b3269c53d4ac58a462af62958730949705643aa8530944b16145bc4a1f897e1ef21d8c3b10625283670c80071aed280e2ed855694031adc90649fd879a083c1e349fb943e2bbc0938abc934f28945258ac493171cb433f83cc8ac313e49108560835316ec0d480ce92e711c48bf491d88e23be209cc1390ca6256448e83d1131524764ac8973131e0f5c49948fd852e0b2a47cc8fd07b223e247ec91d11f9265626f85c8923b0f6c48e48f987ae23e24b9c9730272194c4fd49738caa04e24b1c98f010622cc811809f07e61cb45fc89728763006401483b091bf0394991474580fe020c94c43b186b20a1209cc139076106a606280c1010a02045e14139835200640158029004e3d5446f80b7027200640608bc10c821d14a65825100fe02040f28027027904e63a28641299626cc00c8027027202dc0398bc1018a06a446f80c30182021432088e32046101c72385171d9e13cc4d384791cca128473348df8c821d8c46f49198d223a2a46fcc6714ae24641ec89628ed302140418f50835306a43b4896318c2237c0d4876912c626544f9c3b520460314061808500fe020c0408a57046e)))) (q (q (ReplayFast.packedGroup 6 0x2bc78c805b021e3c4c03c80ab004e00840e58151019e034405a924108d23c8c10e8f250226044407e802f1a9a3ce478d81af0ab2127c3418abc88d30e6c79780270042072c0a880cf01a202bc78c810f1e2601e40558611097a406c78a81f1277618a2009c01308a108761cd8f2f0972009c01081cb02a2033c06880af1e32016c0878f1300f2044405580fd08d23c8c8f9821d1e5511a61cd8f2f015e3c6430885808737043c08981111a9a16641cd898b0e610e6e23481510fda1b7c37181cb021e044430d8f210b321e0479280270042033c0688f13015603f41cd840708120d9c78e834710261f9478685291e551fb66a6810f0222044c2cc87811e4a18149cb85811e451e0634083cc8b3311a40a8861b1e42044c088802f1a9a2dfc30293971e46160424c8f248b03009c01081cb02a2033c068861b1e4202bc78c810f1e2602ac07e84b50b023cac2cc81f10d6b406c78a459980f247741bf8e668b03016c03c821c88d3009c01081cb02a2033c068861b1e4202bc78c805b021e3c4c03c8113022202ac0178d4d0ee61e043c187311e5607f42348f25096e157405a886d0b3108760fe80b524823c320a8c1510c363c84057810f0226072c31e878d1e4e130c26284c11e46160410e8e3d01ba036c78e8f1508321ad4731421d9e2618f479384c11e4a1314795855d09863cbca848f1503ca038478e821d058218e210ed5091e2a038478e8f190c7a3c9c2618f230c222be410e82b314fa003478b41518c363c840a88f1f0726392a0a8c01b02a213242608f231e4e02fc23384631c7a40dc0394151821e3c4c03c80ab095602bc78c805b016a490405f861b1e4203f400d8f251e1a3cac26784c51e463c9c2338e3d1cce054403947a98a4e3c8a3c6c021004e072c068863d019e131c7934629a56e114230dc10f07ba04441e4448f8222043c25f84bd1e5647cc79140af9ea2044c088802d1a9a0a6c0578f2308cb18ac3198730815f044c088802d053654340578e3c86533cb41518f16815f35343a887310c36528a055c027062e00840e580af06523cbc01680ab0c520a6c36580cf0c423cb42478f2308ca3c9c079867f88da38f2314c0ab2a2e3c7418e88c686530ca4055448f8156123c4638373015e353419583231e5e3c6c33f8b448c2f008401380f325b9123e0558317004e00b40e5829b0c1a18947978f2d063e3c7445582a71e4e11fc71e40af815602bc7978329863e5472057c0af098e134479383019e46119c50f40af804e0c5c01081cb019e02ac017801b005a35341ba8505015e0a6c36d86e106ca10047e38f1c815f18a462e40ab814a0c5c07e802f00360084013802d03963c64194832706360c847978f211e3a3c6c055878d019e4b0c78a8e3d06ea0f0c78980af05d60c041af8f1728821b6c795848f02261424788849f02ca3c9495787a91e19123e6a693970c2e528c79140af9e320c8478d83271e420f0c01780270042006c1ba83291e5e00b46a6867f015e3cac28293390a520462057cf1906423c6c1948f2f0d023c941938f2107863c4c18d8f1d004e02ac010878d1e2a20bc79380b3015e03f42e0855d1e1a21c43f640ab9e320ca479784cd1e4a1344791842d09a63cac010882f1e4e0c8478d831b1e3a0c9c79080b3015a02ac07e802f0036009c1ba83c31e26157478687e70fda212c247866306023c5c12b87910076287e8df8e3c905f0ca479781cb098e4882414c7850c031c9434244698cfa12621f4c7731e2a07cc1bf80d1016e3c740e5806702ca03ec78f83911e42545420783e910521eac14f9518872f0dcc089839680230b0c2388f2c801b3c6412b8f231eae200440287ff2476477c42084bd0652184402d95091e2a1144006801108d23cac3008f270c7a118c3e2920d1e5111a60ae95091e2a07dc82d926f1e2203840c28f1d1e520b0423447fb86664a1a35ac1810f81195e78d807b05de48c2300c60121e23ca2300c4d91e46319c234c4691e59136682585172a15085691d8f00839707bca908f1903963c9c31e8f4d1c7a542478a86571e56085410b82111e223c847898f43064e0e0c03c86011032136450f46018cae3cac10a8f111e9a38f4a848f150c023c8c0b393868caf3d3471e81cb1e4e18f43008f232a423c640f780cb017612c435a815d265e01cc78b801f08b2181423886571fbe20ba35ac1cb1e4e3d3471e95091e2a1704258863d2a423c6402d81ef0d6a3c44109820d1e423c4c1938079016a1fd43fd822a8d6b072c79384b11e9a38f4a848f150c7a180479195211e323e9c1078f21064e0e0c35a86051f763c9403e925a9f4f3d3471e95211e323e9c18d8fb09f4f3c4c0e58f27096218f41ad4f4d839633fe2398f26943f1fec94d488f803e01ca3fdc40f1f611ad6a908f1903963c9c31e865703de0c9c970465783963c9c31e95211e3201e40558f13041a083c788800f1e4118f606f80e31e9918060e5845b1e4d0a3e161931083970a3c78e81cb1f4e38f2147d35d039638f476686e3051e3cb430095211e323c5c12b8341051e0b1c0e58e3d2a123c54070831b1e5a02ec22f84751e463ca40cd8073003e46dc302828b100a1ffc44788150cae23241a387571e4210241ff83bc845312ec1148f22851f072c6338e3c8397072c79082090426083c78a8f111e860a3c8ef88a0851f) (ReplayFast.packedGroup 6 0xf3e1e784191c7a02bc234c4671e451066057950f1e450f3e0a58f2b0042009c0e58f27098a033c0798e3d015e1184791428f8042009c0e580d10c7a033c2628f268297052c78c80af1e463c7c15682ab0cfe3cb20a5c14b1e2a0a3c78e80af1e4610647978611001a3c440558f1f08d2036c1e7446984020efa0a5c4191e5e0a3c78e821d1e26003478880fd036e052c1988f2107060fac97990f482970a3c78e80f5015e3c8c20c8f2f0c2200347888201043a3c4c0558021039611a431e814b1e4e0e0c8c68f211e3e3c9420a88bf0492057441f4469815e3c8c20c8f2f0c220034788820101560efa20cc28f1e3a00347888201043a3c4c05580fd03960ccc3c681c124921e4c234815d07063c54790841901ea06dc12441c1843a3c4c01781c088d30a3c78e83330f1a00347888201015603f4924816526220f3e15e8e3c851f00347888201015e3c8c05580fd1fce0f3c71e95091e2a41047968469051e4922234c07b1e360874789800d1e2203f41e18f2107060f9487a43cf9fce00347888201015e3c8c10e8f13015600bc1df86110c163cbc79683cf038301ec03e8f1b1e4a133434081c1093d0f3e0068f110156080478f80fd24921e4c0ae8165085e0dfc1c18f150ec2414c79043bfa7764b04228421d804e008400681a7005e006c1ba84d8829702bc791800d1e2203f401080270396034431e80cf1e4e13142608f2b23c23c92057cd4d029602bc78c86330c564cda057c3cf1c7a0034788802f1a9a02bc10081f91e563c4c2678115022e476c28b821d1e5902be01780270042006c0068f11015e0e0c79080ab029618141df84690396123c78e837511563c9c31e8f391e360f0c26cc5050231123e0a584d90c4e18b424744d99fce0efc0068f11015e0e0c7908f2f10de3cb40a586230c32123e017801b0042009c0168d4d267111a619883371e3a3c6c7f38f38879f02bc0068f1108d211940e5814b077e003478895091e2a07cc1e786171e4e18f43028d4d1e3e0af415b82c31e3a3c5c7968fdf10de01e47978f130c5a189c90a43cf8c0a0cc414a83371e3a3c6478d8fe72a050efe1df8e3d015e003478883cf08d33c841c18465aa1a3c621e7c3bf1c7a12ac0a58021004e072c1e780cf1eda0cfca7243cf81e6136479384b11e550efe0a5800d005e006c0108027005a35341df842f2a4e3cbc316862726710efe05380b1029618140068f11015603f40a491df000a3c6431886251e5e3cb4a93821c835f00347888021004e072c0d7414b805e052c22c41afa6d203e479092c707063c620a5c0af06fe003478880ab01fa006c01680cd017e12ac26784c909860a6c7958f251e4e3c64100807d0c7a0e0c7908f1f24920574039808f1c7a059478a40af801a3c4405580fd015e12ac26784c909863cac7928f27040201f431e8792815f003478880ab005e006c0e584590c0a06bc79380af1c7a542430b80f31e2a01cc0f9829502ba4d6c78c40af815e3c740d78f27005e141422c800d1e2203f40a585171e5608040a791df077e059478a824d209d0efe7f38605001a3c440558d4d000a3c642328631022a3cbc78984bf06b5052e0578f1d1fce00bc22c86050a0a479400680ab1e5214c4217814b23be001478c839b8c4a0ca62408f2c815f06bc793802f08b2008401381cb015e03e445587fb259653920d7c1af05b73cac28b8f2909b25362144cf2b0a2e097623e8f28835f18f401784590c0a14140068f11015603f46a6820109621e4c03c8fc11e263c6408a84648297003478880fd0a2e10bc0a540af801a3c4407e802f015e0cbc198832d1e323c8478d84590c0a3bfc3ec8f00815f003478880ab01fa00bc01080270396353406788ab2586034407a8f271c7a3c540b281f3103201e47898115022e11fc8ed8f2c80270e0c144400d815e00347978339067e043c08883ce801b02bc0068f1d065a0cbc78d8f1900261ff40d78605202d06be00987fd015e003478e832f1e320cb478d825d1c8e02bc06692fe8027043c78980af001a3c741968f1b065e3c6412e839b019a02ac07e802f24f61f9416d81af0cc6199c2ac849f1e4900360098f23001a3c6405780cd005e0a5422c4013801a3c640098e3d00ae043c78980af06763c8419a8f1b1fce0e6c05e8079015603f40e584bd0f8a48dc3cc81c5065210242078f1526f23c7a194cfe726463ad41944013815e003478c833b066a3c6c79095091e2a103c7f3932305423c5a006cfe7073602bc066810f1e2601e4017800d1e5612fc0098e3d08d23c8c9b08fe7077d11a67f38611077f3f7c96740138736016c0878f1300f202ac937883b0f8a48ec1df8f230c22004c7ab43bf815e03340898111005e35348ed8f2d0a3608762408f28801b003425e87a8801b0a1c02d8fe7073602bc066810f1e2601e40898111015600bc00d8d4d0f8a1e6491d83bf1e42087471e95091e2a232437386e91e5a3c9c15d91b51e2e476c00643bf866e3c6c12e8f570f510e6e0878f1303fa07c47958f152a1238f410ec5271e46054623591f0815f043c78984691e4602bc0fe8eb6815f009c01081cb02a2033c10e8f15049a0e6c79795131e3a1ba425980d10c363c840578f19021e3c4c03c8529077d08761cd8f2f091e0872294c4691e4605440179360843b043c78981f102a211a4791802f26c2)) (q (ReplayFast.packedGroup 6 0x86790814f1e3200140088e3d00423c7407c8cfe80430544004837f00ca3c440ff8005002238f4010824d1e2a05941f2814682a30dfc0088e3d067a001406880111c7a015c793824d01f23c547b08f1c829f01941438fa4815717042cb4065800a02ac07c8064815702ac791851b1e5200440d740ab802238f478e80ab1e32053c0a88f2a829f0c6c00284bb029e07dc35a414f800a03440088e3d077e0fa4a6440ab801a072c0558f5102b502ae00280bd002238f46a681571cca3c8c28d85230a563ca4134839b0535019679384191e46004471e851b04b900160028f27004300442398e3c800b004471e800508f206e2002c4191e46130c00280651e5a3534277934b0dfe008479581f723763c52010c5270ba63fa2002c14f2a423c6418d8fe7000a3c9403e80111c7a015c0108f2f2772204420c8f23039611dc794803d0a3622a4788815d02ca0d1c78a4065800a3c9403e8f2f08323c8c2618021029e548478c831b002238f47f3805703961b9c30482911e42019454b93b923ba0f7c4088eb480cb3c840ff82031d81001620c8f231f761814a9084191e46053c79780651e42008478c831b002238f47f3800f1e22146c794832900ca3c8420c8f230042053c7f395211e320c6c0078f110a4610c426180111c7a35348ed80ab000a21b460e40ab801a072c0ae815b071e3c7a032c4191e46130c0108065002238f40a795211e323f9c0e58f6d1e363eec302950308ee3ca428d85171e220804795402188323c8c0108f270156123c79784b924a9008610e8f2b029e548478c831b1fce004471e84650042085479084191e46019425984ad1e5e3c9404291ce891f072c20c8f2300ca02ac79784b91e4a4984255814f2a423c6418d8fe7002238f42328021042a3c847b694e481570874795814f2a423c6418d8fe7002238f42328021042a3c8420c8f2300ca02ac8e7421d829e548478c831b1fce004471e84650042085479084191e4601940e584b1097e12dc7938f2f1e4a0cfc930402188ca3c4425584191e4601940a780111c7a072ca938f2f043a3cac25884b71e4e3c949308fbb00421b0c97d8f14843b106410e446588323c8c0088e3d0a36149c7948f2b096212fc7938f2f090206e220cc01108c238f21f4c6110c1606e47974347863e176c3e08409068e1b8c27543cf802238f419ece7d051711fc796414f9e3a0a2c0a74335a9863c52145c01108f238f2114c31f24dd00467d88ecd18ce3cb419a8f2f0272017c0088f2701e6072c11484c3019e3c5c2328c671e5a1b9c18b8fe72a123c543048257051647ac3ff82ef102a3c6c46483371e410cd66338f2d0272017c0088f2701e6072c11484c3019e3f9ca848f1506720cfc78d8f21081e3b349918f1684533c8c633845f1e5900460088f1e843b145c79142159e2207fc75841b99e5a053c78e8f1f042a03cc71e82ad1e320ae40dc84771e5106e60798e3d1e2e06e478a86f90ec2087418082291e450c0630f866084531d8411486050cc10a3e0c3815b0a2a14745b3422984ae0c6c7f3800d03960a2c92987a7255e0594a618f1107263c840fa83be843b08a479580a31e65085679686f9098e13ba0dcc1c103723ca20e0c0f70df2131c97d41b9aa1206be23b8e3c833f0b5c9d9414faa0a3cb20a5c40f045502be07c87fa81470b5c05581cb01460ccc96d40ab801a00a400c802b010a04e47928f2d096a3c8c30f8f5481473c5471e8f1d004212ac0e580cf01463c64055814b07d202bc2e793c30dbe18c4310900f1e4502be1bf8f151c7a00840a180b10956072c2dd80af0ab23d0c789907b254d052e790840f1c7a059405380b32a363a4c7968f170c424ac48cd9032815f12ac6a690851e4a12d479186310a2e2e0c14d814b0dbd02ae78a8e3d01463c642558021028635343c180af0156421479284b51e4618c428b8b8305364cfc0a5cf29033e526c54340ab9e8602ac78940af828612ac0e585cf27864d5c318862f1e4612d479294630a65028e0108165014e02c4059800d0396227c81d837f1e42456420480a31e863c4c05585bd2786532c9ab87f50c0a0012055c0b1214e156483d88a081471e0c25581cb019e00346a683c101463c9425a8f230156429c28f85250ada4e5c39887710cea3d02055d3c3187a4d5c2b993968147421461e907280430cf419f8f1920763c82006c02f015e3c8c10e8f13001a12ac25d84b5035e3caa006c21d1e26003478880ab01fa008401381cb02963cac051814f1e5e070426980cf03723c9c12692e701e63c5478e8e3d02ca208a0dcc0af060106be7928575092d053e0578f2303723c64308814b1e56028c147800d1e2202ac0108027077e07cc78a95092762532471e40a383723c640578f23001a3c4405580a3066a3cbc308800f1e420cdc78d9017100a210463040a3819a06e478c814b1e5602bc791800d1e2203f4051863d1fce3c9c78e81af06660cb40a78f2f1e361f6c3088214866b06e478c800d1e2202ac07e833f06723c8478d81ff07064b420dcc3cf066a3c6c03d80ab065e3c747f3800d1e22016419d8f2103fe49bc92e80fd03723c5492488a126220aac71e41b9aa1238f41e7832f1e3a3f9c0068f1106763c840ff83351e3601ec19e80bd02963cac10e8f13015e3c8c05580fd2492057421792f708ce06e479390b72371) (q (ReplayFast.packedGroup 6 0x513c2a8922b0a6603e40bd842482570b5c31487830c5e07a400b81ed0212069c04083dd09a61a5c2c481bb0782429c0a687710ea204ac39884f70a22518c2f284d709d24f1c0a8828d05b20d943be88d110c2158c5f6436599d20cd62208cb885b30b645e0865106ca1bb445288a710c222f42b183350eb50d962218cc885b31df446a879f0ca21bb2146c08704e332d42208ce4810f111c2218c9280c70d84212406183764a1200bc62f03d206dc0f68087002e04f404391590eaa01841b78063075e0e8a0a6c78309a64d5ca108b7e810f0cfc10b87830c5e07a40dd90a709a607b41e18081010e4d5c5bf93c328421a3c38f922b0d16513c24b40878c5245643c1862f03d21d540f681b706de02041b2876b02561cc428f8086825704ac9cf804d0dea1bdc07d40878f0618bc19f81e9010245640dd81b7078607b4853862906ca0dbc3b589c108ca03442de8755038a144429085e5225a03e427493c70cc61a441388033006a015404386210722406476a8e49051a3aba043c60506fe0e8c2cb808705b210ec0a68f3516ae226a21dce4308c23d6a043c599010e10ea2cccf59029a3cda043c0870b3240d48628f752191166674f8ed30b32059c3808a3288773aac23b90e485b30a3416c92df0b3211dc5eb42d99d5211dc86f428d85ee0964044929705b1021e04380890f6a1ec43ff9281051a4b7c21d82d8851b40c41469038829b07cc14c924f02990a660b281671c9d09c614c841304e10d9631781e90376429c8ac84d303da0f0c1b285f50c7a1a2a32bc1f3044d18f63aa84351e06125ca27855128650d9619f82170f0618bc0f481bb214e18a426981ed036e0204770892f278648ac977836501f518be2c28587214d18a63c18217067e134c8e78f6d01024db40f48a570b0a4a12313c16d1ef5188e74194671d49186e3a585a90c331b4c3c246178842107c3898786810f021c5ab903105fa41222ccc087138e26622cbc65d1f6516064fd8581024604a4521458194ea04845f045738d3653b22b6c74b0f1114ae26084968a5305b4978923f1ef5149625b880c8a4707a402881e683d7015402981ea8a17015c18d88a889b3168c2f184c30a6911961d78464895b1a449a1448f843e2cc2234c05128fd119614b8b2c885f1ae485b41779a2a05dc329864d1a2505de68a8d1f1a2a05da20cc64f14610fa60c891f886271a44172831287cb220c40e87170c050f3e349828328790ee635c8786873f1adc84f439b8d260d7438643698d7a4d8a19ac737066a340a1a3c65b20550cf62fb84550c690cd62238cd286530fdc9be43218642048c0938ac086432bcc0908be485b72a0ca744291810a132c354406580ca3e147b182ef1ef10a2e82e8ffb02c23ba2144ca5f14c614f45364269863e49a212ec35d083d09365d084731df508a67e194b70552107a10ec69309dd085624394350ac9072e1908f3883731a6432586ec835f1a44a5f830f0d2e3a1a0a8c69105ca1a2a0a7c72d0e4a0e7a0a3c33f0e3503d60708228817303fc1c1880281470e0c1dc87d927550196032912905ee43b2032c2fd05e6439a010c20f181d004619986fd06d10036989801f2901002e0719380800b1b5c36f84cd0d15000e5438ffc80030004a908f1880033c7c0008005017220bc793831b1e3a004471e82bf0515000600280010006008412640038002004407a800501f6000c7928f15001a3c8c0328f111c7a051c78c800b0f4e1f4c9298fbb0c0a4b34450400380ca3c4400884b9096e000a005c0a30015051ea3080651e22004471e816501ea3c7400280d1255e1e9c940814702a23c6a0a3c7af0f321e9c42280f51e3a028c000800d1e460014068919b235218143128f2f1e5a1b9c75a8345119210241768f2106a6099c3b986630d5d03d6000800501f2008479340a380020dfc0518f1901ea12c4795800d1e4602c40328f11000a03440088e3d248a145c21740f580ca3c4400280111c7a3c9c12680f91e2a227c78e40a386fe02c40328f11000a03440088e3d1d263c5c010824d1e2a05947c092ae8043003479180111c7a12c4144400d80ca3c440028011095e12f425d8f27049a000e79780a31e5500060328f11000a004471e800d02ca3c54000901b1e4500060a3800100063c640068021000a019478880111c7a059478a80f51e3a3c7c1c8841706a60a7c78b824d02ba034402b83bd055a526479691a90dd6195a0a3c00d000a019478880111c7a059478a824d028e10ba010c0111c7a0194788800502ca3c541268469000a093403280211e210036006814e82a30964285414f8002000c78c86b1000a03440088ef71c79000e0328f11000a004471e800302ca3c54239824c828f145c234400380021ac400680028043080416d400d800a019478881f31e2a09341008f2b002238f422d847d270e3c8a001c0031e3a01947888011166638f2001c0010d620194788800501ea3c540f980d1002238f402b8002800300840328f111e4207fc0088e3d00ae001406880010f7a1e9c005c0111c7a00f4006400180423c840328f110002002c0a38f17001a1e9c92980131d263c62006c00501a2004471e800d039611cc034824d0669051e00480651e223c840a38f190706426440091df1dfd051e00281471e2a0f3c1264147802238f400480651e22001406881651fe9) (ReplayFast.packedGroup 6 0x2e1e16b93b097070b5c8e74b4185ae4da24bfc2d725b50d9e16b8366819f0b5c067403385ae00ca3ecc6930fb120a62c390812842008a37ec93b1fa51ae63a782d707ee1bf21dcc2d70d1e1ae4382892b12fe20a434293690e4a0ee258fc11125052c2e9c592e895630b945858150955b42342874a978e5e143a54ad13528ca19ec88f493b85ae4c1a49bc6c9213d24ce0498b3092571a3c87048818e9a05045cc8ebc8ed30b5c88f93fb05c22e0a124c20503a60922373c643110118ce3cf90550dd918be11b84248c5716243544145828a080c467462382ca057c695443b8b065082184c559092d0bc62f494b885d308ec55842938e5e2e0c17483cc84831a44a069410837b19c4a5a8b1883632ab41ec8b1e82a70fcc811843a82670ed4120406580ca3c1c230918082330a8c7224065a00e116c77e405f8c463a0c85b40298c5618cc31882af05420aac0328029054e0a4c0a98a950ed61c1a014c065023203cc22b8633055e0a8409982a700be00a400c807f018624aa02fc0650266115c0cb811902fa03cc319805f00de0a541498bec82670abc155863105420a9c099815380fe1da2099c06508ae01bc155811901e62a5c0aa81a10f8613b208cc631055e2d02032c05f00de0a4c032807f00660a54038862b0c66115c067811926721414391876d0362424a08cc133212501961498295054e01c403782ab0c5618cc31882af0542017c22b8769019e019402f80330a0a054c1bb9339037a04645f181910a5d019615082af0c620aac1538769052601bc315863300be019417893ad0ed64ce2178c26726721dac18a40658c560aac03782a1055e18c4153893b0ed20a4c346806512660bc4329830d0caa2e2c184862f17e20bbc49b42f185420abc155893b0c6218ac346806f054e0a4c3b4806512660c341788d1f171a18bc5f886e7126f199c8a142f185420abc155893b0c6218ac346806f054e0a4c3b4806512660bc4328830d173a09e41844933970e346c3288d2680cb1a34186805f006603f40328f8f225e42948b590f722ea24dc2158f308ed3020c04287689257017c0be819717da020c09c830d00ca24cc223892a97db00cc0678505041614c25f4c08125490466390872302312f9e3b685dc97432e847c580e51ef92e8606b80d9228924ee2a991ca8ed304e43b4830d00ca429449d497388be25ca5cbd18508b6463a2b8c07700fa3d3a21ac571099610d25cacd191a0233948d58cb48ac3121c2b04b898e622e0e284850700652d9e0a884cd1fa5229e9f283d1114d2d5e27487088bfb0f6460242e38d2217f41718686968b173c2754b3185ca4a62595d1cd0b212c3e041911c95f301e49564ad9991e111c6584acb8176032c279466b894219aa55ed19d2346507a54dcec9279a482a54bc05f00e249b254ac05f009a2c3a541c5010a6129f60bb866122e5291e0008fe505e63fca510c321144204a45234a7999f214fc6874a75972a2e743218b8c9493160c2ce857c948700e406d816b00d1288e394872d0c6d1dee39e858b0ef5287e22c853693f7137c37849c7811a499493949c18cb61f624d3c20928cd26662d38a4a9317059c72a4121934e2b6457b812117d1258e3298c708a6746f421a853292830a04141803291a303841a188170455048e46894df024604845f348d194f2288c0948a4885e3194c17848c79faa3a9c81648bf8a8a300a454c32706464402453c3d91595004e18d82570082004a452cc7d07a230120f8c3d114b907260f881c88cff03dc33f4013864e004a451c0ed21f1228634790ba818f00b406347d98fb2209244dc4b51fad21c625095108c5303e4314433d8ea20cf2437c19123b1004607c801090db295c4b1485d875252ca119c551046521161ae929c907f1d4492f482f899a43a240cc163228d20560e3912687eb0eac1fa48138d262e5a406c74d1655201634793c0900701dc9a747fb88063b1a3f6c43110b9031e00d80c68fb33eb4a7c472782c62e222dac5b50e4d1f1626185968f831a1434584d12215072606a81c88f7b08c420e47a9831e47e23c9c05903fe1f123c6c05505091e0606b900a8efb083c7b6471b86721a049e9408981ae50ec044471784061dd454a424d849a11745d0424d849a11dc808470f9f96457a27ac54b09ea48b237fc65f1f911bf61d482d88def0d8411d84248c2f40ac30b839a8deb1afc79e46eb8b163ed2369d0d90ec2434a35ac587285e502a13ec27d0eb51ac62c3920e8c27116c30946af852e5142082c12302091aa62c3901c8d071a8439e85988cff131c0a346758a72008a309c5e90c8e184a030c0e100c10936126917e8cbb3f4427785dc8c7b147c8cd83c68c5f44c47c882f3229118a626393988083095c17e80d700824b1230ec5b11449185e26394b127fe03dc0a345af8d161a1419c86de8b33228c37645978bb6499a2b1d0c7207a059475f4521858a147e19d829a8a230fb41b7941288770fcc16cc61718a909061208062829f16bc62a414d8bce1c3c54d86868257053c31b40618c3a232200bc4d3067e085c31781e90102005c0f6810905ae18a40958367128201849e185e501f6064c97740618f0618bc10b806103d104ae095876b05ae18a4317801703da0cfc3c181e909a6053484283c326cd053638e876b0e421e0c19f84d30b360f0c9b38f03092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe60368b3c84630ed41aa82310caa30141ec862f160d0a1e5b98abc84631a4c09c864120560e6c500835d0d862cac211823118cd05660ac865329dd056619e82f9067a3c840ac865328e1056632a865302b2520c78c415987de0fc40368653244622e440f88bb10c20f742448589166e1a5c3a887570c820f8c9a2836d050e233c31c8a230c6e050c22b872b0e3e47344188557034e51a49ce8b9505f6056219ecf210ca651c432a8653104a0cf460248258caa194ca69833d975a1d4409c8641076a0fbc1b1842502662574360882508ae0cf41ce870b0e561cb438f9481170e14dc41893a127450be65b182f89e43194c79094709e4715342a08a729e43194c32a82f506c6108c0de8c1b847e027a59ecb3d18353c7e8ef90629cf70d2c73d4f0d80a601540f64391859a0e441644ef787ae06c2726c35524f12b061ed8ac08e33537466d854b14ed0df63ae88bb10b2207438c837c9683091472684210bbe2d042f24c798b4217825e3c4e909ce4dfa196c2eb065a49fa595c3dd082a2dcc59b4a4b96ba2e0a500cfc50272190412ed02b073619fc12e49998c9a31e24b1c3d1154901b6326865300da258c5b88c0092c73bdc4adc3ed232523f600d809a907f193468b461d8a021872412c6c108ae18d23efc6970d821b0c59b8367019e0f746094753827219041b394c7019d056609c86410e1605641b382350bc10dc61fe83ff019d088e3b5870c82e741740b28ee882b31dbc2ea870480db3bdc320829708ca01b41d48363058e23f4900842480db3bdc232829700da3c741b8883f02b23c6c11187530d2e1afc78b9223166e230c1ee87df10f60dbc4ad814302e611fc2e44753852e190431c8a231dee01b41b88f1d0ea604e44128f1f1e2e27041e986930ca62c62412cef708ca05643ab855700da0a5c320863908ae1644395883f1e3a3c6c111837102723b3c5258f171a9a488c38588c309ae41a20acc37100da3bdc14b889d1e2e1cdc91188b92342209434b86c10d863f843bc858907ba0562412c6411dee1d4c14b863908ae288c036889d1e2e0dc4412851b074e0ffc77b81390c82353438584e907fa033a41fc653148120963208753052e280441f863908ae12649ce8a231e3e16443958a5d08ca04e44cc8b2b252235342748707031a1a4c1c98bc7242253121b8c06d05f3150478c406d88ca01b41e883710a8a3c52036cef700da1004412406d9dee11943208297107e1d4c50083d11e1a1cdc1b8806d05f218e422b8499273a258a17cc3d100da3bdc23283711e1a1cdc3208297107e1d4c50082f912c7258ca1f8f158ca6319217cc6c109324e72036cf0d08ca1d5c2ab8753052e3bdc320806d144618e478f84570b221cac78a8a010272292c6a6870b09ae349c17c89629a4f1cdc2c591fa85f30e7439582f8873b1dbc38343718ca6296a036cf151dee119491188b923421cdc3ab86970ef21e94a1683dd0b12258c2ab85010d82190414b883f0ea6280409c8531149635341ce8371071e01b20acc641107e1d4c5008499273a04e41b7895b02b2033c2748d2727460f2278fc5890a4e417a1cec501295a4e5c3b5876d0e1a52042bc406d8d861b0414b81390c820e740ac80cf1a9a01b447e4f1d8ca62ef278dc65317e93c663298bde9e2f194c6044f158ca631d2789c65319d13c463298a929e1b194c6404f01842e033a77fc4850a1d3bde3298ef69dfb3b0c2698f3c87430dbc1f683a1271d31a66348be498ef0f64604412b8ea60cc4199812a86e70dcc63b4efba88a2f7a77bc75702ee19546028ee10caa47fa16cc3f705b13b861f683a928dd3b7ea558ad29daf0f541ec8bbc9dab3004766c3d9160517f62fe8b069d932bec1ec8bf48bf3140c2fc4063848e018a763c21f13293b061da862e9d7b0ed42ab4ebb8dda0c7407292089d6f0ed472641058a8a04125d7c697175d3ad635b94149d63166c541452f8b0a0504280852f22693abe2c281408a5f155c5cc85350a5e11547dd46b5847e295c35a86a88c5718ac80646cb8d961b340674eab807640d2754c6cb1e8a13249d64ea5876a185a74fc743076e054a74ec3f31d330ed49e542d98e9e0eac16c4e93a0fa2972743d3a90f0d3a0e3a581529c7b04cc71e434986920d5c0674e7d83660d2a73cc5b7019d39ce1aa8faa9ccf39cc73390c302d2409a733ce731d39398e7318e658942129c7c44e639f1612948b446198e9a16dc30c4e55844248ca727ce79219d392e6938bed019e03b49d3420f841e428a02fc36307e6408c609880d00bd391e1da81529c87408c67fc36119fd0b5e12380ce85270b5c1494b0f85ae2c3a5f4c2d717d138f616b8e9897130b5c5c4415385ae054a4a0c2d712811f0616b87c08cff0b5c33f477d85ae1df235ac2d70d690b6616b82d88c2f0b5c30b4d4d85ae4b52148c2d70521349e16b8ede8bf30b5c2fc4d1f85ae481a1b4c2d706d1017e16b805e9a370b5c9924d1585ae4982057c2d7015d051e16b8146824b0b5c0924d0f85ae40fa0d4c2d7035133fe16b92d699a70b5c832434b85ae0d2a664c2d71d05319e16b8ed698c30b5c8c64c5d85ae3a92389c2d70e25307616b91f498170b5c605495d85ae257217dc2d705f50dc616b837086eb0b5c1ba4c0f85ae3aea601c2d71ed90d7e16b835e97e30b5c9db4bed85ae4fb25c5c2d72785) (ReplayFast.packedGroup 6 0x31e467693548ef7294c353877a88f7155c23d4c7999ee4c0c6794b978c9a194c670497392e611d463c497392e62e5a63cc46f08ba460240dc81b059931d663a8ce70882111c65b4c758886111c64a477b8ef633ba54eca9d0caa194c5474c7188c24342632d3890a6d31767368556953f1d3436794f09513151454447d98d321f6253cca79153d1dee3bd8cd71cde333a629cc490eb5314666a8441194930fe671844119652e762218447191519465c68651173930de1668625058930a682e915b0706444a5f9d34b167614d25d4c4c509dd231e463816b02ca3ef2380c70108ea30a25bdcb7b08ea2ea22fcc5f50bf128ce2758c288bf32fcc2fc80328e0330a423b846f1e0d150e3808b6b0a8628ca14ccf3f05323d7a614cc2908e211cc7854c299e0a11e48c74ba79d4e3a1240dc6210589097612e8fc48c1730a475f44e5903613920b4d11502d240f2304d021174d181e30386090c16459a303d10f0c0e446a617d199198a110467a4c29a21e119c8894005800a1a1a612c6870d12021449d45218cb6148260ed0db1e1605948374bb3848e317212ec98f04b92eae8a084611db10a1e05e80c90495019614380648a43148420f4ba9a03240225c5cb8b08e211cc777423184622ea22ccc69b0b311c3e387845b08c23ba2020c257008236625d4ceef22e2119c8b24ba79dd611848b04ba5a3ce4bd25c5d17108f23ba2444c8890eb51bc626f914d132a442437892b5063e07dc9264b7384e6180a1d8c693010601fc1d8831094732dcc1e88a39088252145e74b739636111c2208c5696e313fc5b14b6fa7aa1e2a5b1d3cf04364efc192949e969f0f4c1e88a26947f28f429e8a3e96870f445ee4a77818e06eca73477b985630bc61a877b185124e634d893923fa314c90186ec94430c7c72a432194420c8453b4b3d888e28e458dcc650886314256ac4e1194916e62dc8e7895a70d643498ad294733bec1e89484945728e41eb8a2a943b28741ec8a4095a70c3c18a919b2565184e1ec8a5c83731a6430981b88c2f160c30b412b865e04aa3b4ce5d0ed102ae25880aa957b038c55e45718b0a506a063c02f018d0eb603c857080830c6c0204229875a08a205cc05b01712b068118c1c8a17037428547fb81921fea2cac1fd0b290c9e07092bc801707dc00540ab83ee02aa007c327001d2af60fb945694b701f48c5453b94b614ea3f6c7470fd92a968118d0e9547111c5e44a5b8a82151c5b04a598e020f4c52ac5410a9a2962271c6ed09c609644044a5388863242528c9fd1635288e8c484611e1d284e8bb84611de9281622391ac934f15042a68a7a8f0301dc3c045f78bee51624ccc40517c615b22dbd0b70b6e33224b1c3f31d0d24764b18b43154924067d583f3134e186436a8124919f08647d548a58e9a38f244eca05279e27e210fc21f27ee2652418c3f30ad91b06360853d0a962942412d093061520365d3853d17491f7e1aa8eb68fb31a6c68b46dd898e1b723d0cbf50a7a2f7a3a9c73b0e7230fa1e7c095079d15f676b8ede837f06fc3a9857d0e5e2f8a3a9c1bf0afd0a0600e8281203d0096012857c8e2f1cec5d546c194a6151461546bf99d21514549463999d214f4685462f86c60b34165825f0676107a30ec22d0845185e11a8c788ac312fc38b44898a8a2baa1f1c3d915450bd61eb8a1282b3056432986550c9a344c326865307c6056424482f518021a4c3298159027219041ac87070e1a13a427383d113324a2c6648b7e89130f8c326865302b21224600864d0ca60564320835916e21a4c815805f176512260ac82f487c71934329815918021934329815915a90cf64ae842285f3110456c42f58c9a194c76a42879202117c48e423196de3ba4236915e836306c477b8ac082b305643298655046215042a38ce5113a3352118c1590caa194c036813904620a1c6728c430e7630141e88c7d05ea2a3c1ec943f160e4f8c68042f59d3204cc30c8cc8850f04e432087d88463195432982f500da0564329833d0272190440686bf1d9e227495085890b72353438584d704621cec8fd949519aa3c6c6838ca519f608ce0938560846330b42208c2482b3056411882331e263c5c78886530caa3484349806d188e1cec09383d90f422c2468183d1070a06ec30e8585190216b41748752846708c4a7f823102b2194c119865504e108ce1438bdf07b22bb411983d11e290a1e17c83590d26190424483e3050e2ef21f1c3d107b21cdc52d8c7b15a650fc63883e30cd231d2244d22311761a4c461887b10b21d443ab81390c8240ac1cd861704661a5c36086c309ae2cac76887a5236623ac2c4821901ee319c97282350b92155c5418cfa85f301b41ac86930e6e1d443ab81390c822ea452a8c2d024e50fc1be8c3704e61404187831505ba48bc16682c9077a2cac815839b23661b0431880ed25ca2e1c29b42338d2604e4320902b0c2e1f7c595822d236508c60ac82311e2e194c32a8d2104665122118c1590462194c17c86550a82339217cc65304660be42a083d117bd0be62a08c64846704e43208ea48463056432982310466195445242338ca6056411882f90c821a4c1ac828702b20d643498653046204e43208c651e3a31ec1ec8ad307c631d484085510472161c119922b0bbe1c1c3618b8a87c7488c461887b18ae4fa45a794bb18e1)) (q (ReplayFast.packedGroup 6 0x2aea443c33d1a1e0bb42d081410812164c271892a867b0cf4336c3d90cda3c52247ce85068f112457b433d868e19040ac868f282a1adc16b83e3067a06f21a3d25102821d6c461887b068e2fd43d08a41179e123c55d43478eb623041b18593037241f43498a5d110e1a9c34b83471ded24ae7878a5c915b1504456488194ca1104539437386e604fa0a0c1411db222040de48a587b24242440c141104b3b6477941bf86c6196c9b541b9867a0f8a0a0c1b9028220fc0ac41b98ca605060dc8141104a06fc78b947a837f343c1768355037e19b61ec8ba6837f102452e84e30c360fe41f981be89c717ac92885930eb646bc34d94cf11762304449879f09c619b241fce8903791c5e74481b08b435384602433d889228520dcc1410372343c3ef8355104a0cf41ec8f170b421ce439d8ac88b4316842a28449142d16863ad88c10f3e22ec4498af115b63a34577433d8e2e29742d0875b11821e7c45d88931dee3a3419e8545147520967448d0e8b4352745ef4141828217f4a70846987b2110c57241b98f7606e219ec89317923a3474941b99a1e1f7c0a08c4902761d5c33082d70d221b5c0dc8c771da2404c61f869b04e106e63ac88c10f3e22342238a530886021c0dc8ad885af0d549748825061d01c60388361059905060a0864106c6056498284e7027213a44ae864106c6056498284e70d1e505435e81be82830d8c0a0865b1a1e263c1cd902b09d2139c36180cf07e206fe81182d7084505061b181411a1e263c42288130fbe2b4c0df833d17663b5219ec98f0d262c745ab84e719921e2c2e991b2837f1f7c1b181bf0d2e0cf4234842307ba28c44d34469867208d41238b0f17e20264268801b0b410cf60df83390d2e31241b1875908d20f748d9833d046a091c5878bf10132134400d930b0a6911a64608693146231dc2c9888705ca4d9219ec69306c646cc11a824701322ea400d872320a106fe3ef898f0d260d8c58e8b5709ce11a404c801b003e11640df833d107e0cdc6018bc7042e2df241fd1b30ba616869858b7c867b139c5ab919b067a46ec71a8d7b1bb639b450641bf8bb60cf20a0c58306c60504320813902b21a3c49593050e0e13a427386970d6e1af406782350b42177c29c81bf0b3f194c41f41bfa4b22cda0a0c5831a1e1a4c4c787df0ee21c740a081bf0cb60e6c71984e909ce176c4ae91b2837f343c3ef8583037e167c44041418b0614e4758859b17320502281c7330a0512462fd849091470ed445240b7816e39ea2b0c32b0ac102e602280b8837f06fc63b861788864a320dfcd0f0d264c543908583108a466c1b1881321260b240df869706721be451486170b1215e42f084cd17e106fe6878693262a1c841b18813131e2c745ab88a309ce160c2bc81bf0ba63baa78dc5db1c0d343e77981bc974f110c5d38ada8f7b0ed43de46c585ca4f7c881469f87e60b748d9885317e21b146878b1c8d3b137c3af90af1182230c3cf887b0de2453488489950d3e1a740fb8e549e3311246794a778b0a29da64cc69120fa0c4c734807f012a39f44ae8b670e5a24ec0db941094c7298ca1f8c98835f2bc45798aef05ca06ba57dd28f118621ec460879f07b22bec488891315be2c1c576853d0de13c5e1ec8f15974e2bb24d1c3c3134539f61728ab107963fc42668e7c93fb1a441728fd313fa1b2c0024f13a85a52346934f118d2e3fc25f2c44917ca50e45ee4f0f9e224a3c460879f0e6e41f417283411e1e41f41a082e5251e23043cf873717ca09f40d789fb0d422fda5f2c44917c93c461ae907c9e1f2f540d7827d0d422f42782cafb160e50e45824ef797a211245f04c7798ee2c2277ac6a11cbd3bce22383e289fb0c7c27e453b8eae4c641eb853a9ddf06eca328fa90b121c8ca04900c98a32e74628436786ce257420f4eeb86ce0cf260ac75718293b7e34b908e97534be421146b18d622ea43544ed987520fb49e54ed7847e161c74b4ba981f22ea216bc23505ad16ae35485ab0d62131411f83f31c863eaa656c4e11a4d186630c8cac9dab0fcc8d94ecf863e03840fb9232885f0fcc2174bb3846a2eca753c3f30846479c4298bf0944f1d3474343e387c6449250acb5315650bd650a83d905e9285651383db14293a962a38bcc962f151c553caa707b60f6458b46138c262b8a546ca8d15652d4e1ed8b52829f1d340a74e8587b22ba273cc5ab019d234618e840f11a139b630885809cd70bf47c34a898a7a2a2272ec1870a6d390604993e69c7b2dec37c824c9a1f131c262878a96df47dc5b74d0b8da21b3c0674cad8b72334a61cccad1871329e66b8449194d32b66158449184523a647486f114bd325666c84df19211b568a68e4122110fe61fc86d4943732b464a853f14d9122650d854b0911340e10c841729f6171a680c287084533d634989c095ab137456a4cef8a561c1214dc01d0535333e9bd8cce99db155c5438b90999f4a0c3c4449189221b3c342477f8efe28b43424cc586d21a1a5d3c441088e2b7a14ec29d05461c1a5cbd38916f5237e46f86ee94f729bc2248a7a918f231c5d38e6a94672a1c2ab8a3294272e5c5094cb7a65e0acc65b4b9788f2117c77942f998ea2e5c32682f8996f13a43864c81a3c63202638cc711d4132068fc85e498fb06ec2c28507092a15fa63dc0cd28a5140e281948698f3) (ReplayFast.packedGroup 6 0x4c8435640e981d20d840828a57069e3b5c0d980cf00be1ac429c83410b46226426b90af010d03a60828eb7251649e41f783f107ba041452b823f0b0e1ab4518900d0d2e16241c2889901d202fc0768e4b03d24a8ca2783c3071a1cac39285f518c903a644c83ef07e2295c4ae8ed71a2a130c1e18b99204a1a3202fc10500be03a2107c3f3251506e678c8cc281d3083c0828bad03721a4c1ae8757150e155c074859314f609ac39d836d0eb222e440f828107ba0e240a1828704ba0e6c5a3841701e63072143c281079e2eb434982870dee0ae4734428787e21d5c2ab807317e62c7468d824c85031a4c1ae94b12366304c1408b4681d3083c0828bad0eae2a1c0dc869306ba03a412e8b471656304a074c10503721a4c777820f01d2196c14383dd296246cc140c28105721c8c5854287a51e22e48d08a31088e1dea140c693296246cc1e482b903aa4ba2107c105175a03a40dc83b106ba4a2c10789a710520fc41f7872305f60e6c58e88990cb6292a107c35d25160f743498a310d2e2c745ab84e712b903a608281b9076203a4107426b984e112461a420f820a2eb43ab8a870aae1a4c1ae8c9905ca2cc44968b4705724ffc703938a81d304cc5d6869306ba161c11f928b21021c8438e871f114203a47348093182103a62c380e9019e4dfc1078217289e287a0dcc1b9020a027c0dc8105175a09ac4d3802284d704141b1928b07ba06e433a862a837304145d6875706c61ab40dc8a87251e22e48d0868f1dde2e7422384431e2632220dcd28b175e1a3c497871f25161a1c5ab83c31dad062e34b90b6823f50b476f8e8e820b194c22188a7020a110c14381b9020a110c0c582810e760db4038827304d60e2c2fa91af0eb60f642f685ef117623044828a8d15ca0f943cf8fd3126e011c56d869715d2047c20c8a2916961bb43c7820307c212c407287be837306e40828443050f0a0439d807104e646bc1ec85eb15c50a061ec8ac6837304cc0c5c105088601c4139928907b22b82082c443114e110c08281590c9e19140c54105888604145e68ba30e762acc03882730eb622ec45c888310c20f6c8d08a671622297434881b90bea46bc38a839f05ca054449b909f17aa12145ec86971d1e05345a58bcb07ba0d0424a8b3100a62a920dcc44300e209cc5d1873b0eb622ec441942b17a1041622182810c0a04140ac864f03150416140844317461cec559807104e606e45ea91af0eb61c542f588b914ba46845e4810516a60b9449b8a3b0d22427c5ec82450d2e053443b8b4a83730a04221807104e606e445d888314ce04cc52e4281888601c4139928917a106e65d1873b0eb215045e441b1881228e20a0ca9f114501c60388a3881d31a3c0648337198901c60a0840900e206c40dc81bd1d920bb41aa833d07e620c449b84231d3216240ac8853049603a450e92e90a9613d43378b0715be244434e8b04837305040d88071037a3b240dc83551d3a1d4c50e854b0eba230c43d83f3295241f4211828723ce340c75388130db506c603881b903621d2c723814114e201c40dc81b11a1e0cf41408071037206c4687835507f21d2c0a0893707e620c4753878708461624186869704321d7c16788bb1186224c43d94ed0b8e170c52e41b990ba23e435c41b180e2050416b8e9d162e0ed41f981532952321c94a8735068208640d881b90eb22304461879f10f61bbc34b878b0b12171c55342d780e2050416b82f506aa11a424442f585ea152c55342d79de60b5c779835500e2050424783f320fa52a4211828723ce1d7c75386db11860c3443d82cf1a0614841ec8afd16022a6c57f452197ee2fec54d8a5c891f11a477942d78c82056434882d689130fcc83e8423050e289a234c071068f211434f8812867b263c67a41b98c8a193c5c9855a835f0c7c91e418b97aa2f44099c68f0cb63ad2038c1af076a04cc038864102b206f41aa869128e501c60998071035e05740a0840903161e8457d8638831704cc038814103720f640de8adf16120d5483e8eb303163c120dcd47b026701c414081b9028204cc0dc814100e206bc0ae8409067a0d541ec8add08d20d1c574446985da3acc46088b90f3e4684234861315c911a6461887b11821e7c2248af312162424378433d87b20f5c1f18449154106e603881b9050305643278716837301c43ab81410b264c640a094e108123acc45d88c1117206e4449879f23420bb41aa907d14ba2f949e78945127104ce1ec854715b901c60a081af00e20cf41da813312b60d8c14088a480e30ed41b1864102b201c43478b46867b05043ab81af076a4c6419e8bf518122f3c55d8eb309b60f6c4618b1910f641b47e2433d92b606bc1da836302663bcc140c6931026097414090930a4106be33681ae843f28fc45f854b177506be0d783a9027605043ab821f104a06ba10fc7a11da2155c7fe41af867a06bc0ac87170c9e20fa0d7c21f0eae050419e83d91a1e12241aa875f11821e7c0d78c7715be41f478241af8eae050419e821f07b212243af88b9234223043cf8add1a1e0f5c234848f06aa1d5c0a08489081206bc309c905120641f449c8612835f50e4224914d0d4206ba10fc141067a221c4958bf50f4230145208bcf15763b4410f8bde9257193ca704887a4a2050419e85a10eb6230c43d888717ea1e845208bcf1d8e))) (q (q (ReplayFast.packedGroup 6 0xa2628a839885070dbc1ac869316624f74a0882e501260ffc13e8cc483730dbc9ee81b928220ff413e89fd06ae24ca13ec5fb036e24ec4a08095062508a61b783ed045109ee2c1859d29122922132cc170c863032107c36f27b906e61b7840127b906d614b94ae835f309434584cd028d032606480cb0dc106b61a98c0e831729541e888ac828b0994019414195124d42011c653004503a673e8b30814328fc2a2854b17b9021e2308e1880bf24b44ae402380be008c04380a1020a0d5476085390b5603a43ab88bf051103a608283551d8214e42d586c10e761d6c460879f1176224c38c83f32046519c85b8c1312021a5c0dc82db0dda3a342248c94814302840828023010e0f5c29c85ab0eae21ac4f98141013d02860828023010e14e42d58ea5020a021c01185390b56203439d875b11821e7c02f81050a7216aca7083f3216e1a5c8a68bea810f0414011814506aa3b043af88bb010e062c05088c310f621641f98fab01d208640d6873b035e298c64541ad983e308c52789511841062e02f80230ebe22ec44188c10f3e22e440f8087028a11240c5835507ae230c43d8893020a0fcc7d590231d3203a46098219045a06b439d836d071606d436a8ccb037233642f58a67090e4ff413d843d16e106e66858ff0836b336c0d7d4790b8d06b661886d51855062e1aa820f02090516011805f0ebe021c1eb88c310f604140a28b2716b21cec3dd83d716a2248c0c5414580be008c043875f08920f5c461887b11821e7c2048105038a2da4594892512520db43dd8b61221227ec8a689950de212fc0a28a20810f008c082805f0ebe22ec460879f010e02845f594e10812230c43d82ed1546213c224910927a227ec8a68995129612fc76740a186aa083a043c05f00461d7c461887b11821e7c082808729ea538439d8beb014225240c5c3f3013e06b41a0818b04f906b61f98c131f5652a41168d0b1a0502864fd89950682233a043c7bb0047021c0508b2f00be021c3af88bb1126028401182ed081204142c981ad136a325c6638c270e7610fc22581af037217aca5e93fd09ee13e427d8ca31dfe2d8a0d7cc971372220c1aa869119320b94139892d2306180c1f28cbf0bce049c84f8b6714f61b2c4ae87bc835b1d7c461887b11821e7c08281c5089233dc4ea89d719be30d4884899513f64534378836d097e05140d740a18046017c04380a10a8e041416981ad0a82322a0d6d28f1172468445d8883089227140d68cd90d2232641728273125a460c301814d19ae0f7484f89550d9506b694788c10f3e22ec08fc8932451028608f928f1176220c011835505da017c0438105081207140da815d076a08dc20e83dd201a28c42c4869705ae162c19e80a1035a0a0c83e844719210a0e13982830c061da42f38fd3193d06b645c881f089209ac02c805b035a25a20dad28f1172468445d885905da017c204810505ae0bd40da80a107120f748068a31255216242c58697073e0e141c68c90873f427c54a8c9c87134a3c45c91a101d20e246448c911e2250b21c4d28f117621641c4838c81434a3c45c91a111821e7c45d88930e6e533ca5e93cf0ae609dc49c80a110110e365348951193d03a60dd8585155a2ddc07483cb05d21cbc8c8829127f50e2694788bb19320b945588273079612141f281bb276a049c53041b5a51e22e48d0873716b6230c43d88c10f3e22ec4278409038a112426f9439221226540da8d270b12086446c89cd052626ea17ac05f020a0bd41ee900d0b12162c19ec33d08920e14650433d870a334217ac05f251e22ec42c8737020a0bd46498a6b12a232841c28acf01d10bd694788c310f622e48d088bb112604142248c3105ea33c42f593fd09ee0cf48068e6f0b124fec668433d8bd6108c10c85c70b921dd433542f585ca3fc41e58697037650b466842d7a51e22e440f91a11176220c39b82ed020a102461c836d07160b4c17a86910e8a326417282d704e60f740a6860285eb4a3c45c91a111821e7c17a8449133e24e465442f5938624e466c42d7a51e22ec441869119320b947f88273125a0f2c8c181b30d96329a169ccab0892336a135c8c310f623043cf88bb109e4f4437841b5889227ec9e8914d2212265413588e8823f4a3c45c91a111762184441802306aa0bb402f8087020a1024a708beb09c6297464c82e50d221d14139892d2306180c77b85e70e2a053484f811f07ba1b2c5ed81b5079509ae18f858f1ca9008e3568023010e09aa149c1bb0b0a4fec291829284d70f748068589020a396c2c5809f152a0b4c9bb421f8eae21ac1eb821e81d306ec2c282d68047021c082853b004604143b3875700be021c29d84eb0aae1ab413582f5084603a415f82bd14650bd63ab855709d6408c082822d0476033c19e838905ea4a14267824d1fde25cc15793930cc10bd63ab855705e90e262498aac867b2e640ad837707910bd68d885350cc213445a442d787920ddca73426b820a03248c883cb078e06ec5cc872f18dd03a68b982c10ad5021e08280e906aa4a2c1ee80870b12403430b4087820a03a41aa805f11321aa426b826b0a721d7c460879f010e110c22386ed192e1a6c6484287a546420c0f342818ea214dc395907f055a4e4a135c691129a0b94598871f023a1a2a074c0e900be041401185390d521ac42c481052516) (ReplayFast.packedGroup 6 0x3d9c883816d00ee03540e794372526445488687b10a361464986910f222e0db488d805d03ee41c2129c25302ba03c475f800b092b44540b68289a3b23f6a0b8c0f11d7e057400581711fb605b488a92d90a32445c7ed800b008e421c0e38dd1265e48bc86e8f6701aa0ffc888825322320b048839437252644343d8821302b6146c144910f06da3b8c02e8af9063e446a129c51b08be443a0b8c0f11d7e03e60ae800b23b103c610c806702e1039e22d911281a3146c88a400b81f2444c00580ab88de4452005c0f92226002c2389118801714d407c9113017e034430f851b0a2e12547dd903d222e03c407380ef222239947b48059220e3d9c86384fb0f6220cc129800b10e202ac18c86630ee64b8c88040d181a2446a29bc1cf249e3ee2068c537222e03e488984b301a211cc75f80f101ce03bc8838f67218e1ba425384fb0b8217ca29bc5170a6b03e4292d1130a47116c88745218dc6472227dc08d0576437207cc0ed01e63d9c75f84fb26ea03e488d80f31d7e03b47b380bf017a1e9c4198521222e39fc23c91190df2187c8458fbb0db6109c8888663094a12dc24645219d7e11dc88a85cf0a0a443c23691190df213aa282c4770a2e445227dc0f31d7e03dc863817182e244542b184e38a3639fa07cc0f31cfe138c88a80f909eb145c88b40f989c6445407c9107063e03cc75f80ed1ece00dc03b80f7218e034425f81f71cfe4aac07980f70a36158a271c0f309ab11dc75f44978786440224acebf092711cc889448f9afe1dc2244c1d5190509060dd824088d3509446a879f2572529c46f859888970ea4a13443f8eaa3b641188bbe848f036c9a042438b1212dc9ac418b9d161b2a0a3c52d0a6a1414985402b8bc617743b78587087e01c422587010056090c123818b08d100ae2f185dd0ede161c21f8071089600ac3808e3d0912134437d81470572107c56644898e0201c42a08469857215aa015c02b0e02422c71e444b85664c7a21fc43f0df61d8c63a443f8bba1dbc386865f18e910662ba8a2c86130c240d544018f6e0f5c7c643ff8856129429294f301150fae2628f0084cb099460342f18e720bc4a3e43bd8eae01b401183bc802f2e0c03f8016879f31340118c42877708c404f40038aae000a1d0c55d0b2908c61f683a9077608c4a058755273a0e82118c3a907da10841d48ee112b60fb411490bf046205dc275841f055230bc8b8423192b613ac1e782370452155c1b783cf046e50c411483ed12b63b841d483bb271e42fc173823b17d2505c11884d103662c3c33c81d7257e3a52118c23109aa146c5388a7c8463149c20f82a9054e08c21e7c3a907da107c1b7938f07da2244a4b92c8877750c41b788b30d72256c417867b07520b9c9c783ed0cc6108420f8c6106c20a441e783a907da107c210938f06fe075c85f8771055238347048e051c02382c37283ba879f0fb41d48421271e107c1b788b3040a33fc24984c928620b9c1b08291233e4e8ca0c43bb865612fc1f5877510590ee668f823b019d0ec60ac8a30873b2abc55b43698b0e08fc945832d878607a217fc69706b10b4e1db865f04b90a760ac94ce8283050453c428580ba01f425a926e847b0c6c81741eb93323982044c1ed03d2042497740659dce3bb42ae8e90809f004402786f9050a0aec15c801f21161c3a027c28500a6013c04f868f00220ad432d8285003e01949c4870880cb0044142803505720a8c15d82b5038a1b8c73f83cf17560c6c17f8088809f0a140298055187a28e2008c01104c201942c38285003e013c02a80531e1a07ac2b88239047a08bc1e1829d04ce4f4c639832d0672174c2ed87070ed62dbc61e86e305a617fc3028369073a05644d391971f463c2c8ca917b00ee015c0698560873b348c67c866510510da663a815914b22d22169c59108310a76041868f28420eec1b493e080cb027c8c8868f0022098404182850f1a455400f804f0ae210041dd880507720b4c5d684190a7210fc032869728962cfc14e87a50ce50a762c58bb880cb01945da83b9100a1a3c33186e3073a0a7434282b11a9a25fc596872b0e4a12ac63d83ff14260ec45098e810eea0be451143b19d020f3c1d88c7106561acc03b80d503ea29fa21fcf5327121c1220ccb970e010b4e0418557083202fc06582d326962dea20cc5570ae20eec402845916f51006130809f22aa1e342b88285009e007c8c880831e1a07ac102840108321adc7a9806488330a14027870b05622e2a200c68f0a56499c6338b870d0a130ca0a872b0e4a2dec1ffcf4b0a6d0eee347868119dd004632f87630021097e347870680230ffca4d865f050a014c02a804f003e006c04f82e70ae21a3c5da852b100a097c008815b1f6e0ac41db8b4701ee0eec46394710c8e24721ddcb4f14550046347865f175a0eec1659225002218021ffc65f04c20cb498282b11f6d0a16130828481d30fcc07486c484f309e45d843fd82b21d6a1f2cb9116f20f94393816d1ce10f965bc898b1cb10f86784849687b702f49b943cf9f0e118472443b180ae0174772439f897e12f48b1438d898e1b7a1c5ceab1b150e26455863e86db443c25d911686b301b4518432186420484350858086af162c90e88ea86a727c490d88ea867b192c77a42f587ba1a0a16dc5c528524e0a16bc6a11a390b4e34783690e09)) (q (ReplayFast.packedGroup 6 0x36488780e7021b13042cb40d98136043406c837b2225043608a800b0136065c28d903d0a2e445c26480431fb604340e281cd0256421c88984a70962094208ac0770136010c7ed803700163afc0698115039a421c73f84c90862145c28d8be9222e40f418b80ff0402492425f84792236422c88c41159cfe043612987c5013704340e2836d0862132404d9087022a445c0fe80431fb6040488a80371ef61f243f18308822b04547b39115022e31b426a4117822a3d9c88a81170096135208bc4350996010c7ed809b210e040408a8f67222a00dc0058dd1013207147bd87c90fc6052486381e3022e126c06384370ab206ac0fc81fb08ee40f48868ebf0732498a0a4c0431fb6445404d9087020200dc7bd87cd0291045e6e894008137026c0559112821b04547b390930665026e08a8f670016374426081170ade026c0e280992152007ca0084988137045c2bb8dd1001604547b3809b222a0434512909309a9043608b856f0086002c08a8f67098244547ed8d15021a02648548ad1003e01c424c850d095a2bd2086c1171ba2002c08a8f670136445c2609115010a075455490c703ee084424c83330cc60c5c0258c6d00660bb416f825505c6440416a89cb021908462188288822f44548de8288813702142ba82110832261c00f85fb01361a447e985cb1a164a1208ac1150802431a08ac333001637441b683ff06da010c7ed8dd104a607140e69087040a10ec21884c923ca04548398a830385045621884c923ca3eec042802d0036045c08a85310bf22d5221dc2052246471c08793f10bb910060218fdb222a002c6e881cf04a6117488783ff886213248de84ef09da0e967e6931486f7132400587c5218e036c06a8ebf1ece13b402587c28667135488a4253a226010c7ed803f006e11cc5cd8ebf0f6a1f342378471222a446412982bb025a0dec86e425380863f6c07f8253207903460218fdb006e146c068425180ee010c7ed8037001603fc100924920c60c5c3ea8be90f6641148634249a07a08be0218fdb01fe073c01f80371f721f548ef87cb080204b2085cfb9207903e688784c10016374407c8e771d7e43c427784ed222e042c7b3804b0136420484941c98086290c7ed40f9a21e086407c8e7e82df16f427640f9a10e1304021800b09da175407c8f670096079c04c414980863f6c3f39308821b00dc199833f220e443407092d2821716f408590c70bb60232085c077097601740218fdb006e002c0fb80d5039e4d0411383170fe6345492e820d20c640f207cc0431fb616f401b845d222a176c86381c90fe21f9498440f18016020c5c1911700863f6c01b867f098e431c3be80e103ee421c0e3855d044e4cd440a40d1a28e40f2021c00b01f2010c017810b221e034407840f981f2445402184771d7e013409f410b81f20232068c107207a042484381f9021a042c07e80f9222a03442de80371ba2052492e87f30392431c8f18ebf08fa120488991190986476a07cc0d10086154409d404381f2010c7b381df01a2161c0b785e481f303442c3800b1ba208bc07c8ebe845f010c7b3805101a2002c6e8822f0986026c84084ee845f443c1f4808c82f3118c88a4171a2360c7c88340438086034c06a8ebf23c6431a021c043222a05be0688587001637444378ebf08e6444c07cc4791cfe44642618ff68087010c81e847701f23afa021c043038a05bc3db845d1736022c8879113094a4444a3491bd098603440058dd1087613ba0b7c1c501a216f401b91df0fea4c9c32b908703a6431a0b4c6e30e061be4883911b063e49ca07cc107009a05e409e40f1a72a3d9a068c00b01a221bc75f849301a20fa4005934b1cfd034688a84d50156444c005941d222a2a1c0bc8b3b222a002c9a58b7c811b117488a40378016057407890c701f23afc0b8911502d205bc1038fdb248e00dc1289227150d00de07890c7011a444c0b880f91d7e05a488a816f1fb6491c005815d027607141178bff0ba6445c84380d11ece00dc069944f07fe14ac888422fa17e09220b8c0f1218e0234889815d02c503e6046911301e2431c0ae80f902c7176c62e84ea8257176c5da824a81f303e40b89115011a444c0ae91f91fb61534729812281f303c4863808d222605c488a815d001608bc07c8fdb02c640f44d780730036007c0ad836d236e130c5f683a5025606321d2c08d222603c40ae90c7001601cc1b684c3003e4544976436da22a0a2622e910e82e30234889800b02e230648884171a22a03447b3815d094a22fca0e8a1a81a305c407890c701a2077c7ed81e3011a444c6e893011d7e05bc88a87c5221e13ac9a3846d223105c607890c701a2077c7ed808d222605742ed911502de48bc75f40d1811a444c07890c702ba002c9808ebf01a2092c2ed911502d205bc1448fda81a34c0475f80f1218e081c81e816106d9023604680d102e10236980808c81a302340ae922f011a03c486380d106db0e947ed428980a2077c8f740d19d7e05840b780d1207905c626b860a811b3d9c06c815d0016129c22d847308e2443c75f9119057601cc16090dd003e441c17e808d21161ee488d8799063e5282078c15d001603c475f8171207a057c144417181e23afc0ae800b02e2444c24a82538a36148a0b8c253223205c404080f11d7e057400582bb23f248bc16090dd1fb6) (q (ReplayFast.packedGroup 6 0x398c1298a3b0252297a00ac0390022431c3e291150022431c04d80431fb600dc2868045002a40f40be91c7245e4e747b38a19274607348434015a22a00e42618011218e374407382bb21ba00547b3804b11624d2200ac0431fb603fc02c809b222210ac0238011218e01f404680150f1e1e643ea808a811b026c888842b094a010c7ed850d008e024422680ff0022431c01b827702621f2404687d08123010c7ed8011218e20dc41a808d8f321f4c045c819222e05a48e0404580720044863800b008a08e49a5404580863f6c88a850d0136444401b922f1ece129452f40398022431c88780390a4a39fc046817d02c500e601c80a500863f6c81e80ff01364444887842d096a017400890c700fa03443ea88470f66226c24685590cc6011488b855d210e025c0e281d51ece00fc04580d701221e3c88382ed04aa0b446399100812f004486382050386006c8e2808c808b443c04d9111085a12d481e80a501a6114406887d5108e12342f88663113615643ed882b0f66181401c8011218e002c1058045161e440406a80d901e2443404b908715ae070a04bc32308121a5c3028011218e026c88880431fb600dc0fc855f261e51341f3874107023d9c3b9888b0096025c50086d681e3134c3c18b7e81ab071407880d5210d03c60e28011218e010c7ed808103aa1c4c7b39107007e035c04540d5806e469a022d10f0136444421684b5207a0294069845101a21f54423848d0be2198c44d87db10561f2c01c80431fb603fc02e807d006e446c3038e750d56183c34c86a722320aec86e80450f1e095412d80d5210e07e42af80f101b207149c240f1915e208400890c7001603c41ee8c0f066e0fb41c384c505d60fcc58e8c4e81e310241f3910c81b30044863820b001603c206ac05d0136444403e80431fb603fc21680450f1e0044863820b00160f0c88681ff01aa0364078c24f22ae17440bc911281b3010c7ed80450f961ecc00890c7006e07140ea812d1ece09d404840d588120f9a068c09b2222443c81e80a501a610b425a84510072010c7ed80ff00ba01f401b800b20b64c9c3ce9117210e44340408b830c0e446415d90dd008a034424688490f22096424b40d1801602045c1809b01a1034e0218fdb01fe026c888842d096a00dc0058839107a211c8ef848d20b64c9c3ce9117210e44340408b8301a30f0c73a403980863f6c75f8039014a40f407f809b2222443c21684b500ba0044863807d006e182c235846d222a44640e0911b01a2445c100905b269a1f543ee8255108e210424684510cc639d4355924901ba034c8838f67060631ca068c011218e002c05640a58136444488780a5222612947b38e7f0022431c02591c3011902b62e98b3a814b026c25091108023004406a8f6701b2444c2e080e30136444425b81f700fa12842398ebf245e11bc238845b222a44648878185058240f4883805909fa446c06885530fba215429083008023029406c809b2222010c7ed80111ece129482287b50f66497408080d1221d0046052801101b207dc04d911100863f6c085910f015a0a1492e80f11cfd042e05280110136444421580431fb6011c06c84b703ee01f401b851b01a240f48ef805901fe02d43ca882301b6441c0978ebe8133130c085934b125e0262085c21d26250406008809b2222036425b81f700fa017405687be81e3427408540ad81b6038475f8149220d029604d911101b2010c7ed800b222a11dc75f80a5210e0204086820d08ba443c26180cf07b6445404d911100863f6c06c80a5210e11dc75f810d041a043c22e910f098611d488c800b1ba24fc47fb40a58202071c2ae862720862052008c011207a02942718332814b004481e80431fb602940809087041a0452052c011207a03c488382b321ba02b405280d903ee026c88880431fb600dc005812b220222a41928259221a446c52d930d0c521fd4040807f0b7a3d1c113412b802240f40789107062e020c095911b0656443410988ab221e0526160845f223104ae04d911101b212dc0218fdb015e18a410685bd210e071c1d040f180160c7418c831f221a440488d808326190046056809b222210ac0218fdb008e03640fb807d006e03fc7dc934d02563afc1178f67025e441c18c80f12202045c1638305002249c2097c04b0566437412c87e9220103c604d911100160c7418c831f221a440488d80f1098e13c2095d1df0f5a072208bc7030df205c208ac08100160c5c06784c722360cac1928497221904360218fdb222a143410c809b222200dc81e81a101fe48bc08a8f6681b3036488a84771d7e445c22e910f021a3d9c2938248821b036488a8475021a446208ac4a5025d043606c91170432010c91785271649039e88a84752231036688b8517221e036407340f991920c9c40840d9a22e002c87540d580863f6c0e782528137026c06c80d509e903660868f6701b2431c0218fdb039e094c07c809a81ab036486381f7021a3d9c0218fdb039e094c26080d5013600dc005851b207a05bc29b410d821a444c04d81150a2e148a08ac0d9218e043488980e300863f6c01b911703ee170483b81150fdd043606c90c70136002c6e884c101f210c48de811d074a4d2a06cc09b021a444c04d84731d7e065c06c411581361f4c22d910f0a2e034488b40d981b248bc7b340d98136) (ReplayFast.packedGroup 6 0xd74391809b05f6024c76280170e1103ee4b0802525160d5407d4125929a1c8c9ee4025804a04dc0d081c711ee04941f9896107b21d9c48b4125804a04dc0d0896100fa01e40128137034227844e893bd10ce235c50881d5038e23dc09289790e7e1ddc34b8e6f07ba0f6448b823701f63fc48d98a07286a282a0eac025026e06844f085890b16430450841c7804a04dc0d089e112c22744093853f2805068613781d5034201f403c81c70aca50142c4874718aa275a0e3c07d00ee219442893db133506860d0807d00f24ef4431885b12a2071a0eac9bd0882267209bc02513da27640e4853904de045c01b88ef024e500a012c1370049071e22088e682fb09bc02541378e6604dc3378fa902fa0f640d0c441128d05f62208904826f1ccc4a7866f07b23ea44854025826e281c04e89170b0a27b40a7807900fa027c0dd809105d205f45058ecb004a1c8c6d08be3099606a20beca11017e26c209bc961013a245c03a8c7d03760f5c49e82e519325044401805306e903ae0dd858500ea01e403e807700f61dc4a3287231b3a36846a784cb03aa422407580ed0e1104be4b080fb87ae24f205fc07d00ee01eca0393c8813b0f644b040638e6619bc7d4404f809e018c176808b875204da031c023009f0bb422393c4805700741d483b706c6027c015804f04be0b0c15c82ad00c6108c93388a10e5a1c7c1e481d7268d018e0ae8a870aae027c33181c50812105c1f8809d01160f0c031409d82ba03b498981a100a204ba031c1c502ba079499582991c9e399c134926b2241013e015809f0266198c43681c5003a0ea41db836302ba1be435e86bb00c6105c4ae80f301da155c543808b009e0c2a045c40902ba027414c8e4f100e432c82681651da500ae04f868f10da00741d483b706c6057401593050e12027416186bd0d76018c20b895d025e03ec028808b2885018e30e83b8805700741b180830056027c8c8868f260a1c2435d8063082e08b41dc4063803a0edc0ae8557013e1aec161813306c60ea421180d5180638f48a880bf289e0f92015c363003a0edc0ae817d00c64f4c015406386c6007498282c3003a018c15c83b7031b01c463a417d87de340204ecb99038d018e00e83b702ba155c380402b80e20e7200ec36302ba52a49ff94b107e20074015806304ba4c14385809f049651b45ae82cb0c621c3a031c15d003a197c2ab865f02ba00744ad82110cbe00ac1b18409038a0824543856a805752c41f893ff06c6102407b824b038a21b41b38c5d09860724543916108be18241049172803b52c41f883ef27fe05746358063003a00ac17d84e70bb21c8c1b3934703f5007603193ff12b60d8c32c941d244a197c3178729031a471400e863c805705744ad817d00c631aca5883f106c600ac12e870b0276042c0fd8fff1ff60d9c0ac84cd1ff2128434a8b38805705744ad806318d616f49ff836308121b8c01586930de602745d0813b02163fac7fd900100023f3c25984a709c900ae384813b021600ac6b9920482fb31ac9ff83630d1e084c32f813b021635cc0f591bb02f9084e11881330d1e0d8c982825f0c5e32dc27486bd00e60a6c16342118276042c001420985760abc62e8a87245e3492102c557150e381a061c083010a030c06289d282a71d340a94105a72204142be41ff80660dd4a49416987ee0ea449f401182d21d3466980110da216e20fec02328a907ee09d813911c63ffa021c043083d07e620f8043084907ae6b9877083c7078c21241d592ba0f220e6c20b28d907261db941c838f0f340e0cb1f079502fe05d80bf25fe056a0d5c31513460c320d0cb992652056c47e81e482fb00ac384417987a2045a0b8ca5d02b2299a0b7cc7f180d05a605f80c50d9e0042047c393011d058e036875a8293198c14e41378462517a056c0f7015904c672e8556825f0574676412d80764aaa095c7250efd02de05d80b6825301b494741258756144208bcb9d17e9045635086491695043e6a4810d88c23872085c123020a3b42080cd0b0df903460688b3481e30f6402540e78462008a06cc95d1471035e06b8ea301c23b6a06bc0dd01b6433206ac3f1084500ae2eb85cd0055034e3b88723078d034613c8c44815706ec34d857304360b3c2428a97079902961ec8adc81370cb418840978d96427a013c027019d0226917808881230b741f783ca811b1a6c625408b80a204240ec8136809728f42208a3a808f1ce44448614808b156c1324037808a536c5b08b4318c60b4c1aa83b717823354a548036808b33740228cd50046011a022c045008f2d0c631404599ba536c5b08edd12b63364204806d06fe26fc4e18cdb008a337c947829d0d36230451483590f3e3aea022d4db16c2271479e83f71dfa1d3c5ee83d915d60dbc1b5896303d60492021c20928d900e62c28240806f102466b8cdf137e270c66d86a10c86536c5b0803719ba008c1ac93af15722d2c178820311820c6c319403799ae190c35084090e7a484c1db835507ba1b9c139846920fa336200ac58700e100462db932c8017005475f80390022431c04d911100fa010c7ed80370016011488b84b708f211dc2399119222a444c28d84c30bb640f427980ff0402045c381924901ba441a022c0151d7e141401c4015802a444c05580150022431c04d80431fb600dc0cb922f1ece))))) (q (q (q (ReplayFast.packedGroup 6 0x96004802127d6002439c89a90e6e1cec3888025147201e403e807b00ee25b44bd883107e6162485b85690d2e1b240ac94d712e901de004873913523b8451c4025801228e403b8023004a026c4fc409d8e760084326875a8137002451c8077004600840a78009298227fa03bc02114720024036875b0e723b844d4406b8eb61ce44d44063a8fa26a2012c02512b628e2012c0091472008c01089710e76009402fc64102b219343478eb5135100963ad8008804328e445d88930042009402f889300c64f3c00480230346039c48a406380ea01e403e807700f6255c1ec89130b0a06ec33787711a9e519407587231b4236742658c7d16ee42f406c83051cd1017e45d8861001201e403e895b004602fc4ed4025801227e4073889c804322ec51c80090042008c012805f00c60bb4871807513ee0fcc07482e50d8a0f2c0ee80d280c722ec012805f0012008c45c91a1109e01f403b897113ee27fc39d82e500d6018c1ee812513ca4f244d240638ef24aa4031406b92260f644ab40638d2e52fc4d4405f8012008c449807d00f6503c90593f513521a5c7ec89fe804b0024011893107ae00240118956804322ec4498a3900424f3c430807900fa009411881a313ba4ef44e74025947222ec0108893279e08c448a40219176224c11889f700424fd4a4889fe8043002403e807b24fa04a200bca6710fa4f3a004c0210012005c47d402187b2005c47f80098012258400b800907a2264a004c01700be002401083d3220a246a010c00912420f5c4a14009813601f403b8021020200241d98f888013026c03b807d020201ec7b882e105ca0eb41e18f93078a06cc16e802100c601d401285890e8e002403585bb025e131404e8f99026e137c4c883df12ed01ae3998c8d242e3a1c0678553116e17dc30f84eb181601ac126400980ee01f41d681b3038a49dc0ed81d700023d7437f8009015201f403b85bb0aa613147cd85291f310096080807d00ee026c7ce807b1ee20b8417283ad0786490c7c983c5036600840318075004a49dc0bc87470aa603ec6058135018e07b43ba8f9f09a2051c7c440fb8a06114c9d24025820201f403b809b1f3a01ec7b883ad0786490c7c981d7018e06840d78f5c8043018c04d873302be00843a1921924720f8417280fb0782200a010c15f004a018c04d873300ee01ec0b681c7004207544018f770782079424d83e116621d241bc41e5813601dc000807b09822c347b98f590b8200dc4778127022d07561e182e503ca2c3424d41c78136018c0af816d01f6127424d80cb0fd903ee03a8b3105ca3fc440184cd01f505b603c807700f6534484282e51e91057e04d8077004a0004031807d00f63dc41d683c305ca3e4c0b681a1161a3d7406381af1f3a057c20688e4835f01f403b87751f3e131c7cc85c1081a26120d0c09b00ee01f41d6807b1ee20f0c7c981b305ca018c03a85bb02f23e7493b835f018e075c7bf8f5d081e260c2c5898482db0eb4399807900fa01dc03d9243242e162434b866f0ee2075c7ae815f11da239c2b388f482bf01f403b815f02da3cec28c8f9a82f301dc03e807b1ee2495c2dd8f9f1f3a1dd40d08a0e804b040404d83ad03b60092080c0630136040406584cb02f21fb424e417980ea0b945b3827d1005040603a849b16620b9440180fb83660d2205fd3bd1391026e03a8733013602fc0bc810101f505e604980950b0a16d47d48769060e16cc1e58403019d040603a809501260404399807900fa01ec91c9095060e4e2c0bc4101a8220b941bb83cb080a04020bcc07900fa01ec91c909520f20c0c850841112fa11244c040bf813601e403e80bf0d26492c0638179134a267c4be899d280a162c4328867112e235c9e7916d1356259c1b7941082f303ec0bc8449006d05e60bc898307a2254a0bcc07900fa50142c5886510ce225c46b93cf089226044e7916d28220dbc4b540fb93120f444ab40c781f6265a05fc09b017e031c0bc81a180f201f44f789e3136e4f44426931713ad05e604d80bf018e024c04a81a102f226120d0c07500f201ec0d094110d220b94396837709d6309484b83cb035e2e0c83a85c12135068603e81a1133a3ae44d540c780f201f44f58991141e277ca02858b10ca219c44b88d722da25dc1b79411113902fe04d81c7017e26444d68a0f09b6031c1ee83df1ed625da063c58509d6024c04a807900fa01ec8599097215a0cdc3b484cb042e06a205fc0950b0a01d401c8769018e10dc2c481ff0a0e2ad40ea897d131a02fc4cb41d581f601f403d81d51356259c39f83df257507569e880bf109a4c744ba41c78b0a026c04a807d00f626144f589ef038e00e43b4843713d210d434d940f156a225c4b788d5283d071e03a857f0a12141c0ff41a180f201f403b93c9017e213442f89dc826f01e403e8077141e278c4eb93c927b210ca097c079133e27a44f589ef042a276207dc3d112c9027603e89ad136e26ac75c81bb1339026e0ee80258e6619bc3b84017804a005c02f8025002e026c85c81c90aaa14e4399866f262a027446e945b11d90276093940307b2243a04dd45d129d017e3378b12802f005c04e8916802f009403a80fb025e005c503894d0e3e2d9c34882e500bd005e09780fb07ba00942c3823f00fa01ec1f983f107da0fbc50889790e7e4aec5058ecb0d26) (ReplayFast.packedGroup 6 0x8dc0fe874d0f1216247ee811719f632945408d07046600da028c03f029e1a4402f805108460d2c36784910f0e04ac3c5405f807e08ec8118d0b216d0146040807f12be07a2010c03f047e161c010803f07e608fc2c38a57251602842d4805e807f053c05b8125007e0fcc362874d0ff6258a01fc125022a0e6c1ae902b0d2600fc1f98ac11f5601440cf41258246008c0de412393ce1ae205bc123004606f4092861b07f20fcc4189023016e39e2092c3f30246008c1fc81150eae15b40de81250252408c1aa8423039a2e1c23d41298246008c74c81bc824b048c01181bd1d32048c01181bd022a408c2b683f906aa108c0e68b870a2e1c02091c1151d860fdc357852702d1045608a807105723a0a08ac7570cc204541d482b900460d1c0de41158eae19841b194a88143390c211405384ae026a023c01518a5009e35086430bd20dfc00a8047275e04549448359118208f4446879f0ffe40a459084af01ca02d200ac06d0ebe009c00a8c14804f2334013404d8a8e00da013c01502c61ce4036928f009a32141e88026809b01b43af928f08ca269a013c06d153100560b18739002a009c0ab804d00a60fdc35782d902460f5c49a4053802a0492026c01500da1d7c947875710ba2c52013c01500da1d7c9478757028202841eb885d10d50056036928f06521d7c4d3806d0ebe14e40b18735048a0eac0ab86b51ca2069426c804d06e6014c00a82a701e60fd4013813e802b06942f282a100290496036875f251e2cba091c06d25d61d7a07cc71f1c89002600480f8822700241234111801204b2080c009127103ee004934081eb002444240eb80121e4a074c0090a15035600480f48173002405c40d380124aaa067c0091fbd03260048822818f002459940bf80121e6a05dc0091edd02d600487f8816700243c740b180121f1a054c0090169029e00487be813b0024937409b801247b2042c0092461020e00488ca80fb0024919402d805a381a03cc4e1148901de1ae8fc503c64e2c93b820480a70cec197841c80a3214c7d5403f8d8e0d34383403380660bdc17e8de2806736ec1798dbc805b001c6b9400d896e12ec25582ed006600fc28d8053001a379c6f9807705de4fbc6e1400d897612ac25b8033007e146c028802d071e003433e8b5e805b12ec25584b7007e146c028818705da014c006867d0a3a00b4941815b261602ec33b806b27363062035c423266100b6176801b0222044c98980770e61003628e84bb095612dc01f851b05da0144029800d00ee061c016806b1dc607045af402d8b1212ac25d84b7007e146c02882ed00a6003403b802d030e01e431d807d16be04441478ccf019101f61c9839728ea03241474079895612ec25b8ee3007d00b6771808500f200b400d802f02222e2424f40798df2061c941828f0f12398203bcd5d1bce0bcc6f9405386721a04175803121110146176914100a21a0438d800d1cd643ba028d14105da44ac47982ef27de43ba01fd15d0a36452c028801b0222044c28e8e1505da1cc489f803f2265014628d914b00a2146c8a58e1505da145428e807722660bcc1778f9521f601fc029814480ef147428a851b1c2a44fc19c826d051e0bac33c939b176901d6a73813a80a300c428d8e1505da145428e8051226644fc19c82eb051e19e405d906080a3007c70a82ed007f0bbc99990fa806712dc176803322a600fc03b8f9b00fe03b4028930d200a45e403c90d7010644e4177807480f3029c05880b302d6290c3d387ad104e1fd4115858d07cd0146176807700a23e6a03bc2ed05fa0bcc87f93d5227100fe25b84bb00f200cc8a984ab05da01dc03e8f9b05fa43fc130808321ae00fc3c690048107081c0cf407d8cf20ce489f808301da1f04972820d21ae42d48c3900500a30144989407785da44e417982ef1f3601d69f790fe806712ec25b8079006610c4845805588f238ca019c4bb096e01e401984ab200500ce03a84bb096e01e401986cd0c5a1a045fc8431211602140aa815718ce04745f7817b21aa0ed402a852a80eb12ec25b8fbb00f101567d7810480671a0425d84b700f210c4845858900ea2fbc02a8431010a01f401940558cfa01da019cf8317ae2fbc867803f148e041c95180550066098c1e340758cfa1a0417690a927de46f45ba80751d5d01f603e809a80ef01dc562409b88f23e8a03ec2f308f244f203dd33d082500fe0b5803e80f30bb48be914f00f23e5c17e82f321fa1c6c89b407985da4c4c00680530d0243f4177913680ef0e3c088930a807f073c01f81f70fae0f4c94f407597320e3c5e2406b872a061c5cc4063824601b4085405f8f1602bc2f04025a71203cc447402187e206cc06a81e703d21fac1e5401794da110c54840098012008403a8159002e01ac9fc8970802f002403a815900be00940108a390046005c0948063141101d651c800901ce00940108a39001201d44ff8079251d01d6012842f1471017e0128a39001201d403b802300be27fc03e868f00f627044d4407d801228e403b802312e21cec01083fc80f7002451c8077004602744b8405f94720094004802100be4a3a03cc1330c9a26a203bc07700d5018e37a806280d70024010812900da009451c89ff0dea01aa03bc273147200240108025037e018a012c0250012008451c89f9004604a450780750d71)) (q (ReplayFast.packedGroup 6 0x2d400680c18bb603dc0c08556801b02d4006800f1a6634f40028d390182181469881f5023234d402080f51a5212ac076811d09e635042e784b71a8d04666a480a3855a34ea03dc733014500360068119016a030400780050e660b34164829700f6028e2ed91d480f700146fe8e1300761db43b58db500d607d4207815d03264a7c0e8848e801b046405a80c10c0a003c002800d024a03dc27585bd0b9e01ec0ce8c3701ad01ee00284230e3a1c8c15683a72662057403d80a301ba523c3d387ad24a61fd471f8ddd1b4e374c101814a814700146f88da91b9e028c6c440f781ee47042ed84f30986419a092c733024a176c43441258236001438e8723024a189461b83a700f601aa092c0d70326037a06bc7330aae173c833400d8e66046405a81250aae176c28d800d020e04eca7181c508c200146f98e0f1b5a50dc6ae400d816a1ccc092851b0aae176c2e785bd023214e4002871d08c237cc7078e0301ae36b46bb8e1b063a0ab40fa840f02d6234407c800d0221049605a80c1001e00140c38c3701bd046605a80c1001e372c6e0811908c2370a08cc0051b7a037439986251b72146c6c2904702ca05745018da4816b02d408c80871a8904664868eac816b003c05a8d3301d711dc6e340b58182043c31284c30c0a02d427780ed01d6045600284771a7103ae23b8d35008234a2000cd6f0082000205ac0050182043c30f86250c0a35146fc8e111c6a376c06e831d1eca01043ff923b1ac2047471184b9016a03ac71885271b21043e08a8d48821b001c24740c1821a13ac0608d491c2638dc087811588ee38ca087c0051bfa35240078dcb063a176c6da810f1f76146c7138d95096e020a086c0c11a92031423b851700a90306399866080f705740028193030e34ac6b88d6f1aea40546b4400f801e0ae4060800f057201ec6a4847700aa0ae414f803d0e66146c6ca80cb0aae16f42ed8db502ca03c481a40cb800a37f406e876d0ed60574619819900d2123c82c8db480f7130c23c84751a8a146c03d80b78aa213aa03dc76d0e662a742ab85db0142104c03d813b02123904277400f9a7602dc69d803d0196045439982a300160434261866108ee381c3028d3b000a37bc06e8e0d0e3a1c8c28b851b0f0a38240da8d8b097e080400780e90396380402381ad1bc904560658005084a03dc69d84791c16043426184f308ee3c6a086c71f0e3a1ccc08c40cb819634ec06fc4611c05032e002873301a20b2c31880ca81a31ccc18040cb82ee382a062c067015e0432060c10f015f117c23c8d3e80eb11e42388d42800b28e438e8723000a0454a7e800507da28e2023c1411b15001651c8005025e0d3c1b080d1008e0a941548d3b1c1604e40a78075258e4d7409f40758e3e1c743b584571d52380c83f84670dba3812023c0d114720d3c002871f0e3a011c06280cb08ae01d431d82bf0249011e51c8723008e22cc67f4047800a03440978a39018202bc0ae83b5008e2b2c70280df027d02be06080d114720d841a78133015e16f411a804502aa0ad415f8dbf1a7604d42108dab038a4dfc1c5415581a228e4002871f0e3a352431d8e0b1bbe36d428d841501b636548588e12815f1ccc1028a87015d04ce068812f0e6604cc5658a870aae38ac23f8d44826728e4097876d046a169c09940a188f20282068ca3906c204bc002871f0e3a1ccc15382bd058218ec7058457027233fc06891d9026a08149178c3c81a304e40238acb01a104d63b687330ed604ec09a414f8e3a186206fc2b50c0a34ec0058dbf01be119c9578e030f4e187c9298f651c1904fe7058e0508fe34ea099d35d0bc103462388e04815f155c15f8e3280eb1c7c38e80af07110016399812f0cc20012022c76d29d60d4200bc21f28a900160978733000a04fc00b804506aa0f5c53a4017827e00143b687330ed6382c20a841b1c2636d41aa83a902660a9415e83b501a2377c6a48017070605ac6ca848f020e2e6403a41419a7605946d5413f8e6600140b78733000a111c9eb40478eda15445a04005825e04fc0a0803f0e3e1dac5db8005008e111c5f083d705ca2d92023c12f0282053c01f83411a26011c460879f02aa34144fd8cb082ab05040a78c011d9a00fc68b873719c230042a08e330aa22a2ca1f866919f9053e097873302ed0506326871f007e04bc09f876b176e00140a7882f1c7605041528e0a829f00fc097871f0ed604fc5db85af0d0a0e3426881479c3a051622d8e2e8283377c3088fbb1c3904de09b86a70d32348209fc12f007e056436b8e3b18f20d0409f81411a22112465d4141807e05043ec8d12828300fc63c8449197e052465e413f807e04fc35386991a421124663413f807e04dc2248cc10d42330a09bc2d71a3104d608581ea8267372c1588e0a825f0d8c51c412d88e638ba095c73318e904a669a8d3f0c22352a092cd3b024738142338e02822b0a9c15282a91a7602de23c8e0a814334b43118d308127024c04a820f06de0dc4a088b67036e24ea04fc27300e101e603c811680ff1a6c03f4081a45e47649d340038752000a03fc89511a6247a02fcefb007e3a7c6734051809e11242d2404d8a82013201fc0111471008607f80c8802300441fd94668023008401f8051013e00fc1f99023294a0042028c0210246008c01f814f07e601440ac8e730432) (q (ReplayFast.packedGroup 6 0x33203ac477006101ae38e8721028614c403d8db302ca07cc0028dfb08f238dc37c8e39063e037401e846101a6386c25c8e25008f196c7dd403b807600c4023851b01bd011e01884771c0d00ee38e87210a6200cc0188479007a000470480050e66362c6f78e0b04021be4706831f097e00ec0ae8a03008d00ee0028def01ba034a018c71d0e4200ec29885390076351c01984d7000200143999067089e130c01884e90bb6154469d8c7500ea4cc4a6a895d00d501d603680151086120a018cd2d0e66155c69d815d040201640028d39000201ec0c98d311a56038483187db24ba1e6491d80310df2352c02ec4bf01a900c60028d3900021b8c3b587070062181435b86c30c6234d418d8e3f202e0d146998d3705da4f4a018c001000a1dac3838d39157e3eec0188d41075e183425b8d350636027201dcd4700661ccc69d803b009e351428d85571a7e12ec02e80051a7200042ed8d31015e07dc6a484290df2352c06a883b08a20ab4094404f800a34e4399876b000e34ac08394e3082634a418a8d3305fa150a01dcd3b030e05ec6a280071a5500ce027803b1a5a00cc6a2851b1a7e116c6a1404f807600cc02784731c56146c2308e16809f11cc6c7403b8076013c1008e2d08e6351a027c76b000a0004111865b0286419c7dd87090e6631d401f908b084e007c01780590dc6021c6a18d471a8201d4250804f0636028c69a404f8962021405880bf1096122c027858b1971021e2398e2d1c4212dc0438dd9018e05740b0813d1af101d60028074806711bc01940758a92039469c403388ee350a000c00100ea350c2388d49170a000403a8d4308b634fc2388d490e66198430f8d4b096618142378d45014203940198d35000a0b14699851b019e34b410081f31a8e34c42e891d680eb02840198001000a1ccc2a484731bb211dc23080751c56385c71786610c0a381415c851b1b8a363c71f804124a6357c3d392af02ba05840b2809b1af10286000803b800a37dc2398d388067000401987330076021c0bb8e2e813704ec0ef8dae810f0ab47024083800a37f46e582ef1bd900ee239803a806700cc000803b010618940964083800200ec0198ac3055a048a01dc1190067000403a400f88ea11e46a240018002190400780050e660b3401983b5059205dc14b803b0eda1c7c391876b09d64d745bd84c30c62197427780ed01061a142188a2f1e06508a041c76b000a0c54399815904ce020a019c0010e6605dc00780050c820b2414b82cd00764cc42758b7b098618c42778033031900ee00081390c82003c002873302ee02d416682c9052e00ec05784c30c6202dc54e855700d64cc4050813b12ba00ce002871f0e661dac0768e6906d21a1c01981590ca1020e01986508077146c0574033800a00cc6ac8d5305de355a000c00f000a1ccc000810f0cc2181401d8d391a8a34cc22e8d3f0986189469a80412a0234a201dc00f000203ac0008733021e1984302800d0c4a11dc26180051bf2376c02095011ac10036486808680030304006800f000a1ccc000866107220b2428f803127120312000c001013602f42c4800d018202d400780050c0a03440418425058a36fc6d58def186e38348e8833b0076036c0fb831f073e1b6402380d2810702d40028133055a146c05d8dbd1b5237fc6e78d89097e469404140bb80ae037407b8da51b9a36e46c281f7097e035405d8165263503de07b84bf096e37847148041023a359a07bc0dd01ee369c6c18201019d03de06e81f7019e37846c3831f010503460028dfd1b9636d4a3b8e3b0a360c7c25f80831b29000604d80bd001a03040078005098e4cfc40d8001072203da000c4c7267e1dac19f86dd1d1618142c480b5000a1db438e87330e4203443108131024a040c0c3932b26fe0a1c076810b1ae200046b64103898e4cfc302833f016a001439180d702ba3adc2038a51078607bc417812f0206370c6d68dd51c2a12dc07a410381ba12ec0818d85019e361a081c4bb018e375c0818d9a825f00146f98d891b3e040c6fa409b817a1624006800f000a1c74399878501360e4433080d1103604961d7839301ad026e05e85890e3a1e14060800f000a1ccc07b866101a2188404d84611be5026e30280b501ba026c6d28dc31b7207dc25d831b077d026e06e85890e3a1e14263803f2a0200143b58315024a0bf46aa8d511aba0c6c12b81f70976026a092c73316d6111c5c640f7898e001416480c50c6218340188458817b0034060800f024a02f407b8b45025d04ce38e8733055a03e2097c71d1c6e1e1406880cd88c2386a05ec00d001e001439980bd019a0cfc19b833b09e60b242e786611b9237ec6ee8e391bd618140208ef91ac6199c08e8e24824b02d400780050e660dfc1c891d1058a0ebc1c985570b9e37ec6d98ddd113e364a07bc0b5000a1ccc07b81251c6e37246fd8db30cc20ab43028ddd1c7e494c3d3948f148605946be92a31b25049639982170b9e3af420340f7800a10947048217080d030605a800d001e352469880c10b9e351c05181f70e6635243308605001e34cc0028d391a6a010407a8d29096e04746a040c19a621ccc33086051a66001469c855702ba030469681f301460b1469a81931c7e34ac78f88008183001438e818702ae146421282c510361e1419d86d8816b1ccc060400d8e66) (ReplayFast.packedGroup 6 0x38247028def00160c7c25f820101ca014a014c001000a48bc6df8def001601046ad4021800e00043b6871f0e3a1ccc833801b08aa18dc22b8029135e155c2f08297052a0aac5f681348037001c002876b0e121ccc0bb8e3b1bfa38bc374828c802f000438e8733055e03e2009c001001f0b0c703400d8002066c007400985860002003c12b00120004002876d0ed600fc0038219032a0adc009801723c648bc16183151aca37f46e5848f05fa003200bc03f0002019c03683bd005e33a45498c09188e049c0ba87e11189004e34b8009002e2cdc1ee8001000e0adc0ca80ef23c601cc917801b006a0b0c15580212662498c01180130caa193401580311b8e01ec2388dc4806300140188d891ae2373c21c80b880630c740188d550882271a018c2571b321ff43fb827e802700146b28dfd1b96377c0098d9480430004002871d0e460dfc03691d3074d005e01080090002001c0ca876d0ed614e4017801717ce1ea4161810c802f14e401080090002001c15b8195000a1c743b58721002e53ac2968315061e134419c8bf0805f0ef479140218012000400382b7032a03bc34b80050e661dac2c4820b161e0c3c01087a51452005c32081590ba61c340c58176804300143b580090002001c15b80ef04162c3c1878195007e008435f83bd005e0b0c041402f807e28d42a28b6c804300143b580090002001c15b80ef04162c3c1878195007e00846fc8dc71bd20bbc1618b8f077a38ca010c009000e1744017400d946a2db40938b22800f00840068589007e1a5c00380310f4a19540ac86530b3e1adc69040318042001c0068589007e002434b8001145200c40cd82c31c6500c6000876d01120482010c00900021db43b580210336063c6bd854100560b0c247402b8caa0564329864d19ca1adc670402180021db415b808900e1003e0c78d7a801b003c006800900021db438e8721005e00ac044400f801a00240078021005f0004399819b0aad00860268e2b0b7e00dc2238ec8801f013400480010e3a1c8401087a9001e066c015c1830a61003e39985571c66018c6bd400d801200043b685e10bbe03cc0cd82b7010201c2004c00900021ccc102800f1c160084702800d1c0611bc7038517032e382462885c11b55008607984c71cad003e007845f1c05003e004800109a211c470280f309d900260078e0508e2003c70280090e66382c330861f08b6380a007c4c7000203cc27780098e66002437c8e0b05f231d435b815880130004002876d044600240068e032116145c00f91c50bc1003622d8e04801338142378e068003003423b800d000234b402780071a5605ec69d4001800a34e40008021001a14e40a1800f1a921be46a5831f00b20024262871d005616f42e980450b3634c429980e102ce07cc6a084b901920d6c07d80fd005e34ba015c00d0e66013463a4021801a11bc6a1400d801a34ec0068d4500121ccc0158d3f08b6350c2e785191a5a00040578d490df2352c25e80051a720c7c2ab815d00f6064c69880211a5500ae28b8008801b003400480050056145c6fc402b801a11cc01580090a2e38aa015c0dd08f211cc004800d099e015c2c480010e3a02b428b8e331b621be42938e351b220c7c0b281f3005616f4022859b0a66388c25c835b0192044c6d180fd005f07140e1402b8e6600ac63a400d8012162439980af001a11cc2308c751c2e173c015cfed18a1002638e8721008e14b402e804700d600ec018803300021db400485bd09d2177c23b80550df2037402b871d0e4238d418f84bf0a6205fc0478e1104061dd49c680a88013017400080330062011c02a86f9007611dc71a831f007a01ac26180610862090c017871d0f0a037402b86e30eda1c8429882b9055a371c6ed80692506513c7088d7b040600243ba80850f0204446d8812105da35840158207091101a60ae817f01d207dc6d84061a2a2015623b805480bb011c00281151bf1011e019803b00f601ac0188001000a118423c805d09ce011c6d68da91b6a146c06e86f91b0636dc100831f097e01846d2811102ba05848a8944f1ad5018623c82b91b69011e3998c75007e16f423c8461007a14e437180050ed6036c03a80470e0e387434b851b1b2a059403490350f5e07143cc807111920a7c59b80cb140a2a4a023c03d08c211e43998c7500ea139c2de807b0dc61be4043804702ba05ac15c8071038a018404d851b22a2513c6b4409b8eda36341438e0e808f07dc2de846100ae011c70f8d8d063e12fc0c380f10225021e37c803d08c211e403a81f701b613a42de8057028605940238e1f01ae0c7c25f81930222044c6bb8dc3038a073c5688d5c808f00f404384bf096e011c714408783ee03a4043831f055a3782043c1f701b6034a03ac1f701b600146fe8df30df2146c6ff8d89097e05940698005234a0ab46e7405d80620004019803b00d611e403d871d0e661c8409885570a3605740c9805d00ae00146d48db51b0635ac06e86f90402418c6db925d063e12fc04e405d80761ccc2ab819302ba00c4000803300d611e401e80050eda1dac06d81f700ba35c424786f91b020c7c25f80d280bb01ac0fb87330aae057401d87210e3a04c428d8031000200cc23c8057000a290c3d387ab0fa6418c6c48d950df201746cb406b807600c4019800100d6364c03a8e310a36)))) (q (q (ReplayFast.packedGroup 6 0x8c76c80048047001c2be4017807e005c2d0800717be30240118007022e14f45e79223118621ec26f91091a4e16240124023802e00fc0038c090046009c1188004804f001c604802312b251c40dc8004804716840038a5d0d3605241d8834107ba4a2c2058bbc803b256c002401794722eb4025801d07520012006c2310af9002600380131a3a005445d8861271e069c67491ab1971001e00280090892001c004800d00461a4400a88b9234222ec430888300da0dbc10782e528220f740d38359029a1a5c3448485277a004c01c8b7300e10036003802f007e008c34880c3004e002400a88bb10c200341b79411034e0f545748039002e53340094007805e005401f8009004e112445e836f005a00c40198007001900ce39b807e806316841e88c5a805b07c462c40279db2008a006c03f18be0026006802f192600fc64b8027191e1cdc00a88bd00460dbc03f8c91041e002484f400d805e005445d8893006200340168cf10bd600cc0098a4d059e50c46344033834631a2016c031001a00b400981a3163607c40d18b1b007e005445d88930156202a016c031001a0dbc01f80151176224c430802305da00b401989d519e617ac2438a4d009210f41678b63079a13fc5e94033802a23043cf88bb00da009c08f8ceb14ba0f447708b1a805b00c4016800d86de008c4d9801511762184441806d2822003401c81a7002e09cc00984852276180a018c06d002a22ec441807104e6299c56680e726a605c2017cb3d004600bc13980e7005b005445d806d088e00b2017c35d0d2601c418a83a9175a008403b402d9106299c529402b8af2004a011c02b0116008a015c051278900961c280128043393411f83b70896001463a401b8b0a06ec9fd850f00720244174829114ed005e13e81508023185c19a400f8a7e049c1ab400787a22f62002ca390003006c000802315cd000600d80250022008c1b280010036003c0118737000a1a4c5d68fa928aa004c3ae88b92342005c540943f006d001639b8355001e008c3ab80050caa342465a854709b647ec693858900263b042974005801e13ac0118271001e4a3c1aa81c500460bb42048ad5004251540148005194a26841768006800b023494788c310f623043cf873705da0cf472f90570d2e1a8c352802b195a44244ca80050026162410c88db052627d2015cd07213e3412002d109132a00140fb807c805323c4532826b150100860e2840902ba08dc1da841d21a645141ee80e1201a28c40fb86a5044a205c1a1400f800200844a681590b0e08fc00d80230eae003c39b928f1176207476587710052046c01691e9079e511c1398355005500b6000811b129a161c765877102b208fc0118d19188232cca2384dd04e6415c1a0802b8fbe4a2c0d5809503b20c1ca2140298002161c765894d02b24a3c45d8861047e00447d793a71786079c1aa8095034e49e494583dd0fbe40341d88f23050e162434b81370bc202645ca91fd05023442007c021004600440078d21197200040088023188e1cec4a681590eb623043cf88bb109e34742c3823f14ae0bb420484dd1cbe415c18f8341251600a400981bb05d209ec06c402989ba071424384a9088a48d2012c3d900463c52010c0231e2a0f6400dc02328f5005e000835d0d263c4c7d480138026110c00984411999004e64484471935003e0009080801b024c189400987ba0bfa003c737251e22e48d08b5b118621ec2a384e1101e1e8c82b85c90d4a163c070807c800b039411085c8800300240078001000e00143b582c30e0d0026007800700021c7c38e8733001200340098176801b003c00080170f5200343b6876b0219005e007800700021c7c38e80090036004e155863680130024007c00f000a00040068539005a06242128a38801f003429c80010eda1ccc5438c81005900360038001000a1dac006800f0e0e0aec1618013030a0abc706800b0a3600a43088e028027001c002876b001e004c383400f801a0004399800f0cc20b0c15782bb0c0a00a40c28e06801f003400380010eda1ccc3b5800f030a155c91792750a3651dc0bb8e3b1c3a05141f480b5091e07b4190400f800e000438f871d0e660082006c00700021c7c38e8733001a003c00b80219c6605dc31b82ab1c0d005e0068012801f001c006800500021dac0078706801b00340038001000a1dac01080170e0e00940039477000a1dac383873302ee051a012c0f311c1005e010800d000e0004002876b002e43c43844017800e005a010c517001b001c000871f004200ac017800d120e035c1558591004900360178007000a00040ae819b032a003471a8df91b2238c46d880ff063e12fc064402f8056008400380050ed61c1c00080f30e3e1c743998e0b02ee128c31a402b80020084015802f004a419a017c00105760b0c018802f1b7d00c600081911c0d00be00082c3005e065c703402f8002057415782c3000a109401881c5005e001c3b6876b1c1a362c70481eb001636ac18f8059040212fc02480ff04ae038406a80a701661f3499d403180021ccc391871d05860abc1d18104805f00146f7402b8c0a000401082bb000e001416182af005201bc7038dbf1c1a362c7048def0016470c25f820101ea36aa010c00700020014399876b0e12241c010866105860abc15d8605000e00146df8e0d1b16) (ReplayFast.packedGroup 5 0x1c27c801f18762a145558857178234343cb8d08800f00240068091000d009611f8237047608640098c1b0032009400f8b9e804b004c1eb8b80803f000400981c90a720d4c093844114d50066004800d000e0fbc17383ca802b002c11f802309d5002e21283550002109400582c11f6d002e000826f0002002c011802109d61bdc5e08421084a0cc40e48a37005604f40848e9700121c3c0138fbb0029002e0008023004213ac37b8bc10842109419881c50392102400c801f00523edc32082a9005610fc995801d004a1c3c013800b08e6422c7dd8fbf00b63a847788ee703ee2af40718fe28057000427581c9003a2ff428d870e805309bc00040278a2e0fac3874023975a00040e4802118b9006e5e08000802700040e4854f00261d1ca7b80788027006c01180010e8e53dc1db81c90a36004c0138000804700041db87471d36006c0a1817d0392153c08b853900ce0b04212821910fd006e000874728d600040be81c90a9e1d1c74d94f7076e006c21282c109d6009200dc001076e008c3a38e9b038a09bc204801b245e0aec15782c1001600a47c590f324d6451200dc001076e2f04011817d039200a414581d303c2004c28985171f76006c015402980021d1ca7b80278392153c275402580021b4c0b987611e0e05948354023800205f41db800104de04ec0e4854f0e8e1d940118bfd058207e2011c00104de04ec0e4854f00460a2c62e8ba48047000413781c90a9e1d1c3b282c10085005e27082da802b006c239806480273e847744007800e004c00a80170351006e00d91688043249c000401d940a220200dd16f0aba42aa009c57b0025005e2d68012802b16c4009400d8376004a004c5850025001e2808012800b246404b400380be33a2000cc751472000c0e28007001a0084a2a8409003a00040368015000a00a454740058002005445c91a1004222ec4498003000e0034a2a8023007e26cc01681a306de3b840028ce300121f3c670400590b2008c0068017024e2aac47584f70036004a001c007001a008409d8ed1001a1d5c00180048043008c0108025002e001ca454025800e00340128545143900960128737000e00347688017013e0df2012c007002e00fc9b7400d804e008c1768017007e001c1ec83d1004a2c24488857d0e6e1f7c56e853d0eba230445c879f234200340ac8b05020200742fe400d800e0032016c2830371009651c802306aa0ed401240278046005c00383d907a22c6c1aa83b515da009611b841d07da0012011c0050046009400388b528e100960028023000e0eeca384023802e001c3384017800e005c01181bc801b00340024023802e)) (q (ReplayFast.packedGroup 3 0x2c11b80130012001c001800d09c20014007801c800b0004005822d047600247db86410392001c001800d0b1614e400b821913e221e43cf801307ae13849f98873234208a400289fb08860d0420f83dd243e30b2002cb4d191e0014648400d801608fc6284003801608fc0018caf006d000e000800b046e072400380090432004c29c84e10b9221d442c800d192e110c001400d92a2110453740098002008c0048cf7045230c439f800b047e324c01b8015039214e47db84db000e162c375916f07ba146420f82a91851001e11d823f0032001c60d40098002002c11f8237039208a411d82190046004c29c80250022) (q (ReplayFast.packedGroup 2 0x2c1a003c007088e006c001800b00120014581400b8006008400984e10149002600080090d42000c01480211da2072462e813b1ff640045d286290849002600381530006004c223936e800f000c0a9801326e20004010803709c23edc320801b0006004c1ec83e315de0bd4909400587b2004a001c0011d3e) (ReplayFast.packedGroup 1 0xd88001088e1104001400180022c6a001cc57000300041db80010042000c0e4802918ba001c0028af3088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33044 : (runProg 6 (evenMask 217) (s33044,get4 s33044 0) p33044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h34 h36 h64 h84 h90 h93 h100 h102 h106 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7136 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4700,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1592 93),(R (R Z5403 u90 90) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u34 Z2576 34),(R Z6534 u28 28),(R u34 Z2576 34),(R u34 Z2576 34)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7316,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z891 84),(R Z4883 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1838 36),(R Z5642 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2761,Z6759,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z4072,(R Z7568 u28 28),(R u1 Z392 1)⟩,⟨Z1103,Z5039,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5825 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2920,Z6869,Z2920,Z2920⟩⟩,⟨⟨Z579,(R Z4431 u106 106),Z7825,Z579⟩,⟨Z1353,Z5295,Z1353,Z1353⟩,⟨(R Z2347 u125 125),Z6166,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3255,Z6987,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,Z7184,(R u65 Z25 65)⟩,⟨Z776,Z4748,Z776,Z776⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5456 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2646,Z6654,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z303 7),Z3825,Z7347,(R u7 Z303 7)⟩,⟨(R u84 Z999 84),(R Z4926 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u34 Z1925 34),(R Z5729 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2830,(R Z6783 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z452,Z4203,Z7629,Z452⟩,⟨(R u7 Z1141 7),(R Z5206 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),(R Z5861 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z595,(R (R Z4529 u102 102) u114 114),Z595,Z595⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨Z2431,Z6270,Z2431,Z2431⟩,⟨Z3337,Z7030,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7222,(R u1 Z41 1)⟩,⟨Z801,(R (R Z4793 u90 90) u114 114),Z801,Z801⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5495 u114 114),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨Z2666,Z6715,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z324 71),Z3862,Z7395,(R u71 Z324 71)⟩,⟨(R u84 Z1015 84),(R Z4949 u90 90),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2007 71),(R Z5747 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2857,Z6811,Z2857,Z2857⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4250,(R Z7690 u28 28),(R (R Z492 u90 90) u106 106)⟩,⟨Z1182,(R Z5241 u114 114),Z1182,Z1182⟩,⟨(R u36 Z2256 36),Z6006,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u57 Z3033 57),Z6915,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4562 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),(R Z5348 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2463,Z6366,Z2463,Z2463⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,Z7278,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),(R Z4851 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5609 u106 106),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6738 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z342 7),Z3984,(R Z7502 u28 28),(R u7 Z342 7)⟩,⟨(R u93 Z1054 93),(R Z5007 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u36 Z2047 36),(R (R Z5774 u106 106) u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2877,Z6835,Z2877,Z2877⟩⟩,⟨⟨Z548,(R Z4307 u90 90),(R Z7750 u28 28),Z548⟩,⟨(R u84 Z1225 84),(R Z5270 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6086,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3117,Z6955,Z3117,Z3117⟩⟩,⟨⟨Z691,Z4643,Z691,Z691⟩,⟨Z1571,(R (R Z5377 u90 90) u106 106),Z1571,Z1571⟩,⟨(R Z2504 u128 128),Z6446,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3439,Z7107,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z7161,(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z4719,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R (R Z5407 u90 90) u114 114),Z1606,Z1606⟩,⟨Z2620,(R Z6558 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3784,Z7326,Z268⟩,⟨(R Z938 u20 20),Z4888,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,(R (R Z5709 u102 102) u106 106),Z1885,Z1885⟩,⟨(R Z2769 u125 125),Z6765,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4081 u106 106),Z7583,(R u65 Z418 65)⟩,⟨Z1118,(R Z5046 u114 114),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5840 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2928 u128 128),Z6877,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z583,(R Z4447 u114 114),Z7830,Z583⟩,⟨(R Z1364 u28 28),(R Z5299 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z6190,Z2401,Z2401⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6995 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R Z7192 u28 28),(R u65 Z29 65)⟩,⟨Z782,Z4769,Z782,Z782⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z5465 u106 106),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2652,Z6670,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3829,Z7352,(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),(R Z4931 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5734 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2837,Z6793,Z2837,Z2837⟩⟩,⟨⟨Z459,(R Z4215 u106 106),Z7641,Z459⟩,⟨(R u7 Z1148 7),(R Z5212 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2234 107),Z5954,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2957 121),Z6897,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4535 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),(R (R Z5321 u90 90) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,Z6306,Z2435,Z2435⟩,⟨Z3352,Z7039,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3665,Z7227,(R u34 (R u1 Z45 1) 34)⟩,⟨Z805,(R Z4797 u90 90),Z805,Z805⟩,⟨(R u34 Z1729 34),Z5502,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2671,(R Z6721 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7423,(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z4961,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2016 71),(R Z5752 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2862,Z6817,Z2862,Z2862⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4272 u90 90) u102 102),(R Z7696 u28 28),(R Z515 u43 43)⟩,⟨(R u84 Z1209 84),Z5245,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2260 36),Z6022,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R (R Z4567 u106 106) u114 114),Z654,Z654⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5363 u90 90) u102 102) u106 106),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6390,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,Z7063,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3750,Z7284,(R Z162 u20 20)⟩,⟨(R u65 Z851 65),(R Z4855 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),(R Z5614 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2738,Z6744,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z362 71),(R Z4011 u106 106),Z7516,(R u71 Z362 71)⟩,⟨(R u93 Z1067 93),(R Z5011 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2076,(R (R Z5778 u106 106) u114 114),Z2076,Z2076⟩,⟨Z2888,(R Z6843 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z555,(R Z4329 u106 106),(R Z7754 u28 28),Z555⟩,⟨Z1232,(R Z5274 u106 106),Z1232,Z1232⟩,⟨(R Z2321 u61 61),Z6102,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3121,Z6965,Z3121,Z3121⟩⟩,⟨⟨(R Z702 u94 94),Z4659,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1578,(R (R Z5381 u90 90) u106 106),Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6478,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,Z7117,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,Z7169,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4731,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u30 Z1620 30),(R Z5412 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2632,Z6586,Z2632,Z2632⟩⟩,⟨⟨Z272,Z3801,Z7331,Z272⟩,⟨Z943,(R Z4892 u114 114),Z943,Z943⟩,⟨Z1909,(R (R Z5713 u102 102) u106 106),Z1909,Z1909⟩,⟨(R u126 Z2807 126),(R Z6769 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4097 u114 114),(R Z7591 u28 28),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),(R (R Z5197 u90 90) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2216 107),(R Z5853 u114 114),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z587,Z4459,Z7845,Z587⟩,⟨Z1372,Z5303,Z1372,Z1372⟩,⟨Z2415,Z6218,Z2415,Z2415⟩,⟨Z3321,(R Z7000 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7203,(R u65 Z33 65)⟩,⟨Z790,(R Z4778 u114 114),Z790,Z790⟩,⟨(R u65 Z1698 65),(R Z5470 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6690,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3837,Z7381,(R u7 Z315 7)⟩,⟨(R u84 Z1007 84),Z4936,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),(R (R Z5738 u102 102) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,Z6799,Z2848,Z2848⟩⟩,⟨⟨Z464,(R Z4231 u114 114),(R Z7651 u28 28),Z464⟩,⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2238 107),Z5970,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6901,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z626,(R Z4547 u102 102),Z626,Z626⟩,⟨(R u84 Z1429 84),(R Z5325 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2440 107),Z6334,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3372,(R Z7043 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z7241,(R u65 Z66 65)⟩,⟨Z809,(R Z4803 u106 106),Z809,Z809⟩,⟨(R Z1791 u43 43),(R (R Z5598 u102 102) u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u36 Z2678 36),Z6728,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z334,Z3882,(R Z7446 u28 28),Z334⟩,⟨Z1030,Z4984,Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R Z5765 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2866,Z6824,Z2866,Z2866⟩⟩,⟨⟨Z522,(R (R Z4276 u90 90) u106 106),Z7718,Z522⟩,⟨(R u84 Z1215 84),(R Z5261 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2275 107),Z6042,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6927,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4583 u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5368 u90 90) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2487,(R Z6410 u28 28),Z2487,Z2487⟩,⟨Z3418,Z7075,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3757,Z7289,(R u84 Z184 84)⟩,⟨Z859,(R Z4861 u106 106),Z859,Z859⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5626 u114 114),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6749,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4025 u114 114),(R Z7525 u28 28),(R u71 Z366 71)⟩,⟨(R u30 Z1078 30),(R Z5017 u106 106),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2080 u102 102),(R Z5783 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6847 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z564,(R Z4347 u114 114),(R Z7761 u28 28),Z564⟩,⟨(R u121 Z1276 121),(R Z5286 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6126,Z2332,Z2332⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6976,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4675 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),(R Z5394 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2518 57),Z6498,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,Z7123,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7176,(R u65 Z20 65)⟩,⟨Z758,(R Z4741 u106 106),Z758,Z758⟩,⟨Z1640,(R Z5416 u90 90),Z1640,Z1640⟩,⟨Z2642,Z6638,Z2642,Z2642⟩⟩,⟨⟨(R Z295 u102 102),Z3808,Z7339,(R Z295 u102 102)⟩,⟨Z958,Z4897,Z958,Z958⟩,⟨(R Z1920 u102 102),(R Z5725 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2826,Z6775,Z2826,Z2826⟩⟩,⟨⟨Z436,Z4116,(R Z7595 u28 28),Z436⟩,⟨(R u7 Z1132 7),(R (R Z5202 u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2222 107),(R Z5857 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z591,(R (R Z4514 u102 102) u106 106),Z591,Z591⟩,⟨Z1379,Z5308,Z1379,Z1379⟩,⟨(R Z2427 u43 43),Z6234,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3326,Z7022,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7215,(R u1 Z37 1)⟩,⟨Z797,(R Z4786 u90 90),Z797,Z797⟩,⟨(R u36 (R u34 Z1714 34) 36),(R Z5488 u114 114),(R u36 (R u34 Z1714 34) 36),(R u36 (R u34 Z1714 34) 36)⟩,⟨Z2662,Z6706,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),Z3858,Z7388,(R u71 Z319 71)⟩,⟨(R u84 Z1011 84),(R Z4945 u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1993 7),(R (R Z5742 u102 102) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,Z6805,Z2853,Z2853⟩⟩,⟨⟨(R Z488 u106 106),Z4239,Z7674,(R Z488 u106 106)⟩,⟨(R u71 Z1171 71),(R Z5236 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z6906,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,(R Z4552 u102 102),Z632,Z632⟩,⟨Z1439,(R Z5344 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2446 107),Z6350,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7245,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R Z4828 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5604 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2697,Z6733,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z338 7),(R Z3934 u106 106),Z7481,(R u7 Z338 7)⟩,⟨(R Z1048 u29 29),Z4989,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u36 Z2035 36),(R Z5770 u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2873,(R Z6829 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4292 u90 90) u114 114),Z7729,(R u107 Z538 107)⟩,⟨(R u84 Z1221 84),(R Z5265 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨(R (R Z3092 u58 58) u64 64),Z6934,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4623,Z683,Z683⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5372 u90 90) u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2495,Z6430,Z2495,Z2495⟩,⟨Z3427,Z7094,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3761,Z7301,(R u7 (R u1 Z205 1) 7)⟩,⟨Z882,(R Z4866 u106 106),Z882,Z882⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z5638 u114 114),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2749,Z6753,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z370 71),Z4056,(R Z7530 u28 28),(R u71 Z370 71)⟩,⟨(R u30 Z1084 30),Z5031,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2089 57),(R Z5788 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2910,Z6864,Z2910,Z2910⟩⟩,⟨⟨Z574,Z4363,Z7783,Z574⟩,⟨(R u30 Z1294 30),Z5291,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2342 u125 125),Z6150,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6980,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4683 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R Z5399 u90 90),Z1588,Z1588⟩,⟨(R u121 Z2548 121),Z6518,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,(R Z7131 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7158,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1594 93),(R (R Z5404 u90 90) u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6542 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),Z4884,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1843 36),Z5645,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2764,Z6760,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R Z4077 u102 102),Z7571,(R u1 Z398 1)⟩,⟨Z1105,(R Z5042 u114 114),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5827 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2923,Z6870,Z2923,Z2923⟩⟩,⟨⟨Z580,Z4439,Z7826,Z580⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z6174,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3257,Z6988,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7186,(R u65 Z26 65)⟩,⟨Z777,Z4749,Z777,Z777⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5457 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2647,Z6658,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z304 7),Z3826,Z7348,(R u7 Z304 7)⟩,⟨(R u84 Z1000 84),(R Z4927 u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1928,(R Z5731 u102 102),Z1928,Z1928⟩,⟨Z2833,Z6786,Z2833,Z2833⟩⟩,⟨⟨Z453,(R Z4212 u102 102),(R Z7633 u28 28),Z453⟩,⟨(R u7 Z1143 7),(R Z5207 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2230 107),(R Z5862 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z596,(R (R Z4530 u102 102) u114 114),Z596,Z596⟩,⟨Z1391,(R (R Z5316 u90 90) u102 102),Z1391,Z1391⟩,⟨(R u107 Z2432 107),Z6278,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3339,Z7032,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3658,Z7223,(R u34 (R u1 Z42 1) 34)⟩,⟨Z802,(R Z4794 u90 90),Z802,Z802⟩,⟨(R u36 (R u34 Z1724 34) 36),(R Z5496 u114 114),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨Z2667,Z6716,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z325 71),Z3863,Z7407,(R u71 Z325 71)⟩,⟨(R u84 Z1016 84),(R Z4950 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2010 71),(R Z5749 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2858,Z6812,Z2858,Z2858⟩⟩,⟨⟨Z493,(R Z4263 u90 90),(R Z7691 u28 28),Z493⟩,⟨(R Z1203 u20 20),Z5242,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2257 36),Z6010,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u121 Z3045 121),Z6916,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z647,(R Z4563 u106 106),Z647,Z647⟩,⟨(R u93 Z1487 93),(R Z5349 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2472,Z6374,Z2472,Z2472⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,Z7279,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R Z4852 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),(R Z5610 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2719,Z6741,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R Z3988 u90 90),Z7507,(R u7 Z343 7)⟩,⟨Z1056,(R Z5008 u102 102),Z1056,Z1056⟩,⟨(R u36 Z2049 36),(R (R Z5775 u106 106) u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2878,Z6838,Z2878,Z2878⟩⟩,⟨⟨Z550,(R Z4308 u90 90),(R Z7751 u28 28),Z550⟩,⟨(R u84 Z1226 84),(R (R Z5271 u106 106) u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6090,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3118 u128 128),Z6957,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z693,Z4647,Z693,Z693⟩,⟨Z1572,(R (R Z5378 u90 90) u106 106),Z1572,Z1572⟩,⟨(R Z2505 u128 128),Z6450,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3441,Z7113,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,Z7162,(R u1 Z13 1)⟩,⟨(R u71 Z740 71),Z4723,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1608 30),(R Z5409 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2623,(R Z6562 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z269,Z3786,Z7327,Z269⟩,⟨(R Z940 u20 20),(R Z4889 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R (R Z5710 u102 102) u106 106),Z1893,Z1893⟩,⟨(R Z2770 u125 125),Z6766,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4083 u106 106),Z7584,(R u65 Z421 65)⟩,⟨Z1121,Z5053,Z1121,Z1121⟩,⟨Z2140,(R Z5842 u114 114),Z2140,Z2140⟩,⟨(R Z2929 u128 128),Z6879,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z584,(R Z4448 u114 114),Z7837,Z584⟩,⟨(R Z1365 u28 28),(R Z5300 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z6194 u28 28),Z2404,Z2404⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6996 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,Z7198,(R u65 Z30 65)⟩,⟨Z783,Z4771,Z783,Z783⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z5466 u106 106),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2655,Z6674,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),Z3830,(R Z7357 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1004 84),Z4933,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z5735 u102 102),Z1977,Z1977⟩,⟨Z2838,Z6794,Z2838,Z2838⟩⟩,⟨⟨Z460,(R Z4216 u106 106),(R Z7645 u28 28),Z460⟩,⟨(R u7 Z1149 7),Z5214,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2235 107),Z5958,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4539 u102 102),Z621,Z621⟩,⟨Z1426,(R Z5322 u90 90),Z1426,Z1426⟩,⟨Z2437,(R Z6310 u28 28),Z2437,Z2437⟩,⟨Z3353,Z7040,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7233,(R u65 Z62 65)⟩,⟨Z806,(R Z4798 u90 90),Z806,Z806⟩,⟨(R u34 Z1732 34),Z5505,(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R u36 Z2672 36),Z6724,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z331 71),Z3875,Z7430,(R u71 Z331 71)⟩,⟨(R u84 Z1021 84),(R Z4980 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2018 71),(R Z5761 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z6818,Z2863,Z2863⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4273 u90 90) u106 106),Z7712,(R Z517 u43 43)⟩,⟨Z1210,Z5246,Z1210,Z1210⟩,⟨Z2261,Z6026,Z2261,Z2261⟩,⟨(R u121 Z3055 121),Z6921,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4571 u106 106),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5365 u90 90) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2482,Z6394,Z2482,Z2482⟩,⟨Z3413,Z7064,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z178,Z3752,Z7285,Z178⟩,⟨(R u65 Z853 65),(R Z4856 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),(R Z5615 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6746,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4012 u106 106),Z7518,(R u71 Z363 71)⟩,⟨Z1072,(R Z5014 u106 106),Z1072,Z1072⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5779 u106 106),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2897,(R Z6844 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z557,(R Z4331 u106 106),(R Z7757 u28 28),Z557⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨Z2323,Z6110,Z2323,Z2323⟩,⟨(R u126 Z3204 126),Z6966,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4663,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u29 29),(R Z5390 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2512 57),Z6482,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,(R Z7118 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,Z7172,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4734,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5413 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2634,Z6594,Z2634,Z2634⟩⟩,⟨⟨Z287,Z3803,Z7332,Z287⟩,⟨(R u84 Z947 84),(R Z4893 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,(R (R Z5714 u102 102) u106 106),Z1911,Z1911⟩,⟨(R u126 Z2813 126),Z6772,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4099 u114 114),(R Z7592 u28 28),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),(R (R Z5198 u90 90) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2217 107),(R Z5854 u114 114),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z588,Z4463,Z7847,Z588⟩,⟨Z1373,Z5304,Z1373,Z1373⟩,⟨Z2417,Z6222,Z2417,Z2417⟩,⟨Z3322,Z7003,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7204,(R u65 Z34 65)⟩,⟨Z791,Z4782,Z791,Z791⟩,⟨(R u65 Z1701 65),(R Z5471 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6694,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3840,Z7383,(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R (R Z4941 u90 90) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R (R Z5739 u102 102) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2849,Z6800,Z2849,Z2849⟩⟩,⟨⟨Z467,(R Z4232 u114 114),Z7667,Z467⟩,⟨(R u71 Z1165 71),Z5219,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2239 107),Z5974,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6903,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4548 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1430,(R Z5326 u90 90),Z1430,Z1430⟩,⟨Z2441,Z6338,Z2441,Z2441⟩,⟨Z3373,Z7046,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,Z7242,(R u65 Z67 65)⟩,⟨Z810,Z4806,Z810,Z810⟩,⟨(R u107 Z1802 107),(R Z5600 u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u36 Z2680 36),Z6730,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z335 7),Z3883,(R Z7448 u28 28),(R u7 Z335 7)⟩,⟨(R Z1044 u29 29),(R Z4985 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),(R Z5767 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,Z6825,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z523 107),(R Z4283 u90 90),Z7719,(R u107 Z523 107)⟩,⟨Z1217,(R (R Z5262 u102 102) u114 114),Z1217,Z1217⟩,⟨(R u107 Z2278 107),Z6046,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,(R Z4584 u106 106),Z679,Z679⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5369 u90 90) u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2489,Z6414,Z2489,Z2489⟩,⟨Z3422,Z7078,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3758,Z7290,(R Z189 u100 100)⟩,⟨Z864,(R (R Z4862 u106 106) u114 114),Z864,Z864⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5630,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R Z2745 u61 61),Z6750,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4032,(R Z7526 u28 28),(R u71 Z367 71)⟩,⟨Z1079,(R Z5018 u106 106),Z1079,Z1079⟩,⟨(R Z2081 u100 100),(R Z5785 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2905,Z6849,Z2905,Z2905⟩⟩,⟨⟨(R Z571 u28 28),Z4352,(R Z7764 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z6130 u28 28),Z2334,Z2334⟩,⟨Z3211,Z6977,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z710 7),(R Z4676 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1583 93),(R Z5396 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2525 57),Z6506,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3471,Z7124,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7177,(R u65 Z21 65)⟩,⟨Z765,Z4744,Z765,Z765⟩,⟨Z1649,(R Z5437 u114 114),Z1649,Z1649⟩,⟨Z2643,Z6642,Z2643,Z2643⟩⟩,⟨⟨(R Z296 u102 102),Z3818,Z7340,(R Z296 u102 102)⟩,⟨Z969,Z4900,Z969,Z969⟩,⟨(R Z1921 u102 102),(R (R Z5726 u102 102) u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2827,Z6778,Z2827,Z2827⟩⟩,⟨⟨Z440,(R Z4191 u90 90),(R Z7596 u28 28),Z440⟩,⟨(R u7 Z1135 7),(R Z5203 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2224 107),(R Z5858 u114 114),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z592,(R (R Z4515 u102 102) u106 106),Z592,Z592⟩,⟨Z1386,Z5309,Z1386,Z1386⟩,⟨(R u107 Z2428 107),Z6242,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3328,Z7023,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7216,(R u1 Z38 1)⟩,⟨Z798,(R (R Z4788 u90 90) u102 102),Z798,Z798⟩,⟨(R u36 (R u34 Z1715 34) 36),Z5491,(R u36 (R u34 Z1715 34) 36),(R u36 (R u34 Z1715 34) 36)⟩,⟨Z2663,Z6710,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),Z3859,Z7390,(R u71 Z320 71)⟩,⟨(R u84 Z1012 84),(R (R Z4946 u90 90) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1995 7),(R Z5743 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z6806,Z2854,Z2854⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4240,Z7678,(R (R Z489 u90 90) u106 106)⟩,⟨(R u71 Z1172 71),(R Z5237 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2253 36),(R Z5990 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4557 u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1440 84),(R Z5345 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2451,Z6354,Z2451,Z2451⟩,⟨Z3380,Z7050,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,Z7247,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z819 1),(R Z4832 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5605 u102 102),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u84 Z2699 84),Z6735,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3950 u114 114),Z7484,(R u7 Z339 7)⟩,⟨(R Z1049 u29 29),(R (R Z5002 u102 102) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2041 36),(R Z5771 u106 106),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2874,Z6832,Z2874,Z2874⟩⟩,⟨⟨Z540,(R Z4297 u90 90),(R Z7736 u28 28),Z540⟩,⟨Z1222,(R Z5266 u102 102),Z1222,Z1222⟩,⟨Z2306,(R Z6062 u28 28),Z2306,Z2306⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6939,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z685,(R Z4627 u114 114),Z685,Z685⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5374 u90 90) u106 106),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2498,Z6434,Z2498,Z2498⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z7307,(R u7 (R u1 Z206 1) 7)⟩,⟨Z884,(R Z4867 u106 106),Z884,Z884⟩,⟨(R u36 Z1835 36),(R Z5639 u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2755,(R Z6754 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z386,(R Z4059 u90 90),Z7546,Z386⟩,⟨(R u30 Z1087 30),(R Z5036 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2093 57),(R Z5817 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2911,Z6865,Z2911,Z2911⟩⟩,⟨⟨Z575,Z4367,Z7792,Z575⟩,⟨(R u30 Z1305 30),(R Z5292 u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2344 u125 125),Z6154,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6981,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4684 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R Z5400 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2550 121),Z6522,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,Z7159,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4711,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1595 93),(R (R Z5405 u90 90) u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,Z7321,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),Z4886,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1871,Z5646,Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z6762,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4079 u102 102),Z7574,(R u1 Z405 1)⟩,⟨Z1108,(R Z5043 u114 114),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5838 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2925 u128 128),Z6874,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z581,Z4443,Z7828,Z581⟩,⟨(R Z1362 u28 28),Z5297,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2384 126),Z6178,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6990,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,Z7187,(R u65 Z27 65)⟩,⟨Z779,Z4750,Z779,Z779⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5458 u102 102) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2649,Z6662,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z3827,Z7349,(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),Z4929,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u34 Z1931 34),(R (R Z5732 u102 102) u114 114),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2834,Z6789,Z2834,Z2834⟩⟩,⟨⟨Z454,(R Z4213 u106 106),Z7638,Z454⟩,⟨(R u7 Z1145 7),Z5209,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2232 107),Z5866,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z597,(R (R Z4531 u102 102) u114 114),Z597,Z597⟩,⟨Z1392,(R (R Z5317 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u107 Z2433 107),Z6294,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3341,Z7037,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7225,(R u1 Z43 1)⟩,⟨Z803,(R Z4795 u90 90),Z803,Z803⟩,⟨(R u36 (R u34 Z1725 34) 36),(R Z5497 u114 114),(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨Z2668,Z6719,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z326 71),Z3864,Z7411,(R u71 Z326 71)⟩,⟨(R u84 Z1017 84),(R Z4951 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),(R Z5750 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2859,Z6813,Z2859,Z2859⟩⟩,⟨⟨Z499,(R (R Z4269 u90 90) u102 102),(R Z7692 u28 28),Z499⟩,⟨(R Z1205 u20 20),Z5243,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z6014,Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4564 u106 106),Z652,Z652⟩,⟨(R u93 Z1490 93),(R Z5350 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6382,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3388,Z7057,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,Z7281,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z4853 u102 102) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1824 36),(R (R Z5611 u106 106) u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2731,Z6742,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z344 7),Z3999,Z7508,(R u7 Z344 7)⟩,⟨(R u93 Z1058 93),(R Z5009 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2054,(R (R Z5776 u106 106) u114 114),Z2054,Z2054⟩,⟨Z2884,(R Z6841 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z551,(R Z4311 u90 90),(R Z7752 u28 28),Z551⟩,⟨(R u84 Z1227 84),(R Z5272 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6094,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3119 u128 128),Z6959,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4651 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1574 u29 29),(R (R Z5379 u90 90) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2506 u128 128),(R Z6454 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3443,Z7114,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3522,Z7166,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4724,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1609 30),(R Z5410 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2626,(R Z6566 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3789,Z7328,Z270⟩,⟨(R Z941 u20 20),(R Z4890 u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R (R (R Z5711 u102 102) u106 106) u114 114),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6767,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4084 u106 106),(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),(R Z5193 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u34 Z2151 34),Z5844,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z2930 u128 128),Z6880,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z585,Z4455,Z7839,Z585⟩,⟨(R Z1366 u28 28),(R Z5301 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,Z6206,Z2409,Z2409⟩,⟨Z3317,(R Z6997 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3612,Z7200,(R u65 Z31 65)⟩,⟨Z787,(R Z4774 u106 106),Z787,Z787⟩,⟨(R u1 Z1672 1),(R (R Z5467 u106 106) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6678,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z3833,Z7365,(R u7 Z312 7)⟩,⟨(R u84 Z1005 84),Z4934,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1981 7),(R Z5736 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z6795,Z2839,Z2839⟩⟩,⟨⟨Z461,Z4221,(R Z7648 u28 28),Z461⟩,⟨(R u71 Z1158 71),Z5215,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2236 107),Z5962,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2962 121),Z6899,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z624 u29 29),(R Z4543 u102 102),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1427,(R Z5323 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2438 107),Z6322,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3355,Z7041,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z7234,(R u65 Z63 65)⟩,⟨Z807,Z4800,Z807,Z807⟩,⟨(R u34 Z1737 34),Z5506,(R u34 Z1737 34),(R u34 Z1737 34)⟩,⟨(R u36 Z2674 36),Z6726,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z332 71),Z3880,Z7437,(R u71 Z332 71)⟩,⟨(R u84 Z1022 84),(R Z4981 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2019 71),(R (R Z5762 u106 106) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,Z6822,Z2864,Z2864⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4274 u90 90) u106 106),Z7713,(R Z518 u43 43)⟩,⟨Z1212,(R (R Z5258 u102 102) u106 106),Z1212,Z1212⟩,⟨(R u36 Z2262 36),Z6030,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6925,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z657,(R Z4573 u106 106),Z657,Z657⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5366 u90 90) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2484,Z6398,Z2484,Z2484⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3754,Z7286,(R u84 Z179 84)⟩,⟨(R u65 Z854 65),(R Z4857 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1828 36),(R Z5616 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6747,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4019,Z7520,(R u71 Z364 71)⟩,⟨Z1076,(R (R Z5015 u106 106) u114 114),Z1076,Z1076⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5780 u106 106),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6845 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4339,(R Z7759 u28 28),Z559⟩,⟨(R u57 Z1239 57),(R Z5276 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z6114,Z2325,Z2325⟩,⟨(R u126 Z3205 126),Z6967,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4667,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1580 93),(R (R Z5391 u90 90) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2515 57),Z6486,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3449,Z7121,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7174,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R Z4735 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R Z5414 u90 90),Z1637,Z1637⟩,⟨Z2635,Z6630,Z2635,Z2635⟩⟩,⟨⟨Z290,Z3805,Z7337,Z290⟩,⟨(R u84 Z950 84),Z4894,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,(R (R Z5715 u102 102) u106 106),Z1914,Z1914⟩,⟨(R (R Z2821 u102 102) u114 114),Z6773,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4107,(R Z7593 u28 28),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),(R Z5200 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2219 107),(R Z5855 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z589,Z4464,Z7849,Z589⟩,⟨Z1375,Z5305,Z1375,Z1375⟩,⟨(R Z2423 u43 43),Z6226,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7209,Z35⟩,⟨Z794,Z4783,Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5472 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6698,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z317 7),Z3841,Z7384,(R u7 Z317 7)⟩,⟨(R u84 Z1009 84),(R (R Z4942 u90 90) u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1990 7),(R (R Z5740 u102 102) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨Z477,Z4236,Z7668,Z477⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2240 107),Z5978,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3018,Z6904,Z3018,Z3018⟩⟩,⟨⟨Z629,(R Z4549 u102 102),Z629,Z629⟩,⟨(R u84 Z1437 84),(R (R Z5341 u90 90) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2443,Z6342,Z2443,Z2443⟩,⟨Z3375,Z7047,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z7243,(R u65 Z69 65)⟩,⟨Z811,(R Z4807 u114 114),Z811,Z811⟩,⟨(R u107 Z1805 107),(R Z5601 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u36 Z2683 36),Z6731,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z336 7),Z3884,(R Z7450 u28 28),(R u7 Z336 7)⟩,⟨Z1046,Z4986,Z1046,Z1046⟩,⟨Z2024,(R (R Z5768 u106 106) u114 114),Z2024,Z2024⟩,⟨Z2869,Z6827,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z526 107),(R Z4286 u90 90),Z7723,(R u107 Z526 107)⟩,⟨(R u84 Z1219 84),(R Z5263 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2287,Z6050,Z2287,Z2287⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6930,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z680,(R Z4585 u106 106),Z680,Z680⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5370 u90 90) u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2491,Z6422,Z2491,Z2491⟩,⟨Z3424,Z7080,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z7295,Z194⟩,⟨Z869,(R Z4863 u106 106),Z869,Z869⟩,⟨(R u36 (R u34 Z1832 34) 36),(R Z5632 u114 114),(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨Z2746,Z6751,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z368 71),Z4035,(R Z7527 u28 28),(R u71 Z368 71)⟩,⟨(R u30 Z1081 30),(R Z5019 u106 106),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5786 u106 106),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2907,Z6854,Z2907,Z2907⟩⟩,⟨⟨(R Z572 u28 28),Z4355,(R Z7768 u28 28),(R Z572 u28 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5288,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,Z6134,Z2336,Z2336⟩,⟨Z3231,Z6978,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),(R Z4677 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,(R (R Z5397 u90 90) u114 114),Z1585,Z1585⟩,⟨(R u121 Z2544 121),Z6510,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z7125,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7182,(R u65 Z22 65)⟩,⟨Z769,(R Z4745 u114 114),Z769,Z769⟩,⟨(R Z1653 u94 94),Z5439,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2644,Z6646,Z2644,Z2644⟩⟩,⟨⟨(R Z297 u102 102),Z3823,Z7341,(R Z297 u102 102)⟩,⟨(R u84 Z997 84),Z4901,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1922 u102 102),(R Z5727 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2828,Z6779,Z2828,Z2828⟩⟩,⟨⟨Z443,(R Z4192 u90 90),Z7612,Z443⟩,⟨(R u7 Z1137 7),(R Z5204 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2225 107),(R Z5859 u114 114),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z593,(R Z4523 u102 102),Z593,Z593⟩,⟨Z1388,Z5310,Z1388,Z1388⟩,⟨Z2429,Z6246,Z2429,Z2429⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3647,(R Z7217 u28 28),(R u34 (R u1 Z39 1) 34)⟩,⟨Z799,(R (R Z4789 u90 90) u106 106),Z799,Z799⟩,⟨(R u34 Z1718 34),Z5492,(R u34 Z1718 34),(R u34 Z1718 34)⟩,⟨Z2664,Z6713,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z321 71),Z3860,Z7391,(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),(R Z4947 u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),(R Z5744 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z6807,Z2855,Z2855⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4247,Z7683,(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5994,Z2254,Z2254⟩,⟨(R u57 Z3029 57),Z6912,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4559 u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1443 u90 90),(R (R Z5346 u90 90) u114 114),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2454,Z6358,Z2454,Z2454⟩,⟨Z3382,Z7051,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R Z7252 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z4834,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 (R u34 Z1820 34) 36),(R Z5606 u102 102),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R u84 Z2701 84),Z6736,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z340 7),Z3975,(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨(R u93 Z1051 93),(R Z5005 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u36 Z2042 36),(R Z5772 u106 106),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2875,Z6833,Z2875,Z2875⟩⟩,⟨⟨Z546,(R Z4299 u90 90),(R Z7748 u28 28),Z546⟩,⟨Z1223,(R Z5267 u102 102),Z1223,Z1223⟩,⟨Z2310,Z6074,Z2310,Z2310⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6940,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z687,Z4635,Z687,Z687⟩,⟨Z1553,(R (R Z5375 u90 90) u106 106),Z1553,Z1553⟩,⟨(R Z2501 u128 128),Z6438,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3430,Z7102,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z7308,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z885 u20 20),Z4878,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1836 36),(R Z5640 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2757,Z6757,Z2757,Z2757⟩⟩,⟨⟨Z387,(R Z4060 u90 90),Z7548,Z387⟩,⟨Z1088,Z5037,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5823 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2914,Z6867,Z2914,Z2914⟩⟩,⟨⟨Z577,(R Z4427 u102 102),Z7819,Z577⟩,⟨(R (R Z1312 u28 28) u58 58),Z5293,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6158,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6982 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4688 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),(R Z5401 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2551 121),Z6526,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3500,(R Z7133 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7160,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z4715,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1604,(R (R Z5406 u90 90) u114 114),Z1604,Z1604⟩,⟨Z2619,(R Z6554 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z247,Z3780,(R Z7322 u28 28),Z247⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨Z1879,Z5649,Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z6763,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4080 u102 102),(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨Z1112,(R Z5044 u114 114),Z1112,Z1112⟩,⟨(R u121 Z2126 121),(R Z5839 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2926 u128 128),Z6876,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z582,(R Z4445 u114 114),Z7829,Z582⟩,⟨(R Z1363 u28 28),(R Z5298 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6182,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6994 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,Z7188,(R u65 Z28 65)⟩,⟨Z780,(R Z4768 u90 90),Z780,Z780⟩,⟨Z1659,(R Z5463 u102 102),Z1659,Z1659⟩,⟨Z2651,Z6666,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3828,Z7351,(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),Z4930,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u34 Z1937 34),(R Z5733 u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2836,Z6791,Z2836,Z2836⟩⟩,⟨⟨Z456,(R Z4214 u106 106),Z7639,Z456⟩,⟨(R u7 Z1146 7),(R Z5211 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),Z5869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R Z4532 u102 102) u114 114),Z599,Z599⟩,⟨Z1393,(R Z5320 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2434 107),Z6298,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3663,Z7226,(R u34 (R u1 Z44 1) 34)⟩,⟨Z804,(R Z4796 u90 90),Z804,Z804⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z5498 u114 114),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u36 Z2669 36),Z6720,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R Z7413 u28 28),(R u71 Z329 71)⟩,⟨(R u84 Z1018 84),(R Z4955 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2013 71),(R Z5751 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2860,Z6814,Z2860,Z2860⟩⟩,⟨⟨Z514,(R (R Z4271 u90 90) u102 102),(R Z7693 u28 28),Z514⟩,⟨(R Z1207 u20 20),Z5244,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2259 36),Z6018,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6919,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z653,(R (R Z4566 u106 106) u114 114),Z653,Z653⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5351 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6386,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7283,Z141⟩,⟨(R u65 Z849 65),(R Z4854 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),(R Z5613 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z6743,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4007 u102 102),Z7510,(R u71 Z361 71)⟩,⟨(R u93 Z1064 93),(R Z5010 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2064,(R (R Z5777 u106 106) u114 114),Z2064,Z2064⟩,⟨Z2885,(R Z6842 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z553,(R Z4327 u102 102),(R Z7753 u28 28),Z553⟩,⟨Z1228,(R Z5273 u106 106),Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),Z6098,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4656,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1577 u29 29),(R (R Z5380 u90 90) u106 106),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2507,Z6466,Z2507,Z2507⟩,⟨Z3445,Z7116,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z7168,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4727,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5411 u90 90),Z1614,Z1614⟩,⟨Z2630,Z6574,Z2630,Z2630⟩⟩,⟨⟨Z271,Z3800,Z7330,Z271⟩,⟨(R Z942 u20 20),(R Z4891 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R (R Z5712 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u126 Z2800 126),Z6768,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4091,(R Z7590 u28 28),(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),(R Z5195 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5852,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6881,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z586,Z4456,Z7844,Z586⟩,⟨Z1370,(R Z5302 u114 114),Z1370,Z1370⟩,⟨Z2411,Z6214,Z2411,Z2411⟩,⟨Z3319,(R Z6999 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7202,(R u65 Z32 65)⟩,⟨Z788,Z4777,Z788,Z788⟩,⟨(R u1 Z1677 1),(R Z5468 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2657,Z6682,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z3835,Z7378,(R u7 Z314 7)⟩,⟨(R u84 Z1006 84),Z4935,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1984 7),(R Z5737 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2847,(R Z6796 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z462,Z4222,(R Z7650 u28 28),Z462⟩,⟨(R u71 Z1161 71),(R Z5216 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2237 107),Z5966,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4544 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1428 84),(R Z5324 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2439 107),Z6330,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7236,(R u65 Z64 65)⟩,⟨Z808,(R Z4802 u102 102),Z808,Z808⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨Z2677,Z6727,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z333 71),Z3881,Z7440,(R u71 Z333 71)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5763 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2865,Z6823,Z2865,Z2865⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4275 u90 90) u106 106),Z7714,(R Z519 u43 43)⟩,⟨(R u84 Z1213 84),(R Z5260 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2274 107),Z6038,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z3057 121),Z6926,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,(R Z4575 u106 106),Z663,Z663⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5367 u90 90) u102 102) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2485,Z6406,Z2485,Z2485⟩,⟨Z3417,(R Z7072 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3756,Z7288,(R u84 Z181 84)⟩,⟨(R u65 Z856 65),(R Z4858 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 (R u34 Z1829 34) 36),Z5625,(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6748,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4023,(R Z7524 u28 28),(R u71 Z365 71)⟩,⟨Z1077,(R Z5016 u106 106),Z1077,Z1077⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5782 u106 106),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6846 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z561,Z4343,(R Z7760 u28 28),Z561⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5285,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨(R u93 Z1581 93),(R Z5393 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2516 57),(R Z6494 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3469,Z7122,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7175,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R Z4740 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R Z5415 u90 90),Z1638,Z1638⟩,⟨Z2640,Z6634,Z2640,Z2640⟩⟩,⟨⟨Z294,Z3806,Z7338,Z294⟩,⟨(R u84 Z952 84),Z4895,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1919 u102 102),(R (R Z5716 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,Z6774,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4115,(R Z7594 u28 28),(R u65 Z431 65)⟩,⟨Z1129,(R Z5201 u90 90),Z1129,Z1129⟩,⟨(R u107 Z2220 107),(R Z5856 u114 114),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z590,Z4467,Z7851,Z590⟩,⟨Z1377,Z5307,Z1377,Z1377⟩,⟨(R Z2426 u43 43),Z6230,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3325,Z7018,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7211,(R u1 Z36 1)⟩,⟨Z796,(R Z4784 u90 90),Z796,Z796⟩,⟨(R u65 Z1704 65),(R Z5482 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z6702,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),Z3854,Z7387,(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),(R Z4944 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R (R Z5741 u102 102) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,Z6802,Z2852,Z2852⟩⟩,⟨⟨(R Z487 u90 90),Z4237,Z7669,(R Z487 u90 90)⟩,⟨(R u71 Z1169 71),Z5221,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2241 107),Z5982,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3019 57),Z6905,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4551 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1438 84),(R (R Z5342 u90 90) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2444 107),Z6346,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,Z7244,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4809,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5602 u102 102) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2688 u20 20),Z6732,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z3885,Z7475,(R u7 Z337 7)⟩,⟨(R Z1047 u29 29),Z4987,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2030,(R Z5769 u106 106),Z2030,Z2030⟩,⟨Z2872,Z6828,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4291 u90 90) u114 114),Z7726,(R u107 Z529 107)⟩,⟨(R u84 Z1220 84),(R Z5264 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6054,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨Z682,(R Z4587 u106 106),Z682,Z682⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5371 u90 90) u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2493,Z6426,Z2493,Z2493⟩,⟨Z3425,Z7091,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,Z7300,(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,(R Z4865 u106 106),Z873,Z873⟩,⟨(R u36 (R u34 Z1833 34) 36),Z5636,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨Z2748,Z6752,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z369 71),Z4043,(R Z7529 u28 28),(R u71 Z369 71)⟩,⟨Z1082,(R Z5020 u106 106),Z1082,Z1082⟩,⟨Z2083,(R Z5787 u106 106),Z2083,Z2083⟩,⟨Z2908,Z6863,Z2908,Z2908⟩⟩,⟨⟨Z573,Z4359,Z7780,Z573⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5290,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨(R (R Z3232 u61 61) u64 64),Z6979,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,(R Z5398 u90 90),Z1586,Z1586⟩,⟨(R u121 Z2547 121),Z6514,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,Z7127,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7183,(R u65 Z23 65)⟩,⟨Z771,Z4746,Z771,Z771⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5454 u102 102) u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2645,Z6650,Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z3824,Z7342,(R Z298 u102 102)⟩,⟨(R u84 Z998 84),Z4903,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,(R Z5728 u102 102),Z1923,Z1923⟩,⟨Z2829,Z6781,Z2829,Z2829⟩⟩,⟨⟨Z450,Z4194,Z7619,Z450⟩,⟨(R u7 Z1139 7),(R Z5205 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),(R Z5860 u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z594,(R Z4527 u102 102),Z594,Z594⟩,⟨Z1389,Z5311,Z1389,Z1389⟩,⟨Z2430,Z6250,Z2430,Z2430⟩,⟨Z3335,Z7026,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7221,(R u1 Z40 1)⟩,⟨Z800,(R Z4792 u90 90),Z800,Z800⟩,⟨(R u34 Z1720 34),(R Z5494 u114 114),(R u34 Z1720 34),(R u34 Z1720 34)⟩,⟨Z2665,Z6714,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z3861,Z7394,(R u71 Z322 71)⟩,⟨(R u84 Z1014 84),(R Z4948 u90 90),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1997 7),(R Z5746 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,(R Z6808 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4248,Z7684,(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z6002,Z2255,Z2255⟩,⟨(R u57 Z3031 57),Z6913,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4561 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),(R Z5347 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2459,(R Z6362 u28 28),Z2459,Z2459⟩,⟨Z3384,Z7052,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R Z7254 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R (R Z4849 u102 102) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5607 u102 102),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u84 Z2710 84),Z6737,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z341 7),Z3976,Z7497,(R u7 Z341 7)⟩,⟨Z1053,(R (R Z5006 u102 102) u114 114),Z1053,Z1053⟩,⟨Z2044,(R Z5773 u106 106),Z2044,Z2044⟩,⟨Z2876,Z6834,Z2876,Z2876⟩⟩,⟨⟨Z547,(R Z4300 u90 90),(R Z7749 u28 28),Z547⟩,⟨Z1224,(R Z5269 u106 106),Z1224,Z1224⟩,⟨Z2313,Z6082,Z2313,Z2313⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6942,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z689,Z4639,Z689,Z689⟩,⟨Z1560,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1560,Z1560⟩,⟨(R Z2503 u128 128),Z6442,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3437,Z7103,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,Z7309,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z887 u20 20),Z4879,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1837 36),(R Z5641 u114 114),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2758,Z6758,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z4071,Z7553,(R u1 Z389 1)⟩,⟨(R u30 Z1090 30),Z5038,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2102 57),(R Z5824 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2916,Z6868,Z2916,Z2916⟩⟩,⟨⟨Z578,(R Z4428 u102 102),Z7823,Z578⟩,⟨Z1341,Z5294,Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z6162,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3254,Z6986,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z722 7),(R Z4691 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),(R Z5402 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2556 u114 114),Z6530,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3501,(R Z7135 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33044 ok33044)
