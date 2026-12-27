import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s40353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 87971467575444) (lf 8633995044390051610648) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228341803) (lf 1026922976333529146) (lf 4228341803) (lf 4228341803)) (node (lf 6376087639) (lf 7674593214670058078230) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 7896125283639350624284) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1035947769116541018) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1044936279357980704) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 918828890037256236) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 7305676339897124077576) (lf 114362968260748) (lf 114362968260748)) (node (lf 7449747505) (lf 7674737340853250474026) (lf 7449747505) (lf 7449747505))) (node (node (lf 7896026205551422750854) (lf 1035947770123173978) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450157) (lf 981883681256456244) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 8781343810401557757964) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 8560181067388035842110) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 1035911484024815640) (lf 10805829783) (lf 10805829783)) (node (lf 434221) (lf 963882478497087564) (lf 434221) (lf 434221)) (node (lf 1585320401457250336) (lf 1044917583901917206) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139271) (lf 819738698689216519) (lf 139271) (lf 139271)) (node (lf 125906229502117) (lf 963856090218020892) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399685) (lf 7674476113383164837896) (lf 5436399685) (lf 5436399685)) (node (lf 66527500755045) (lf 972874287541518372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 1026919677798285323) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 981879284820557868) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 7305766411889671651336) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 118759067516976) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507017) (lf 1053967664244621323) (lf 119307280507017) (lf 119307280507017)) (node (lf 6863008549520194945170) (lf 7822257256844736544822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 909828289194442764) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490073) (lf 1044957166320730180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 8486276978811053899804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309471) (lf 8412679184486756958292) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 972874286870429722) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 810733698323546123) (lf 1302663) (lf 1302663)) (node (lf 11879637157) (lf 6862999537914772619308) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 8781325793804024987656) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 101166210383910) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108257235077) (lf 100063611633675) (lf 117108257235077) (lf 117108257235077)) (node (lf 96768634470540) (lf 8486322028001467220020) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750395921) (lf 7674755336560062316552) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 1071961177267748926) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 963870383869182006) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076770979996205891734) (lf 1044953870201847820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260711) (lf 8781695128555888640080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 7896026204447548293148) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8412697199984778100822) (lf 5033746499) (lf 5033746499)) (node (lf 15571132580) (lf 7674584212968361459744) (lf 15571132580) (lf 15571132580))) (node (node (lf 5436088337) (lf 810742494416699399) (lf 5436088337) (lf 5436088337)) (node (lf 12416589961) (lf 8412535047308448284716) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173398221003) (lf 8560009900915381501960) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 909391) (lf 8560226090190170095654) (lf 909391) (lf 909391))) (node (node (lf 84022336846697872777953286) (lf 1053954470104891399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 8412634130898297126964) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 828743704692031500) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 118761215950928) (lf 3227907) (lf 3227907))) (node (node (lf 981886983818403986) (lf 8486313005409049673752) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361651925158) (lf 8633995063081749282874) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 891794094777991188) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3440973) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 8634031073187070640152) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8634103149472806371386) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 7305703369191469744150) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148056227) (lf 8633995046589074866204) (lf 12148056227) (lf 12148056227)) (node (lf 6912860231) (lf 125352379449440) (lf 6912860231) (lf 6912860231)) (node (lf 135805726941383) (lf 936836688792551456) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 837768490630152203) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 8412670155297269645356) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 7674638242969750470664) (lf 1695823) (lf 1695823)) (node (lf 202317522141232) (lf 999917875941326890) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 18143619768329) (lf 119854821228555) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 981883682867068980) (lf 1466419) (lf 1466419)) (node (lf 14497259730) (lf 972867688861040652) (lf 14497259730) (lf 14497259730)) (node (lf 3260687) (lf 1044953873557291070) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 1026904285978066968) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 981896877006602316) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 8560181045397803286550) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 954846689523597323) (lf 253963) (lf 253963)) (node (lf 1368103) (lf 8634058096983858167836) (lf 1368103) (lf 1368103)) (node (lf 5436399625) (lf 7305577260705321746440) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 1044936279626416164) (lf 8121032807) (lf 8121032807))) (node (node (lf 83417800140907063963435012) (lf 1053941277911760948) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251149) (lf 94566053838892) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 8560145008904202862600) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 972891880533131312) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394325) (lf 128650914381835) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387137825643986964) (lf 8633913996089433210934) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 1044936278015803404) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293467) (lf 8560226107782356140102) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 10625756950164750401552) (lf 7527082315773431414812) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564857) (lf 8634058127770183745620) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 936849887898239002) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 954848888546885639) (lf 1695903) (lf 1695903)) (node (lf 12416589991) (lf 8043591158634331406380) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 828747002958528520) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 118759605190694) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 981886979388424203) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 7822257255745224917044) (lf 3288719403) (lf 3288719403)) (node (lf 14027440332) (lf 8781587002582412951560) (lf 14027440332) (lf 14027440332)) (node (lf 206716307161192) (lf 14497022020) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 8043555118842196099096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 1026920777310273590) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564376788) (lf 7305631310497920057364) (lf 14564376788) (lf 14564376788)) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (node (lf 11476967587) (lf 8633895967397272535068) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1035945568885276758) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 828755800662294560) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 828759099600830600) (lf 7822257251347178405932) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 7010501413119470108680) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 8781695105466144456742) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834835) (lf 116554675683335) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 8043735278220454035508) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7453151215494289850380) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 122060287705182) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 7822257240352062128152) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 954865382027067450) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 972891878654083092) (lf 120410684874907) (lf 120410684874907)) (lf 3277119)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 6375612447) (lf 8412679151501408124952) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 8043735291414593568844) (lf 104466155454634) (lf 104466155454634)) (node (lf 1004422578034032798) (lf 909828289865531414) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 112711552835717) (lf 112159246352395) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436579) (lf 8412670146501176623132) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 1053967665184194660) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 972886381901168672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 954862082686615563) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 963864884700430380) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 891813890416492552) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 909828291610361904) (lf 974899) (lf 974899))) (node (node (lf 88520954929301) (lf 126452897726560) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 98964100350004) (lf 12550840499) (lf 12550840499)) (node (lf 14497259668) (lf 828755799320117260) (lf 14497259668) (lf 14497259668)) (node (lf 3227925) (lf 1044943972181000260) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 14966841503) (lf 6715389547731715719196) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 112158239883340) (lf 4228309023) (lf 4228309023)) (node (lf 7181492323) (lf 999917874599149590) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 1026904286984699928) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 1053928081825988636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7046995977) (lf 6051207670890045292552) (lf 7046995977) (lf 7046995977)) (node (lf 991337) (lf 7674737337554715590692) (lf 991337) (lf 991337))) (node (node (lf 117108257235091) (lf 98964099989515) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020201997) (lf 1035922480349102124) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 999873890375729160) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1071975470382039088) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428072601) (lf 6862891440528599253016) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167217918100) (lf 918834387595395126) (lf 101167217918100) (lf 101167217918100)) (node (lf 122609976631495) (lf 7674737324360576057356) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 8781695123058330501190) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 88521223381137) (lf 810733701276532764) (lf 88521223381137) (lf 88521223381137)) (node (lf 12416589985) (lf 1053958868151566420) (lf 12416589985) (lf 12416589985)) (node (lf 1603338648727339044) (lf 1071957876719599642) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1140957193) (lf 85770967449628) (lf 1140957193) (lf 1140957193)) (node (lf 15637880999) (lf 8633886968994110799916) (lf 15637880999) (lf 15637880999)) (node (lf 129206375243971) (lf 6051252706886319079432) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139946) (lf 891803990382641190) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7822230220957885309074) (lf 1053944574500093963) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3154468903) (lf 8412553066105004310580) (lf 3154468903) (lf 3154468903)) (node (lf 14027440272) (lf 8781695088973470040072) (lf 14027440272) (lf 14027440272)) (node (lf 7449862207) (lf 936857586492899398) (lf 7449862207) (lf 7449862207))) (node (node (lf 102814874558611) (lf 774702706844860440) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 1035927977907241014) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564376728) (lf 828755799856988180) (lf 14564376728) (lf 14564376728)) (lf 3178801))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 12013854883) (lf 7896044218846057807900) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064261315) (lf 1053959968602800214) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407277777123) (lf 972874287273082912) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940553) (lf 94564442800135) (lf 14026940553) (lf 14026940553)) (node (lf 1044936280432230536) (lf 8412553061706957799468) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495239061920104516) (lf 972867688592605192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407344877774) (lf 909828291207708714) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 118209782161559) (lf 1053958868151468039) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 8634031088580233429044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8559955859918876213260) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1071978769453793374) (lf 3178761) (lf 3178761))) (node (node (lf 2214830101) (lf 8412553050711841521688) (lf 2214830101) (lf 2214830101)) (node (lf 1515703) (lf 954865383637680186) (lf 1515703) (lf 1515703)) (node (lf 120410617757850) (lf 828747003898052630) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 4228112407) (lf 8412697165899917639704) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 8634031101774372962380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1004422578034032798) (lf 1044936278686892054) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 918828891648401540) (lf 702645106632753159) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056197) (lf 8043744272225569259548) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 6272523563778688778248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 999917875270238240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 98962489376775) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 981879283209945132) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 999900281473581064) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 1044936280431722544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929289) (lf 9060679776) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388643) (lf 8634112153373526245428) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907479) (lf 828759097855049740) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277079) (lf 999913472794427460) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 18143888220177) (lf 7895981168451274506268) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819325087) (lf 1035940072535146572) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 972867689800564762) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 83571944390680) (lf 1187975) (lf 1187975)) (node (lf 12282355879) (lf 1026906485001322524) (lf 12282355879) (lf 12282355879)) (node (lf 1477237857751449608) (lf 7305586267904576503816) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 61030076801099) (lf 999917875538673700) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 86321931657349) (lf 100064618610742) (lf 86321931657349) (lf 86321931657349)) (node (lf 95119232770189) (lf 7822239241346715402292) (lf 95119232770189) (lf 95119232770189)) (node (lf 663631) (lf 972886380290555912) (lf 663631) (lf 663631)) (node (lf 7986798679) (lf 936853188446388286) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 8412417942723020161048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30239992635415) (lf 8634031089679745056822) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 972888579582279692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 1044953874765250640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 725166411895472272) (lf 810733702887145500) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 104465954111648) (lf 1026937271326900308) (lf 104465954111648) (lf 104465954111648)) (node (lf 15571132642) (lf 7674755346455666966554) (lf 15571132642) (lf 15571132642))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 2214731785) (lf 2214731785)) (node (lf 15637815461) (lf 7822239236948668891180) (lf 15637815461) (lf 15637815461)) (node (lf 129207314800843) (lf 720650711733633032) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7674737338654227218470) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 112156629106699) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 7822338320538517733428) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 6051198665889813790732) (lf 6107603027) (lf 6107603027)) (node (lf 210014103650366) (lf 1071965575314260038) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120409073868947) (lf 7896017195049270280216) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 8043699252721969889338) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 118759605043220) (lf 52232909840411) (lf 52232909840411)) (lf 3309873))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 8338730055520019054755) (lf 8486340029205837201436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 119854821277786) (lf 6778626117) (lf 6778626117)) (node (lf 131407277777095) (lf 909828290536620064) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252833928) (lf 1026915279751708683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58827831894059) (lf 7822338316140471222316) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920055308) (lf 7305658325498614562824) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407076245678) (lf 1044936280029069354) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6715326495144419672198) (lf 1035945568885194763) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1369121227842879504) (lf 8412679166894570913844) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 972859992279531532) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 118760007041086) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 7822338305145354944536) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 963872582892437562) (lf 12416622745) (lf 12416622745)) (node (lf 6510338139) (lf 828752501456273430) (lf 6510338139) (lf 6510338139)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 87971467575436) (lf 918817894920978456) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228341787) (lf 1035930175722487866) (lf 4228341787) (lf 4228341787)) (node (lf 6376087631) (lf 972868789043773462) (lf 6376087631) (lf 6376087631))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 918820092333621276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 1053962167626055770) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 1071957877122252832) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3422740499) (lf 94567060668460) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 7896161321232462676012) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 828759097586614280) (lf 114362968260748) (lf 114362968260748)) (node (lf 7047094321) (lf 8560181056392919564330) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253401) (lf 1035947767908483083) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 8412697181293080428596) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 828750301761896460) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 972891881472655422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 12819112095) (lf 1053925882802733080) (lf 12819112095) (lf 12819112095)) (node (lf 434205) (lf 8412697194487219961932) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 1071939182068793366) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253969) (lf 819738698689216523) (lf 253969) (lf 253969)) (node (lf 125905692565637) (lf 981870487116922908) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047012421) (lf 972854494452875272) (lf 7047012421) (lf 7047012421)) (node (lf 7047274597) (lf 936849888569327652) (lf 7047274597) (lf 7047274597))) (node (node (lf 46732801155093) (lf 1035926879402246196) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055131661) (lf 1026915279752134700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7674701293364533772296) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7674737344151785357360) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007063) (lf 1053968763756265483) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482805) (lf 837769592691966006) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 936849886958714892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195163) (lf 1071984262045827140) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 8633850931400998748188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 860289795624386718) (lf 963886876543598676) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 101165405077530) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 837755296490422283) (lf 1433735) (lf 1433735)) (node (lf 12416508069) (lf 7527082324569524437036) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 5903651732698609958920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 891813892429758502) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136316053) (lf 918836583665713163) (lf 117110136316053) (lf 117110136316053)) (node (lf 95119165653132) (lf 8633895980591412068404) (lf 95119165653132) (lf 95119165653132)) (node (lf 794705) (lf 972891877848776712) (lf 794705) (lf 794705)) (node (lf 16577650871) (lf 108863999754308) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 6715389545532692463640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 8412697182392592056374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061472918) (lf 828744804740546580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309863) (lf 1044957173837004894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 3422871587) (lf 8043600157037493141532) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 8486484176279750525014) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 972867690203217952) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 810742494416699403) (lf 5436219409) (lf 5436219409)) (node (lf 15637881009) (lf 8633895976193365557292) (lf 15637881009) (lf 15637881009)) (node (lf 1053962173263995074) (lf 6125057697579801018376) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 909359) (lf 8781587019075087368230) (lf 909359) (lf 909359))) (node (node (lf 84023517438318590189256710) (lf 1053954470104891403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 8486421107193269551156) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 7010429357724455305228) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 999913478834339920) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621714) (lf 8633886957998994522136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651925142) (lf 918836586618650682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 936830091722784788) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522871)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 2214846491) (lf 954846691940007960) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 1026922977675739194) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 972874286601994262) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552868493) (lf 83571943604235) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369281699) (lf 918820093944234012) (lf 15369281699) (lf 15369281699)) (node (lf 6912925767) (lf 126451891093600) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 1044923081460056096) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 918833285130780679) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 8634031084182186917932) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 972874285662470152) (lf 5436465227) (lf 5436465227)) (node (lf 202317119488048) (lf 855785096081817648) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 18143619751945) (lf 125351037239303) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 1026919677798645812) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708308) (lf 828753600296828940) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293455) (lf 936857579513495620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 1035911485232824344) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 1026932871938179148) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 8781541974282720559126) (lf 7181475939) (lf 7181475939))) (node (node (lf 385035) (lf 963853892201398296) (lf 385035) (lf 385035)) (node (lf 10846928735012479320070) (lf 981870488727535644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047012361) (lf 7674512142180183867400) (lf 7047012361) (lf 7047012361)) (node (lf 8121032805) (lf 1071957877390688292) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980732527781374738436) (lf 1053941275965161483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 8634103141776224976940) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 891787497708224520) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 8560226095687728234544) (lf 991351) (lf 991351))) (node (node (lf 119307280490633) (lf 6346382606463792283672) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973740181) (lf 7822338321638029361206) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1071957875780075532) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326235) (lf 999917877820375110) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 7822230220953321111580) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819243169) (lf 981901275053113428) (lf 12819243169) (lf 12819243169)) (node (lf 55531981545509) (lf 118759605092378) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 954848888546885643) (lf 1695919) (lf 1695919)) (node (lf 11879637129) (lf 810742497369554988) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 7010456377123196321800) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 999900283486847014) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283269) (lf 1026922976333217799) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719399) (lf 7896044232040197341236) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 999917873659625480) (lf 114912791199888) (lf 114912791199888)) (node (lf 25233924214) (lf 122058139484228) (lf 25233924214) (lf 25233924214))) (node (node (lf 87421711769747) (lf 774702705234247704) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 1053942375477149750) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647448) (lf 7674566191972782178324) (lf 119311374647448) (lf 119311374647448)) (lf 3244331))) (node (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 819740902141902876) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 117655798022230) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 7305676353091263610912) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940557) (lf 981879282806915079) (lf 14026940557) (lf 14026940557)) (node (lf 1044936280432230564) (lf 7896044227642150830124) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921869) (lf 738665110243147784) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 828759099868315690) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 116557293027412) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 954862083492184116) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 127557845844072) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 7896044216647034552344) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 8412670162993851039802) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 8191291198819703324692) (lf 122060489244874) (lf 122060489244874)) (lf 3309887)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 2080595991) (lf 8634040080386325397528) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 954875277631717452) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177982622) (lf 936849887629803542) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 112711552966797) (lf 117656804573195) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148121765) (lf 8486457122796149047324) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 1053968764695822438) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 8560181050895361425440) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 963869282075574283) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 8412679162496524402732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 909828288926007304) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 936849889374634032) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 126450683084811) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 972870987395973132) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 118760812396612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 6862963500321660567580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 8486529206778466173004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459491) (lf 1044953870872936470) (lf 7181459491) (lf 7181459491))) (node (node (lf 647199) (lf 1035911486239457304) (lf 647199) (lf 647199)) (node (lf 11745419427) (lf 85769960816668) (lf 11745419427) (lf 11745419427)) (node (lf 7047094281) (lf 828744803935240200) (lf 7047094281) (lf 7047094281)) (node (lf 15638257893) (lf 972886382169604132) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516339626131) (lf 918834384642424839) (lf 99516339626131) (lf 99516339626131)) (node (lf 11068262641749675245580) (lf 1053936878858616876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 1044909887320522760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974951) (lf 8781695110963702595632) (lf 974951) (lf 974951))) (node (node (lf 119309428007049) (lf 7526974227183351070744) (lf 119309428007049) (lf 119309428007049)) (node (lf 99517749035156) (lf 954863183003811894) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804653068487) (lf 972886380558991372) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 972891882277961802) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3506539) (lf 73735) (lf 73735)) (node (lf 10805813401) (lf 8412526031313100505116) (lf 10805813401) (lf 10805813401)) (node (lf 1515697) (lf 116556286394452) (lf 1515697) (lf 1515697)) (node (lf 1603336999258325028) (lf 891797393312874522) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 85768349646859) (lf 2214731789) (lf 2214731789)) (node (lf 15637733513) (lf 810742498980167724) (lf 15637733513) (lf 15637733513)) (node (lf 129207314784459) (lf 6125039683181291503624) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 936839987327434790) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7822230218758660702340) (lf 102262634921995) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 8486340042399976734772) (lf 4228243499) (lf 4228243499)) (node (lf 14027423888) (lf 5534689831825006821388) (lf 14027423888) (lf 14027423888)) (node (lf 210014640652382) (lf 118760544862278) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 6862999526919656341528) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 1053942376416755766) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564360344) (lf 828759098391920660) (lf 14564360344) (lf 14564360344)) (lf 3211569))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 5704818755) (lf 1026940568519573594) (lf 5704818755) (lf 5704818755)) (node (lf 128108608643271) (lf 855785095008075808) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 94567060471852) (lf 11879587985) (lf 11879587985)) (node (lf 1044936280432214152) (lf 8486340038001930223660) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12248998395249496195084) (lf 828753600028393480) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407344877742) (lf 936849888971980842) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 1053958868151468043) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 954862085102796852) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 1071984267011932264) (lf 3211529) (lf 3211529))) (node (node (lf 2214830093) (lf 8486340027006813945880) (lf 2214830093) (lf 2214830093)) (node (lf 12416639129) (lf 8043744288718243676218) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 828750302432985110) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 8486484142194890063896) (lf 6375596055) (lf 6375596055)) (node (lf 483381) (lf 954875279242330188) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 1071957876451164182) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453732493) (lf 774702701744422919) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369412773) (lf 963856088607408156) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 828739306377019400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 1044953871544025120) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 98965106982964) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 8412697176895033917484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 1044936277747367944) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1071957878195994672) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349911) (lf 8053850123) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388627) (lf 1035926878395613236) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 972874285930905612) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293463) (lf 1044949469739221060) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 8043555121041219354652) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292335) (lf 1053954471044661324) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 828753601236353050) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 83570936971275) (lf 1302673) (lf 1302673)) (node (lf 15503581351) (lf 1035913684256079900) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857751433224) (lf 7674521149379438624776) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 61030076604459) (lf 828755801064947750) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339658901) (lf 1026920777309929483) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390243469) (lf 8043600170231632674868) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 8191246156226359771144) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 118760007991358) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 8486204919017992585240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 954863184614424630) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 972891878117212172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162407) (lf 1071975472529522768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (node (lf 1335331) (lf 6863008536317934354460) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8634112170965712289876) (lf 1597507) (lf 1597507)) (node (lf 127558718603428) (lf 972891879056736282) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 3288473609) (lf 1053928081825431559) (lf 3288473609) (lf 3288473609)) (node (lf 12416491657) (lf 7896026213243641315372) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 7305631303900850290696) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 972886382303821862) (lf 7449960551) (lf 7449960551))) (node (node (lf 30238247673875) (lf 1026932871938015239) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 7896125296833490157620) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 6124985642184786214924) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 936859785516154954) (lf 3162371) (lf 3162371))) (node (node (lf 837756402579759250) (lf 8043591147639215128600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802505322663) (lf 918836585008037946) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 1044936278552674324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351717) (lf 8633913981795782049820) (lf 1351717) (lf 1351717)) (node (lf 5167947781) (lf 8486529214475047567450) (lf 5167947781) (lf 5167947781)) (node (lf 131407277777063) (lf 936849888300892192) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 8043699245025388494892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7674593206973476683784) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 1071957877793341482) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 1053959967663112203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 8486466143189543338036) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 6272586616372495335436) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 1044939574134472766) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 7896125281440327368728) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 8412697184591615311930) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 972867689532129302) (lf 6510338135) (lf 6510338135)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 86321998758028) (lf 8412670144302153367576) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576050203) (lf 1053944574500405306) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054863) (lf 828755799991205910) (lf 6376054863) (lf 6376054863))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348923200854310916) (lf 8412634117704157593628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1035953265466703968) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7305766425083811184672) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 94566053412875) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 8043735273822407524396) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758972044) (lf 792708305771692040) (lf 13758972044) (lf 13758972044)) (node (lf 202317522337872) (lf 972891880130478122) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 8486484157588052852788) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 7305631306099873546252) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211535) (lf 8560226103384309628990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 14966595743) (lf 83570937561112) (lf 14966595743) (lf 14966595743)) (node (lf 368669) (lf 8486484170782192386124) (lf 368669) (lf 368669)) (node (lf 193520556703776) (lf 7674737329858134196246) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 385041) (lf 837753097467133959) (lf 385041) (lf 385041)) (node (lf 125906229436549) (lf 8412697168098940895260) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294601) (lf 828743704423596040) (lf 4765294601) (lf 4765294601)) (node (lf 8121032807) (lf 118759605174308) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801187861) (lf 1035926877187244043) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 1035922479141093420) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 972881982243979272) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 972886382974910512) (lf 1728691) (lf 1728691))) (node (node (lf 88520954912905) (lf 126452897874022) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187621) (lf 8412553067204515938358) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 118759604977676) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244315) (lf 972891882009526342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884652048) (lf 774704905868115996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819308721) (lf 981901273442500692) (lf 12819308721) (lf 12819308721)) (node (lf 15772442787) (lf 891813891624452122) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695879) (lf 918820090991050759) (lf 1695879) (lf 1695879)) (node (lf 11208532105) (lf 7822230229749414133804) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 6051225685288554807304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 909828290939273254) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626117) (lf 954865381221548043) (lf 99516339626117) (lf 99516339626117)) (node (lf 96768634421388) (lf 819754096281436212) (lf 96768634421388) (lf 96768634421388)) (node (lf 663569) (lf 8191291192222633558024) (lf 663569) (lf 663569)) (node (lf 135805122822326) (lf 111063023042628) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 85232590831888008332066826) (lf 6862963498122637312024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512780695877238806) (lf 8634058111277509328950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326247) (lf 1071978771601277022) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677795333) (lf 3391859) (lf 1677795333) (lf 1677795333)) (node (lf 6644097059) (lf 819740900531290140) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 981902374564741206) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 828753601639006240) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 837764092583575559) (lf 9731940489) (lf 9731940489)) (node (lf 15637815433) (lf 819749698234925100) (lf 15637815433) (lf 15637815433)) (node (lf 1053962173398212802) (lf 6272631650169745866760) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960551) (lf 999917875672891430) (lf 7449960551) (lf 7449960551))) (node (node (lf 84023517546408279848181766) (lf 112158239719435) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11745452199) (lf 8633995059783214399540) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 666609715228344332) (lf 14430150867) (lf 14430150867)) (node (lf 3285391) (lf 1044949475108126800) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 810731503863889944) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 7896161328929044070458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 7674737328758622568468) (lf 122610245066907) (lf 122610245066907)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 2214846487) (lf 8043744270026546003992) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1035930176930496570) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 101165136642070) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 95118293049477) (lf 85770966892555) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517413499043) (lf 8043735265026314502172) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 128650914381920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7453376406470775062560) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 918833285130780683) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 954857687056285740) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 855785093397463048) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 101166881472560) (lf 974947) (lf 974947))) (node (node (lf 1261025489527685128) (lf 125353386082400) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959873587) (lf 1035926877187604532) (lf 3959873587) (lf 3959873587)) (node (lf 118761551708308) (lf 7453232280287582666764) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 118760543928388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819095703) (lf 1053925883742339096) (lf 12819095703) (lf 12819095703)) (node (lf 4228341791) (lf 1035940071327137868) (lf 4228341791) (lf 4228341791)) (node (lf 6778806339) (lf 972891878788300822) (lf 6778806339) (lf 6778806339))) (node (node (lf 647179) (lf 83571944194072) (lf 647179) (lf 647179)) (node (lf 10847144907794593103878) (lf 1026906483659112476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094341) (lf 972858892499451912) (lf 7047094341) (lf 7047094341)) (node (lf 860261) (lf 936838887815807012) (lf 860261) (lf 860261))) (node (node (lf 86321931657363) (lf 98964099989511) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055082509) (lf 1026915281094344748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 936823494653018120) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 999917876343980080) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007061) (lf 6641530511643681980440) (lf 119309428007061) (lf 119309428007061)) (node (lf 99517816152213) (lf 918834385984782390) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 936825693676273676) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 1044953874094161990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 10805829789) (lf 7896017197248293535772) (lf 10805829789) (lf 10805829789)) (node (lf 1564849) (lf 1026937269984690260) (lf 1564849) (lf 1564849)) (node (lf 57731139018789) (lf 999900282681540634) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837191354318982) (lf 981870486713761799) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637815463) (lf 8412526040109193527340) (lf 15637815463) (lf 15637815463)) (node (lf 129206509478091) (lf 7305604282303086018568) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 1044936279760633894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6641530511650192507012) (lf 1026922976333217803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 8043618184630142189620) (lf 4228259887) (lf 4228259887)) (node (lf 114912791199888) (lf 1044953869933412360) (lf 114912791199888) (lf 114912791199888)) (node (lf 25233924200) (lf 127555697705028) (lf 25233924200) (lf 25233924200))) (node (node (lf 102815008792731) (lf 8412490000317058220056) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957911) (lf 100063611977782) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647448) (lf 828753600833699860) (lf 119311374647448) (lf 119311374647448)) (lf 3309867))) (node (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 15235063971) (lf 7527109337371195686940) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 8634103164865969160278) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 828759099197227040) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715081) (lf 981879285827190828) (lf 10805715081) (lf 10805715081)) (node (lf 1044931881714614408) (lf 8043618180232095678508) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 7305703380186586021930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615985504407) (lf 116554675683339) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 8412670159695316156468) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 972858892767887372) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 130856380727406) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 8043618169236979400728) (lf 1946378253) (lf 1946378253)) (node (lf 12416639157) (lf 8486457139288823463994) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244826) (lf 999917874464931860) (lf 122060489244826) (lf 122060489244826)) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 4228112411) (lf 963853891194765336) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 8412670172889455689804) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177917086) (lf 118759605059606) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 774704907479523460) (lf 9060483083) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185285) (lf 8634031075386093895708) (lf 11611185285) (lf 11611185285)) (node (lf 127008023109831) (lf 5460866824533992112136) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 7674755349754201849888) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013756563) (lf 981883683873701940) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 8634040091381441675308) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 936849886690279432) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 118759605272624) (lf 811059) (lf 811059))) (node (node (lf 101715094462613) (lf 128649974775815) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 8634103146174271488052) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 8191120057635816423436) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211543) (lf 1044946171204288580) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 7527046286976412385308) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 1026932873280389196) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 828750302701420570) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 1035911484024225803) (lf 647215) (lf 647215)) (node (lf 12282290339) (lf 8486529180390187106332) (lf 12282290339) (lf 12282290339)) (node (lf 1477237857751449668) (lf 7010438362724686807048) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15638249700) (lf 972891879727824932) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108525670547) (lf 954863182198259719) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390292645) (lf 6863008549512073887796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1071931485487398920) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 104465953226814) (lf 974935) (lf 974935))) (node (node (lf 6789122479188201341064) (lf 7822122132363240767512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 8412670160794827784246) (lf 101167217803412) (lf 101167217803412)) (node (lf 122609976533143) (lf 8560181039900245147660) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 8560226109981379395658) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 10805813393) (lf 8486313007608072929308) (lf 10805813393) (lf 10805813393)) (node (lf 1515681) (lf 8486529211176512684116) (lf 1515681) (lf 1515681)) (node (lf 1603338648727093284) (lf 118757591121946) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 1026906483658555399) (lf 3288473613) (lf 3288473613)) (node (lf 12416589989) (lf 6863008545114027376684) (lf 12416589989) (lf 12416589989)) (node (lf 120410416439491) (lf 828750301493461000) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207784521898) (lf 118758396428326) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7822230220957683957892) (lf 112156629106695) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 8633913994989921583156) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (node (lf 210014640652350) (lf 999907981276201030) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120409073885339) (lf 7527082313574408159256) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 7822338323837052616762) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 909828289731313684) (lf 1794139) (lf 1794139)) (lf 3244337))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 12013887651) (lf 837755299040804892) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 1035947767908532314) (lf 6778560579) (lf 6778560579)) (node (lf 128108608643239) (lf 101165807730720) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 94564442800139) (lf 14027071633) (lf 14027071633)) (node (lf 1400875) (lf 8633913990591875072044) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 7010510420318724866056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1076488969238724782) (lf 118759605223466) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782145171) (lf 116556286296075) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719405) (lf 8043744285419708792884) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 828744804203675660) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 891817184522174526) (lf 3227913) (lf 3227913))) (node (node (lf 10477894764999764770828) (lf 8633913979596758794264) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639129) (lf 8412679170193105797178) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 7305631311597431685142) (lf 1826911) (lf 1826911)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 6375858207) (lf 981868289704280088) (lf 6375858207) (lf 6375858207)) (node (lf 483373) (lf 8412679180088710447180) (lf 483373) (lf 483373)) (node (lf 193520556818512) (lf 891795194289618966) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 918828892453707908) (lf 810731499300257799) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369281669) (lf 8412679153700431380508) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575865442438) (lf 630578719186059272) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 828753601907441700) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 98962489376779) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1071957875511640072) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7305766433879904206896) (lf 2023635) (lf 2023635))) (node (node (lf 119307817394327) (lf 1035953265466703883) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824099) (lf 1053941276905127988) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 101164465553420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326231) (lf 122060286967876) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 53328528744465) (lf 774704904257503260) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292319) (lf 8043744303011894837332) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 828755800259641370) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 774704900767711239) (lf 1433745) (lf 1433745)) (node (lf 15503646887) (lf 1053928082765594652) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 972859992011096072) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 828759099599880230) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 117108525703317) (lf 1053942375476805639) (lf 117108525703317) (lf 117108525703317)) (node (lf 792728653582860428) (lf 819754094670823476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 663629) (lf 8560181037701221892104) (lf 663629) (lf 663629)) (node (lf 7986667575) (lf 999903583229689918) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576584) (lf 8633778871607937433624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 65424633159703) (lf 963870382258569270) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 8560226075896518934540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211559) (lf 8560289163674697580624) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 7527091322972686172188) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1035944470581657684) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603428) (lf 999917874867585050) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 5435957257) (lf 1053928081825431563) (lf 5435957257) (lf 5435957257)) (node (lf 15637880997) (lf 8043600165833586163756) (lf 15637880997) (lf 15637880997)) (node (lf 981897982156300482) (lf 7674566185375712411656) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 909419) (lf 8560181054193896308774) (lf 909419) (lf 909419))) (node (node (lf 30238650343447) (lf 1026932871938015243) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 8043699249423435006004) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 6272559594774731063308) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 1044946176573243466) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655615122) (lf 810731502253277208) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135802505322647) (lf 8412634134196832010298) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1071957876316946452) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275619) (lf 837755300651417628) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778691653) (lf 8634103167064992415834) (lf 6778691653) (lf 6778691653)) (node (lf 135805324288199) (lf 118759605141536) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 1053936877918584839) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 918828888426643500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13960323274) (lf 972868788104249352) (lf 13960323274) (lf 13960323274)) (node (lf 7449944145) (lf 118758664863786) (lf 7449944145) (lf 7449944145))) (node (node (lf 7896026202252887867526) (lf 117655797940235) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879702701) (lf 8634040095779488186420) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 828747003226963980) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195149) (lf 7453376422963449479230) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 8043699234030272217112) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515673) (lf 8634058113476532584506) (lf 1515673) (lf 1515673)) (node (lf 6510338127) (lf 828753600967917590) (lf 6510338127) (lf 6510338127)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 87971467526284) (lf 8486457120597125791768) (lf 87971467526284) (lf 87971467526284)) (node (lf 11584834533905444192282) (lf 102262635233338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376054815) (lf 828759098526138390) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185315) (lf 8486421093999130017820) (lf 11611185315) (lf 11611185315)) (node (lf 6912794691) (lf 1053967664244621408) (lf 6912794691) (lf 6912794691)) (node (lf 127008828350631) (lf 891800691847757856) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 819754091852234763) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 954857685445673004) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960323212) (lf 7305703361494888349704) (lf 13960323212) (lf 13960323212)) (node (lf 202317522337840) (lf 8560226092389193351210) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 13745439023113) (lf 119855828107354) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450129) (lf 8634058110177997701172) (lf 1450129) (lf 1450129)) (node (lf 119311307530389) (lf 972865489837752332) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 8781587032269226901566) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 8634103130781108699160) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 8634058123372137234508) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 972886381230080022) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 954846692946640920) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 8486484144393913319452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094343) (lf 666607516205088776) (lf 7047094343) (lf 7047094343)) (node (lf 860263) (lf 999900283352629284) (lf 860263) (lf 860263))) (node (node (lf 46732801122309) (lf 1053941275965161479) (lf 46732801122309) (lf 46732801122309)) (node (lf 24741897609229) (lf 1053936877919010860) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8191210127429340741640) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 8560181059691454447664) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349909) (lf 126451891093515) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557072917) (lf 8486340043499488362550) (lf 3557072917) (lf 3557072917)) (node (lf 135804653084887) (lf 999900281742016524) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 10625756950164884619280) (lf 6862999529118679597084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819308705) (lf 8412697198885266473044) (lf 12819308705) (lf 12819308705)) (node (lf 8634112179769926238370) (lf 909828290133966874) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433759) (lf 918820090991050763) (lf 1433759) (lf 1433759)) (node (lf 15637733541) (lf 7896017206044386557996) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 6125012661583527231496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 936849888703545382) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 963872580610506763) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433647) (lf 7527109350565335220276) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 8560226073697495678984) (lf 6510223377) (lf 6510223377)) (node (lf 206716307161192) (lf 114361557975108) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 7822194189957278826520) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11437512784544503480342) (lf 981884782378696758) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441764505) (lf 828750302298767380) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162411) (lf 1071984269159415912) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3424627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532131) (lf 8412535038512355262492) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1026938369496318038) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 7305658338692754096160) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715085) (lf 837764092583575563) (lf 10805715085) (lf 10805715085)) (node (lf 15637880969) (lf 7527109346167288709164) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 828752500516749320) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 1044953871946678310) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84023517546408279781031942) (lf 981901273039798279) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 918833288083767348) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7305577262904345001996) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 1071971072872398928) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 7527109335172172431384) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 8043735281518988918842) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 972886381095862292) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 4228128799) (lf 963853889584152600) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 1053944575440011322) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177982670) (lf 891813891356016662) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 112710479093893) (lf 100064618266635) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565667) (lf 954848889352650780) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393151171) (lf 1035953266674679908) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 7674737335355692335136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 954862082686615559) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 8043744281021662281772) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 101164197117960) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 891813893100847152) (lf 974931) (lf 974931))) (node (node (lf 1261025489527668744) (lf 125351037239307) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282405043) (lf 1053941275965521972) (lf 12282405043) (lf 12282405043)) (node (lf 14295908500) (lf 8560036924712169029644) (lf 14295908500) (lf 14295908500)) (node (lf 3195157) (lf 999907975236206660) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 14966579351) (lf 6641602571436743295004) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1053954470105055308) (lf 4228309039) (lf 4228309039)) (node (lf 6778806307) (lf 8781587010278994346006) (lf 6778806307) (lf 6778806307))) (node (node (lf 385031) (lf 1026904284635267079) (lf 385031) (lf 385031)) (node (lf 10847144912193109417990) (lf 1035913683048071196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436383241) (lf 5903633718300100444168) (lf 5436383241) (lf 5436383241)) (node (lf 8121032805) (lf 118758262210596) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516071190675) (lf 98965107179572) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288702989) (lf 8634112148975479734316) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 118756383162376) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 1044953872617766960) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394313) (lf 6715317487938654404632) (lf 119307817394313) (lf 119307817394313)) (node (lf 101167217918116) (lf 8633995060882726027318) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415255) (lf 118756651597836) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178785) (lf 8560289158177139441734) (lf 3178785) (lf 3178785)))) (node (node (node (lf 738671712145571973) (lf 3441003) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805829785) (lf 8043591149838238384156) (lf 10805829785) (lf 10805829785)) (node (lf 1564833) (lf 1035944469373648980) (lf 1564833) (lf 1564833)) (node (lf 1603338648727339076) (lf 1044936278955327514) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1187857) (lf 85768349646855) (lf 1187857) (lf 1187857)) (node (lf 12416508041) (lf 8486313016404165951532) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 7674539163777948139528) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 1071957877524906022) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7822122132367603810436) (lf 1035930175722176523) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 837768493180338228) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 8560289124092278980616) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986864223) (lf 130854232637508) (lf 7986864223) (lf 7986864223))) (node (node (lf 120407194837147) (lf 8633850929201975492632) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 1026920778652483638) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647448) (lf 7674593213570546450452) (lf 119311374647448) (lf 119311374647448)) (lf 3391789))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1026938370838528086) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 7305703374689027883040) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456905) (lf 981879282806915083) (lf 11879456905) (lf 11879456905)) (node (lf 1044936279761125512) (lf 837764095133827116) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 7674584199774221926408) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 972874287944171562) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118208171548823) (lf 1035944469373550603) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 8486457135990288580660) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 8191020978444014092300) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 1044957171689521246) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 837753100017549336) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107974297) (lf 8634031091878768312378) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489179290) (lf 1044953870738718740) (lf 122060489179290) (lf 122060489179290)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 981868288093667352) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 8486457149184428113996) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609909481630) (lf 999900282413105174) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 918820095555379332) (lf 126452897726475) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369347237) (lf 954848890963263516) (lf 15369347237) (lf 15369347237)) (node (lf 963883583311200390) (lf 6051162634893771505672) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076843046387410583718) (lf 972891879459389472) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 981883680853491723) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 963864886311043116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 118759604944904) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 999900284157935664) (lf 679987) (lf 679987))) (node (node (lf 119307280507029) (lf 128649974775819) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550856883) (lf 1026919679140855860) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 118761215098948) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793625) (lf 7822194192156302082076) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 8634112166567665778764) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 7305631313796454940698) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 83570936971271) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 8634103132980131954716) (lf 15503515811) (lf 15503515811)) (node (lf 1477237857080344584) (lf 675614715459846152) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1925227) (lf 8560226089090658467876) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 981884780365135879) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390292621) (lf 7527091336166825705524) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 7674737322161552801800) (lf 6510223439) (lf 6510223439)) (node (lf 974903) (lf 891817192172601406) (lf 974903) (lf 974903))) (node (node (lf 7969714099905612644488) (lf 8043483061248158040088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 7674755338759085572108) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 999917878491463760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 10805780625) (lf 8633886960198017777692) (lf 10805780625) (lf 10805780625)) (node (lf 1450145) (lf 8634103163766457532500) (lf 1450145) (lf 1450145)) (node (lf 128108474425509) (lf 7674737332057157451802) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 5435957261) (lf 5435957261)) (node (lf 11879620745) (lf 7527091331768779194412) (lf 11879620745) (lf 11879620745)) (node (lf 129206509461699) (lf 7010483398720960593928) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 1044926379994939430) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230220957885309060) (lf 112159246516300) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 837768494790950964) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 5903624713299868942348) (lf 5839167571) (lf 5839167571)) (node (lf 210014640521278) (lf 1044943977549987910) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120409073901723) (lf 7822230218754297856024) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 7896125300132025040954) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 936849887495585812) (lf 52232909905995) (lf 52232909905995)) (lf 3260721))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 15235113123) (lf 8412553052910864777244) (lf 15235113123) (lf 15235113123)) (node (lf 5704884293) (lf 1053962166686449754) (lf 5704884293) (lf 5704884293)) (node (lf 135805726957799) (lf 891813892027105312) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 1026915279751708679) (lf 14027202705) (lf 14027202705)) (node (lf 58827831877675) (lf 837764096744439852) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 747672309497905160) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407344681134) (lf 999900283755282474) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 118209782210711) (lf 117656804655190) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288702993) (lf 963869282746941492) (lf 3288702993) (lf 3288702993)) (node (lf 8043744303020015894674) (lf 7305586270103599759372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260681) (lf 936853181466968126) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 837753101628162072) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515701) (lf 8634040099078023069754) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 8191075027137100775446) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 1026904284635856920) (lf 10805829787) (lf 10805829787)) (node (lf 483357) (lf 8634040108973627719756) (lf 483357) (lf 483357)) (node (lf 193520556818464) (lf 936831191234412566) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 139275) (lf 810731499300257803) (lf 139275) (lf 139275)) (node (lf 99517413499013) (lf 8634040082585348653084) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 7305541231908302716936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274597) (lf 972870989006585892) (lf 7047274597) (lf 7047274597))) (node (node (lf 29139004497941) (lf 1026919677798285319) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131685) (lf 8634058105779951190060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 855758700554993672) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 936845484885573680) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462601) (lf 1053967664244621319) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824083) (lf 7527109351664846848054) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 891813890684928012) (lf 122610110882003) (lf 122610110882003)) (node (lf 3424537) (lf 127557845188676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 8412490002516081475612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911309487) (lf 963886874932985940) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 828759098794573850) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 774704900767711243) (lf 1695889) (lf 1695889)) (node (lf 8486322024707295297670) (lf 6715425585324827770924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 8191029983444245594120) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098570) (lf 855785095410728998) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516071190661) (lf 1053942375476805643) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768634470564) (lf 8412535051706494795828) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223437) (lf 8781541966586139164680) (lf 6510223437) (lf 6510223437)) (node (lf 16577781975) (lf 1044939579503476798) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161560200) (lf 702645112806801432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579116744491030) (lf 8486466144289054965814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571222) (lf 999917873928060940) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227943) (lf 8781650092559614853200) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 2885984291) (lf 7822239228152575868956) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1053958869091172436) (lf 5033730115) (lf 5033730115)) (node (lf 15369781412) (lf 7305649331493499338784) (lf 15369781412) (lf 15369781412))) (node (node (lf 3288604689) (lf 85769960259595) (lf 3288604689) (lf 3288604689)) (node (lf 15637717129) (lf 819749696624312364) (lf 15637717129) (lf 15637717129)) (node (lf 1053955576194228418) (lf 972865489569316872) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 909415) (lf 972891879862042662) (lf 909415) (lf 909415))) (node (node (lf 47832447000599) (lf 1035940071326973963) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 918833286473154612) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 6493920523659648335884) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 1071967774337515594) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952629915) (lf 8412526029114077249560) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7010591510958326464662) (lf 8486421110491804434490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 7674701299961603538964) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473717))) (node (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894341157) (lf 7822338307344378200092) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560517) (lf 1026940569861783642) (lf 6778560517) (lf 6778560517)) (node (lf 135805324288167) (lf 999900283084193824) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812111379) (lf 1053936879865249836) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 8633995055385167888428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 8560036922513145774088) (lf 114362968260748) (lf 114362968260748)) (node (lf 7449944113) (lf 7453376411968333201450) (lf 7449944113) (lf 7449944113))) (node (node (lf 7896026205551489900678) (lf 1026940568519524359) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450159) (lf 963869284357554228) (lf 1450159) (lf 1450159)) (node (lf 186922681647124) (lf 7305604284502109274124) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244301) (lf 7674737351848366751806) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 8412634115505134338072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 981886981401952314) (lf 1531963) (lf 1531963)) (node (lf 6510338079) (lf 7305658333195195957270) (lf 6510338079) (lf 6510338079)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p40353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a401c7ed1005425684a82f7216d455603880d5065a00ec03f51538456451a8a8c2210199453e1b486fa855b015c156406f80b601ba3c4c6a7207902de3c480b6a29b015c1dd90bca29703dc8a4c5210199451e07b91458a46033286ad0d50105450e1bf80cca28301d4872513f87ea0f823c2c0b70ffe1e1289ed109048d449e2309126a17b42f405b513b86a2425289cc0f722711fbe3f787ff90f61ffa89cc35d019944de0798258a17f02dc85f8162a26b0f64221513380be0d7c066512f842a01cc89751318776429a897c10107764392896c031010544ae3ba87caa143428405b478d8f1a02da894c0530312058a893c6bb098d442e0c4910a8f071e0c05b5099a1320ab2432c87d10ca1c62892c2690689448e06d87d0a243014c01a8066a23f062406c834b214d43260299090a14f014c864882b0f860aac0088007214d432602987790f36432285ed0bd055d1fa642a87e8a15702dc8558246a23b1e5c3d24765802e02dc3b2875c8f9b20ac3e6511b80ba08bc2d4817aa22f08540399116a23309a41a047f78fda1fda88bc43303861fac3d4c82b0f51435686a80b6a22b1e1405b50af816e42bc0e15113a1d208fa888c7750efd443e0808160a21b15742fb85dc85f701d417d47e590fa1f92885c05301b2083411f816122131e5c3d951078e5644162fc9084a1bb03a419d90dca207094c1005101a202278c5b8812114ad4406880811f02462a52880ca09024a26f287fc5c5033a16ea840c55921011dae3b58816a1fb154c30f50fb8e561d2280ec883104721f4411486f90e221ba3c5c78b016d204643e88108f8f1f1c80e8378a1f31cd42fd8756a1ef08a422150f58d423f9285dc0e7217521fe440887f20e543ce29280cca1e314c430a50d381ca434a847c0bb211d43be02e822d07a205e2876c8790f8d43ae130866905611efe43487bea1d31ecc3bac8690ee9438602b90e0a1cf062411f50e580aa02dc85f8166a1c7032422150e18066019a3bec87b0ef9437e7ea883aa1bb012c04a50cd80ea015c13090cd05fa1ef486dc87b0f9142f685e87bea1b3015c86650d7841607a405b808121ab1e0c43c877aa1a7010c04a50d18086011410247878f0e02da3f8c8690fe1433e3e1882b0fe9433613082aca19711842cb848ca033011480c50c980ce00140b050c780fe0de43be90c590f61f4a861c51f0199430685f80b68fb31f6405b479790d21e5a85fc797217b21a43c347d98f1240540b047678ece1f6285dc1fd211d1e4e43c8792a173015401a80d90312424603380b721221dc23d3c8550f4d42de80f8378a16b084c0b047bb90f21eea3d1c87b0f4542ce134831aa16302dc857c7a30ecb21ec3c2475f838a1e8c3d3875f0eca1e1440080b70012130a856c0df21594286850878aa15b08fc05b90aba1221eba854c10702f11e663cc88550f81429e0b08067214b1e4c43c87708f1f21ec3c750a38086066403750a18556427e3b387c2a13b220c426c87d1099426e070823ea1331f0c05b87670f15425e1b38316a12b09841555093821e078a3e8c379016e1f44848c8790f05423e0248094a11b02ec42ec0bd08851da63b4885ca117039403750898a6a13f2843c29b20513f663958fd8a10b150c3f1c6b120711db63b687e284e709c41398726a107107c51f50818afe41fe40b874b0ed71dac43a507da0c61dbe3b7887ea0f701b40de50798476187a83bc17107c941d60448506a0e71cac3ab507190da1f7643e87dc8edf1dbc435874aa0df0e3c1d8506d8196185a835c6dd1f7541a6395874aa0cf09b40165065902615fa831c7370ead1f8644087e0a0c3187482fc81110fa20c282ec25120b704f410050598aba177282bc5650b8e04f42c5505582be0f0a433c8670e31204e4388812a0a7045c08a87268f431dac3d05051901e20864408820a09f203c40cc881103141362098415073a0c52825c0270052191a824c27706d20c52823c2550112080a822c73d02be1672821c367062541061b28314a07f134c27e503d8ea61c1481dc87f1102215a81cc747206f18742a9c86f10e220ca2a4c549017e154a81ac5570af93c866d7832d1e4140ce1358269082d40c6209841704d240be1b383148b6316d42d88118a05b0eb4085814c9fe7119c7f9502b8a4e119c272502987ee0eba813c107029940963398726a047408c34f86ab1871408e61a86a5186540866a184a71a71407e3dd901d90f21f4280dc0bf0192096280cc05b01da069403750178fe6405642a8798a0271264808c6730cfa1c9a807c391075d40361128614a0170314016426d84d609b439345bd8e7e16f40308527093140260308527092d401e0d885d2a00b14c406650038e361c842df5001844a1842310c5f90c413ffe0768221033209627fec0ed00b606bc0374ffb8352174a7fcc107029d3fde29185509feb0d8c37c4ff38a4e13722e1c5c30e3a16f2309c5230aa202ec30a460f8c2603243074ff18a4215427f7c2250a4618527f6c521092d3fae152829100593fa613783129fcf13043614fe58e9219447f1c86d107b21f441e4fe18e4a1c74113822907c53f7e26085e09fbb1a347e64fdb821a045c1004fd98e923f5e3aa886b1fab220443f4fd3822e07727e8c7310e953f3e2b4856b00593f361378365057d3f2e2fb855d0bb53f2629e85431861) (ReplayFast.packedGroup 6 0x46c395889700e601dc6d7874710da21ac43a87dd104621347ea8837241a07d42ef87571dfa260c21388d9026a05240a389250836253c0ea85f108260e24391839d075200b413d84db134647e432f899c83eb48844b78823241a1eb408d807300e217d42fc861b130607d42f688d902920754492841b129d36be910896f095a39544c18f930bea1a7429a889700e601dc03880751b5e161c2f685eb021214ec357895f133a141c2678659009218ec0164f938e561d2c4358fd50dfa1d4a77ed079116b108c45a4e558e5601cc03b85f923e2177a6d7cefd1f2636bc72a8589009204240fd85e91f9e3f4c0f08305211d48a62fc85dea41b01cc03b85550ace4832910c11b244a48844c1522790ea1d2a912c07300ee488e8f5855920cb419441252218a6a046c395807700ea48843a3886d102221342bf87130d8a268c81f853f12bd4886395869d243a14d403b8075102221342bf85850e2648844af903f243d488603b807509021b144ce919d1345487e36289a2a43b21b43a5521b906220cc408886f0afe1c3c3a55219828e163a90bc63b0c7200b290ac5350c39484e1038507046a14d431252118ace17aa907c07700ea1b0a906c5e11305482e4378fd0916b22d40a18924a4130c243685207835a0802902c6370cb5480e1848410a4030e4420851ff84d20c528fec07700e247d28fdc3f7201d47e603b807523d947de437884ea3eb14fc27a51f3a21a47c641291ef90de1d2a8f6c62b0d89101e1c68429080d47ae2ac85e0a1ef0d9c20690f68feb015c3fa87f1213e1e1c00682aca3d301dc28b8782a317039c0664d27a08e033265fc23f231601fa65acd27196a087465f4d278432086c6935017844a03d48a2486980aa165c434901702cd479e3c9877aa3cb07bc03f51e3869a10ca8f0c63d0d9d477e1a691dd8f161f0c21951db8086025a8ecc60b23af15b42f551d5844e043c0ed51d3817e02f48b9863d0ded47462d185eaa39f06540bc51cd841e444a8e5c219077605828e4c179030216a40df51c78212087c0fb81daa38b076c0ef81170bd54286039805706ae085485051c38126080a8b0c64522c14706014810b021a127c8dfc6830d121c9a8dec663093946ee2d6918ea373191c39351b788d611a4393510f8776443c3cc82aaa36b148424c51b38aca16228d8c847104a176a8d7c7e922d946b62ac85daa35717dc12051a98346446a8d3c38f075d4696296849ea347143c3c151a180ba08b4066519f845e05e28cec6370cb1454602e9150a33703440188066a33310e4066519786c208c48a35005846240128cac14f02ae042c1d75193820e06028b3c22d00ba459a8c8c6630931463e0bd8029092d4636120808123171df43d851898a6245ca8c3c3dd07ae1c9a802c36f2009461631b86d4a30718f434b51818f320aba874d0e9048145fe2778080a2fb058c80a8016a2f714842a551798be218628bbc5a5092d45d62cb8166a2e70dbc37c517182660a24016516f808e01ba8a5c22d225f041c0bc512d804e04441d882a685fb01d418f825f05f944a610b8782a24f019c85290b4a23f20dc30e50eb8696435e06a803b065a431a86ac0f50a950f9e1f3817aa19b062485a43e78e860f821efc3df0e3e0f9a84ac05721291d7e03b875e85fb0d2417e50c780e2431a865c07121a9426602b9098a17b015c85e50b981a6435a809c06120252206022806e90fb083485c45bd8b7a16fa43dc077224d21e61ab912e90e3016487548698a2a432a433c0612295218e106912890bf083488f485580e244b2428c3512199019e0298066838701cc0e142ab80ae0aaa041c0710105071603981c4839301cc0e4407f80e201fa262c0770989123602c848c838f01cc0e342b180ae0ac2157c057055d059e02a816682c701540b1416580aa05920b0c05502c1130e03b84c2810301c4040484b8a7e13c217fc07505fd131e03b84c6908f21c4433483f90e2211a40ec87110391e7e438879e907321c441f480790fa201a3e7c87d0f9d1eb643e87ac8ec321a43b047b990d21ee23c8c8690f211e0e43c87828eb721e43ad47fd90f21ff241bc839106d20a641c8828903f20e440f48179072205a406c83910191fee41c87fa9093217c428484590be2122405c85f10151fe642f87f89083217c420471991021c62416c88110951fb644088448f6f1fb441647b590aa1ed23aec87b0eb91d8e43d87b68e33218c38c40178ec6005a3b0c761002d1d763ae80168eb71d6c00b511381b2014c889516d880a08541a98432a277015c89d50b58202015485a51638416458a816c04d20593fb60308feca2d703c47f8516981ea3fda7eec05f1fb90afe02f82be8933018424c417980ba05e20bfc05d02fd060602e818082fb01740be417b80ba05ea24dc06109351276030849c892f018424b500988ce40227e6c05f1f99459e1b790f28f8f1ecc11f42fd8f8e0bf2851c0e700ba428a0cdc05d0442066c0bc51658c7211c2889d11300cd42a6110805d032242a28b1c07301fe079c0e151618c8600b2870c5ad0b11431606d90e08f9343143e45109842a443c884823ea21f085402b83bb221d457e0c1908b8086016c845515d804200a424c515b844a096224fc061093d456607a8550a2af1e5c3f3482b8c2a185c3f5c56d0be11f0e41587ea8f531ea43e150b78bf6)) (q (ReplayFast.packedGroup 6 0x20dc30f4765a6f234420aec06102ba12a42578de082bb018402d8ca90942329a0adc15d02b61d929bcc4a9095e3d0a731c1230b0937ee6fd8cf10312398a9bbc06100ba15942e0537580b6352a9b9c0c5017215447db4dc7830a32ca6e1cdc70312062c6e14dc79b8e061c6f9537185621e640b3536f831239fa9b6c757223f447c444536b83aa08029b4c189031637129b3c4c109e94d966e2818919554d8e0c48e76a6c30a849afc95f075d33fe2528cfea6bb018402f86350d2d4d6e98888b4a6b3031405c8550a09f155c9ab904f20894d5e0919246a3c7083c8f15355869642629a9c7210e4a09e29a8c39708254d3e113934d8b5a06840bd534b84ba4d261ac82aca68f16240a9458d803e00940158fcf0b194d168058498a68714bc24c513586d644d29a0c0bf017a1bea2f2c5e503c54cfe2ec81c8a67b084c0808166a677015410d878aa673039c0fc8094a66f15bc99ac46f0e4d06460c8817aa6670d44158533183f6055a997c21902cd4cb626591d8a657013432f53299092209a502d329140a26e40918a90940b047c0928a04a653277c529812116d94c9e02e80cca64b21b441e864ea6471cb43a353218aca4c7e3a18726a63b1c541d4531b88fa4c66315864ea62f0fbc837531588f21abc3275071a0e20ea2989c5f926261c4c38786bf213a1d4a989c5f924b64c0a988c6ad261f11f491e530d8e2615ec329530b840608040248098a613134c2825307901a210a982c4cd0a054c0e2fc85daa60318ac41d882d0d7d4bfe36d86310d7d4bf60498340a5f70dcc38352f99e9e4bde68e92f5894a3d62979ccf325e33b042528ec2a5df3aec76286bb1d9d4bb641c885aa5d71f741d452e982360ea2973c29306794b9614983b4a5c7046c2bf52e18a7a1c1296fcfd50ea94b7640b857ca5b7206482252d98db21d5296bc4291fb14b563158650a5a715642bf50558e7a4152968c4c10d8921de2b385f08ce319c4393476d8e620f0c3a5876d10ed4b3e40b88751fa14b362fc85dca597211c44252c9a14a058213ac27504ee1c9a963c72704ee105a962c8231062187a961c07506921e2a3f7c51308c212343f784c68eb7015c12e875aa583145c230866909194afe08090bea57b268c27252bb80ee14543c152b986ae08743c352b787f204fc1da52b580924ace074833701314ac6114840d03b54abe3998754a55b03cc955c22301994aa607992a7844a0332952cf49095e3d82951c52f09394a861ae8335253f09a4189529d9b5200e46ed529b90fe21aa94cc5590bb94a5e3558655252b3f8c3a445b38ade16cc23587268e23017438852938ada1eb2948c62b0ca54a3e383928d8ed221ca945c813109d4a2680e85dc8e2301842e143c781ea039c6b543bf877e1c441e352878bb2130a942c04d02a54a0e34682bea503444403f527f85ba351a93ec367019949ee368902aa4f303f40808d54a4ef04540f150bf80aa42fa93ac213038644740b1512ba2560bea939c32324e3098417d526f8c7e1d04393526d817e02f437b526b870a022c1a047c986920de43e482faa4d3089c0878180a4cf1694932c52d0939260e2938982a18308348608164a4c7103482152618d82497e213925d85ea104292dc8291112209c42486dd0d7e49663868752a4af03a404c5255886a0e5c20846e98c061ba43a9507d885241f2929c093040d49462988ff4a49f3f543a9524d88422bba925c543207949263148650a48f155c2bf52458cde1fb441d523f8aae48fa921c5fb21f2187c920c837111148fe87c857f246b204c442521385260eba4d3c13b134d48360a189a787f20ec24d1c56d0bd9055e08481da82a3055c00d815083eb07d44d3499d8dba1d524c9c5670b11260e233849892f320e4427496f89f615224afc7230cbd24962fc861e91f7159c2c541f583ea2366436906883eb24944ce884d03ea47e44d141f5904607d44c988d9241a25ba46cc925133a1aac411880703ea1cac039807723d647f43a38983246a257c43a84d311f620dc81f92130a6a236430e86250bea07c44bc85eaa47b204441e864f0e2615f291dc6010bc5487e2ab88110af9253e2b3858e924b264c834886d104607d4906896f243e249423b895e924b01dc834886d104601cc0fa920d12de47ac4c18875106e48d447d921311b2108c20f8925129e0a8491cc3910765484e0499212a46b1084212841d124a23644a7839103aa0ec410084470825487e03b906910da208c03981f5241a25bc8f5898310d63f54426881100ea15f42aa8713246a257c910921ea46f075410252218e5618dc26985eb24421b3a91ad06910da201c03b807109ed4836906858ea467201c41852318e861712917c74307c5201640286c2a45b17ec30f522b85360ed2910c6d90bea1d4a83cc5650b153e4e3a1817107c507d60fa89929dfb0c2420b46c38dba1b0a2a9c6370d9d07d62a9896f0236486c08d81f50aa625bc4bc9225130601dc03880750c3a17d4834886d100e2044426857f0e2613d4362895f1346395626985ea900b20b44024979a44a260c2aa856d0afe25e46d7c8110bf622d22a9c1f50aa6159c9068983104617e445ac8310c39154e2a98daf11b208ec45a4daf83ea1cac0a489250e9621d441b841b0c3a253c2fa85f913061eb60ea85ec8aa707d439586250aa61d2a0fad22112de) (q (ReplayFast.packedGroup 6 0x16c011831d0626057464b831f19310576191832d19c9056e73d84a91ced041674384a91d1102b60ae81050f3e118c056899102b612a4252938713321aa402e81ad115a063c16e93591c3e3ab40c48dac831f031405c869882b704143cf80ad1322266435480c50172016c49c8105133202b44c886a908c61cb43a388750f421e7c44a815d0c4606b4456818f0cd61284243805b116201049ac8d4500b64d640ad466b93322644354872d0e8e21ac7ea87fb0cd21d4a311c79f00b64d642a2cd1508ff128468740ad820a05743cf84630cd6031405c805b015a343c2508622815b04140ae879f08c6255c34e866b1332225402e805b035a22b405687fb196e4d64696850d0a8a1d3443a87a1031e083467540ad88c605740d685d100c2017439f85d30b0e171408288ad0f3e255c34e866b13321d3443a87a1031e1acc34e89990e9a21cc3b480c50172154422e84a1112a016c4c6847f05ba1c2c0568cee92af19ac4cc80c50172016c35889399a6612846a0466b89524e6c25284a9018a02e4030805d0aa24e3470f81ad115a06249d582dd1d59118e3cf8105018a03042318939095212ac335899126ee185c9b9466b80be19ac9ac8ede9273118c082899900b624e44ab89910d5235324abc0c501824ddc30b93749273118c3cf8105018a030402f805b0d3a352c67e866b13224ddc30b466b933219ac33488d18e8e493c43544638f3e031405c805b08c634bc250939888c704144cc879f094a12ac4b584630e991e7e0ae80c50172018402d879f11a234e47c684af273d2346030805b0ba606b468893791c6d1e7e468879f0d3a12cc9cd479f91a20574082879f115a246c4cc80c5017215443a688730ed224e406280b90aa222b4060806100ba12bc29e8e1d12ae0624743850703fa096249cc0c10172018402f805d1c4a3ea476c870b03120b7474793a504b207940fe93a8923701849bc938691a3057446881051332018402d8d11035a22b4358891b00c2016c69e805f19f2017465c8d111332225406280b90aa21ad469b85450a72198c16e82e30e9a33b4683887504ba4d543d0820d031d246e030805b133234443588d3d018a02e42a88d370e9a21cc42282dd05c61acc32f8d071322189c380872d0cd9234606280c100c23eac2c4856526f5069e06080b900c2069c12c81e503fa43ac6d9479f827a050c468842312351196030805f1db50ee67d284b31f5905761dc806126b205746f2446390da20442c243b9877204149ac84a900be01746e28dd71b9e0ff445681891b96111c1f88ddf077624e21ded0a510c50ee602d935904cb0574655426384ca098c38c40138cd20d643c387f1091a004c232846321ca0ef41dc87470e3221aa082c0c50172016c2a18e97020a154465541059d2e150c06280b900c2016c08285511a6d04162a18e97020a1e7c458c0c50172016c2a88cef1a5a128c93f4833894634b23cfc0c50172016c74b85430c47154468a41059d2e150c02f805b04f60414311883310de1e7c0c793970d3a128c17787fb2712199445c88b30d5e1d2c458872926b94e5e74b8543020a188c419879f031e21bc02d93a30e9a22e40d69396a7473a5c2a180c50172016c9ccc5511a854e5e0d48cd4a71306b40d38cde9a8315446a3488d8c6a196a3fdc05f00b633da3aec7210e361702082c0c501723a5c2a881048ccf1fec43a41058a86016c6a1805b0a86351468a81ad1a5a117402084a31a8e04140adc0ad05c63422056c05d00b632ec106805f19f6097406f80ad0205041602d807100e6222c6508ccf047607ec44641038696014488a878b26aa1d7484f866b0cce040c08282ab0e32056c4358747117102b602f805b19f60d2c02e8cbb018a030402880ad0912144c1568d410f7a1d740808ccf1e3f179c30a4e978a86017c02e9389272e4e6474b81ad27464e9c25293ab01b24d647698e1f04ba0624890888b0ee20b8c3dd8f1f069621f424482aca17301cc85c4dad835a030405c805f1d123b4c12c84511b594eae0d680c5018202e402f85511d123b4c17182591b5b07f478f81e521d636b29d3c1ad018a030405c806100be4e9c2a88ed91d1e0b8c12c81fd1e4607949d4d0eb1b614e9e34e80c50172018402e85511c4a062481b88b8a7474e249cc85432746129416e93a5818a02e403085511d614e8e2a193a327120b749cc53a3818a02e42a88eac9d2f4e6434e8543206e3a5a9d0c7ff0f794e761ab91309d2f4e649cb93890a86031405c855105ba3ad41718f291d2e0ff445c4e9780be3b7c1a5805d1c5a030405c818303123a5c12c81e503fa435c6dd53778e7e4dda9cdd39d018a02e49cd84a50d314e7625884ab27394e662a19399273612c49ce539f8aa23e929cec0c5017201842a88f8aa737031405c80610aa23ea29ccc543018a02e425284ab0d3315447cd46958d321c6c34a53978a86031405c8061272e15446f253978a8612949cad3591bc540de81b874ca72700c484853918aa23d429c7c551271b3d449c5c4a51e8d4e262a193879c6e12949ac8f469c6f01849ac8f509aff35fc71b81eb1b0935fe0f781e71afd4e167ba88791ca53726030805d1bea061c6e453838aca163a9c0c72b0ea54dfe26986cea6fb024c283537b8ace1842675c2e305ba198c6828ceb257f09749aa4ca984264afa653c875046a) (ReplayFast.packedGroup 6 0x397c3ad8077112213ec746466b80c214d425781048a73004c132806100be017406c818b26b214e433588ad041a37fc7128e090a8643143bb87b5049122b61328013031600cc030805f00ba22b476c8e251e4603f486287710ee61e4c3c788630256164c2bc85c91f4922b61328013031603640198543117119ae29c826501b2004c019806100ba19ac2a188b3115a383a459c66b0a86099425985390026036401988ad00c201741718e28912b0834889466b8a724d64132801300c23d4402e80611c4a03f40c580d9006619ac03387710ee61e4c3c788630256164c2bc85c88a734d6413280130316036406080b900c2017c02e8021003207940f781e70a723b647128db11cae083404a81db063a0ffc44a90dd066e3ac4780912104ba0d448954895804203040ed83ff00ba0184712805f1db23c8c4c890c522621dc47bf90ed256249c47804539802607bc0f282650316036403080b900be017400c84af096622cc29c8e0f1bfe35dc7148095063a0b8c7048991218a224e3bc876706f114e613284af00c2017c768801303ca099425788b304ca004c29c8893096612bc03082e31f2114e629c8991018200840ee84af00c2179c7c7861b0a1e225449c453993220304010820d03b6062c06c8061133214e449c499980ea01dc77f840d22623df24c8c06100420d2c1ab83511e3a4ac47764939841a062c06c803300a24242459c1e700c2394a456c20d1271225e397859b103e489a449d35904ca004c0c5811b00c2017402d8f51036a1fee2a188ac84cb016c030805d1972004c688826508aa336c10680fd030a058c3cb87b326b234dc0708543048207940f78c9f01c2016c030805d1972083407e818502c6405402f8cf90172014400c8095063a1fec68083370a8614e46838895069602da3fdc0e100b6018402e8cb9041a03f40c281630f2e1ecc3ca90db00be33e4060802100ea0d4413090bf05f614dc1ff824103b6079c666476b83de034c04045998f221e922cac1ef23191516276808084cb031405c855104c912de32c83ab8e42163a132c05b00c234dc0098d1104ca017465c8d390362336c25b861b112a143c2ca859901c208342c9805f19f2046c2e48999075612b43fd874710d6098c2c7872111261ad433182e326aa341a25bc06100b6164c06280c10c2e34ea1d5c6b10e8e199c25b42658b26016c03085d11a71004e06280b90aa2004a0aec6650696037c3fa848d001e00549aa40ad8ba601969c185d080270eac030805b00261514688401387561fec1328065015a17d4030805d00b606b40ae85d30ba2161c65085c50e7e32d40098d3f1a6e186c36f899080270eac13287fb00ca06b405685f500c201742e885d30b0e171439f8cb502ba32842c9876b0d3a017c02d8519195e004c250861b19ee34d433489908027017c02d805119f6352433489911166269444b823d002532d606280c30df13286030805b193b336466e84a119b51fee030805b0ff634ac69b84ad1a791fee4198d330942351a0aec0ad0bea01741d5805b04ca01940d680c10172111c65a825903fa07dc0f2845100c2017c80385d10b0e171438f841305ba32f428c8ce5193a05743fd84a119f5327665084a11939339668284a11a1105760388051069603540ae87d0997b018402f805b19f2341c64f90eb19d932be02e805b196e32662508cba9067129c419426580b60992453d28d0e090eae9ac88a7096212bc1d58065015a17d4030805d1ea237947d481ad05ba174c2e8858708c6171432f873f0d69325e1dd885e9273062445cd0e900cd22ae1968082914f0eac03280ad00c23d0c6f0935900c23e2c28780dd035a017470e85d10b26229c082861b031222b2453c06100be3b4402e8e1d018202e412c844703ee4e122c0c6350cb11196439874c87570eac25484a500ba4e1c232818926b2387a232d35908aa3a221d5c4a9018a02e4030938f00ca129425483ab035a4e521d5c4a50952031405c85511bc6129425484ab018a02e405680650b02165c2a88f9b0bea22ac231893900c2017439f85c50b0e0eac23288b88b03031405c805d0aa2387a1d5c1ad004200640a985cf114e0eac231873f0b0215543934957876e42f249cc6b511270b7432f476b80ba016c108821b195d1c4612e82aa890f1b7c33644658ed61d32231c06100ba1c8438d85c4834f199c25a41038e4a1c7c2e24065815a17d4388805f00ba016c64b935908c6326403281030a3224e46858d43197a33f4071834b0b2e224c16e933b19e2427c12e82ab0776349422389568207018402d8d3880cb118c03280610772119402e8fa51e4a389c287834b05ba3acc0d38e910c36225443e406588c617d4388805f00ba146445884ab09523b7c7168f2905ba086c2cb80db19ca3ad4449818300ca09749aa84870205339628c80510436165c4498cad81b60d2c3c190bf0ee200140334caba51a43ea64cc0611932379c2548de89933016c6564c97818a02e4229855108c701842318f53131b12a47b04939916224e24bbcf8d09623eb24b5c4a509563e7a4abc5f50e22017402d8cdf1a8632f430d859712ed19ae1b982e3127222c4335493980c2016c8108d4c916312a42558fb88f3f098484c476386a2436234cc031224d19ae03083b905c63c92311d29b21f5118e02d8d16831f1d8c3e9415d8186)))) (q (q (ReplayFast.packedGroup 6 0x4fb630085daa7d7139428f8506a7d305342c753e78dba18044684c618bf631829f2c72b23dd4f8e1f883dea7c3213c41c9318a7bf150c31253dd86720cdc17453db819205e29ecc41b18094f5e41188b4a7ab00a400f8152a7a7009c0f153d187160ea29e7c09327194eee01293baa79b0af41f053cb84f64a429e4c56f00594efe2ac93bea78f048c84053c5a7322e429e1c24b01994f061288152a77f1d2c4368811104615fc8f5811b038208129dec1cd04054eee06284e4a773154407a8202a76f107c52753b588de19629d9c72b23e24dea91dc6a5271248ec44253238d4a4c8a9d8c6b10e8d4ebe36f86a51fb14eb61f193ab844e043c0ee53a9a20a2e3a9d3c7170afd4e963598658a7471aac383539f8a561bda9cdc42315794e6678f8b88a5174a2c2bf5397884e07042095395909a4e4642c8704a71f150c382538d870245c29c4c7330dbe1d4a6eec2f1066a0bba6ebcddd0e02375a9c3c423152930f62fc85fb18794e164119302a6f7156498153778afa166c250861ca6eb00b41cf88b18ae21c9a1dcc3b91161414698190510af931a63008c689f8b31e46358c8b0c021b947e2537388fa48f4436534f8bf2188a9a4cc8d0bf2320a99fd2a51a2d4cee1a68f7ca66720844174d8d9b1a06f2992c6ab1fc94c5e7468c02a627048c4fa529ba5361d2a986c48b0cd94b0e36e86ab11a14ae6134865ea55b11f481a5021a0fa4082948c38106894a0e359865aa5031b747ec527f8ede43e293ad0f916f949ce36186dd24e321244438754a48b0a8c32f523b90de43ea915c6df255d489e10f80cca3cb108c54750c180aa43028edc2970cbd473e43690fa92f325e432851c988fa4a5a655c5431955470614b865aa31b21b43a3517f870211628b8c297068944d68fb86c2a2631ab498d512d84de0d9418d512b883626c288ec2950689443e1c18344a1d343a4876c423083629d2874cb4f21b3107c52850cba18a431e20d842314dd4316525841f169141f6211841b14f541262fd88d0a0830da437b502196aa107c52b50078e6e41f27f4c22f23913e4614c91709f17041c8964f7d81aa431a48dc69f123522ce35088b28b2b034c2ca44878e66121a7a1c05725713c962e391b290d3086c4344f2386ae443a682c52f238125de0788880915714d4682403b807622aa419c4ab106525ae4b589769e3f1b749894f1d842e4cfa780c0d722fd3bfe1b092ac9ddb089430b4eb3820249d2758c03923c93ab62ae923a90f7144c43d487186aa21c24ccc22b1331223e115888e8ed700e43b541918442064274bc22d22693a46087934e9d1b1a7c9244e8986da4a0a742c3f72455215606888548bcb08ac2f24e6f82764c5a735c6c92091399e1b28fe89bff37fc72b80989cbf012c1534e57803a007c729c3150196137a71bc7130bc1389e0ea85ee9c1307542f68725082d37fe05e80bf062a00ac26f4df58a6237a61b480cc9bcf14fc30e497b80ee25ec7e589849bcb106c21088e69bc7108c46e4de1901220e440985850afa0e9c9864ddf83aa337a6e7c301019937261cb83e09b8b47dc3a54db38e461a5a655ccab0e1536c639283e49b5b0e442094d8d82fe464c0df4d858a560da436586f49aff14c411886149aef09849994d419eba3dcc35d8ef89a7f12049484d35884610945694d2d9b86345a684d2490ca218ac61b4d078d5a1a9c3588c8e9a0b12a433543b987724082680c417066a40c2458cd4d077322c41dc49a5806226922f2c1170bc933f63cc816499e306848454ced84ba0d5c1554ceb81ca476a672ca35147e120451b4cdf8ace17b2666c22b02ad32fe06b8511219532f6320802c996b2e5c20d8c0a91a31cac4684caf882e110a650c6792685327e1379040934b03449408066933314a478f49918c86134436746f3820e0f348e7426784ce0afa378c6f101961bca49cc309067d246e31492490dbe491245cd11d039122ce3968629264a1d2200cc6692691004e0098019018a02e42a8805d195e12942548e1e84cb12846a2405183f2025a009c26500a2004c2e885d302364e0a456c5590af91ee63b78752848307c4120459580721652142c2850f721f541bc48918baa1842447c5e703b9222e10680df217d09961fe82648f9b0bec3e692c28ff707bc3adc0d3197d14e603880771b1911461a7878280a3031405c85510032014425484a51f2d014629c805126b2016c009811b00ba06dc3fd8d4280a3099400c9359002603f429c805b1a86143402f805b19fa014422884471a1634941a580e3077608643ec888b07e6223a29cc05b0026061466f845504cb016c48d93591a2a11fc00c40658436165c0b14019818a02e4030826500324de49c8401980320994009811b00c24d6429c81b100ca401a335c66b095e12c47d4466b9f1612cc7c845399f1a12bc7d2401984ca018429c8e77003239bc030866b05c63a4a239c21927390066009806100ba14e46fa80fd00be399c73b811b04ca37240608021218a0d2c3b890ed0f26472c742847303ca00646c28d7f2562076c73583ff24e5006600982650a72018473b847303ca046c6e4805f1cce43143bc87670696036c05c8019012a0c741bc466b89623a1a239c06100ba37d407e811b1b92017c73390c50ee21dcc3c7877d01b600cc095866b1d1e3a1c258847708e63a4c0408d8505ba) (q (ReplayFast.packedGroup 6 0xb4a74c1d1205d539e05f8610a9cb2c848868b16a9c7186c79454e1873a0e7c01653dba05613849ed85c4a9371624a4d858ea0bb04f4102902f20ba007404c53eba7d61412a6fc50529bb03ac2a854db86ba0c52a6cc2f508292ef639787311779535e238802ca9ab17442c454d3815a1642a68c7312109216e42d856703aa17c46ef85290b1e051ca5786170b12169ca63902f072e04d42fa94d1298a004c01684cf2993519421094c915ca14fca2fc6dd0e6e517aa55c6dd0a7e52aa43fd02f0e46133c32c802d0d3a030c87d904d10d6109c43f54d190b6377c2fa8dc5299f1caca3594cd8e9621ac7ea94cb8dba4e02a64c4211601531e1ce863b0e4d53163959084a987130478f54a18bee4f5c7e5545fa23e1d4a957c6310dca498495748f389e248cc30e485b90b623cca2f543585b2197a479c85b11e650d42fc842128ca528478f84c11601528627e94a10a6a20c441a882f109a1da47ea86dd0ea61d64382870d084e1a74360865905ea520aa28c70f084e1b042ee82f528a1528690a84fc90b723cc395885b220e108458f8afb0dba5282a55d11f270151be09e946e93031d0415e86350d661a4a42dd43511e613f42828535011e5304a55872b0dba216ca5a87050d3a196431a89811fcd530639585f90fc523ce479945aa97f1bc47b35071886a0e5c1f48dc907e605ea7f3c7210c7618e49f8858e91e751ac4798dc588422ca2479d43508421b74a5f8afd09821b7447888f30e560ffc6e28adf07161ba434e86a5164a18d432e827b053a0a2c7e7858f023641c43a54dc5a4aa0bd46e28fe6a97f1cac27e8535297e216e8f7885aa97f52d43828b250d3a1602a5ed42524aa10d40fc94bba5720d7422c54b98c024e02a5bd28f21f552d636f86a50e0952ce34b8693296314bc24b5435a86a14a44cc8615295f031c118904ca86b0e8ca1a54a59ca612f4a1a944108422c1478f8b06a90f150c3589471914e43eaa1ac421286a377c729948716421cac36e947115f6528629f874b10e61da43588704a8e31b74a3886590d3a43ec4398769271d521e25e8f1ea8a70bd4a4354359bbe394c1ff943508422b7ca298b28a9171574300925b0bb5514e58c88f1097a1ac4374c6dd0e6e43ec7ec886d10e621ac2178431109a1da47ea86c30d7e1c1c38286e90c66038c3e65435a4aa50d4270945309c551c639094a0a86b509492a92b9017a032c272846d0aa2522a2f0c1c10bc14fb62ae93ec9ca7394ca38542f886a49543a194349f33046c77bc2350401394ea338ef728d650bca528e5308da1eb4270851f08422cac57f8b1f0a7e12042fc8f98a94b3bdca35842111fe52940ea8e09099617b48238725082610e493e54a5884212f4a528b329ca7138c7298e08a8cf51c4a208ef7295e51ac25e8c5f28ce320aa57cef728d612f4a52c42116164ecc58f4ef79dee5292a1bd255086a50daa52d4a528c952b6412881d2089493e39986df0bf6493aa55c421163d52a60e09424a94f0d3c3e854a5a8d6528e2109107163d52862c787230c7611bc81784e50212032428f948b03b93e9e0bc85c49a8b3e647d384a51a895086a38942114ad3bde6ef94709cd33bcc734861b1ded31862fc8c60a93f07ec20a549d85961a52a4dc13d0ba15266a3a8c80a92f1d043208726a92b01240748094a92718042fc8c6aa88b511456754918e7e1742a47cc9f082152360478506a917141c0fd858ea05f105c8178412a9130e5c9905487884e1052a42c60118cd520e3918410a1fb43f43a554819a6a2962a3fc421146951f631d828b0cb551ee39f8726a8f301342c754778bf220944429229272f4e5c83954758dca4bfc84e92aea5734ae418a547388422c1298dc42115b14a5694a9318a5bb4bfc84e9460908711f498d92dd108528fe2118a3ea8e310842118a42a8df094c103546d824615fa95cc63b257151ae2108b26a8d32c7c2108b86a8cf4ecca32c4211665518e44494618dca1ccc3a9545f88422c82a2ec421165948761c588652439516e2108b18a8b31d2ca2bc86d107a50c2a2ac48124792c6e2108b1aa8470af4a115453819600ac18a545183821052a27c0e7012951361c48416a8972b142128a4aa893102c393542b890250aaa23c5fb0ea551162128a54a887109452947ed8fda21aa87ac6290e5a43d29bbc38b0e761c6240fc72d1681205e41b881f102e1cd42ab85fb26ed51060ea85ed0e421c94818865ea87f1d041f2543d8bd21c9aa1dcb33287310845ce53c18112080c9e08204a86f327c6e45435993e0fc46e454338dca2e6aa18c6af2635194e27b93070ca54cd62108a449caf11b499a4e539ca6395c6ff81d5040608141298152a85f1084585542d884228daa15c84f10a620e44068d3f066213daa14ca570842290a51fc421147d509e29580cca84b0e5c21a8412a8471d046e45421884a2b42729c0270052394aa0fc04b012d507615e869aa39f48f48e7541b88de191aa0cc2f319d60d12a0bc57503b217b2a0ac423156d504e2118a84a823120481a540f8e7e1a42a06c39724dd502e233852709bd50263928412a80f0a5c19f5405882208a40ee540381220d02a00c4230836230a9ffcde312554ff601e8f7ca7f7106c53e53f98a3e15429fbc73f0d354fd61c082eb05da0ff403753f39f9e16229f8c13500594fbe5ce93af1731) (ReplayFast.packedGroup 6 0x15647ef45778a7e031636e87048187156496640258186411c01280c5252615b4996860d0be21544267948d0aee10dc2bdc0130199031606180251fb6488c8238fc502b6197c062903105ba0b64392871f29c23f9c8268459018e032c129857b0c2a174c81585ba9fcf10dc21c80cd09923f9a911cfc50cb1118e39b8754818700940ea8fdb08c6030c32c4fdb803e023c9f540c3804a118c7ed80c2a143150ca5a426388422c1a061c1d50cbe0b7416c828b018a1164a7581f904c6030a827c38b0e620f027edc40b086e0094231869d039a075432f86b305160314a75856f0e4e1ca47ed85350c263f9c27d844f040e046c21384bd03aa413c9f792812789413e25e81d50382519ca52904f24465262827c74d10e610843b493bf296a2c727f3cfdb0a0a11c404491489fb741d427e84c90199118e0e881cd03aa18ec31c900b08c653aa7e2c7230c7640ba2bbc413082a0e742bb4bbd98f215646294025804a0754a2094af177a185a729d0f920c62f02696c66926a92ef629184cb09f9288e294861694271044504c01329c1226e7dc8e9b0c363f0a185d4e10821008e01182790616033240bc5fb209d15de9cc94ea86e31084a72426381ea41d2012c15b0b9200949dd86390cb2197c16e860f29f2248c7b440c581720312061c57b1fce141a012c60f1fb6030c01486390cbe196400f82dd058e52f416f82d90d3a056c0a982630b92009412a844f0af612f4a528e5306e215dc78f8a1c8af7141427e81f90aa2032c82643718c72196400f865f05ba1a740ad802902a6183c1ff84bd294a394c1b88577824637621b8c4211392270c44d86e8804b00a4a5e817d004a081c10084591a5a02240e081cd084e10dc06684c909fa14d440b872b0af5030e9f5808f01120314a75863b0cb21a7406194e1082e0704208844f0892109c0ad8577298e1ca47ed9255004e05f40a9908b04c61724696837109fa14d42bd8817943a4ccc50a457b8e8e21d49408a13102e28221b8c60f097a52947299281143a28548f585f724b5098e3078fdb02b617249dd8029003e18e40a986590cbe1a7435982dd058e0b6416f86f1144652f40be87450e4e0dc410093c1089e4134065849d0aa211c4a528e5304c6183c7e24263977a1d1c7b48f611e923cec70a8e4b1d92345c6ec886b0a1e03742bd8263077642821b8c025039a102c207845906e209540fc80cd09921412a5ed425086a07340bd83de944700a401585c90e4a11b48178505039a07e40bd8459084e34b451153bba7d6023c04480c5232653aa062c0c527764ae62a884fca32718ec145865e944728949408a2281874ae4061830b29d515de39087250aee197c0e890309fb7056c2e482531fb618e432c865f05ba0b6416f8459037e06f421a843923253f6e129815b0b924fac0478089297a3f6ca7884fd0aa2031406580c929d6538495c80270c76104420b81810cb2197c22481fb05be06eaa78d3eb297a023c9dd94eb0c76531c32c86b30e893f6e7ed8576a9df17e45c35333a21a17dc9eb524b96fa278c5a1885b0aba4112453c6310db61b0243fc61d2666177a42dcb870bee2df20adc85b02b6159c6ef81d50b12163c2fa85f1295e04d40a381490a52185c2d285a7298e40bc391839710fe229c925869d24ea4f9e35886a7173549d634b869105761bda925c54316ea53c45a286dd0e6e40f25bad4c51739229e5c886b1114d21fe81784cf29c221fc49749238bf617e45ba415b90b6248c2b2858f0292056ca7b86b1114e36ec36e90fb11a221cc2fc876916ba417629d87049b771cac8828b86914f2d7c5c786dd21f6180e29e88a682b7248c2b2858f0292216c0ad8dbb2912196434e8603173a2e245a285f90dba1cdc9254603924615942c7905d1b76196434e865f10b605243598602a0bb42ec12a85050a0e4fac7f3c4c90aa1180e16c82dd08b2109c94093ee82b7216c49185650b1e05240f28b81171e24645c8891d1b761cac36e86b10cbe522432c874711a23f6416f8b3d10e60874301842f0ed252dc38280e30a6a1e0c27e85070f5e1acc16e902b21760914378815b1a3936ee2b2858f028e04d431d86391fce402c06084638c2a118a491d05d027a4f9c82e813d29aa216c82e814929ea248c93a81c10d3a104c2138dbaa9171304a4553e78e4a53529ccc0c3062949d639089230cba07048184dbba9ee4f9c87d886b1faa4a0493a4923a0ba161c39287210e3a155442d814929ea54049cc8dbb21f61a74491865c9b775404436887329fe208c3b4842729de53f4209853f03f6196434e870b0a920cbc6dd535da05e0804102801d04aa0262491d32329f64d74491550197022ddc5af8b8f2a021304300925aaa032e045af8fdf171d53f65b294fd16b941762c8905d0ba153ee14594faa9e7088c100505d8b1e1c9439094f529e64172a7fc86b1faa21b4411927529fa43e45ba54fda21a3f7c5ad5399973a2e245b384c1273153ee14e8fcea9f34f9c3588b90a9ef2e745c48b6709824f12a79c65f04a6081c02594bd013249a405e80e5036a4ae4a7954f5a9ea534ca6a87210e4a15a432f903103f64faaa7ac13d04a6163c10382010e42197c32c82df297a49a416e81b4a9e7112420854bd87e652f29f3cb8116ee2e3c9f38b90a9e31b7446854ef95a22b0c7ef8ac8a9db538420954eba9c2))) (q (ReplayFast.packedGroup 6 0xe5c1c4872508422e745a2862b0e6e0c945c48559108e50e6412884f110a5142192cb9d0c560754a8187ad0be217d4a57860b097a24bc1928b66925f24bc82380cd086e4b6ea6c94a4977b13fc4c38bbd25b650e2a5ec42720c54b6e31592db084250940e0925505ea2e24061882710924f9636e86c0a5b710845a28b890bf24b6c9aec1c1018620a444493baa5b717e4209842720c6220c40894fc977b50e4315842103aa105c64f8413084e40bc8188bbd26ba4f9408d8253247e080c5bf8dff0fd52ef60ea9425168a105c13b82f5082610e482380230996389c2fa94a4930f13fc4c394c9177a210c6464987872213fca64944d130e2b9496d8b20a89b0e444d394e92979261e27f94c90722261c6418bd325b747ec40792daa3f717e47ea8821289a418a4c3c4ff0722261c8fd90310382030c412881325b74b4c5e3c11b2a51261e27f94c907222f1ca948391134e28748fd811b130e547c632880f0bf6155c96d4987930e1b744bc869f1f2232042b7863f28f554a61fb83b0a98f15bc9374c4b8bf2030c80e906289ff2c34a948c53072253a44d394c9189613fc5dd94bda4aa10d41f58c9f291e1d0ca5e44ff8bf2317c3158b0d298e13fc213920105ea529636e93bb213b427436044ff838217e41c890631106208c91484c118361b74a85832109fe0fdca5255378bea15543d6553588422de2a99c42116d954c62108b96aa5f038c3e4552d8d5625e2a95c421171150ae3fe877a88cb210423251f1a8aa21b2194d1f125310c96240942b0d8a0c94194497992f2216441e884d25aa0c94a8253e1a7c254123e6c3490f9954a62108b72aa4f2ca4a92c4211721548e2108b6aa43b1cc490e552188422c5aa8ad5150c565192a8ac42129ca2b94a8a8824916b22d430f4fe38e8e3f8c96a551fa48e4b4c632551d88422e2a96fd2df10ad0ca61948652a91f0e5ca478dc8a8b7516c5c0551b8e6a157430092890ead53a601394e8aa33208c2ee5517811e081aa7fc1d5099e53fca70551587161cf442355138382080258dcb1b17055446934817d004e0e7c8174ad7a1be4b5227fc5f91e3e1b7425e8ad70e1214d427f550fa16e1084491550d96fa2dc47ccd2431f3248faa85d505213a1d6292cd2590d814b169628fca91e714ec23c88f2aa131c3c2ee54518bf218ac36e875928a21d4a4bcc62b0e0e0c8419589792a09541e356938ea16f17e485b4a0d8bf217ec5065271a4e2541631586c0a58f4b1c817550383aa1eb42f894af1445540626794e0a9ff04e40478204a9fb11f445654fba5da1c2a9adc54326b5210e3568842a9f314a430854f7a3d64ca699486be90ef075443b5233a46613c2a56c55d0bee52b488654f58b7e17042968614a7cb007401393e4a9e314f427854cd8402080c0248152a9770754a5d8dac80f702fc30b4025804a01eca64c1d5298f36b41c894bba062112480754aba47e2c5a7ebcfd70e9547ce39791f2a94b07ec1d854998192152aa46c8610c39422625e9088a8e714a427054678536197203dc07b0722421aa31c56f0e4d517e36e94b6a89b513406151ef8bf21cac8f78825110a030c839944d8382109c6d65441897a13f26d7cdaf20694fbe90380c2a7cb054c7ef53c588ee14ec9e0d06111594bae2fd938890c320dc4305261993e0f3c20852079052518a0d8c1b1240d4136975888295af216442b884d1faa1d4c3ac870d24c1009603d81d5004a2b5c8268b9116ce14fc5ce94410bea5094a2f8b44a09b413403d802515ae51042fa939916ca3f9e3958fe6a09b01ec0ea904d110a21bc56b94251fa22cf2826c07b15ae2e3c826944095af009403d81d5284a51042fa8ad7299237129ddc6dd0e6e1d4a56bc07b03aa51042fa9425004a4eec2108aff15ae4efe39894cc95af52ac56b4aff8e563f9c57f53bb80f651042fa94cea733532c967d3e5110949d639f9274a59b14a426f507f88ee40d2826c5f5299540ae17a86c09fb752d49469322967314d42fa861c916b070477b475b82464b4a375c26929b5156e1f98f92897f0bd4a2641c387160f0a0adc3fd037d01ee012875b02b63f6c0e1807b16ce2dcc5c4902b173901ee3ad802502b63f6c0e18b39116a2cec5648b8716ba14ec23b8917259e15f42c290350e261c5c2ad904d097e1cc43a5886d10ea201c426883709f21874312807b065217fc36086eb0ea21db40c290bea09b11dc278920b101122d683f855908ee14ec82688ad09822044a7788b4a0ff2cdc398910496731d6c012815b1fb6070c5ac8b6916e22b1429d84c120fe1c4c59c886d100e213427a83290d8941fe5b884c120a12ce67e88b38a0a317e49eb930283872d7c59e8b9116d6070c5c0475b9fb600943ad504d88ee14ec2be84f1101620520e1c4770e62070a3adc15b03ca413483f84210eb62c845998b0120571564260847720a11d6e210902b15ba2bec39884770a761d2c4368875100e204441b84f90b0a18743128039024617fc3ad502ba05615642108ad715fe0e2c39893b30bf247bc3a5888510da1d4c35c8864a0ff056c826842116522bf458c872b08ee070e83f88ac802f070c3d38016a44711dc456504d84c651cc2108af9161a40ae39585f91fcf14ec3f14fdb87e23f6a7efc201040a039c04c4fdba4aa327ca1281d1039a10d46e483df0e8605ec12994ba9f8b) (q (ReplayFast.packedGroup 6 0x17c42fa860d0c16163c0a384ff097a17d42108903005a133c4798b0089ff12f43158b45125e23cc5b34281864a18ac11b839707121c94a81828115ca2c5c590873d0bee157443288471036209482294e504c62742140c23707120e441cb862b064a1c94a818421168a2dfc39e8b890bee1574432884710362094822910d13ca098e0e0813d220508de11b84ff28d632f4a178263163a18ac11b8c7709fe108447888f516322b7c398838b0d5e43ec436886b107a213443287e10ac2158c14085d7299d32f658e862b046e098c63b84ff29d232f492a942505ea327c0e690710e521d046e28b1116322c9430086e5213a1d4a6e2c42109fd32f6315842116222c6456f855d24392c7627f82371b891f2e39f87270edf18fc65e426389fe08dca35876f0c560c9427f82370f96098c1d1842128b61564a17921d15bd1f2e131872b0e960e8c210945b163a2c423b7c7cb064913fe11b876f09fe4b6c5c74c7780464c923b7c76f0e5608dc27f8b8f18a252ec4c38c7689ff1dbc11b84ff272f2ef4565529b83aa104a27fc4ff0edd3bde3008b10963b156442dc60116751f2e39581d50826105c21382f528651dbe11b8b9106e34b6c192423790b61dbc1b88b1d0bf21f2c210823720ae2c2c2ac8b3b295508de21088fd120217e439589cf0e9621ac43a886f16763f5441b94770ac241cc3a9861d0c3e14441ad80e1046e1e3440184c509ce2bfa3e5c5f90e56108458a855d05f72cec3a542818c560ffc35f91ed05ea0d542088427209e098417d87cb0f7e1d843b182810d4249225dec6dd2a59216e3b78371177a2c7442d85f91dee278c82b86ab16e243ec2ac8b3a9def17e439589271256492c435887510de2cec7ea883728ee158483987530c3e1874285835b047a08dc3c688031ded492e7e8942f16852cee436886b10463f549cb85dc90b717540f283ff16fa216c59d818304a61aac87d924b10da2dc4411813d2a264432925c55d21f621b443a8811104648f441b857f221a120c30f80ff025216648b14b3b96fa1cbc3a58b7d0baa21b4435882310324434a54924a963b1dbc1b889158bf24b0a194c8ed084e104c0e0832891db1cac94d476f8ede008c5de94690ede50bc48a876f004651642b2837108422b744768fd110da21ac4268fd5255e52bc58e49158ede50bc5de876f00462e1ca2c8565122a0dc459d8fd110da21ac4268fd5255e2e14a57c73f0e4e190431f921929d551665de876f004651a41b8872b177a1dbca5780230842516458255078e0a17f42ff94d9869a532607187d0a95f008c5b48023170e515e3578b0fa8ae43ea3b7c371177a1dbc9928e53161d50e61f894369ca751a421090b725852c3e49192c3170d1dbe1b88bbd29d2394c3b78b0f24aa509464f81cd20e21d04a348421216e50e458e4b0fa8d218ac2108b0515ba2c3c2ab921c8edf53a44918b870ede4954a128c9f039a41c43a08b8528731b9435088d08edf2e1c3958b3b0ede4eea729c371177a075420984172872109c2108e53162a4b3e96790f89ca70bd421381d51ca652ae35590faa873075417a84270e565434a19c74b1ca721b4435884d1faa47b483984bd0bea17ba1b8cbbd064a50e41b8942f0aca17e472994ab038210842fc8b3315ca18ac39b94330bf25292a55c413082e4b1c21382f50e521cfc3ab8883084221345998b31240f1b94a824e538aca17e45ce8b450e6e394c0e0920728670bd420884270eae220c44388230ed248a435d9506a40f17e4a574e53973a104c20b92c7084e0bd439f94332a150dc6a1c85d5177a53a47299255284a327c0e081cd20e21d042fc9207295620a41b854ab9112108459994611661481e2fc8b9d16fe2e6c903910c9ca750e45de8e53038252ac2fc8b7f2a36109c20882f5295d394e2fc8413082e109c17a8e53110a52bc2108b3315ca2c5c315855d248552be5ce8b450c565292a55d5210baa1574a8a5439977a50e49ae802383aa40c48178417193e008aa1cc325177a4c949aed52b16414c962b39502977b4b6c1928bbd0e5647bc840944d09fe2f147e8886d102240a41fb827b0762046c2bf871326494b6e0a49528a3f70a2414c802ca1031cac0ea84132062109c1d9811b0e9621b443588111faa15fca9b9072977b0c94a64944d177a31244b88973177217e47e8886d10d621d443788231faa20dca3b90732702187c30e8427085e10c428880e11b5a44540e087ff0bba158477bc53f09892ef619284ff8d561cac27f4987978e420227bc4f71fc913fe7f184f784f640a2192c025064a2cb427b83912a6113de012832518b22cb464484f718fe54c42fc8c91289a2f3c8fd880f25a6046c1d9935d206113de1928025165a5324a984325864a2ca44c39524864b261c27f832515a62ccc3158bbd0e4a0e5c57284f716421564921943889ef2ccc31581d52a061eb42f885f5295e182c25e92db1206109c21b9063019a220c8238255100e2c04101848100f213da5decb33177a2c842ac85f91dee07040618825104e20a4409884911121d6c95789d11662490c572843507e61d04a47524387161cdc4234ef7a84a104c572842707161cdc9659062977b07542098417206240bc2138c9f177a008e0ea841704ee00ac2098439252615b430585f10046411c26f4bbda9562c5c08d8ef724850c9627f8987177a) (ReplayFast.packedGroup 6 0x17c237dc36f0df54f0e2968498a77f3a6c6a68f2f1c66217c773539783c608029c8c38f263d4c9626784fca61b136c2a943e787ce0f7a971c4a31a714b6e2b88118a58f3cec961cf690ea23db226fc57503a6137c944d2cd0be1137e2f585ed09be074c805527f839e17b2925ce151a2e3c54764885f1cf93fae7f5909d249549663a08fd70e4d492e09983b0a417301c2fd8bf8a3e70f948f8c1130e4d47be7908f62a33f129c2598d108b3f167c2d3826ca3331d0c458510d8cb61c8c1d75103826600b284ec393072a00b27ebc3991fad42061e68726a0ef41340da816f03c541c62d785a30e4d41360b581b4a08b3f1c7c487511f853f5e1cd802c9f97148c2a54f998e563f5a3dcc72b0f7132b602b8cac98cb14ec3124c3d8bf6319250bcc3d142d3abe3078eaf0c2d3c867b387511e713b960a483b49d5f073c12582009ca71d0c2b8839b0e4d387e7e7802d026a162a70ec5f511a137fe12582329b8b1d0c83b4dbb8126140a65ec17107bd311609d83b4987f1c941f04a17987e18046224a0d941a285c3008a0e996f0e843934ca7839e17c263bc1772461311e085810d0e4d00963958024978f0e6c1f0425184a24f0a5dac5f927892cee0438202963f14f427a4b1d8aea17b257fd04d0ea9261e043834092f31544283492f8026401248ac63723b5240e21b919891ff073420a48fd810e0e141a048f38dba40f2192c325133923c639f8692908f387c65b84a91c391ba62e0919f0b75175e392921903aa175a362c62b26291ae617a86b88d7b07542f846b9897a1b122ebc7252a0217c22b1c4fd013113fe15a83e4890711c4a7043718c561afa194c15f1c290c9692f950485f747ec1d742818db64c3211bc83d272104767908eae804b1cd439b8bc080471cd4300855d25121d4a00bc017004a008c5918237002e00940118b232a3a4b6c00b802500462c8c08e82378722547208ec01700460094591951d002e008c0128c4d023a31cc644872b130d04760128017004632246268b2305025472011c025002e008c595811d046e0e4496d4237804a005c0118c9118ae2cac11b8025002e008c6488c5716560474140c391210108de63e91ef023b10845ca4023846e00940118391023a005c17d4237846e047494985f5273108de012802307220e24392811d002e540c58d82810e5631843a5855d10da21ac411884d10ca3f547e586bd0d724962011c025002e04740118c77046e0bee58d85f927310a06a9a8b12846f4b6c011c2fb285e0bec011811d002e009411b8b1b0bf21cac1948324846f0bec011811d002e009414082370bf24efa11bc025002e047417d80230502311c11b886d10d620444268fd5255e31ec39f8371039a120c2fa86150a6214b483180cb084e480464f831504ee4fda241d4e9134e009417d8023002e311c08e823710da2044426886b1faa4abc63d873f06e207340bc84830aaa174c2df4483804a0bec0118017188e047411b886d10222f1c2bf4371a0624b1c1d9855525c50beea74811d002e00941b882fb289a495464f8c61284a0734838874103822c6c24191f308422c4a241cb6d27de2e4a17dc017004a0dc408e848318c22c6c27f872b16da2de42ab82fa89ff1cac210874b16122c4c2ab8b3a89070dc43078025002e04744d382810b9a54446308e310906418c90588848907109c1dd9201193e3b921b8c025002e04740ea8413084e52ec3958371084249fc589437196da3e645bc4325aa662c22140cbb523de2f0a11bcfd1178504760128017165a54c41c88370802f08dc1c88017023a51ac5c7411d823a0c9400b8237072e0ffc140842111e22b7c58c862b243a1aac96185d70dd10a0608e82810649047608e8325802e08dc1c895268503005c11b83970e4a07543d685f10bea12f4210856315bd047600b823707224e5a00bc2370502005c08e832529461c940ea85f10f5a163c0a385f5073e0e7421088ff15fe133c0164325823a0a04a32411d850208dc1c88b9d1b7608dc1c88281173a24a400b839f073a1c940ea95030be212f42c78147249600b443684cf100e2d9423c884a802f08dc1cb832505021cac0f283ff09fe211c2108b1f120223f45858ae30ab217e490e874b0c5a18bc436886b1022208c7ea88ad0afe030c8398483023a005a423c23705020c9427f87250f5a17d40ea85f10e560e441cf842111fe1d2c43588751faa20dc839861f084e08d420a94cd040653fc6ff44ff846e0c94140872b07220e240f283ff1256249c5b884ff170e53bc2ac86ab21f621b443588111046219491e8fd50afe030c316862f090641cc07f8017842a005a27fc23707220a045b8832512521c940ea95030f5a17c42fa84ff29fe1aac5b2881ba3e243ea27fc391073e5334653924a8503206c27f8281046e0e5c2108847122a2b72423c72b0e9621b442691f910d63f54439876910461aac36e92c328a24a04a5b87050bfa17fc475842f2991206e27f8281046e0e445de891515911cf6a3993da89ff13fc94985f525860a022b1cfd110da21ac4268fd523da514c83944ff850208dc1c887252a0613fc48a8e5289ff08dc392950305020e4449192c2850313fc1408237072e10845728b210bf21cdc2b0c6dd0a861ab481e44ff846e0e4456986dd0d5a25e2140c281064a08dc1cb8391073e0e743928ddf03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x127a007c00f2b23005484c558f8a3a144430e52838c6a4a0a1e2c05500ae0f12ac6c381067d562e84582e8ab13134c2f855878dc217f43a94195832a5366083817ca6af20449ab54ab88462b0a965c41b15cd428e84e802d025e0ec2815c63f09261a5a790c14920dd3c2e39085ed0be211bc9664f03a5961d5a6dac7250e3e16fa559c6df0d4a4b5a532c6dd27024eec5e64a3d8dba08dc96a48d38dba4a541b884e90e09233e7c08f271b6a410c1918f028d53181405b44f78a1e0874a6c43c3849e0dde21e8458834f069c3a340d79566035c55683c30d5221ac7ea872b14ea0ddc3aa842710da213427b95870cbd1f3e1c0893889ef189c3918637082240ac5584377ab0e0dda1e1c0d7155a562455983c31fb20ddc14d94aa87870ffc06b8aad085229941ba90ed14a10dde36e86df15622abc31b928286eb0a6cabf40d7ab122acc39586a910d63f54439876910da213441e88d3119e428c51e842114a20fdc06b870527021d549d185f50a1e0874213837306ea0ddc22c91150efa0f0c53a92d714ca55fcac0827b2176194492492970c5e2abc84c8f01057a362a1e1c0132402528c8078dad05ea01341448109043e541401681dd156215cc199c4db0bd5035e559872b2b1228f42108a5109ee0fdc354886b0fc23f54439876910da208c3e7883d11a6004c36c86dd0dc21b8c36f8ab1155e18f48f086d105ea562c53a94a3201e0c44187804d04f61944389862f2b1a1d5c785843514ca0f041e1821b21320ddc38580d706653c2e1fb900f0db23cfc6d682d908b23c2cabb87011e41563625e8013084e1d446d681c10212178c01684db1545562e20e8a3c89ef1c541c484f6a1475624559872b0d5221ac3f08fd510e61da4436883d00260c741c0958b25220cfcac68ab112720c1c53a90a31fb248ac20d86d9155e294431e91e107ee484c8d383b507121c7c1ca8a6500920f0401682a908ce1a6a851c8d3119e109c214842b085a29941f884592b1e1b7c55782bd05d2428c1ef558f90d63f5443987690e0a4e04abe93a2ab1b1b74aaa558b863a1cac46988cf04f60a4c32892d514a2189c558841b14ea0c2490492550db2299438293810eaa4e8c10e842f2af9562655995890d5e2ab2ac4cab30d3a1a9455786350cb6561e14b829b2b0b561451e46a98d52561c55990fb26461aac557888d1559561e34e90fb156552ae20d8a508d531aa451e94ab155a0a6cac2c42114a152aea558ab2a1bf48ac86f8e8c8d532acc35494ab15591aa614b8ab321f61a7432d86350d522abaac1c3f304a61162ac0c3eb20dd55fe1f591a6aafb038c28787d0aaab18ac42088492aaa19429cad3950d7d3abe09e90571d5d017602e94ed021e00b2857c073000200148574583907a204432a83a70b0515f682f857caaf7405c29085baaaf30c3c1808016aaef087c07a90c2aaeb087c0ed514581e2016c1189144aae703fc10581c4862f0c5c18982770d9d55c6087888ea2eb086c8ba556f81e23f2a820c6cb208155b6075851f09f6025c00f84dcaad718dc36855699d920eec79d55678c7a4822a04c1d528111a6606886988abf03f42af859ca6df385c9b78d18aacb12f436755638ba2162aab0c4a51f35557e1fe81bcaabb4a343a4555b9d86165c76555598e461c6c1f2555799e619a46885555aa0a09ec17a833e87570eac32f5553a4120c24a4147cd81c61f3248dc73312354b060c29552a3bf024c282403b81aa00ea758c0d31d61064608381908fb301543ec5095841e477a17cc2f92129433e33492c1219e0abaaa9c20d28b555463e0877700ce001c1564ca980e632a2aa7c19728ed55361c2837d01992d0e5d4841b1685552e36c8704aa930604aa3c3950761551607a90f2a5530d8c95455439bb2345c0c38e14aa830d141a1837d0635418e2fc9062aa7f021c887553d818e032437b553b8da2399c34d52e39e2a3a946d290eb1d9125ae4b58d2f25c63532a9cc983236a13f2a9bc17507c954d61f182c307d154ce0b483e4aa5b1c7438f8118aa533f5c8cc55278112140a7f5d4e1005a04b40e885711fd552ce3a082bd296554960728098aa4318e432c551f85920fa2a8ec3df0582196ca8dc7230e360f8aa8ac2b504f11a2e3458726aa2315642c1550d835a06ac17855038bd617c48ec822b0199152e28f854aaa03159c2b581e2a9ff18ec147865aa9df043410254eb843e078a942c2070406042494254e98736078a61ed493187a31e2a31c02d03a253b29e9c56f08e13fae0b581188183078c060802c997f00f465f4eef8e86518a6e3c2a51fd5370e1c7926e994b370c66a8dc719493a862b4858e91631cfc458404f8272013a74fd3d30625366e77a8f15064636926c9c231082536266c48eef1b360c9c7504d899b120c7c1968d929b1336241918e9e9d733ae46df832d1e59539e7eb931ea9cb1fac2f794e38a46185a478c69511e2402258ec1d316394c7e2b6931ea99f0d741b186d0a9930d74189549981765262a5dcea51b4a0cb478a54af844e05eaa54d4e31ce13c0601e8f00a9470e441d84aff87162bfaa3bc227021e05e2a39c22903c551ae1c889a6a8d3108420d8aeea8cb106c5ff545b81fa058aa2cc3670635514e23684dca8a30174116811327920602a26c3e507c250ce116817a89071c943918482a7df02eca7353db9446) (q (ReplayFast.packedGroup 6 0x5bc606f80db2ddf355cb678c94addb0f3c6b15681ad0235c28ded1bd1acd5baeb748d6cadbb5b746b056e98a36147428b8d671ade57746b456e78aa235aab66d6d1192a358416896cd1ae15b961648d5eadc759a46b856e1992a358c1a680d92cd63564449831f1aba3f742558d6685930b246b056dd85925b72b6bd6d721915a56b4a90c8adbf018406683612dbb1bfc6af56db8a5e127ab6cc22d03015b5e01a96a8a2a303cc8a8450b8a16117c26256d585a6129c6b856d385961162b68c2cf1ac15b3e6b681af015946061718d6082cb46040b256cd89623592b65cd6f056316946b64011843201541dd93710f0e43943df801105614dc6005800d26e15b2603a826126a95b1e1a3835f06c2356c6b1826107765b16158879926795b0e6b980bd0a2214746b58ff71add5b06b5a8246ad7f08341078d5307b2358ab58c67b1ae202fc05d80bd2d62325407896a11ad61c0c6af56b18d1a5ac28f8c11123e15af62548d6aad774e74b5ccd612d6f11146b156b5830606240bc8d52ad670d2418f8892ad63359c33d96af895635c2b56c2310d9645e2b55c4451ac15aa66b082c31ab15a9e35b831aad4b59c46ac56a380220ab2b50c05b01de0332b4fc3ff2d3b07940ed566d841e0d343c152a9814e02cc286850b0a1e14446b38d691ade35ccac992a92cda357ab4dc34b06a2357c89c8d5cad33067488d569780ce5a5601b8d64ad2735841e98d52ad2308bc0bd568f894e5a36b2c8d70ad1706846b65689863e3572b43d67d078d451628c91451add5a1600882aaad070ffc221568185ca357ab3fcd5f05c23582b3ec4a11ac959ee1e98d60acf3128c6b243cf879e3582b3bd0091acd59d602b878d2132200c00a84c68f3f01d43cf56739ada06cc6b0501fa03e0aba8a2c50d228a35aab38c2db1ac159b6112852d00c219e46b8966d202e03346b580ed09663252b37c4471ac159b63468d5b0696198c1b48d5d00ea098484c91691ad6142c6b495dd1ad959ae1618d60acd30b446b05667845a5996b30817f2cc716a46b656619ac259760d18d6c8df70dbcb1b86fa833759746ab819b021e355410a965f888e358ab2ec20b1aaa0ff4a3b565b8032359ab2cc2e71ac1595e2d68d6c8cef1bf437f8d6b1abe0d84433445d8cd2117428d848c8ce319dc3385655810e081ab29c13d02ad5946b288d2f09523e5ab28c4a1094a350ab27c3af20de01340a7564d9042203ab25c5ab0b421c9a133c26705e5439e06c90e6ac9316e439356479fae48bab22c7430b7d590eb219645146e048c5175645823e04845625643938e26ac09289c0a6531574994564183120592b1fc22102f558f60fe963b809205528d5c213202a1e9c3da816323560712791c25d1e452a4e20b8229082126ee4dd8a9302462952b1ccb3d15be09fc5e456378e461b2465750658ab241942ed563588524db2b19c11503b558c625484a11a6558be2568fa4ac5b1594a3d562b857a0bc2b14c72b1339589e07195a2a653130499485daac4b1c7c39186908cd71a74255866a9b671c7c6d95623835601bab10c1b300dd587e0158029074158768458344ac370a4c6225619805215ccad4c5f12b5217aab0bc253027a494a892c09303a6073c0169617224a4bf2185d619060a0c2ab0cc02d03b253b2b0bc37d2a9a132c2f591470a05175e0ea85d7040658562278412ac2718dc0148309073e48248c284170a56076426e5611861224e4b07c34301d2025ab06c63b051e197ab05c293067d582626684fcac0f0dbc36856058a5645ca888ca250a7e280a42ad11110a9580e076916eac0317d472a55ff899a1b3aafec69b0d6957ee07e821b02c557e62f39000abef20f432a55f589f24c1c32a55f383aa5092af8c4030bb957be0498a02abdb038c1bc55eb8842271aaf4c30924a94dde3149376a8b70864a2d41b7836e0b9c0dc55e793ca09fc51455e5952e048c52c4bed97da106c5b7415b84a6056a515ca2b02462e6aaf1c4950b852b5e56b899cabc318f436855df9d9a38641dd8f3eaaab0dccaaa55dd8b4a402291ecc47005933362f88ccd0bd5463691e918cabb70c1420b55d981b64482aebc0ed04b154a6a94802ca55314c495454fba9f61952aeac4d31c4d574e23b86af239d37de298852923c1364e1158d9285031a9c14042838426082c10b8df6831f036c1a4825f006a0c7c1bc818f0505091630d8244aba30d3486b4893912644820b8c5650e8605c42e055cf8bf24e0281cc72f0bee40e2a92c0432a4950f6a1e8416ab9b14c4adf55cb821204342f655c98d3e1b7c399903caa8b0da4aa255c786ae0aba61fc71d187d57161b4831aab87148424e5509857a0baa410c5f91faa2084a848752ab8311e432751838dee460c37c55a585965692aaed55d0e1556fe1b786f68faf1ed43eb4e0b9a2e062470a4d0b9a16062470555bd804e0532addc03100fd56e60808162ab6f311c0a655b58dde0c3436855b384ea0c4aad8c229081a4712ad7c5d503b956b6191834906f156ae13a9042ab5308ac0ed55a7845e05faad2c3d907a611626bdc07500e635eaad1c25f063e1f2217ecd5f1ab20bf46ae513d841a44f2ad0c20d2b3e44f689e8160ab3f06146b0559d93ba17ec4ec559b89061042a57c10f295d409e0229026ab3301140a9559782fe05f405d9595803601baac9c52708ce) (ReplayFast.packedGroup 6 0x357c11c82e50d2908e6b678d571ab603746b585211ace19a455382392ce6286a0cdc5b71ac6569c6b083d10335569e00d95a70a4e147c6b38d6b2cbb02fc2548c952d1601baad3c10f1aaa01cc16485090c12356c02b80b70f4e02fc2db8d6301f6006c0138d692b4e0c6c1ff8f1d1ade14b42918d671ad612a464a966702d201baad3cd690a1201cc16480570f1a200c35b89570bb235bc29685231ace35ac230853d0989255e28484c708be3592342c50901f6009c29785310a56359c6b78d690bb23c7423086848b6f18246ad8057021e35540398111059203ec0138427042a255c8d2965d0f4e16dc284852f0a6214ac3c68d671ade35a440185d91e3a118420295a7098d16deb2e87a712ae46940878d55042a109c3048d5b00e6044c08882c9004e14dcb468663237e359c30c8d5d0d1e16dc35b86cb1ade35a428c85d92ce9186610a82c901f600a413084050f3e1d8c0e485130f7a17546b490db09ca1adc17f45b78d1e1b2436587270be216dc30c568d8df2255ab24c5ed09c94af6b6d92bd2c915a062da96daacbb00a4088811312ae043c6aa821500e60b243048d5b00ae469405b85090f82109c013965d1ace144c6b486f90cc61d8c6ae86cb0d1d59768df9342a34b008429b80cf01ba03342928d6a92af008429b8d7312ae033c06e80cd1ad6148c8d255a78d6e1a3c6ae49579ae6043c6aa82150c12356c02b807305925a04b4687870fe2255c2c996571ace19a4ac8d5910919255e4ab91a58ea235ba4abd68d005246946b38d6112ae5974ad349578c12356c334810f1aaa01cc164821512ad5a36088810f0a3a146c28b8d6f1ace35a42d89592ad0335cc331968d0e7e5a046b987511ade37dc29b8616ad03043c6aa8215084e18246ad81110592009cb40568d8cc635cc0878d55042a109c3048d5b0226044416480270e4e18f4b40c68f1aba1e7cad0c111021e00a428e85110a3635bc6b58d670b623fb2347c41306351826b3d81130222009c15f86091ace1a2e343868f0e4d18260898111004e0afc0878d5505921a2cb688c952b42182410b8d6f0a465af2ad0c0db1abe0b34b574685898e0ffcb5346098d0a5b4464a8d730a36016403986092b411a2e0108537019a1a2c64a96d501e235aa345c0210a6e033406781130222009c15f86851ae6146c02c810f1aaa01cc16486090d16568684884ab006a46666b882c71ab11a2e0108537019a082c6ab84a9078d182629b818302fe1cfc39386752d5d0b261a380210a6e1a2cad08d73004e182416482bf0dda033433d8d712332359c2538d6b01e259f62558c94859318241648d5f069a5bb28ccc68b0c1259f46b491992b4235ca8ccc029004e3a2434686c707364662ad0d5a10c1159f6304967d2dda0e6c345860900520d6c1a98d731aba1a343649199a3325b6a8a4c02101e24522b3ec4bd0d1618241a38027057e3a248f0468b8c121a2c6b995a1869e5b9277fcf1d1ad11a2e34585250a5e35ac680d67d1acd1a2e3048347004214dc06696b10de91a16342868a8c130d1c6ad83591ae6340437b8d5b06a235741ab8d632b42103401480210036538468083591ae6009c29b86c90c1235bc3db857126ea16dc08c47b7ad5a15d430c46099ab60d446ae83591ae61b2c6b486b706ae358cad0840d1aaa0ffc1a58d5f1a02008477f8d572d0235ac05a80b101f600a430d85d91e3a1eac40187b7098e182423085932962359aad0cd5b0696357c29b83471a020d5c6b18021019a0d446ae8027070a410a680c0211ab65a046b583511aba0d2c6af83571ac60d646b980a5068e03ec01385370a6235bc680844308960c6c1db839b1aae1114364861b23e60f74ad08d529a030d646b9852b1ad214bc6b384610a6235bc01096811ad60d446ae834b1abe0d5c6b180b5015e02ac07d802900360ffca70840d1aaa176478e87a50f56200c26386b71a02356412e8761006a5a3c64a568186b235cc29b85252d355886b418f1ca57b14ac36392bcaadf0d642cb86692d8900160c4820d01f6001493c969d222552766b282e7095a35c2879c36321e545de172949ca29b03c47fb513dad1a359489e84ad1ad544f689e84670a0a55ba89ec52d0562125a860d09f1aed14de10496cd1ab65bd46b580dd2e063254b678d57218235bc11782310456354c6b18d5524f20d5c1dd8073229a1f6429b913ca29b43046b79703192a5bf46b380c90176060c0378d6d003e45da860d703192a5bd46b580dd2dfa359cb668d5b0412032405d850f2182060c8b7806f1ab2007c24c8d650cc612b4b7f92bf2d014306b7a8d6b2e063254b678d570c36143c06e96cd1ab6015c10490c11aa608b41138d631aaa0d5c03990aaa1835bd46b5850f2e063254b678d5701ba5bf46b396cd1ab60324b1082291ac60d5c1dd914d0cc612744c185931ad201dc8605621ae063254b668d5b2c420d2cb3f56219aaa5bd46b5850f2e06325406e96fd1ace032405d8ca90b26125c6b68d61003e5882b81d6f51ad65c062578d64a29b5b346ad96f51ad60374b7f820906ae4532b7fd6f51ad60374b7e8d672d9a356c064807700e602ac6b48d5508ce089c1148d531ac60044b77c593092d037606e80e12ddd5bf6b7a96fbacfa35aab7cc2e72b3d5bde28c8d670a3a14546b98d6908ce3282b7ac0c901761542b79c2750635))) (q (ReplayFast.packedGroup 6 0x9c29b87011ad63fb49ba84428c130d841b38d5f1aba5bc43cf45f3822a066c6a986190c1214dc0b281630336354cb678d57041a17cc8a48d6b01ba198c6b082e105b60b9c6af8d591ae24afc37f80731ae63554344868320a517ce331836105760d9c6af8d5b1aba5bc4b64416382c6325408a819b1aa617cc30ccd6307761826b688d5a8be7058c64a8509004214dc2f980cd06de5b0a2f9c0f1227a35ac2878d6e82c704541db819b1aa6009c0b18d6d03125ba46b08d571ae63a246ad83bb2cbd058e05380b30a120594331819b1aa60b2407d8029092e164c0b190152aa2356c34696eb1ae516deb77816285ff066c6a980210a6e0bfa0b2c02902ca126217fd19701ee358c89983bb1ab5059608a83b70336354c16480fb0036009c06580bf0a1214b42938521057e35bc6b48d6b1ab6086c03b80dd0776358c6b08165217e060c0378447192a06246ab41658052164c24d41158336354c16480fb00520454284852d0a4e14846b78d691ad6086c03b80dd21ca164c24d81150a5a35bc0cd8d530a12086c2908d6b01ba03ec16485271ad201dc3ec818300aa1e2c84f80bf0036198c0378c95096635c434082af1ab504560cd8d53059200a400d8537092e12642c986630b6e35ac08a8c952d9e45240788d5700de083415d818302ca356a08ac2ff1abe00a424b85710b2612640cd8d5301f635b42d28d6f0436059c80a81150312358422a8d56822b5bc4331819b1aa60b24aa88d5b0d161a3408a8d731aaa147465442ff8b6e35ac010853705fe03dc43390f32d8516de01484972d96037401484990cc6125c2b885930336354c16480fb0436143c872807326e235546ad81150d150bfe0cd8d5301f600a417f835f06c20d746ad8d631aba125c24c85930cc64cbc2d8c7991aed0bfe0cd8d53059203ec01480210a6e033443396a1019e03cc6b58c951aae062410687d900e6355408a81170966404c6b842ab81e6355c0c490a684731e943df8261042b0eec155419b859203ec014810f0222044c6aa80730336085411c8d7306c60dbc1b4836d1abe358c6ae8d5b2de2101402b85b705fe359cb408d6f257a35a478e851521610bfe0cd82391ae60db46ad82ff06d2357413082c906c6357c15686651ae20dbc6b18d61021e355420296f105ba568c6ac42ff833608e46b9836d1ab6015c0878d5506de358c1b48d5d080a09841b18d5f2de208540658073059203ec01487bd0f7e436c3d1878705fe072428986b70b6116de0cd82391ae60db46ad83691aba09841b18d5f2de20dbc6b180cb021e355408981110592198c8df8d670c321ea41564239833608e46af835d06be35746ad85b70f7a17cc33187628be716dc3de819b0472357c1af8d5b06ba3574130965b0336032c8ae45b7821e35540cd82391abe0d846b1835d1aba10141af8d5b04c2085406582c901f600a486d87a305fe072435b86bb0b6317542728d68847308e46ad810f1aaa066c1b58d6306ca357420296f12b461bfc8cc4239ade208540cd80cb021e35540398029047235bc28e85b1192a16e46b391912de216da2dcd6f10cd216de95f96a48b63085402b810f1aaa01cc16487870fe21e2c84f85370b62359c3348019217a005400383b7091a42442c9818302fd16c60cd80cb0a6e16c4b2b918e8b6300a40b58496847300a411c85110a3635ac2db8d6684735bc410a810f1aaa01cc164819b019600a429b82391ace19a485e83b72cc908560cd80cb017a043c6aa8113022200a40108217041608546b78d571ac64014b678d73192a16c46b384a92dcd16c629b96df0b6a35c4808849e847316d424b419b804214dc0cd80cd0b62355c1e382391ae645443808d5e8b6308e46b995a10b6116de2da8fec8b63043c6aa820b033617cc6b38029232218246ad8057021e355403982c9004214dc0cd80cd019e02dc3d385f31ace16c46b482391ae616dc6b18113022203ec01490bd0f3e0edc6ae844307fe07242ea84e50d9a1c9c33b85b91ae219f424f45f3847235cc01085370336033406785b71ac618246ad8057021e355403982c901f619a428d96871aae082c05b8957217a1fd484c87a71ade0edc00a848d0c025a0c0e445b1847235cc28b80210a6e066c06680cf0b6e358c3048d5b00ae043c6aa807302220b2407d86c71ace17cc0ba85b1088635bc1ff821721623c722f9c6c71ace08e46b98517097a008429b819b019a033c2db8d630c12356c0878d5502260b2407d8029093e198c2f991791add1b1e11c8d730c12356c33496208473066c37c8537021e044408985b71ac6592411c8d690cc646fcb108d6684731b1c36582390e4d59260cd86f6ac43008429b819b019a033c2db8d630c12356c0878d55059203ec28985f31ade255c10595a7ad0e355a4abc073217a0edcb3345f380ae01cc10b90bd016e0edc3d3962087bb1b1cb24423987ba32ba0cdc6091ab608e40cd8d5d0a12015c0878d5500e60b242f98d670a5a149c2978d6f1ad235cc10b85d90d761e3440189568be717cc6b5801b2cb917ce11c819b1aba142405f85b71ac618246ad810f1aaa0b2429091670a46359c6b98d6f0cd2085c3cf42398b6e358c304810f022603748d28d6b0a46147c2f98239192a036c06c8d5f0896355a11ccd5501ba35ac28f8d690a4635bc2ec85211ae65b3c6ab81ff01be) (q (ReplayFast.packedGroup 6 0xd7e11c81631ab604546b382c90cd242f4167c0191ade00546aa80210a6e01dc6b485290bce4fbc0664239803235bc00a8d550a6e032c1678077047235a2167c1631ab6066c6a9805505921e1c3df82cf1ae60da489d8d5c859f04546b382c90cd20aba0b1c0191ade058c1b28d5d06da35cc03a82c906be357cb78819b1aa601541b58d6304321e3440185b70f0e1e5c06580fb0a6e16c46ab85b9217e218cacf82cf192916e62c986108b6f00546aa81151ace17542f3887b1ad116c60b183651aba01d4164835f1abe5bc40cd8d5300aa0dac6b182190f1a200c1b68d73019600646b780151aaa04546b385b70b2616c48008d690baa21ea2dbd6cf192a058c1af8d5f2de2066c6a9836b1ac608641b28d5d00ea02f400c8d6f002a355408a8d67059203ec85f818322b612a40e98fef1ad5058e0b185b7192a0454b6a8d668b6f04546b384a902c516c629495f88473179c3084163803235bc01085371ad6148c06680f1192a04546b3815d894a359208cc0210a6e033c06e80cd0a4635aa00cc01902c6356a00cc1191abe04546b3815d1ae619a400c81151ace066c6a980fb06ba0d846ae8d63077616c48ba40198336354c11c80190c3108e608a8d6702ba35cc334819b1aa6086c2cb82c9001d057608c8d5f0336354c10d81151ace165c16480fb06c646940b290e502ba0eec6ab844b1ac5059600a8d550052009c03a80771aba05946b4415d8232357c1b191a50336354c10d81151ace165c16480fb217e0624acf82e1192904660cd8d53043604546b38597059203ecb788119192a5b3c6ab815d1ae216dc6b982392df242fa11cc02700ea01dc6ae8d6904721b2cae245b7ade2066c6a9821b022a359c2cb82c90cd2003a11cc0151aaa04546b3819b1aa603ec1ff840d1ac60eec8ba915723c50466b78819b1aa6086c08a8d670b2e00546aa82c90052009c00786691ae6046403a80771aba35a41b481658a561b2c18d81d909c904660cd8d530592086c6b081151ace165c07d90bf21ca06241dd965f1aad003e3fa800f0919005608a8d670336354c02a82c900e6084c0b18d5b0cee357c2db96f10cc600546b785970a321e343fb9590802b05946b186771abe08e401085370c12033400a8d7302c6356c0cd81c1022a359c6a9802900360464289850d228a35a41e38c951aae217c1db90410b7104660b28d630cee357c11c80210a6e5bc430480cd0336354c10980730382015416480fb0052006c88a87a30d060edc22183ff29c2072408c85d50be51a0e03981631ab6066c6a982130cee357cb7885b70cc60b2485e41658cee357c0b18d5b0336354c1dd81648cef00546b981631ab6066c6a9821300e604546b382c901f6008429b8363234a182406696a101e603dc64a8d571ad606242868d610fb20eecb5b4609802a35cc08a86091acd16de00a8d73022a359c2db86098a4a5bea2dbcd5f0336354c0b18d5b0b6e0eec6b183b704720704014801b004214dc2dc819b1aa614dc0e0952d002a35cc6af82390b6e0edc0b18d5b0776358c33b8d6f00420334b788213059201cc02a8609222a1e8c07d85372682110c36583ff1dfd19de01080cd0052006c01393410df6110ca7093750f6e105a304c19b1aa6058c6ad85b70776358c1db8d5f047200546b981c1022a359c014801b004214dc2848513019a35a49a086cb0b73110ca708cae8b6f357c11c81631ab604546b3819b1aa6008429b81651ac616dc284850d228a03341e38c9510be355a2dbcd5f2de200546b9819b1aa6084c03981151ace0b2407d853721ca164c2cb8d6f0a62185a0b2c2392de200546b981631ab6066c6a9821300e604546b380550592008401385370b72445443c81650b6e1e8c3ff85930b2e35741ff8d6f0d0a0c6c06686b70d9635a423084c70baa4fba2dcc1151ace066c6a980210a6e142428680cd1ad603c41e38c95192e355a11cd6f1002a35cc0b18d5b0336354c10981151ace0b2407d853706de0da46b18d5d0776101411c8165039214642ea90f11add00560b18d5b0336354c10981151ace0b24334851b002a16e46af96f10cee0eec3048d628b73005406581151ace058c6ad86690336354c10980fb0a6e0d741b08d5d1ac60984b638405077655bc2c988711ade1ef43d188910391005608a8d6702c6356c334819b1aa60054b7886191abe00661dd96b8802b04546b3851b02c6356c334819b1aa6084c039805505921e2c3c6909f0fee19dc3418d5f0b72006464a8015000e12340af90908d07066c6a981631ab6358408a8d670a36084c164807300aa1e2c84f866905aa4d2c6ac4677822a359c28d819b1aa6084c164807302c6356c33490bc8c3304546b3819b1aa603ec0108537019e03740668d6b0a46147c6b788691ad117ce2b893ee82c7058cb7145b78336354c0398213059201548ee41658336354c0398213059201543c587c322d9058e08a8d671ac20b3cb3e411582ca04546ad868d0d0235ccb6e8d70822b04540cd8d530776058c6b18d61041a111e2238d5682c7066c6a981150776358c6b08163088b11146af41638336354c08a8d610776358c2f98c9502ca198c16480fb00525bc40b1852f088e355c0c49551202a16da0b1c2c902c60594331819b1aa604541dd8d630c1235cc37f8d7102ca19f43398d73022a0edc014801b0042) (ReplayFast.packedGroup 6 0x5740cd8c9502c635ac1e380f7000a355a0b1c0151ace143c2888d6f1ae61a340b2401580c2354c0ae819b0a1a146c28c8d6b078e00466b980151add001e0b180611aa6066c64a823900c2354c17e82ff02ba0bf40308d53042635540b180071ab60b3c0d18d5f019e066c64a801106ba3574b5996a886bb095495842fd82c6001c6ad82cf02ba033c0cd96d719290b3e0ae801100ea01cc6ae8d5504de4ac4931844f2ca9001e0b1819b192a01846a98007047335840c48446800f058c0308d5302ba033c0cd8c950472357c00387770ef259bc3da87671aae0de4106842521cd001e0ae80cf0336325403382cf0006001a167c15d00c2354c1068d5706ba0f1a003c2391abe01846a9815d019e02fc0cd8c9500a61e1c8488cad0f7e001c2c982ad091646f211cd6ab02c5068e0308d5302ba03cc6ab820d019e066cb4a8c9482c70574067819b192a014c0308d531ac6086411c87830ee2058c01bcd650336325401b81a28473058c6b180611aa6000c00682391ab235940d187710f760854b358d5a83470574067819b192a004429b84af00ce0f1c0d1423980ee35a4005816300c2354c6b1815d059e355c11c8d5b077633b43e09015265e5a1c2c99676847305746b18163059e355c11c83c6859f066c64a80731aaa01dc6b4800b000601846a9821902ba033c00885370312473489081e50ee21ddc44787930f6a35bc43185fb2d81058e6b182cf1ab6058c6b241c982c24294890416382ba066c64a81631abe03dc2578d6a82c707240398d5500160edc0308d53043205740cd8c95002214dc17e83c71aae06240b0910b0f3607943e1816283930edc0308d5304320574067819b192a014c3c187870f5e1e5c0e480611aa608640ae80cf0336325402980110a6e35ac1e380f71aae357c86690951aaa5a7c87342cf80c2354c6b1821902ba033c0cd8c95273a01846a9815d033632540c48d572e020f1a030c15d070e0b3c1af8d5f06c2356c167859300c2598c6b740618696057428c80610422569a030c15d019e066c64a8061001d0d8600885372cc259ec0bc406180c25af2167c0110a6e0b3a1afd6571acd05760ae8d6b06bb066cb808c9485ff08346ab415d82ba3fc46b342fd833612bc64a42cfacc205ea164c19d02f50186334866500c235ca0aec19b02ba325211cc19b192a0726b3484b31ae1068eb5a8d56833759fc0cd8d732cb2067e37f8d708337596402d819b1ad603c429b81a30a420334b78837300220db41b4836f1ab635746b196711ab20bac17e95a305f20edc1dd8d53033e05e20b1c16303b5068e6b396592cf235c20cdd49d1ac1059e87b845882cb499c6b6416387fe478a002c1632d7e0edc6af96f10a6e0f3c6b181651ac20f4c6a99697000a4b220b2c163076e5bc41ff91e30fce1dd4b4b416383125a4a08ad6b31ab903ee31b865e80c335c40308d5f1ac202d41688d5b05ba35b40788c951ab202f406e8d570a4a03ec08c81151acd046633c8ca10d6a11ac32f411586965bc40088537022a198c24586f50d6a18dc08c8d53031221f4890800b077904660d1817b02f2168c2d79080822b09741a596f1002214dc15687bb0ee244840c181892d6a354c1e8817b1ac6164c107800e81f70044b7b8d6f002a46a46a940dd81ea02d62928550814f4d64aa24061a30235c2010c2112575006607b90f2802b355c64a8189003200546af8d612d6e029c059805f273a356a00cc53700420d8c8a34015802a14dc02f80611ab6359c42f8c970a260edc6b18d691332110c93c8d5507fe0062010cd57192a357c0108d5b01ba358c05a83b71aae325400a80b30a1214dc30b861501f6164c3a185d50ada49e46aa964104e61e543cd87a30f8607248b683ff1aba0c6c364931f0796358205acc950312029c05a96e12cd635c46ac867b11263f34b4440fb8a1226646b485131ace1a3437c40dd9aae32540108d5b0a1203744cc8d690a26359c346917281bb14dc00a92791aaa00641ff83cf0885008664b8d610892358a00cc0b30a12185c6bf85930baa22e4431401586da0dbc6ad8c971ac5004608a8d67002a355400885190a2635bc4cc8d68802300546aa819b1aa60b2407d80210a6e00646b78239002203746b981650a62033408c8d6b078e454c0788d571abe32540c4888a8233045468040dd822a359c0b18d5b0cd200646b78011023208e40cd8d5305920084007820d1aae5b3c80b96bd1929004611c81631ab604546b3819b1aa60b2406e82cf1ae619a40088d6306ce35743b187c50fee11746b240dd819608e40b18d5b003235bc08a8d670336354c07d80a301ba5bc46b58d5f05fe0d8c1ae81671ae635743cd866921810b3e11c81631ab6066c6a982c901f60dbc1b48d631aba08641dd91408473058c6ad80191ade04546b385370b2608e406e96f1023235ac6af80cb05fe0d8c1ae86111ae635743348d77274216da11cc1151ace066c6a98593003235bc0108239041a355cb678c95059e405cb5e42cf81963bb211cc1631ab604546b382391ac60b3c1b0836706de357c6ae8d7300ea098469642cf8b260b3c11c8d63022a359c24581631ab600546aa819b1aa6015416480270f3e42646ae825d081a498c6ac92a1063a1f446af4239822a359c0cd8d530b26058c6ad83bb04720d7c6b9816509160b240b190bd1ab5)))) (q (q (ReplayFast.packedGroup 6 0x19ba6aec211041e188a066d50309b203346adc60d24fd356631e86410635355e08883a0846f1b7411b93189aab1b546a9c6cf06d21be269cd2df0e0934b631a947a9a03587c8db4cbd8b82041c3744cad9cca37f40c48cf299530dac15f4ca38dbe417264ad525036931d621a83971f252bde20d8af698c710a457b4a218ada39522a0c54101aa13d250dc6270e1a4b64368418d80aa014c0c64a198b5252ba2f2c27307410f261b7823104060f2422181d51afd0f26298819b0406081c084843528e6004c80287430bca46248e9931f07aa0f2481594e7008a013417745e58406081c084843528e6179c2f28013200a4624ae691d30cf219c49c88399141e286409c94d6943356649848549070e03e2507c14729ad281e0c48ca2912b062444a49bb88ba191c825801d029926962b384d3199a163a4abc2a30122141c0eb834322720d120aec63702c603ec984826900960ce40ae48b9884a107c57b489183b6078411585ea911f46dc24b488b803a009c0a7487d828a04cc3b7487b937621ec090812513c121ee503811f16dd21e6073809a90e31b74a82486987f20eba431c5190b2e123242fc515250d216e101804904011fd6026804b04091fc615a8dc48fb304349e447c5ada64f8a3e1c25720f51ef61fa82b9087632f20eec10903b91ede74a8e5903d236da3d4c109043e07723cfc0e70f33012404b478ba36e126a3bcc53b246631923bac1d526d64ad4101476380560c4c18c836913211bee3558fd88d8f06ac4bb469187f6311232ed2170cb91a2e18483428d1320f43ee931d0ca114460a2851087c710d4a12810f07e20f8a342c5650ad252ca341c4810c9d1996abf804d2b0118660a283b28c2315bc24985c08be718fc24986908bbf0e3c1f78dc48b7f1c3c2bf4537852655fa288c29f24711176014801f02990f9e594853f1601017e02f836d284d0aa629492a6839717dc96240c187be0aa406085372a860b2c0e580c1055214dcaa183e707be017c22c821f08ba07740f183e303f249543a085b706ca3614ac99577058a14420e5c3e707360f8c3a0959301820aa429b954307be017c2db86112da6072c12a81f905960ae41629577019a14ac28845b186b6435a29bc5d107cf03042df85b081830aa429b83df0212177c1f381f706be26642f98743245e48c4139839708ce03040a385d28be70f9c0fb82a90bbe17441af45b998c617ec63a43e78bbe042415481dd03c2087c1cb85f306bd0aa62dc810907ce070425e83df055219940ee81e10192087c1cb8459245e0f8c506874105820e04a8e957f211e18640a6801f09ba141c29a887f141e288436f80228ccb16e43328147003e26641ef82bd0d0654e47f946838a6e48c450686778b9a3da2332c5b903ee26641ef84590212017c29b82b5058200b4abf8467268e48c42e845df87be18440fb96d28b7316e41ef86112da6177c10f845d245d18461ef96d30c13087caeb45df8b6e0f9c2dc8a0d038212f41ef805f0552546c83796d3043e09540fc845d07c61ca43a082cb05720b14abb80cd068a196c30c866503a2005c30484cd0bbe3f0c6df8fb70c2213bc8114665ab2a078a2dcc5bf0b7118464138611101628944258a028c3328644ed8a1b139209fc48d4611904a209c437880b0e8e408c352884b144118260f183970be748bc2e845bf8a6e163c2e945b98b620f9c2db8a0d1a963e742588fc28b6f08aca7c45b18a6e1d0c91785bf072e0e6c2d7c22b03c511761cb94e887cf0f7c1f38397073611740f1458ba036185a29bc71d0e4a0f8a22ec21f059a11621f3c3e7275648bc1f183df0e3a0b3422c821f03ba04242e8858b07ce4eac917860f0b9e0f7c02f845d059a0b1c16982b908b255fc10f901b02a2462caa18a0d0d6a37b475c91712c850f9e0f283e7245e0f7c16682c705a611640fb81f90ba2183caa18a0d1a9636fc75c89a487cf117435a8227295e043c849874307ce0b1c166845903f24a4407d948e8a2336947b08ea51ea63cec7b48f6d1e2a01c4196805906b60874abe445d8e824f32223d651095e34e2222c63d0c6e1ad21e7c6431ddd0f1e10f8258877b130492d85de86c31a945cc435186a21e7a1afce0b1cf90d762e3907885ff1b6c353870485fb157442d42cf89b61b3a158cee7077638ca155c4bd23bd08e6af0833f0db24bea0d1c41d169d067e3578654833708c430b416586121b520b1c4d30da9057604a80bd01d640fc18a411589fa1414079c0eb012902e6391871b07c102ce14b928280c30dbc955403781c2468a00ac6f10df214ac36a4011811e518a003c4cd23c1001600296cd1ab500166b0800506ae358c1a58444800b057405c8007002a359c00283c72552143cb654005800e066c059815d01f200446b48d57002a359c0308d53192a03cc6ad80050ee21e4c3dd90091306164c33196a310c500460308d530336145c28a8010800b001401b40f3ad5201846a9819b192a06240598d5f02ba033c08a80b31abe001400380151ace3f347ee8681033e35ca059c007016601846a9815d019e066c64a80f701e635ac6ab816303125aec6ad4005800e02cc0308d5302ba033c0cd8c95076e00146ad82ab000e0edc0028d5b02ca143c6b78535002a359c0ae80b9033603e415892a882cb01846a9815d033632546b583c701ee355c42f8d5e800b) (q (ReplayFast.packedGroup 6 0x48362528e8ea3ef05242c751d38d4a474a8f9c5d509b9478e0a48590a3a71cb436d8db6a39b024c1a251cbaad238528e0c1490b1e1c941d851bf8db61c128ded37f0e42395259dc255167546a63929141234b0c4420b51a3947e510c5664fd38ace3f4a56dc727081e56ca530c72f0e622b6c2128a60915722ac6a395611f51466616395fca32f1b3c36a83692b653bfe1b390228287483439281430b1d22ae4558eff1a794646009802ca31b2bc42128a76992b49a464a50fda1fa1c128c5cf571eca12a468d4a9b9546180454d4f318dfa1c0c79851818d621ab4648510b96da11dc5b049239246442c5c051798b923daa8bacda903de3a028b8c41b15d145b663f85f9191106960d28458a2bb128cb17515b9f3e3eb42508fb89f573eac7db84a71f853f867f0914503b9455e3a185c10eba1c948a851539f9e163a8a8ceef2a5145266448c911e3e31fa1f7cdc307dd451639391418aea15cc0164dc388da370a89ec3f908b144e62fa8de6a26741e46aa45bf902216fa18fc74910da21346db831f0d8144a60b2852b2411449623c94f0a243107c20d8a5884bb1ad4179421584ba08526b1c645060e1b4267ec309068108660c38d62842b08641dd8cfd0429447603991289867305c23e8c32a21718045bb50fd89d21afa59cd03f16723952879d32323ee229a83dd07b2005016e02d8045247907fe09681fea1cf0f6465450e59a0e1ad47b550db86ce581a867cb2d21be2cc2866d0090d353cae2118a389e0f107c2128ae8917322e453e841d148936f67838dbd06463caa794cfbb0dfe3ca2802c4d90bde17c480287210dad430639086cea17b00cc06c818b00cd42c607b855092af3db47b089571ea5429e184956a8d471a8c31495c0a14b0c1c3229514a13f134c8f050998b121c8432f50958a7e1c2a849c5c70b11424634e91c0a11312f491450818a56137283dd3c30eb941e637791e0a0ab0a1c14a802c823f047c82a89d2823f047c0908b48a0cf419caf28121023e2dca833ca0b137e04944f2447381b211ca6fcce191bf2193470650418ada410282ad05514de048c4d85055824a047c4f45041a08217aa829c2cd225a0cf21a9c35706a63aea820c56d134647542de502b9f9a0afc1b6956aa04f16a48ea89a2a0471c7c39296f2a0270444b6c46938e461c7c3928275225a5714349459b8aba18042cd5001885243e27f7cfef1696107c5264fef8846106c5384fe788362e220d3c6b1034d3e2e09881410059018607a80609abf1ccc6af43e387360f8a3e1c3fd0f8508561ab82149e3b1cd4a234eff894e58c2776c4cf2c31035606a95ac9d3f083487344df804e137a285c4e90a153a5607b80b48be71cfc2f94e8983562202164c22105913a0e1fd961a9cb3064c8134e0b8c8256d20b8c5c702e137b639f902a9bd314ac8204dcf83ce55ca1e1c3f307851e7e0fe879e8f5307dc3d44d7b80e235ea6e2c227212536c62b69502973b0e6c8f94b9986b2433a26fc01b09bd2e5600d8f8a971f0e64a4b4b878a4243525bec6cf0daa14bc6f4426784ce0bc2028c0e700a116de2f385b696eb01348334b65932605425aac2132b712b46127845894af1e5c3df96852395278e19195ba92af255c3808f1492af12a42538d1705ca3daa495c40d017602f4a398e9f02125952494c3690d9647fa493c71d1b61111eb2884471f191d963b28f508f171c6c391878a9033051c09a876e901312048c645db8c3a42242ed47c78db226023bcc3730a6a1c2a3a7c76920b916762fd936c88f7548432c87210c76163c90c93f086c32e745c7836116fa17ec39a908486c32d545ce8dc50b3a295c1b0847b170e15b493f91d7099e17b499689290126553488e912488f71cac9d4436196ca2e745c7853f0b3a249c495874f10da21cc43a88070ed220dc30e86250bea08445aa85f90bfa0c741b08b8720ba1c2c8eb86e301be12f488a884b23ea1df423d807e8e9f2d541b0874c8b3b079449487c70dbe2e6439f877916ca278c5c3856d265a20644ab89a30bd62e743a784cf0d621d1c436883d084a2b4481081d70b3a553413d8809172a1944313872716e3103ca0194e0901318d4a24880893c72e3c2fc895796ea2e3a3bcc7c70dbe2e645c788190ef22e1c2fc8ded173920666e28b9c8f8f2e7439593b110e61da42128ad106c21f1a404c95706151f1e9c78b8e8ef31cfc0f290210ada1f1c2e285bb0cc617543bc847908ee2e545b886350b8e337ca4494768ef32e3c29f859310321fbc4258779101207c411d881313c616142e38b7090332d545ce872b06c2069a3e3c4e70ada502c2f5459da65a55341a2833f0116373a2afc5570e5e1d2c87e886d10d621d44088819106e491c81a859d0abe187401f820d030a04a407087910f8d37162fa872b1b8937b67f38b8e8b1708942c54dc5971e42145ce438d871a41526dbd28f0e911bde29886f69adf156496985dd0236544a1b0c3610d5635ba336c4a10cd913ce25e84f29aff0af49f14d73a50a0d126b8c6df0e6634e2030c52500c135be0598b9480bf017c1ef466d8c521a8c3364447888e3e925aacad1083a10945aa801714ad35b61c094069ad732a47e684109ad31b7436f8c929acf3a0c70d81891a39359626785049ac701c402980d12725358611683d9225d0fbe1f790a3027e41ba6afc6310dca) (ReplayFast.packedGroup 6 0x5212b2ac0df1cf936fe0eb8dbf0bde1c946c94dbf83ae17c240fc731103d2efe3968bbe98d31c846df92168b7316e42fc8c68939b27c420e89cc94f32e342118aae948329e4520841f15e529e6212841d14f12cd659a841d2ca3106c55f5103ac760a641449102ac9310841b0564784621712b20ca09253558ee1d783b5028a4272881d103213a0ec2b18c231045a170aa76caf129d947fe1c8900f23fe1042b17c0c7062a58ba1d9c393076558be21c9200a85b108ca165621884226aab0dc42114612efe3978731177d507ea0f833eac33108c20d8a78abfb106c2108af2abf356c4ada53ad856e3f3a69bc3fd106534aea6586c30bea4eb264ac29b0d2120ce82b813d04a6081c64a82008cd719ac4198d2b095a34da8cfd19f1a2a12ac7a84a338aca17ac2f8956f0c1a58ca446c29b111928be519841d083e106c5174a33abf22b042118a32abf310942108a46966b2cd42108ad4a8f70fec1c8900f29460a2414c812f0ede51ea578c41b08422bc2af2c1072d215736623814e9ddf012c026820684a309441034e31a322485c77744b78d3a12dc33081351c6156ee2b595a6ab7310d422c55b5959e10742128b53002e2952ad8c4210836108c5798017148156b634e919cab4f0a741459190a74f1d2c43688110fba4e9c1d455a188760f7a74cc6390c76547272ed26d0169394eacd8e318d3a548432c87210e3654a26dfc1350b1d352e31b8e528d330d7c5068dbf1a9638c434c8e5c888336fc72e81e91d3105b60b6844107bd567e1f9843d02da0f7aa0fd41f0681566e34e8660ab23548425b86590c763e2a825d04b1ca555ee2118a76aaef09d419f55738aca1712a42d48518e506460c883de9ab715b46ad4ccd8ace3332aa2d54507c94c9e05d80bf0c2901ee05d807a82e705cc993556f8ace1c9aab4c0450b1d55867e79258a43f487c4414d5986ce3562aaaca17270155460248344aa9b10fc220857aaa8b0e3c1e8817b020e0ec2a8ec14b2a39550e2c485691f161642a9dc617045617c2a99c251027206d2a96d103040d54a65ba858ea75b12f490841e1821207828abc397086a4eb4a12455f8bf6157a445d64f111605d48ab551d826e4642a8ac3f12a270e1c22c54e9a9d2294c20d8a76aa0b0e6ca995503a95e0fa2a7cc43d02f553ce09a9190a9df04d48a954ed96a2107456654eb886a0fc4a1154e9883e108c5a854e7820e0f925cecb9d289953862fd87b8a9af2ab42118b8a90fb0fdca51839120520a2414c94470fb251ec3e5887d0c7a04dc0979030a8f71f64a3d54b38ade1f2aa4ec7252431525e25e91e0a0630e4481483f7053240c4a51948f8212053aa44c23b18c9520e20a8b3b1205518eb138704a893240c509544787220fdc90946ef8612559c47e86ee91ff559c377c6ed0dde240c47f857aa887268c2b691d70ba651dc2dec5c30b7a124c4c154278702562c9485409963a0e82a03c3f725c9500e36e92bca7e70fdc74192e505260e040a282f32a7e01ba9f8c6d90be54fbe37686ef0af54f366838f3ea19b43348f053c9a7560fa2416c83b105a54129bbc55d26ed4ea62b287caa74314d4aa5539d839a4d627a2d39d09d73d1427584e91b393d167a284ef1b414e766d18f5b09da3d1a921d24304094e4e11e87d09ce3132485847798ef24df2685cd0b1ce1092e0df81bb049606029c8c5c50ba14e3e0a495808d0b1c8434251a9845253ca1d9c88b0765450e1c391428027004c8d451538026454a6fac0131be9489e0099226a2af004c8ab4fe180263f828a2c013228945060099140a2a3004c8a843ef80260fba5bac01316e9415600990549f17004c7c55005802640125bec01316f920660098818819b004c06640618026018223dc01308f52dc60098b70941f004c507465d80261972154c01305511f6600987d88edf004c3b747cb80261f2a43ec01310f900460098010a187004c8614019802600629bac0132c8d0c2e009830aa4b3004c92c45d78026175a90bc013242d4dc60099374a287004c8a1536b8026566a9acc0132a994d2e0099576a683004cabd50a38026428a997c01328c53fae0098fea84a3004c12844838026120a6d8c0131b61371e0098dc69207004c4814e1f8026387a84ec01321393f5e0098fd6a3f7004c8fd532b802653b2991c01327e549f6009927c9a4f004c69350178026405a7c8c0131f21451e00991469f9f004c7e7531d87220fec90951c5a38a17ba97dc0130126494c9be91df2aee081296fc27b25894b6685883448d071c4c34145e18126477c10284bd0bc14b2631e953aa58b0e048e652bf81260d0a95ec7692aaa1c1a95dc0f727f1044608890eea56b0c24a418164a557004c0ea887709b653b2954d32b0b1d4a9ea0486bca51f1c9435e5189a3121034ac4482b8a6220aa8c4c4d302c61b4c31e918886673954aea872109a6058cad885ee805b004c8a0833300594a1e39391618026458293fc5c711f50bee00982faa4f3021c67e486190c241720ffc1d103fd499e182809324ce11b428252678026518c016840d29dd38260098e090f5a0c148a05243a9d6081a91ec01327e658ea0e4c0db039148ce20681dea207004c0a291028c074ec43588602a463041c0bd51f1a3e205ea769d243110935be2528ed2850318c414042a185424432124c5f91add090e12480a30485))) (q (ReplayFast.packedGroup 6 0x4de423f50e38196438aa46c2310336032c2215013a91a1c2a7fcc4af1ce906960d283609c370ebc1d8804d1ff12cce70d8abc852335a480941a585222af40d28b32953f345c2528f5285230fdc14842a1a3021a9c4468c9285230a4455e8a2d191a150c11d9597054246047b2901b1d010a4655e8291153e2ccaacbcabd166710945994e1b883e303a148c2910d6a1a4c70d4291a6c20a44521501ba0364562818cf651a2a12c47a34e1ba062290a709ce1b1c261c04703558ba42e3f5c99047ed8fda1d22aa3c3ab1d424fac02591532c1a53e604a80bf01d6139427e5441909a51041b854d5872e3bb47eb547ba4de1dbc92c48fb8ba223ea6dcc4e909de36e2a33c41b06c1515e1d5865f0262050490b4ba197422e9440d8b9e8d07075478545838d06160a856c53f20ba31946f3870b2b1e0d3c10890ac8bc31564969811b0bc150ce180833e8d1f18ac34792d4a827485c8ed5341ac1a550a98ec6dd25c107c60f88c64a5cf0e9c96a52e5ab4e4a0a95fc42925014a262b3928919bd48ce31a962c854b137c0ea94cc85230a441c8900f294640bc152948ea40f2dac4048b5e95d702cc14b8aea8ef31de48e651c195b24b4c56e51ab85ee481a27bc6dd28be4a04a6584f70e090fee1fd8ab697c330244048be09627150c57e426184c22c4a809c6f11ed93c1e36d905c9dff150c6154e99a8262d82719c9771bdf129468d4dc78836568a64acfcd05d11a3e13d85f288331a3c20c41959c6605fc0ca9597044237bc6a6818b1d352c4e19087c8961f26e421189de96170a5c584c65f07562c0e8c98639028e53ca575c33f068a3f34ac54ae18cbe3a641d5466d88460d8217fc6db0cda0bfa54ac0cb2681298639296648b371cd42cd49e381a2278a1eec72107b90916070824494b708a491944df8052137a51bc4091dfd283e1eb9012939f161c50748cf863a233a4e6c36f2c6d224e1c7964e8f8b04048d540cd8ada033239cc3f10f891ae606f966c806f084401b43dd88de0f72348c0db11250916108824485031ce4140464f9b8e58ea316c6b30b0117ce95f86b923bd11d623a862d0c9d0fb67a68f5709423d92194c2f30cea0ba2125c6b107ee0ca41258741071e0af429b83752afe39bca7583e104f6290c84184270e562b5a125c329256e463431f824b0e7e51ec24983ed192a04ec34882530be60b648cc913d06de46a422145f384a61a44a3d92b7231a37b42f982bb058254f44d5c44322790fb6194824b28f6050c35889ab148628dc587888d2105092e19492b7231a00a40a183f707da269c09d869104a6172412581b905ae404c89e43ed86524adc8c6863f02861ac41f689ab148628dc58790830d66519a4d5c1a506510fb61fb86b10722511c80794a3210e298413d811b0e8e21b440889ab1fc60fb24d5cb092cba491c2128b1287db20443588a95263a10949878b0a86530ca44d5957f298e0fb2194c3f71356440c0148a5b06521cfc2b784930dd3174c3744329a5ce4b941fb8a5b0d6228c42e789cf15d62c3c7b586b3139a2b8420e8bf506522e92570cb1306522b82575caeb083a2e844f4832917c92bae5818ad90652271a4e7c9cf083a27d45fb83291751273e4e78ae306522c5252dc9ab14730fdc8e049aba5ca4b9c4d5888d210628dca2b8a42946f3c1c537841d146d26ae4d58a39298e55fa51cd2e525ce290c3588a3904f60a6c841872b1fc528e697392e51356290c1fb86b1075e0ed439183932a3a124c94193d3210612f43158a39083e1094b2f8ad49473035c2a186dd272926ae97392e507ee50cc2e889ab14635364aa3817c935726ac212841d1362296c1948a70935726ac20f89c515d60ca456a49ab946228e419489aaa8670fdc3a0838f057a41bc1f083e5026e53e2521ca43084a107453d4a4395ea107c52152e7a5ca005c973531d9656109455b52e790fa4b948188f3129a94b9634994472cf64fca349d44707020fdc97282930d26414c8ca8a9fa88e4b9a54aca95248e2a7a1f6c741071e0af41f6906f07c20f940999432911b1acc44643fb8d622a244048a94834b0fec90992e5263a0a4c1c0833f225a3bfc0d282e8a21f022c887567f803e02449f5469788e21c7434b4faf9f423ebc2528d4eacfb3e0469484a51ef559ee14983f7280e0e0482992e7232a174cb3d50538092011482982e8a5cf0e04a0383f702964b9ab39c73f0e4659cc84e52e785260cfc89692e6acf7484c391872525ca0a4c881814525ce414c34082d308e225bc22352e7a4260a4c174908b00de4b9c05e9022acf3124c9e95677a1f6500c439567588fa11e45ea567389261a6ab38c56d0f95531e1c7874107da0af41f28175298e47eab37d51d23f60ed2b32c3932a3a163ab2fc7310e8e21cc3b4886d109a3f8c31592810dba517c9f2842928c546361fd909d2cc93cc61fb87250ad615a417d4f299e623ca28b8d171158a10745a45171884245c215bc2b72cbd420e8c6841d21052c265848425152159ae969892522c6030ab34d447002d3e9ea9e86f71f4d599e36e8f1c85230a441d95665a146009c17d566380f213e292bc33b24ad1a4e1fb82930702511c9098693067d59860de94852db14ade14c92b6acbf0c1413c521b8476486c632565d9522491c54e565b84761892b2ccb3f2caf108c5335485837e041c0de4c6198c2) (q (ReplayFast.packedGroup 6 0xfbc4288f088daf0b941658db28d2f172c1fb83b3075e1c8c0d2871f201e1c948cb45cb87ee0ecc1da81bf075e1c8c02281a50e3e5734abf900f203226ac9488ceb0882124427e43ef9fb230f21d9c1bf07ee069402382d7058a0b7c14d829321a60ecc8b79603017a02ec05f80f108b2173c28383ef2012172c68386f91dce37047dc8f9f1f5a3c347e345cb8c7a172c4788db3088624a41d8948f082d0fbe0df83b322de03c414990d3034a0a6c28382df0b9e02fc05e82c50d2e0fbc68386f91dce3ee47cf8fad1f8e36e46194697837e0ecc8b783f705ae580c03d82df0b9e116407880bb017a0694149829b008e0a2431e85cb23c21b542219263294617bc0a78d050d1b3eac8ad86ad0d62462a1d9c1bf0526434c1d981a489df140c248c4d123190ece16b85c905be0a6c1d98d07092215247dc8f9f09423eb49518a1489230b7c14d83b31a0e1724036804708823ee47cf8501094240247d644418aa214944c8918c87670b5c1fb85c905be01b41498289058a011c8c683b30a9211048048eda888318f434b849107722b445be43b992063b621d9c63d09a2264483c86d527de0c4c21c8ad0837f0ecc1fb81a5077206fc17980fb0d6906fe1dc829b07ee06fc87243efa0124a8c3c586ce837f06fc2e743b9876606fc1fb81a507720ebc80783b505e60ba438f91950d0219ec024929125910ee61dc81bf0b9e06941d983f7088e402422083ef05e1110633c91e087df111c163868d14290ee6149829904f606fc2e781a50c7a172c44683b307ee386c80d854908b20d7c42e89af294657340a7871d0212562408a956d0c1e0fba1d9c3f7037e06941c0837f088255fc1d983af201e0ed407d87232992465400f84ef07720afc35a82ee87730dfc1c385cf0772111a277d00929621b5a220c3f7037e0a6c2e790e5034a06fc1bf838707ee0ee42e7933e87df283422043b9adea3a5486191e086db3d947a684ef1b5106fe95b81bf2afe21a484e839307ee06941b682f305d244f412b824f0dd640ac35a436da56e06fcabf8869213a0e4c39183f7201e06941c0837f29920db417782bf0b920fe422390090d1a1b5a1b6c1a5256e06fc434872307260fdc8078381299203ec84e86b50b920fe422390090cf21b5a0dfd2b707ee06941f781bf05e217241dc913d04ae093c8c680290dd6099c7e6836d22191bae9f782bb23c2135c2bd43b987ee0a6cb158e9a837f0fbc14d92b70b9206fc127918d070e44fc68395be837f17241bf82c107de0a4c95b83f7034a557c0df9485075a11343758d8d24d24584b7a8dad253e0ee4768d0090da91bae14d86eb1d37341cb0643f98a923a544c843ef85260a2414d92b707ee069416c84450d6a172474d83ef049e41bc768844687df116489e83f907de3b6682186d49d370fdc2e4829b0d6a0a4c14492b7034a1524b7a8ed904ae46349f7899091373f0c44d8dc11e5e3ee47738e9b0422143c038834b00ae3c3a76dcf611ea612847a44ed59db63b542508ede931b3d4c4c68d169a773b0c2548ec687f30fe4adc913c9a63005436849b9a01219e42a942659a62099469d49b586d20c4a4d7c9b9137e26bc4da8731239144368b086d0a15740641da4d2f9f3e3e5c2598d2ea0df41bcaa44ff99ff239ea787c0d321553c362778c338cd230ca67bcf0f1e1a129468143639e7a385c1dd8eca85434a8c23841a586c633dc0d283f70b9e0a84ad141a587f206948bc910d07f20d8c0d285c92c6d45e61b181a5052645e4acb518198be11dc61d4cf7834a0fdc1b18cf72afe40a480782f305de0e4c1bf82bf04962cca67bc3630b92069414d91812c1922ae4558cf6834b06941fb900f06c6597452183f726c159769618b32834b0e8c1b1829b03490a8635882a0ac9f217422c45cb87d6172ab1bd1811ed55526aa481ba834b4b0c0d24ed1875a04bc76855a3ab4640a41da871f0e460114ae655a387ee4c0616f8f6a86c70d8c98085cf0d62568cb06c3f71ed556fe7cf8d4d12d612bcae18fb8ab470d8c961954587ee54f614d935ea71702f49c5485da1c65bd442e8550a717031c12c530186c64c048bc513d87f244f42e49660a6030d8c961930107f24d7a980c29b06c64b0c8bcc3f90d6245e2961c24b0d69386e518838f1c3544fe1bf82c10af6124434a8e9507711bae3a0913e866b0cd4375521f8a4242c2805c38f0e820f8421e838f0e82551276ccd8d07de04524d5c0bd017603bc4d54ed18cfa46dc805888e9adf27dc20e89d099ef33dc67d4cf9a6024b5267bccf7094233e2455c8ab095e12a476848ab9ade3b62335c66b1155467e25784a51c4940c6818919f096612b4687519f9a3612bc7a6518b98de180463f4d39a33e462a3b2c6dd1a7111fe3b2847f27163452794cf671eb61aec7794a9f9e62162250acf291f8e3cbc3808fb891271c8c31f86410aaf54741d843638aae0d8a2e5d58111261d04623458b953e3d221b1c3f70b96285479d858b08b21b747b68e5d06c63d849cf84fd1f91162e2e5858b258649b4a9e8258942b172c50a844f1cf9285621385cb0dba3db472e95bf0a5e3d847a985430942314c50a8735243e267250aca1518d608ec550415f82be2f329bccd0710871ad47b9455787f24de4ad18c5318d6155c421888d1911568e2e485431ec2397436e8f6ca6f30fe42e4829088ff) (ReplayFast.packedGroup 6 0x3bb422c900d1b0d0a6e0cd83f7027e0ebc1d8804d210e341c35a824b231a0a24909837f070e437414d82bb07f213ba15dd1ff135e4cb4481429b870e0dfc35a8d0704f601341fb92a105765bd474a8441218628546a095968497174c7b5413f87ee066c392871f072a0e441c986e9256e4634776824b05361ad423582f104ce32a406380cb027d11ae1c8819b072a1c7c39286e9256e092c149829b0d6a341c13d83f7070e11ac74a8441142a35a47b9446b85360fdc15dc6b51a71092e1fb8daf26be0dfc35a8d32827f116430a8d86825f066c39f814b037e0fdc43e813f05260a2414c812f07621c943918395213a1ba41258db32c4a0aec3358e5d092224a2125c19b10fa0a4c3b1827b111a1cfc34e91990db2092c36a8e5d09f9092e43e8eed111a12f4268824b229233e4599412f8e7e0eb43ec87cb025e174c65e413f833621f439f83f7076a0ebc39283950dd204fc8c68d4d1dda184c23f414b8296066c2b2814307ee2a7c2d580ad026e11ac2b88b75075a46da2b8c14307ee0ebc57083930d6a23c41bf8d3288d7124c6dc414b837e050c1fb819b153e02b409b814b08d60a6c14491fb0d6a23c41bf83870cd65bd47fb8179218655cc38d93d288d70fdc0cd856502860ebc57087230726298435a847111e239c4335414b828606fc1fb8a9f015a04dc0a5819b0aca21f43e58db911260eb423884d109921a4c235857121620b34335457185761cfc2b8901b2c9d15c62b88d612ae608c4221457188b242ec283446b8e7e15940a182e91ade0dfc7d341bf837e0fdc34b838f03361d0c8db86652b0255fc1ba85370512093c9a293c3026e15c45ca846b2c891a5e0df8375049e1ad42a4866a849f55fca63819a837f15241fb819b037e0dfc1c386bb1b121a5c6c6828905320b641278dab948611ae2e9964b08d6428a127c3f703360eb484e848f148615ec2e985ad049e06d26c6c3f71b1a34ca34bc1bf07ee1a5c16c854920611a5e0cd85650d7636244c181bf07020e1c04d837f06e615241fb900f075e34cc38f869d0d6a0464ad980fb1b821a5c6b48f291d563bec6d5832707cd370687d88730ed21c2c2a1853d01ae107c5ed4d898a9219ac35d81bf07ee0b646c64d4d9b121712699c3af05de0e4c15f46bb837e15241fb819b1a66124c6dc86bb1b820a2414c90a31a9937061fb83b5075e427409f8d4c8d77066c2498db906fe21f439f83810a920b6433982cd02320ed41d796730e4a04fcad985d30da2092ca058fc91f763e5c7828fb30d7646026dcc8932c5a0e541c9966e9a670fdc2a4847e837f15241fb81bf1a6636e474286b5206128563958a149b7315241fb8daf05361ad413382f106d611647fd8a429b5f0fdc1798d8da6be1ad2699c1bf0a920fdc0cd8d33076a0ec414c8d8d213934ce2a4819b1b5e01341d682890fb21f2c09785d31a6634126d7c19b0e7e0fdc1d782f305d21c9415d86811b5e111c22c85d3032e17141188c329b5f3fec85485c09b13065c2dd41bf83364e0c0a183f71b120e4c1d682e91b5e32a40df82be9b5f36241fb814b213a066c2a48d8d892611fa6c4c1370296050c1fb819b075e421c9d482890d6a23c2445c38f0ba6222a6c3cd7907621c9438f90fe9af342a47fd85c29adf1cfc3b7869a8e7b1cf46a6c5d314851cf62b291f689c71cf401484e29a873e0c2578f789a7719ccb254d338e7e409465e49ab9a6626ac25284af1efd34ce7bb8d1f09523dd2697c63d116134162a48a42916322c4a5991909973260c9a18552993318f4b16468d8e6e1d92327c4fd130619aa2e5ce8b1a66062471043b3ac0642aa0cdc3b30b960fdc327819b2b020ed41d882d7072a1a3422c82072db206e4845468d84a6580a2e5c3b307ee193c0cd813b0266051480c8977211601bc05e80bb017e0e1c22c820318660b7c14d868d0b96341c24e915a8d1b0fdc0cd864f00de440c01580bd017630cc149926305360b7c03d83b308860754b34868d22c23b42619d57f201e110a327c64f07670ecc2e44a07802e35ba42ecd79140e361a327c85d03360fdc32786390536197a42ec85d1486066c42e896b0a9240242908bbb8a0a02242a8485d833621740adc13b02b5217642e83f7267d28c68358a2c90bb1ad41fb819b0b96440c31f8a3123c614d42a496f518660b1c1498c99002e4b0c42e91cb17762f345e78bc108fa36ba64cc4d11322141404493ee986715241fb9029201e1c94619850508e202247f84c33adea152401484cf12de13240f193b8948734bc52184ad095e3532521cd4309623ee250aca431fc6420a4d7c391205e58bc0ee42b19f120ac49df49ab9a4212846914929a53e1b52478c2f104ce32a40df4869a84a10d4428d4af07bd0fbe33d82e88337066c79883ef0b11211e80492a30aa51bae26a857a8daf34ec679454d908e467c2a646979e8a30ea2e5c2bd2015155e3568a288a9b326465c43ef83360ece0a185d0837f4e2c22c41a5a13a155a0cdc1a507ee06fc1d9957f075e403c1da87250e3e1c8c1c980452032573402d89ab0356172c0cd91972012134426b80fb0a9a341c35a915a833706fc2e590d307ee0ecc1da83af0e4601140d2871f2b9a06acabf900f203226ac1c9805b0d6e198c34b900909a2135c26d80fb0a9a1b5c22c84272086066c368868d1b121b6434e82d31daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac45f08bee919f253caa3407d962e01f461048b995f62024582486190c2319244dcf571e9a38cc1f648938a7a3bfa446c2b505720692445cc6f248e31622abc557192121f62e98d0490a35844024868a8f97214420947638b9a3daa39ec47708fa2a1234cc60f0d310fbe8b083ef23210b3e8b082cf23211bae2988d548dd31c1429a94408d77272496989c68bfb563c2fe87b88d2f134ca9380cc8d2715b4b0045b3930648449e185b324c91a1e64e8105820a12bc9064681ac4e1c1a339c5f50db246f2309cd291ef612bc7c245df9c4638ac2528cc08b8321746fd832d1a1515c636e8a2c856759f41598d1f09563dd2159c4b10946348213ccde9002a0acc13c455798160bdc5964537a7f21412277c48f1aa912668a085ec892b12c42598f7685f7335417d8e74892307542b984db0be111ae91585b887f31a7c95e43f78c860fbe3b1819287cb02f405f86f8877354940d78206876b456c8ae8f97094e3e321d9cd291f0a12a47c043b187de0bca1c9d60f067d0dd61ba839318b10ebe6758c94872b1b544da86ce872711dc23e8c3486eb11e423e8c1a86df1ac42ab42fb894a39da15dc4e308e10a4e6a18d24851303bc1a242679ff23352125cd691ee106961898d3082df183c0b74191832211620cdc2c71ed5064e26886d483134f6c2f6416f987a3da20adc4d923b1053e0e6812e828b356c3758db0827f115c101413b9a363a040c48e18825f10e46d6405b87ee04bc0cd859300b60edcabf95810cca0e3c3a182d7058a406422c85df07ca01bc16f897702ea0dd405f82fb298e45cc8db93371a0e04ec09f8fb10e023c9a09fc4a11dae3e545cc8fa282773f047708fb517323ea202dc05b025e440c014813f04a651ac09d8c451d060b5c22c964f040e5494100932528e504fe881801f005204bc0cd908b076601bc05e80bb070e1164619844304060a4c00b887d03aa24ac099d1611a61016eaa2813f025e066c14992130702511ca03871f0e460e4c80c805b08b204cc1759419068a582c8718ca9221e422c93e8493035658c209fc12f028a0b1416b804704f6066c16f8289029e528c1d887250e3e1c8c1ca909d1bda056c036816f0326123c4c183b91a0e04fa0c9c1931ffe3ff42e04193a086109c68390d32c9e438c8b986d1142a433c6b488cf1b7a12847d1416f88b22b447ff8ffd0b8253d44c195a882b704bc16b8047076601bc8468458829f066c097814505be0a2416282d7008e434c80c83ad0fb2056c39f8d07029e060c03681ab2146064c0b7916b0b66226a0b7c19b0b863fdc8ad414f8e7e25dc03780bf02de16ac24c80290b12053a0b7cd0707d9056e0978145008e066c14487d9075a056c0d590a3032646dc2e0415b825e0514023819b05121f641d682d72032116416f897700de452c05e80bb017e110c43e8d0702b6069424c85d30b81056e8db83ec828b0ebc09783b5008a42741c9871f0e4a4064807819b02660514175845919520dac74b84430926591a0a2c133075e04bc1da8045213a066c07782cb00de37b40d58d071ed504ce1d7812f076a011484e9019201e066c16982e50d6a59cc22c849306de110c05d96232c6104be0a28375028a19941c7819b0e8604bc1fb8f212b0204cc7379103236e174c0b7896a828b0fdc0a29361028a04bc7418145025e0fdc0cd91030526484c1c093f3005215bc772871f07f105161fb953d049604bc1fb815b07620aec0a281f72c2905160cd83f7025e0ec4099814502de0ebc22c843708d61f2c133446b8ade3e4215dc12f07ee056c1d88149134e092c0cd82bb0ba6290cb27915922d214846bc42bb825e0fdc0ad83b1028a04cc0cd816f8d6a52cc881415b849604bc1fb819b07220aec129813b188a056c0da8459040e05bc2d4804b0402110c84e9077017a475c267809885770e4c1ca871f0e4a04bc0cd846b0922174c3748d050e7a148415d855122b2124c075952c892311ac1ca871f0e4a04bc1fb819b22061ba424986b487f30ba437486810d69092e235824b025e0fdc1d881450266269c0cd910329660a662e990e484970fe423583ad07220e5409783f70336440c1bf83870532092c12981b502de081c2bd9257265a4e5a235ca39025d110623c847d15f10fe61fb812f075e066c7728c452c760ed4099824a853711e423e8c12849f1b749f0424b8e3e1c942e986e9243e124c35a8a42837f13448c2412f825e14dc125812f03360e3c332957f037e0fdc1ba828905360fe4127915087f3066c3329581022a260c248888a8537092c09783752afe0a240cd838f0cca56040df9321026e4584127d41b0229092e127812e827f285445c412f825e06fc09f824b05350aee4c1852129bd0a6e4c18daf05260a6408a424b825e0fdc0cd849304960ed41d8839523f5092e0cd812f027e0fdc0a5804d075a0a2445886730d0e0bc20a5c2f30d020ba209fc12f037e0fdc90f813f076a0ec486e83950a02119c8fd413f837e04bc09f898306fe0e04a4a85012dea219a09fc12f03361254858812f033612540a583f706fe0e1c1c0857b292a04fc1d7828905320b646d5413f833621f40df812f09261cfc0a587250e464274ad98501256e174c521867924f61834820412f829604bc0df83f7033604fc1d883af210e01341448d070d6a092c8c6829b05e2099c6b58ca90196) (ReplayFast.packedGroup 6 0x16c3c58ce50d562e2c4ef8b6114a6281490d8b6c99cb016c395878b0e9221d441b8a7f1716277c5b0948914a529fe3c5805b19ca0c742008db88b0b108c02d878b0e9a21b44088a7f140a2a4454284770b0929fe21180d708461d3443a883710e61fe44368807107a3b9425a8a7e9dcb4dcc3a64db99b720d82563cac7084a2932200c62b0e561d247f286dd28be21b443986fb109a1da49f287050802097ca974ee196de36248e74ce59866468cae991cf175a33942108a48834751a40d142b78c820ada76dd0572935295e1dd8a5687bb14ac1ee41938c86064a76cc5690b113b563928fe09da3013482949cf826a273a74dc05b2b693256024923c856f0e7415b4333a3120cca2cec7350b39296e05f9004823f079408f4a5786ae295a495c92b14b528ee64a8421084628ea74bc3fd15a11d3e439874f1b653a16561881b15893a0e49c868b2a7e0234711890322521c8c8b081d11df939de20d8bda9ce343ec436858308362fa2428c3092c22214400d801f129e137439194051df913760b2912909b9160e41e85829cdf108c8954e5d883655ea719c07923e9185e6c986169c57265c8fe89629c470c2495a84152aa614ac9ce4e21a1f621cc3b4905d1fb22d3c2148b3c95270c249048a9327de34c270dc83d0d8a0d826e0c6d92aa508e649c8373061243ec43987690e5636dc11c8e1a9b73370487d88730ed21cac49c830906e636e449c8373061243ec43987690e5636dc11c90951c371b7c5c64dc19b66206c8624dbd8dba43f24d6c9ad083e274a6dcc2391b6e1b7c5b14db3949236c620f8b469b5f17d4a214dab955a15dc55b4d8d92722d4244fc89f113a42b44ee44b58d4612d26c4cb6309022dba6c3c6df25c112d66f3853b08f21b142fc85fb09e21fbc25a45838902160a6bcd0fb10da4c3c6194d43ac3e395a0d9c66b03660fb2699c42508462b3a1ebd31f0ada0f5a027c08d009d330697094f117af1b64ab2479980921e62235c46b11d92f166179107184d2ee64c9894f1f1617421ebc3d70b892d0e1fa8f6a832f065c0d6951a96071c84581858e8f971d0c3e54b0987e62f12494c01b028e490a3c5c78b07024a0c49449a799820d82494c92901f6269a520c397086a495464f87ca92531e2c1c08bd68f1724a43c58b430d665422458c8b123221c9424985c48f171e2c5848a408cb744b432d94ff28b202e2520c78b01f624a4520834519d60cfc699912d177134ce1a2843507e211643cf83aa8f1703ec494878b1a660cfc1a283f11a86560c22c908b03f20ba4a12912c9a8710ec21a8d869a6703ec3c589a780b61ac400b8d330e990ee60d583b88f17269c2e48a41068a33ac2a4865f0f16111a692c43528b129064d380fb1252016c5a18a41072e10d492a8c9f0f962f1649f82e896870fc449449a781f624a44d38b43067e0d148968ceb17730fc41744b43925203ec02d8a41134f0e5c21a9425285e0d141f88f9308b20f1e07383c6927f0fcc22c819927c524f61268376926735b41c08aeb04a6059c82d492992522c2402d8d2501f61ac44998b430e9a24f4439841b0ed24a0c4d3493d966e32a459e493785ea43ca499cd2501f624a46bc8d4307fe079402d86b10e9a21b4439886b10ea21343b48fd5106e24f4a2f94cb25021b741b9834d043a483c382833f0866038c28782f50fd21b0c05b8933098224da49ec361127a2ee449f8baf0e562f145e593c7215935e607d8d251252350602d8017166934964948b091af2349407d8d410e62016c3588d6d05ea1d24436884d0cbe189c9f28361083648745f7855917f9361e8c9831a9af324a46a08d6d07024a44182808d0cbe18e490b932f03a211242278aeb1ac304b41004d259a8224a407d84df1a86349432f4d4383aa3c2c32f4d41925203ec00b873100b61ac494187491a6721cc3b48d3308361084a3495b115ea3c1c5734d3386c2068c65e8f072b6933062108cc09a5310745a64d258c76485c046954082b7356ca9f815b019a4d64181833e9a0b106c5764cc188362bd265ecac3083a2d1a0d1c1a3159532a63958747251a15da0f8c875106e21b440881f10b09327629e84f8992b2b242128a4e989f108cb0d492997ae4a446758381016635b47e682e907fa016c35880fb05ea24a418e872b0846035c6278a8921e62a1a627c74d10ea20dc439876910da201c29f91fd20ba31946f3955d2b1e0d3c36e821101be236c3e8492986c243cc4f08b8d14aa2d8c494874c988b2cdc5a38ab316c52f965f28a50986750b4a254c2d975a29225f0cbe1084658825f0c9c1084a26b25ebc0fb00b62f5c02d86b10e9a21cc3b48be101ae15dca144be190d63f544398769084a108c47188e117c1304eac28be5884a108c5654be189ee0d825ebcbad176751fc5244bad884a52aa520d0e914821b7ca434ba989a64dfc0b28d550a6203248e2485590aa466a5d3c73f26e12e8e269937f1aaa2e6629284fc972b12f45ca42cf810e02349f782ce972b1b642a9479987261e6405e831a96674f242094b059fe62df257cca1d0982280a570c63d21992a7e61a8c7f09823242530c4cd0af520b641692d4947309b48dc4a15936a2f224e3cc4f101230b24dacbb310122eb2454c8a9215a27e24d7c5491ec1269e5d48ba3173e3c1c5d3496b97ca574c5eb4929847621d441b8c6491e3)) (q (ReplayFast.packedGroup 6 0x12d41dc487d8ec2005c220874e8ebb2974997474fa1f621d441b88730ff221b4403883d096a441c5ae43fb8ec207943a783fb21f621b4403872b0c0611e429e86e3252e13e486b955c8e9f43ec436880715962d7c3a7833108c911069558147129d0ee68838afa876b43ec43a883710e61fe44368807107a068c25a83b508424b2a1dad0fb10ea20dc43987f910da201c41e8d33083a2b0a170c1d51c390ac65b4881b16b90a4e903842107f6574c58340698ec21d3443680691b56005c2108b3508821cc494a89a680d315243b0806907fa094c22c838706fe36e42e483b9019a11fc8188ff30b4216b42d285ab088a2df46ff8adb0da901a6149874d10d63f5443685490ba6386c15880691b720b8c170887c8563174c32485490ec2093412a857b0a5e26d498782b10c1e43c429684470eba0ed416993f70d690ac639585d30c920ac450b908505363e724dac4d9254d14bea3b8179073e104a158d5e30b861ad4297904480d31d8470e81d5039a51dc98780690c1e185487889990a5a1d74367406983aa26d4a3b81d5160a400c6da85c3017e10447f983110d9e35546978fdd0cf201a41584e1d88260e7ca664b05a5260734a3b9003160a170a70dc761018e032cabc837f082a10440ea94770e4a1c7c30a94f5261e26d650b95551e5a1c047db42938a921d8414983fd04a611641c3837f136a36e67b582e5267d26d62a485c90772033423f90311fe616842d58445232d0a4e2a485d30e9a21b44398875107a201c3fc8837052636e43958429136936e6b3a8d3308423e5c577853b15cd0a4e79d8f8905ce0a4a6d9c73f0b8a1c84a0782d127ed36ae41e83610d8a35e69878b589a672d3c25a8b46936b1d1c43a883710e61fe44368807107a19244da8ba1096a106c59b4b11884e437a56ec5671caa40fc7fb80eb261119ce7ec86730c452a3e56294fd159129a656f930315b929761888a12915b17d48de47618d5e1d82431c5432cb51e965928adf16224ddc58c47618ec259dc547476180b629741b0842314ba0d845348863156118be395855901864b4c9bd966b115a1c6407f812708be1e94317876090c70e2c46e88db21f621cc3b4886d107a11d4a4388bf0a861c2c3c6c6e30a8643ec4358fd50e56561c43a883710e61fe484286250bfe1d4406f87830f1a1db43d787f71d3e218c25c4a8f80b628bc1ff8d3321f621b441e92d50c5621cc3b4884d151d34ce52e9420955f43ec436883d25aa18ac4398769109a2b0436e945f27ca09f4a97870495470d8431592d5063f1cac18f4a8f8dba517ca3193e4951b43ec436883d0e5610841b0862b25aa0c7e36e831e94bb016c6998aaf14ba1cac5468a8f0846107c551910521d208e445f8309171a064c31e8d8d0e4a1c7c1cf9528954743ec439876917022d3445f8543170a1c1436c9566951f1cac547910501ad2a3e5518a4f117e521c20d8aa70db2559c5394a8da1f621b454684231af24c3c8838b6a951b20443958a8d220a2a3a6bcd30f16d12a3ea7e8a8e951b4c3c5464d33955e34cc51d4bd7ab9e2f5c9814d33a20e304a557d0fb10e61da43958a5d155e34cc199c4d302ca4ad439083329a6743a42a190850ce61c12557ca5d09a61cac6bc88bf0ace48445d985f50c7a42146998aae9b1b0c24901912924d6240a6aec56717674dfc72a86d91c392a662fd8a98950f17ec6f34a5d80b61aac6c68d5d03e209ec87a8a8708462ecc5418a5d0836108c53695670db2521a52eca5d0e6207c413d8fe5084618ac5444a5d88462972543c423150d36363558d5d16be2cdc3988a4903e209ec3a4886d10d620f441184251faa4b5456183611b1a18f47f28db30e260c240b29567097a1b649818a1b296e2d74213837309b633f4025830a9b1b35740f8827b166e1cc43a4886d107a49245b14d5d8d5e07c413d846588f211940cf4c9d88f2195253fc4bd260528d600f84dc8f331e64aa048cb8c024ca2464c6d90d9d231631e9258917f43ec4398769108a18a445994b50942121a2c2ce6f135907c6358858500b61e2c74c858500b61e2c8d18381063a07c487d887310d61da47ea88bf1242294c48f84f7083e36341b048bf9cba108c4288daa917b21b4439884d0ed243f23a7cb5f08f232722c2c6b103e243ec439886b0ed23f542c2841b0846108406b874f117a231c4628a6d09ee214454448bda1f621d441b88730ff221b4403883d09691d3e87d8875106e21ac7ea88730ed21cac45e88bf146a561c8568c65212a417411e8d5d294d161687d886b1faa21cc3b481f100b61614616890b121a36cc18e84f710a20d822c2d0fb10ea20dc4358fd510e61da443688070e56016c2c2831d0702386c35b8939252243a43a7807918ca379c84a853f2b0e1b8c8fa84f901be17e41bc845f098e1ffc3e94585a1f621d441b88730ff221b4403883d00b612d460943fb88422bf20f8c05b0f1616141fe83fb03e21a748d18381283107c61fd805b0f1607c421191a31cba2a141c0893921f64a346d541f187f6016c3c58b8b16c2294c5b690fb221607c21fdc6b114fe16140c1805b1b720e0420d842301ae0c743c5872b21f621cc43587691faa232453688c7118a24e427b83fa919321d441b88730ed221b42c188cb119242b26dcc423084230ccae98a3494ff1ac453f4ce58ba637622c2c6b10b0a) (q (ReplayFast.packedGroup 6 0x1d841df82e1080202863b0874d10da204441180a10e9a0924436440189a6073c2f743bf8e4218f472a872b0e960ed643683658ec20d941da8abf15822acc567436590462044050c42101410b863b08001047209f41708201299a046c01395cb188e0e54394874910ea20dc4368823102221ac000824908420d9420d91c100e62bbc4728ae915da0e2c3174249904620443b083b515962b141248ac8876b208c4088761083a068c5a4824916990b86b04874d10da07042bd9133097a134c170836589a612f4411842108362bbc9148aec85c3208c0d19229052734a4564427d92de1b541ca86cf061a14949f786f88473081c101810902b74c240f140a188362bb4577824915d101a611890db0885002647e890280031d8403490fb10da08e40ad8875106e21ac7ea88730ed2201c41e872b063a0794ac380010012028413e82931c562ebc4b082b1186e2f14a4381d51bbe21dc2b384df13261b6459d92890a525774a4d801f120635bc0a283650829028620d80a0856343ec4358fd50e56561c91d86df1fb64ebc10e8db70a8e10bc3e8427d80d200243b081e5063a43ec436880710e61da443a8837047221ac7ea872b2b0e00043f0883d08ea22fc2a187052aba09f41c5841b078a250c3c6427d88362e7a004c76103ca01a418e90fb10da201c439876910ea20dc11c886b1faa1cacac3800102b61fe441e8b371216243427b836105262d1c62292d7200e400431e86d90bea11045ad962d1ac65022000cde718ca42548fe857720ba17e42ff80df069e0de43e887d3000200243ff8f7d098e47d211cc15b21f621ac7ea88730ed221b441e8069063a1d8411c827d12b2255427b8c2f052639da13ec06902b608e487d886b1faa21b4403883d063a1d8413e82b105262f2c715899507160ed43118fd90eda1b8c10d82e0876b09f43b090fb10da20f44358fd5052626544038e2b17960c74218842f05c343ec43987690ff21cac23c853d25c2557425d86e122450ac613e93d921f621cc3b4886d100e20f4395876103ca11e498a853d25c24a5c313955d0db21b8c86b84f30d9d0a4e74183090bfa0e04741830919fa0a54143841503f6454a11cc76102b643ec4358fd510e61da4436883d00d20e0418e8919123a2d7c27b8361052608e41848cfd04f60a5414386511436454c213949e85270d8459e90fb10da201c5a78e2115661b645c691e1097a449213ed0fb10e61da4436884d0e56234a0adc15b07fe0ac487d886d107a01a41c0831d0ec2079413e818307fa094c22c84270c463f642fa86d9076a17e4050829305c224e49878c1885c309ec14a86511c12189c9048c26852721ac3f0886d28aa0fec02a8057077e24d213ec3ff21f621ac7ea886d10220c743b083b50526028413e84270c463f6491590f90bea17e436c82e1183e4a4c3898c1885c3559c43e8c2484fb43ec4358fd505c209f46088c191b82573a13ed0fb10da20442008712814343ec4358fd510e61da4436884d0e56517c7f191f910e209f427b80a10f911c4e500875b184d0b860ea92a725360b8420a8b3b0e4a55e415487ac880343ec4368e8306124ad413d8415097a1a240ea93b3024627f2149d0fb10d63f54395958710ea20dc439876910da201c0f294550a7e15dc6f38c65052653042fa823512e2004c4b343b5a1f621ac3f08fd510da20f4395831d0ec2192450a838b078a10047418309076a17f613d842714361942200d0fb10d63f5443987690e561004404895909ee30ba200c96d09ee31421dad0fb10da20f43958e830612554c13d88fd082a3a340e693ef138d056e158806907021d840ad83fd04a61164213815b03060ed431185f921f621ac7ea90f91fb21b642fa87e110e61cac3b081e50c92106c5d0896b280648ac1c588f1078a358c1fd8bd917be2c742b6863d0e7e32da1fdc875106e21cc3b4886d100e47f4856415b863a0ed487d8875106e21ac3f08fd510e61da443688231022201c395876103ca19242fe841b17420e2c1e2829317aa279c4a1862f02464d5c27b8bd90d1225ac478827b02b50a4eae9909523fa41746f38c65052622a21dace711ced0ac687d886b1faa21b4411883d0e5601a418e876107f6481c20083b506c23a0c184827b11fa4a5c74686511b12189c3898a1b2ace2f5c21393ef0562073c20a43fba1f621cc03483810ec20ff4129845928060d842138fd90db2358c31185f521f621ac7ea922b0ec23b84af090f710b612643a743b58e56481c87d886d1af243ec4358fd50e56561c43a883710e61da443688070ec20794ae99095113e47f47108de718ca243c149c34f0bfe4e4a034c069084e1d8487d86231fb221b443988750bea147441e88070ff21da441b82931a6e0ed46ef83fb0bf217fc220842113922bec47788eb0dc642549c98c64888317e41dcc4b516b90a4e03484270c4617d43b0829304a60ee400b80130e9e108439584410bf222e23a7c72b0e9e481a009c1d50f5a216c00943b983061d840f283b9084243ec43a883710e61da439584410836379457388e521591106583880915f90a4e21386230bea1cac3b082930bf2110443e88b908420ac243ec1d5163a113ca6644418772108420d8ae710362ba21dcce85197a1074ae98b4880d301a41da83fb0ec2005c220887d084243ec43a883710e61fe44368807107a) (ReplayFast.packedGroup 6 0x954129824d003208e49c1858f11f61554390856b2486023c8a9815b04fa13f425e84cd0af60c34705910d0db223441588421124508e6099876103fa000428385050467147c8ac415b84922a3455792bf2ca104ce3b080010032094432481330532056c82b9383036604d48b081ff0466326450484d12cf108ce11c83e50169056e00080190ec20a643a688730ed204cc324856520ae09440f293830b1204d48b083ef04b606cc0ad90750a0e13f40fd84cd0472198c39f8e0b062e09d42bd910d0db23f6446884270bea08cc2d6868711560d5c15687c10f6a091438242398d6a193a0add6f5047207ec0ad42398406411c13e41b3847201ba099c7610002006412881330366005c3ae8569293509460a395168367094417f8761000209e4a8b8019026611d42c791530b22174438e80c907ee5bd424b84fd03664b2433d86cb1d2e0b649a942ff8ec2000413c82010382545c00c82510e9a21ac7ea886d1046454c23a858f129e191406485551aaa12f417f84210f4a106c5eb8aec85ff248c91d85e317090ac61b282b114d20efc8034279800209441fb80190ec2051c09a919104f2382c8b0813d29b204cc17f85670c1e0d9c11981fb2dea141a1b3d5010406411c693827d2c110bfe00c949b0ec109e6000825107ee00643b08147026a46448b081330c920bfc2b385870c1e09e406380c90df21ad48224279800200643b08251026a051c8b083f723220bfc2b387250e9a21b441e95010406411c13e84fd099a15ec186910d0db209e4468827b1d1a16e217fc7450e9a21ac8cb827509a6443436c88d1124610841df424986c210845938af5162a4004571413380321d8400084270266092400b8add087218f408e904712561b4436c8fd8849304cc26f842700321d8400090e3211a52341b3881905fe092431189230842106c85b8aee85ff1d8400c84df05fe0d9e10091a92a02558a17fc72b026600643b089a71fc609ec2638819028e04d484b82ff275a0c5e2f2872685ff526c9a98fce826700643b080010e8a0bfc00b8437062e545c10090f703a204ca18bc135028e4584698831108123f3c94342ff8e8a137c00c87610002438c17f83f7089245cc24f838d21ee56ac1b382010406161c18b84fb12ad0e3636887210c8a48642e8932285ff109c26f872b0e8e0e34459872b05fe1d1a26fc0190ec2000409e946f00d208048d4808909e6137c00b81d122c2047223ac475040113ce3b08001003204f410090f700d2137c00b81d1086e04ca26fc761003204f410091a908e9131e38e949a85ff2efc4398769108a0bfc4d3438d90d61f84afe89e116822dec1c68b528977106c5794475aa02163a170c0e1221100663b0800100320b84221825301260e0494892fd04f61d34436883d25aa0d84344811b08ea55e497d4475907a4b541b0868908364c4c5f7444384aa09341c092fd060615ec26691de85c31d8400080190126080c17090f708830e0497e42e18ec2000400c809305c110067118cfc87834f549f542e187024a4422c83fd2509006600c82998ec2005c128c9a700021d3436e886d10e61da4374423981e241d20ffc9910da20c448c8411da7de0ed2034c1392a2d006600087610c9201a400c825303fe18f408e41ff84a6093412a83b527de047622a8298814f1b5405384fc803301a400087610c92006439186450c7a35ac0088449089a047477782a6823b111417540118c8a190c391841100221b34282406d89a61af200cc0690ec2000408e80190872073474b885b26560dcc4c886d90e9a21cc3b493a280330474034874d10e61da43b083fd0002006405e80bf0112411c1c3806d04a207fc22c80f9027243dc29a954b221900661da93ef003211644819605173100667fa80192c1104760348761023a10e40e68e1c823b1d840008069014207943a6886d10d620443f082390112411c1c38207250a0744a3b811b2b32174c08e86bb23822a3c6fd885d1a161cc41c590d721d60d341e0411d884204742e0847d13ad08e63b0800100d20ed49f782390db21d3443580a1072a0ac44688fd9084e14bc1df840116fa0b82200cd850822174c6da43bfa16e1e921dac6d10d9e55e45304239884200043b08069014208e41cac61521e257fa11cc239084e240c7ec84cd119108e6050852f04721b3c5be86d911a2248c170c5d30b8508e626884cd0af655e4a24808f12f10286269937f2baa07546df882a80d300043b08069046a028431e872b0e9621d441b82e104720d9420d82b1959e2b2c47188e105622afa1b2caef11ca2b5447382b115e50b8639084d31caa56240fc91690a0502863b08255049a08d400080a10e9a21d441b82e1034624946828ac885c31d3443a88370473108420e8b4f124a2d32050c4d326fe058c1ca93ef1bea029c00e8d550bde4ce49824069800208e4871908d00d21c8438d863d2b561cac8b987490da621b4269836480d301a4871876101420926269937f08024fbc6aa423980021d8412480bb011208e2124c2490c7a1cac3a4886d0ec200041b2872109a6562465381d30472023c8b042498492000417083fd08b20284269937f0a6242c427e42e18ec20284269937f02c60e546fa802704565332124c00104920ff422c82e10e4218f472a872b076a1d22170c0010ec20284269937f0802006427e42498002)))) (q (q (ReplayFast.packedGroup 6 0xb9416f938d25c60794517429187e201840b785d11a2e0a442a492a485230fc42e886b11ed61acc4aa858a82df0fc4030818f062e17441f8862d06a205bc14886370a8d063e030818f05a60b14330418f831e01841f8844b0b9e054468b81e50d0a1a643588763059a0b1c49e8f151d4a48c401a8e15112a39f422781fd1e76369435dd4bb26751a661f882bd02de0a44af9863711190d467e489ae831f01841f8844b0b9e345c6ec86990d623dac16682c71e2a1e2c75280db0d7647341a895f31cce3bd46e3818e8d77018415e887b0e5a1ac41f88f6b0e8e21ac7ea82c70f160b3415a86bb271a02444eb835122823db491086f08d773a9478a832b2c851a662e782bd05720ad41f8906706a20a44af98637034a1a169e78728889701842e8890a86cb0b7c6ed43518c1e3da450689230246285a193d5e713a10c5e38e86ba853307c433d424b8de2183c61e824a84333cfc78c8d1b1eae3dbc6d48e191bb60d3428c821d0431035676185191d9501861f885d100c2079406a843d086a43943318741057a0a6418b8327211621dca1f839b040e56640a3806f0d0a0e1c16f92e2864f0fc473e83651d92345c19380d9070253248a18ef50a120d421b2c20d04163854a578e4a864f0edc464924a862f0fc4764843508760edc2258f1506960abc3df87d5062e422cb0192e2862f3b2478a834b1a2e0ba406d8379063a4a7c72f8d9a81ab0fc41b240618ba20fc41db80612116369434c843b087a10d4aeb8e7d01a61eec3318741057a0a6476480d5063a0e0478a834b062d03561f883b706263bd46bb87bf0faa035478a82d705ca3a947b583270d621d3a3ddc5d121c91a661f885d106cb0d9487240618ba20fc487283f1076e1d0415e94eb05320d9421d843d0d323bd48218ddd1ab20c6c1c091f115c2492c33c806113191a661b2843d07e20af476494eb1a2e0edc89d87bf0f761f543b887c11cfa42f46ec84f32462055c0a68b6500921a623e0d13704b2039c78a80d51b490d961f882bd1d921d0414c94eb0cc60edc79d8d7f06ca571ca57838129921f0472591af1de9275e36f887a8e1f55a4037457d8e1e15f24e4c72f0e8d222e54f9148901f3224647888b18de493c40749c78ade4f4c2e285290c292326a5788c884cb09946a249b58bf22a624d3d4ff23220a8c330426584ca12a42578f8e8b1b11742c649958bf241849694925932a24921f1c29707024e3404883e3284e1ed4174849f242e259a1f1d38d012235b43a182b5057224541f1831b242e0e5c98f9156932b417c9694979a0aa0cf23dac7430f6925c68e6878a91530bd445343e39ada0f8c18d4729852e1e2c05983811ada4e34a138729127a023415a82b92be645040c4831b03a618dc454919092d70254025866092cf01ac8c8952112c30b7c32f4959a4ca564c24d84690bd52556ac995c309f924d63538d8692572234ad081a4925318dc698491b8096513a150c637274a3c9415048bf899e22fa150c63728ae464c14e8fcf22a60a847c543f787ee569c07d490b9db24264add858891f718dc9bf48f18c3a49049c448d38a4e2df23c4c6df0f1123269188200917f15cc99294e30bd522e637888b8898f1d0426348b99ad23cca454c4db049200b244fcd35266921f6426887085570aac9ca45378a6e152243bd231040d168e2d19186887f0e5c9018efd087e2174549838324f1217632181d122c24154046868a90771a7c92486df21be246c41d883d06ae3f5442c93890e0a1c1c2ff957c90570d2c7be47f1884626fa3e9d4370e8629023dac39b2a6d1e9622e8ea08f1b0d041a282691a491db60fc83408e9f2ca44e8823b1489161e1cc85868e53183c61e85491f9217447db4713a95e0622375c42b085a55f2374c63d0926134423846bb8e421c945ce45919db2387c0a385908d0b1a142c444f38736041c27946878a7a53ea33dd12116ae108c53e464f8c9e2b4c20e8b568c9f108457b406984a601a2317c5430b390dd62a485c906e917f61cb920281e7012c07945e5a01214121bac3751f923e5a2f1c5491f92170e68386b51f7917062b482a08b7309d41c94587850e42922a3ce5526fe058cac4807b045637d2177c2ef03420f7a279c2bd287d137e9d5955f0f5206ea263d43f020e513224fc3990fe10ac62b382b1129e50345c78f8a88eb0e5ca3d4443a7de1b42220c6dd06c11026183802c877f54148c843b5a28239521c6c08d12510d9ea2c912d07c10d9615e874108b235fc5e3963e862f407c1bc42ff8dba1ba2158c5671dda2e3c7c5858e8543264426882a0855b10d46e44299804e0e6415a944c84fb0cfc89682e884f31d7426884fc84931bac36740a189a24642036c06d0e420282000c05b000100b658e802c848b15b45d9423981264a44221928480031abc000411d8c7a04720adc1d11ac1029e1038203025a51ca00cc4cd173100063b080190002029c099d1df04664df200cc761003200040539253026a09443a6886d23be04cc2689191060e1102099d37d23be147c25e92530236024c101884d026607349ac92fd239a0bd413d91ed0d120d82099d37d23be147c858855125fa473405e90b2814f1d8409980190002056c00b844f014e1c8432192190eb9029e2278255049a0ed40538de909a21044a4e8a1282b700043b081330e9a21ac7ea886d1046) (q (ReplayFast.packedGroup 6 0xaf415a90e7036a028c1668139025a09ec68d865d1a0d028e1db80a31a0632cc06f820d047e1ecc3d887970efa42d48aa8cc92662326a051c8952226381c058820b21ae37c49988d7480cf0fc40c181e504a600d402082b5057a09ec1db8cd500ce028c21a843d21ce06d46f981691cda57640e4877302021df471a91552662360a0b4c25307e20b342588e808147094c1f882bd04f6028a033c2bd04a60fc403380a3ab060b34330869880cf060c05180670ee61df412983f10f7639fc10482b5057a07941db843521ce06d46f9812d224e38d499881e30bce360c2a28e78806b39d46878035112a444c706820f07b23cd2060cd070d6a3d9205cc5c921c9026e48a863700b6006c05c816f0e86352c07d95a70ade026c8cb40b9a32602e41f8862d108e18dc00d892b111a06940b4843b299e116449f82c8817318dc1f8801b0f7a127c31681a48137006c1fb862d130603ecad393b507e203ec2a482df08fd00be8c88fd709fd006e00d802f284a026c1f88435017211640fc85048173006ca1281cd228600bc00d809b086a004400cc0190d9d00be00d95f301360fc4a758435005e11641b9819b018205b4395874910e61da410c82cd01721b3c36c87068433183c79f8f6f0ea236da0b6d5e9072e4954a7583f1086a00bc22c819b0ab648bc15682cd1ed641c42d48e6b02d903061cb843524aa0c3ca7583f10136006caf9802f08b2066c06086370aa609241488fc91eca3d8c1668c3d0ab60ab2060d4eb003657cc017819b018230f430785e2818310d41f88459072e156c91782ad2b4a0b3468d8f6b0b5a3d5c2528f4c805f509400d81e507e253ac21a825303f20ab401780c1033756b468340c18a92066c06082c7058a40c2060cfc91e7203046d1419b859a3f247b2402f8a9200ba0b6c2cd065a3dba060cea32ba23c4a017c6b1072e0fc421a805b0036094c0b7922f24aa0c3ca128255244e0ab40fc809b29d657a40608e6b2642174c02d83970036094c0b795e924aa10d418894eb07e2026ca1281f9055a0c3c12a9227245e1ac40608e6b03ca066c22b9151005e3cec6d286bb1e2903062a980c10a6616b487240c183ca16d42d4819b01820b341658d3881830304169898c81833cfc7b98da91e3216c4754401b872e026c1f894eb00b6495418783112bd2509421a816d08b2095c10c81f107ce154c36782a70172546c060801b008e0b1cb4c901714850f9e35883f108b221e410f805b0db20a441f282590ab61cac3a4886b1faa1d4c7a28bad150617ec540425781360fc4a759255061e095c36780c1202e13f212bc29109f905b602d95e902da227a0c7d389187105b60b6809b07e20e5c92a830f031e364c8a391430a5a13f40f882d705b234e20c7c6b107e2509421a8f6f05b20b340f883df031e4eaa0b6c09b07e2509421a85f502da0b041ef8c3f0bd64eaa0c7c09b07e253ac0c7421980b657a444f418f81822e8a0b6c5f501360fc4a759255061e57a406086cf052213f40f8805b113d0306390871b0bd6455a04dc3f129d64954a12843507fe37a44cc82190136115c0c78257013603041f89425086a05b212bc2cd240a095a196cf730ea23cfa12bc2571a0e3dca12bc7512799063e1db8f3d1ee23a9c73f820f06b610cc3f387bf0e223b2c16692051a0e3dba04dc0c1043250941cb899907e2016c92a830f2bd210d422c934b08964f8c917818f04ae489c26684d9013607c461e8ea71ec63c5c6d3832d07cd0306a128397133249546f486cd07e2016c21a95f30bd2560c0b780c120e24b1a2f4d425039a49541f8830f070e450c86185270bd21ea6172847e8bd350940e8925506220e5c0e6914309ae4644293830f070e430c36695f3043253ac21a920507e2016c2f4816f21ca41c406045e987e201ac69c4219a4aa57a410c85e908ae0b64777919d140117a692a8311284a0864af986cd07e20e5ca75805b086a560c0b780c122a241c414e90e4843350941cb899907e253ac02d9255061e57a421a8a8f08b2246c22593e3245e0b1c1629593031e095c91384d90f520864358889e889749543668397061e50949d5931f0bd213642258257244d2a3e1f89425086a0b040b6c2ad07be05b49d584d922851f2e12a857a855b10d41cb87cb055924ce0a38fce913f227ca4043af816635b49c68381052e24cc1d74a8d846249f24b8c6d91f3106fe31b9245061206fc5048d8c8df7157430091b08dd70e0414b89708d431a8491d86df0e0a1bec37594b694fb1ac4a2f4a6989b63e2c4a74a6185460a3c8c84a5d8e361c8ca8f951a9483318c5724a1b84d6355a50bc05900ee144c3c34a1586961c42509c20704060424acc417d8b5a05f240cc8190b1d11c623884932935283690c88c485930b242c547638ec6128c2588cda940309a402d82a693af3bf43918164935f1ab423c92e125da19521fcc6db07f1232613f805b168921ee4e882f713ed21de2548f3690d321b443588231faa2f5a3e0c67925451eee10d821d1be60f647394613881649da24ac613092a348c2568d1e8ec73a1c2558cd88e9f12cc2538d208e53367c64d84a51b391a6635a8d071d011a1602980591a21146e28e851b1ea9173e6eb8dd288970884389435188ba05347eb94e6862f14f458942918a4a1be20b7c16f0d620fc40c7886900c217447b582912116) (ReplayFast.packedGroup 6 0x13ac29c80551d7a362c732803b0ef61ff401b850b06921adc8a78eba865b3b3c76080831d8e12bc67980ef0e023af2191c0831d8e3b0c170c4a11d8103c60d08dfc807700ec16f8e9c810703ac0788d8b19e60b848cd80831d9e03c467980eb1b1602fc05e87710ffa0c8c76592f31d8212c476686791942260c37a845b1d8a1adc276851509890c8e67992f31d92169476087c109623b32177c4e70a910b860788cf301ea39947648cad0176060c0c58dcd24620b362d692f2810703c404192f28597060c656818b0b5257946e640839d920b347658ec101ee3af41a780f119e6014c0758d8b006203d473285a505964024762851709da42e471d808323350b3676480f71d7a0d3c0788cf301d6362c018807101ea3994067851d04224bcc86482cb81e203d405f80bb030646ec65640838ee61df43b88ec101ee3af41a780f119e6014c0758d8b006201c407a8e65019e0b2c35c87831d7e08346fe810f010613b476285e72ae237140f289e3081a3aea041c08301020c8c0f292b11d750b2e28b8ec50bce4c9a164ccf31d8e12bc76042ab8c56024c283853505550ad60499308854f016c5b64291852e1e2a0e9c1d30aea5622133c06d002d09261a2833f011a1022118ca092045082e2b4856b20a907161828311002d06f602d8b9b037a07120c9d2030612554c95a8193082a14ac7fa8b7083930c24aa992b50a560f947fa941e837b08c40e48c0d041606f4180837d082a1db4118820b037a0df464581c9181a0c0497e8c390a7e10540ea8c81019602f42a784110e4a031c02d84590c2a17e41a081fb0b1e37ac1fe8a2b18b906f611881c9181a082c12480c9039a105464596f50612150c37a820b0392303411881cd082a0c240de8fcd1916104c3928bd11ad23b8c7c383bb1c5e08bc3d68fbf0bf23202124c2310392303410582491926480c18487231a6109261248231039230341058c8b1e3e320494d81d50e4a2cec0c487ad0c1615ea124c2310392303410581bd17a212f495a92a7192632042608c391b7614d4645824904af1cdc2fc88f28493082c9e78d0684630724606820b037a2f4421384370e6e08c46478249192635a44ce8883110e21343b48c8b04ae0bd49f286270a86424438242579ada082a124c309125108c60e48c0d086e082c11883091a621c8c20b885d00b607145cd4231837a2f4439b842700b62e6c1c5820b192635a4315899d24e2220c17a884d10ca0dc42aa8381046230e497e81c4846312f402d8b9b0392303421184c115761af4640422b933a221c3b4927115ae1a043b24219847624920e4c41b0391082e5988421039106f60e481bd083630320dec3f1003606f43a1805b1736509412581d5038906f60de81c980b62e6a0dec1bd00360e5ca12843507e20f846b486f1070211640e49291058e0b147b98f4f096234720e4c1f9038b108c55d41bd803650e20cdc423157105a62fd911f1e3904b602d8360820b1e042108eb08163117c276885f28560202051c01d2b7900d612983fd070e3fdc01a80a305ca099a051c03504a60ff4740838704a63fdc01a80b10146041425584a719b9041674784b319b5028e1c38ff70162028c16b91770cc2341a058c1050161028e29880a2806b0dfc01a816905ca0b2c082812d0a6249448c191430e7e1c74653860e825b05a4096838707fa3fdc0828956825b016c1c3838107fa3fdc0b482e5059604148bb82d70342198422682ef1a0e3d94aef812d1d510416035837f070e3fdc01a8381020905a6226838707fa3fdc0c181e50146142429685310336014c06c81bd041e08fc88987af00061e0c1ad8168837b066c051852d07fa0e1c7fb88771e71066e1fe8d0d014614b41fe8035070e3fdc29881bd01c2060c0f2820f21361ebc3428d1d1a26066c8f441bd87fa0e1c7fb8d1483370d641ad874f19ea0b341d940a386fe0e1c1298ff7006a0e042bd822b10b6028a0b4cf671a3a12a47ac41058a5a15ec11580a2816300d41fe8381070e0dfc2969143045608bca9980a38ac604fa01ac25307fa060c2949143046208ac117813f12de00d403181bd01460b3403195dd020a22ac2a684731355028e12983fd0a52450c117803500c606f4115813f12de5774335403584a614a48a1822b07fa08c4100813f12de0e0402d822f030600d405880a305ca0b5c0d5866102d23e0c76f8e2d1cb63c8c75a41699d4a472c096c5432c71028e0f283fd04a614a48a18209046208ac117813f12de02c40c1812d02d232cc0518cc31996331c84d8a570f65028e051909b19ae3c8c669416999f6348c65d8f23199d04b612983fd0a52450c11781bd070208c41158eaf10b604fc4b78201025a02c40c18d1503ca066c16c816d02d1066e6748ce3196233141708cd082db485c32c416980b60a9c2cf85c881630b2c166903081471ec43d187b30f2e04045aa81c50b26019e2ea860e806b094c1fe959f0e720b0401a8ce68083006c00b403584f6094c0f2818307e2016c15e80350082019c051958307020b3433080b11a361ac43268139a8ba2e5a058c1832226083c9e640a380ce0fc40c181e504a600d402082b5057a09ec21a843d07b6439c1ea81b5023604b409c813d01460e0416690430162225470c8df91c0a1ac432e802f0aae0f3c40740b187e2060c0f28253006a01040338435087a))) (q (ReplayFast.packedGroup 6 0x38ec2ec8dcf0f56200c23b885e807f00ec6e68ec1007e020c0408ec50062036471d80ff03ce1764052812a81df13b42ca40d99d92010c0408ec5007637340418515042201dc01b85490aa2139c2908ec300b202bc3c391150f2e1df43b592f31b1602d667881c7041102be76080d901be33cc05a8ebc814b16646e740439d9202bc6798043006e03c476183470a4215ec0528e3b04523afc1a6835b01de3af2052c0af19e6020c02180370b2603c47618fed003e01bc0d08dfd014a02047628ec108be00ec6e6803103ce1f14400885f09ce088a078c0830076071c2cb80f102f23b22057c0630086164c760808109624bcc7668521093a19e433e8ecf23c2223c1ad83551d7e28dc75d40439d82010c6fe80af19e63b249798347006e14842d6849d096246847668ebf0cf20d6c76740ef9d2a3b3a057c0431bfa02bc75e83471d823a54767835b1d7e08b44338ec3016b0b942518ecc815f00dc1a6834f1d7e459c7674043815e0d1c0408ec51d82117c01d8dcd007e020c28a821100ee00c407e92c122fa1e543ff80ef19e604146c58043016a3af2021c04304b6020476282d71d3a097c75d833725660c5427386b7098902d601b834f016a3b3a077d0150eee0812041cec91d96020c761817d01aa3b2a058d53b0c1d020e2d2852d092e11a401d858f0b9102060418d8b0102399401d8dcd03de00e428f82168107020473280b11d96084404184fb1d8e020473280b11d96186c11980e10062091a058c0b1055a3b0a058c2cb0107020c7638ec11d92090405885a501dd02c604180b11d8d09060408e6501063b1c070803b1b9a00c476582110c360904119c7af046602c20bcc1791bf902c676084a1059902060408d8b0162147c27d90d4816302c476343138baa1392058cec11d9212bc67981af016108ce7608ec90f26128476185a505923b2a058c0812116362a040cec90076373404081af046602c401c40818626164c0388ec11d9200ec6e68031006e33cc068808103d638ec979852708ce16942d692271d9637f41a380fd043642fc28e84b11d9e3284766408199e603449798039062600ec6e68ec1007e3b245c385a509ce3b2c04091e705910c4e76482e120124bca170c1af0ba10b368048ec2859713ec0bec2e11d8d04a62278ebe80733b1c01d8dcd007200c476084af1e0233cc3bf8791095a3b24766817d05be04a41d38e9c82fb00ec6e680fd01fe37f40be8e3a859300ec6e680310b2616b4afd8dfc855b57747644223806e45ec7e5955a820b00ec6e680fd03de00e401892c10f2a40543c781050251085e01b855084134b046fe4205807642f46e641c78b26165c07894af1bf903c62cb80f11d9105fe0d0918e8227016c0a6410f9fe23b1a06ac0371fed00ee7648ec100763b1c01b8e89095e33ca041c0370a9500ee76480370d8e3fc497940318076399401b818301aa3b1c0e381e50076399408781f71c763b040898d8b041233cc01880d101aa3b1c01b8ff70aa23b2c28f8082821f00ec73280d51d8e456401d8e65041233cc6e681871bfa088408980d51d8e060c291851f02fe475c102810f03c60ab4a3b420981aa3b1c0c18ec90d8e02b20e3d6f504b1044e0c1821701aa3b1c11184fb1d8a139c01d8e65041207e471d81fd1b9a03fc0f28183030e37f476481c70226113c22b8ecb1d7e3af428a85d9069a036c3af422381aa15247634217a11633ca104c03b1cca060c01b825922be33cc02980d51d8e3b0401d8e650412087c1128223044238ec7658ebf1bfa01cc0c38dcd08ae1e7c75e84e709f6036c1a68ec508be14543c2885e8227088408941c7807639940c18221042e3b2c089d6990b52044c389860e82ff05fc0bdc05b02dd03567608183006e128425784ad1d8633cc766806f05ca007c75e8ca10e023b3a058c1e503d6182471d403b830600dc01d8cf3016237f40c2817a816300ec67980b101aa3b1c7648ec102fb3a44077c4a11d8503560778ecd016200ec6798183006e0b7c4bb908b05ca3a746e68d8b1d7a01c406981ef2ba245547648ebf0ef63a4450c91671d863b2c06a8ecf00b2084422840ef816200ec67980ef1d9105ee4408dcc81df3a4476184a31d8102c601d8cf3030600dc07780b11d9105e601b80b1ab2a446c7658dcd006e3b0401f8e3b03ce45bc8458e9d1b16034c0588ec502fa3b341728ebd2ba2455475f877b045a05e40bd934d0b463b0c06a83dd00b244741a78ece82fb3b040e3900902f9071e2d6817d89463b0a077c03b19e6060c01b8880807708d40c18063031632b46e68ec9020e00ec97885ad02fa05ec26380c90939020e0588ec48077018c11a8ec900763b2c0c58dcd195a03640c180831b1603bc1c78ec10062018c97984af0b5a40247638fed295e3b1422e8e3b03ca02c2077c063046a3b240c58dcd195a041c0c181c68107018c11a8ec90076062c6e68cad020e03640298183010603bc0e3c17d25e503be1138e3b045a3afc06380491d960844083839707320e3c7eb8177029a079424c80ef1d760d4c20281c717e61764762846725e5071e300840500e6071c3d386a881df4f7418940838e461c7c6568183059a47c201dce65059633ca01bcec901063b1c01b8ecd095a3b0201bc32301063b1c05f832d0f8219e476085ad0b4a0b244c18dfd1d9603bc07280ed1d8a) (q (ReplayFast.packedGroup 6 0x62487d886b1faa11aa0ddc5c91d12068496d41a9a8ae1ad20a5c00100b60c74059814b00ae596435887310e8e21ac7ea88730ed206a4940941483531ac41b0892109ed052e35896590e621d1c439886b0ed23f543f0904f06c2045e490891f09ed03760f8929101220e0419f83050602039c887800107fa24e402d845915a215ec06e80b3022e0bcc174814b065219fc0dd95431f9e06a43938ea1141106ee11a86b12cb21cc43a3886b10ea3f5441b8215037606742e48ba70ade17142fa861f14ca321a0ddc1bb00ba00a40c0856f152a263210acc472c79045e358805b1ffa3ffcb2c91cb05a63daa06ec3fd07022b4422c81f12522024419f83050602039c49c81831f9a1bc417582e90d6a3ff47ff80dd03f205f4118932b022e085483d860f258d085639387450b2600847528f3b042a38520fcc0290c72259a06ec0dd0615039e1c08939284a4954a75843507e20c1422c929103f2039c10f82cd04b231d4584824b03e21ac41f88c7529d650942e480b91686036416984de8497060c49c86f1063a35a41258eab1e363d040ec834d0d22347403582d30cba02e2166c0e703f2087c12c86f1059a07c42a48fc91ad23d9a166c09128ae550c35a8ffd05e503c607880fa859354844d3425d980e097402d8b4f084629d437581a284bb016c6008b4f0592301c357825d13de43a4166811b04a6494c92642cda1f610844368aef05974b7c344425d980e060c02d8c0100021abc1648b4f0e9a1084436887315de20f440882cb280630141f8838100c20b3413d942725220af4845825c859b159498b90ed0dd22832165c03108fa398a164cc0700b6300400086af17b611e45a7872b21f6574c2109295116621b4439803115de3014601883d0ed21d0432a827b057a4b841f886d9284e3c9457042ad8dbe1a94a5b42ab8d4e1ab455a407d80fa2a82151d0670ec22812148ce931d161294670428f8a7a1a8c23c930709f1096e36e816882bf057c635419983322b92123c42113a1090611989d0845b08b44df42278836089a119c421044d08b602d8423010508ae0418421138a005c5f0422780b6020a0f9c1f307f5086e50f8a11150e27fa104c3fb0e8d020e10489df01062792104c9e50e56086c4ea853d04121ac430180ad17c21b641b090a71359086e10d89e50d621cac4ee8543210a02b42fa85f906c228844ed421b93b21cd4ace89dd210a2792041c0831382086c1b082238d6259da041c31d0105086e4ee86ab010643ec436887310ea20f440387f9106e085c4e989ad0436276c15a84b513a9086e87d886b1faa21b441185f92b9e4e2431186d913c2100c84491e0810727944e086b121f621b441e8aa313ca00044e0801b0105085e00d80008413275435881e5113a27741fd9068840b2be451641ef872e2cca0f5c6390cbd079e7938edd1c523a4c7c08c971a79074ea578a1923a1071e4818410833323245e7417f9e4a1e920bec345067e0244182919082f34a3c20b41678dba0aaa095c4bd10fd04a636e822a823343dc1a0410f8c164a4a082d3ef2acd03fe8458a1281e318dc0b2828f0546584c26d919081df0c0421b841481bb4c9426788bf1aca4764a6e40d9872e509492a843503b2075c18280d9061638c445f40d98546024494840d5a79e099a069c55910d103461b086b1252902de2b381d31aba48648b040b5a9f24faa057c42726a102b636e9470814b012408481fb0299020e20e89d28103074c26985031b761a5c047916107de0c340b1405389162a82021c2530126080c1fe838102ce4bf201fc72d0fda19ba01cc08d068100deaab8d1c8063314c019803100023132018cc5300622c1c1488031160e016c5b593cf23c900ce6298031160e00dcaf4803317d100de62886b1076e25a44b690fb14fa1b7443988d11f321da410e834d0e0a143c07180b70fd210cc019c41b00b62daa018c05b2a4500860108cf3006600dc76084af021d0086764803f00423994040803b1b9a00c401b81af2116362c7a2850100b600e44ea81e503d6049471d89f9043e3f4c387403fa2d600ce0108e65007600cc9798ec9033202b2019c033007e164c764802105c2399201fcec301023b1423085131bfa00fc029848d00861e543ff84c50d6e020c33186f081073b0c0408ec508c2144c6fe803f00a6123402187950ffe13143728ece80cb1034a2c40439bfa00ec6e680211cca00c40214053807637340108e6500621fcc80a8043a8b604a2019c043007637346798033007e37f407e80811d8a3b0c230851300b20084732807700621b5c06e8ecf01aa3b2c10d806522fa1e543ce825b0ffe1fdc262848d0d6e4bbc37390bf01b6034475e8d8b066e536a021cdfd1d86008473285971d9645a436b403f807e0bbc763403f81023b142748ec080433b040108ec7095e33cc25684a11d9a3b0c17282df1d7a1c0408c8ece80433b240218ec1010608440408ec50076373401880a5007e02bc6c580d309da1dac077877f0ef61df42fb87970042036496080531d8637f467985210592089c0bf40af814a3b24021808304220204762803b1b9a03c476180af142e1e5c05a92f2807f00fc0408ec51d82117c041851501e23b0c06c87ff08ee130a078c0371fe1036602180811d8a020c28a821100ee01640579114814b00fc0408ec51d82117c041803b1b9a) (ReplayFast.packedGroup 6 0x1b548c893d3091e124c6a943498142464479291df08b90d1e9c1804d00920d1c2828507099a4b621a3c05b062a0e5c196d383009a051c14c43298da2420436a431f87360e5c2d78c7703c50a26845828900dd0c569c1874300b64c843228643062a0e042b28f8b250e051c18f4315a642326408481750c6e164c18e84451a0e0c5419183b70892113c78c8e191d02393c06f933d0f361d9c1bc8349069e3be43648f728647113452e431f88ba2dd4aa8814c862b0fc4917430d87e213ca134c26b04d2501481942ef9206104a174c083083607ca088c417022210520a0c80d109502d676c88cf0282264c05a42e5958e108479542e185c22a6c2128ef716310b864da8425216d0b3e70086691c490a162a1825a82f307540bc424586c21ac496a42338e66150c3c441f393ee1ac40f98245059e08cc36f89f30c7a0a143a082e513d20b844f6956f071e0182170c1f305c227aa172c2cf04661b7c4f9863d0db209144f882e510da208c40881f313d650444f3937f23c227b425e860123590b8630089f7050a0b3c11986df13e618f436c81f313d615743a08897090a5072142c9f7048a00044f84233850a09144f889f70e564a5c1708232850b27dc17288730ed209144f882850a6a21ac7ea81f313d652e44f682cf207e11e44f342e193ee0b94436883d048a27c4167886b1faa07cc4f594b913da21cc3b493a306e60a1429a93810bea0b84313881104f6192c12481f1206a35744f442e18ca209ec81f824903e10b3e12289f105ca21ac7ea88730ed221b4426883d03e627ac4fb88a513ea18ac36e94cb25aa21c49d182850c0a181c18f825f0f99091612e89f703e627ac1728875106e17ec11590491bce150c4fa86d913ce40e447d89ec846708cc4e241f393ee07cc17089f10d4a27cc02d80b3059e020a0f9c8a5048a279c17288730ed24c744fa82e113e24b8436c8553097a097443a883710da201c8fa81f318c90b9687d89f6848b09144fa89f704560972122c9f70d620b844f8863705ca27a44fb90fb04ba034c12289ec85cb0b844f889f70e561594358825d21f608ac43589f51faa488488289ec85c3016c2c282e113ce27dc35790fb10ea20dc43987f910da201c41e84b504b90b864fb86af010610844e290fb10da213441e872b0d1e27d411c80b713da441412e42cf88422712115c6b70d620b3c02d808321f621cc3b486dd0aee1c1420d853504560b844ff937d161d0b8602d86b70d6243ec43980830836500c11542cf80b60b3c04182e50d6e1ac487d886b1faa21cc3b486dd0aee532cb33841b2b9e17d4211822b05c226c44db80d913650b9635890fb10d63f5443987690e56228445186dd14fa532cac3875508361c14071834d0bfe4772167c05b0d6243ec43587e11faa21cc3b488d9059e2134395808307161b7490794cb0e0e1d541e2950685c34f3c4fe89e7252627ea167c41d0d6e0c7402d822a859b1ab423c8686852310a423142198ec60a420e1c731038504860908218856f006c3e942858d561c1213cc01b286d096635889c884970fcc63a4231850e0ada114c2290c25001e376800684471cfc45841958306065210fd2050cb5084e3a183d683930a5c07341a9883609720c9cb91007600045c5821306c2245406e414b8326072201dcb9104260d8406e95e904ba06a45c680b3171600ec20f814b14a106a635880dd0cc61cb40d442158ed2202c42095c108f2189c66042139722084c5c5822301b9084e06e80b3171a03746b682f521e62e420fcc811104617820dbc38d1f9d03765c880dd171a1cb436f86a517ca1d247ec8873084e1da40b594b5171614d40d181b701f64b8414e827916bd05ae06e8001008205aa06ec1b703f203745c541f9836e06ee359919c836f2f9400b81a2835309743a4886b1faa21cc3b4831d123224745c6938924561b7c10e842b1b6e55f4a5a419f81360d820b5cb8d0d6243ec43688730ed2213412e90d921ea09ec01d86b10ef2097456591ab01ba0d820a5c14b1596010420e825c82971ac487d886b1faa21b44268823102220f43478361042e18f40d48b8102960e340b58b7729721b644c88d632ac105ae2b286e91189052e2f0803080772e443588919123a2d7c39590fb007621b41b0883d1046085c06e814b04ba0c7420f816b14a22e340cf81a9036e2e020a5cb9116ee1cbc5af803b02960d8201dc6b10dba00ea0a5cb910d622ddc397874910d63f545af88090062085c06e825d02962e04491855d2be21d5a0cfcb5f1722415c36286a308f2067c1b08b8d04f603741f882bd284d06de40894fd006106a65c886b121f621cc3b4886d029600c4874818928aa2d7a0c4c4d3213e4e846dd414b863a085c12e86b1123224740b58b8d0c7a35740a5416b8d6243ec43987690d41052e358821704ba2d7c20f8a5121f621b441e863d0e8255bc1cd8567171e0fc41c08479127a195416793ca81bb2e4410b81a281a3159c4a79309134a07ecac4403b8c561adc3a488bd01a100363a6937322e1000e0f880e7070224e41fe833f060a03742138a3700ca10e40a58fcd05d606a4174910f12061424948809100020c7435a81f9089e05f40dd816b036e000c02a80571c05000e01d8e1500063c547258213069659543e8400380e602ac001800d013e39041428e3882d7109c358945102d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4210800d271e1ac405b8bbd06c100360068425063a000402d842101ba10740fe804122e2157c5a541fd949a157c525400d80b6000418e800d145e092c0a2c3f1056d0036000831d00821ac4006408f89fa141c04780a0822351dc0884119a7f6296207cc1a90325003e9c191b303fa04d42b2800f2432046407c81338266470a08cd161061244a4a4140f983fa04d42b2800f243205c408c8fc90a9207f482b800f0aca486409a8065028a09cc37880f91ad23f047298d0684e71cfc3b784930575051659d80ef028909a647986dd0e1a4e5208cc1490d620464112c19304330d84107c5430159046600781fd041e104c2138118841f003c0328b3b03fa03bc107814500561ac482b874d10da1f7408d856524320e2438f87230752138c13d89cf0cbe124c35a82bf27e9083e0fe81350aca003c90c8170823307f400786b10a9204d42b292190c463e642fa86d902e2415c00785652432046410784951356124c07c420f80ca415c00785652432046459d81fd2296240c247866b08fe36cc07c41fd8aca48640a4813503fa1dbc1c0820e83fb003c59d81fd0a92415c2b292190232052409a806501f219ac2d58d0123222dd413993f4841f01942b2873f2c5a0e84135957683fb024c29b937c8233406403780e5040501567b98e191b523c647408f4d06da3d9402a820d069e32fa07ccb0b0d6903de07b8536801f0e049c1800f03ee07ec032801582321162007d38303f60e041a0905700ca4e0c0fd938d070200540a481f7026a51dc87b929103ba415416182db05ba37b40fe81d5039a103c180820f0af603e42a491df001e395a107d383026a07ec9489055091e02fc16e82db0a6e19aa007cded1a0e15942c9857b0c2a033c07c85350b1216ac0f382b304323ebc107822521f621cc3b4800f19fe3b5a007c51906ae003c3348704844b1bc46b488b90bbe3ba464b8d5083fb01941d0831b017a031c065855103c616cc3354015a70605240fb81fb026a051c8b0801508a607741a0834519fa41541a4830305860b6c16e854901f237b406681e301923554233866a802b4e0c09a814722c207ec82b806528ee15940fe83410daa0d0c886837d133200542de949104da088a0fed38303ee019487b917e83df103cac641dda2320d120e9c02b0c8a0c1c1944171a3222824aed413f84d24642032cf2500ca08940b8813f0e8615940e98a39236e163c1f886b50581074e0328295057a05c43a181dd02ea074c3da41dd82e24ea2032cf250aca01942c741779f423ef42578d4e80cb05c499080650e8605dcaac81d388920fa20bbc17100ca4c8409f80e7225a0c8c19f406583ba05d409f87430aca01940bb8589204e59fc089417783fa1e62032c171264207740bb8175044a04fc0e991a7014605344dd8049068604fc3a185650b1216a48ab8cdf00ca508a0e9c171264205d4112813f0e8615941e990ef03de4d44208899303a609d42d6941b1bd21a520eec17702ea08940b885650b12051c2d6947b07e20b020bbc177028e05d411281710aca51ec35a417782ee04fc14c81dd0572007402494252a810ae60ba8112853305d40b887430aca264c2d490270bd6395c14c814d06160f448d342998e8605c42b285eb1cae337cab78225027e0074024864706860d1403282e3284508961f88565052e08942c7822980924a42112c171264218e4ac58175245e04fc19182970c76084e692833e83fb00742dc41718e46476c2b29093270605c40fe839b0732084c0a39191044a08a414c80bd057201bc1f882f0853307f41099383028e0e641cd9191044a08a41cb813f2046261c14c42c19a0e226a14cc1fd04264e0c0a3839907364644112822902e201bc1f882f107aa1162114c39705aa0b0419d837b0706080c0a282291b8a0f7a112c1710702587417683cb05e5084e9c1838f07360e641cb813f029a40b418a829882e315942c78f2502e204fc1cb83f107023b420b8c38f07320e6c0b887230aca4d1c2d685a504461ad20b8c17107e2084a0b8c17103fa0e6c1cc8397071e1c8c09f8565062a4e0c8c8814d27a6470c267831e84270e641cb8723027e1d0c2b285490d6a0af434d95c5044a0cb42c783990e461d0c35a82bd0d3605c40fe839b071e15949a3814d0406273c18f85e70a56356c109935908b10cb61cd801f0f5225e2112c54902e2422c23f41fd827e0e5c1cc81fd044a0c562b280910b1e0134aa0422583fa0e5c1c7832c83fb3f5c1c7817f0aca163c22a84570732113c1cb8723027e1d0c2b281fd238e0d04b79912d01960f7c8ac937d044a0c542d49322862b15944d184e1139e16ea112c56521c104fe3a1856500b60c54391839907364e0c1a3834906a6464426d846709ae04fc80c90d506aa171411289c686ab0f3423f413f827e0d1c18a839907360d4c02d93832322119c0b8814d0aca136c18f872304060ce404386d106aa1d0c8c3892f0b890d5618a813f0aca0d4c1a383990736464423384db063e016c9c18171029a080c19d8355079a11621aac315027e15941a9834707320e6c8c8846709b60c7c02d938302e20534101833b27c60f2c22c413f8aca0d1c18a839b00b64e0c1cc83532322119c0b8814d09b60c7c26b872306aa1b4418183f1027e0d14043893d0af504fe19b813e86ab1b2cac64353868e0c541cc839b0e46) (q (ReplayFast.packedGroup 6 0xae490489628153237485388c2813f265c853825c801721b4005806d909a01d403b86c28017002c480805b2c91017e3c5805f075625ca02fc07700e6208c8f5898506c208ec21180d511b9002e0a18001001623e431b865f10da208c039807700be23bc91488f480bf21b4403805f11d247f447a405f8c6e23ec0b18369253e03540ae400b8842016c4368823100e01cc03b8071084a1074460890901ba47d4486806d2452245a002c14301b20034436884d01b247e4411807300ee067c002800b003657cc4c291eb12e6003c4bd8996801721b441e80d903f621348fc81430d62208c403807300ee01c411d800b0836017c007894704ba3ab48fa8949016e250a02fc41b1046201c039807700e225148f5894904ba47d415a8942801721b442680d923f220f40fd823b001601dc0398823122247ac48b880700e2064c8fa82b51219002e436883d01b207ec0a186b110d63f5443987691046201c039807700e2003c48981931d5a47d49758917121a06240fa400590da20f406c884d23f2067c0fd828d07e221b406c884d23f2067c086883d03f6050c039800b05d2001404f805f01560cdc19c80ed015207c2076c07300ee391c8ea8e10815701cc03a8e3d23aa3812054c2e9000a13ec0458091013e09d46f491531c26440418184cd02e6028204fc14300ee01d46e88dd5066e0ce46f481f109f6173a02fc159030e017c1e3908b1991017e8458ca4800b01cc03880051afa47546ba8187030a326c6c180ed2b2a55d2005c86d01b221348fc819f107a07ec1db88730ed2027c00580a9015601c40c1815723aa017c6ba81610f361d9c1c083791b31017e1c0815702861ac403b80750786077c0ed857500be08a40f087011e223bac4cc8196845301dc03a896f01d63bc411d85eb0606148c2bd405f83b6009c0ef85752c66050c358807700ea017c7788f5d1ebe0ce433895c503e21b245d4405f83b6077c2ba963323aa050c35880751332065c77c8efb0ce20f94b02805e832f050c19c8de9032d07860a1807700ea1c147798f5b0db20ce44cc819783e246f411d415780e601dc03880751c8e38f46be8de90531043643680d9021a0134114410d907a07ec42691f90c92055c0cb827707e20784086828d80364ffa0f0c15102ab0194030410d851a37a40398155005204240868e5124b21b7c0fa415580e601c48c8815503c235f414cce51066e25bc71f87011c91078695881e12aea29a47768459066a1e62146c07300e201d492a8d911c7a4cc40528381078509de039807100ea009c051815507e6019413a92551b2238f407c896f0b6e55d47344275860e0c1411d419783f619240a186b100ea065c32080a304ee0fcc35a8ef8832f11bc38d872300e601d48c88109284a0fc471e86cd06cd055e0fd815704ea0fc4039807700e201d47238da11de204240528c952562065a0abc07300ee01c403a80a307e6391c6d08ef1066e0c141e1815684eb07ec32481430d6201dc13a83f10d6a3d7213ac74104ea0fccadb42758e8201cc03b8e47188e3b5423a889083f7050c358807300ee01c433283eb071e55fcac0828d04f6492432881f50c4e1d0439382751c8e36840fd8ed484eb1d046238dc32321067e324814300e601c403a8901042e239c20d88e30cca0facabf95811402364471e933103f6423a06cc05b10da09d414c819f10da09d4159801b084224044cb801b1046201c039807700e247d4914896301b22612159c41b05650ae69e7894323fa0972159c09b12a10a66426814300ea43cc90787c703e909d602d89210836253400d89a1028601dc03a913520d109ce03b8071163d08eea33895083fb45840b241cba25200261848008828709cc03b807303fa266c4c4814312ea47ac41488890476072c45d827512a60a644be824b12821cdc3a986d920c6109c159955324b626a214cc99b03fa08ec03b80731312050c4ba91eb104a2074409903510fe12842cd4275883609ca11dc1fd133617e44c44143839622ec0a18931053207f44cd81cb1176050c498898900e601dc914841b12a620a44448827109217e403a905712fa008c21093890d861b6448281f52ace26a20e5c99b03fa2624039807700e201d402d8931039608d411d88df245217e4413882910162124444841b12a647f421093890d86259448281f51352024cab3830908020f246ca41cb83fa266c4c4805b12620ae44ba807704ea072c4be42b98246489213ac05b04ea24c214cc42311bd09d621188df001e0aca0fec05b126207f415c89a904ea237c4cd80172be6250439b81d500e601dc03880750dba0a649398965084e024c95384151bd2360215cc05b126209d446f82b909220754210890506123a0c77e8d7b0096282215cc05b03fa24c2159c42112090a6603b807100ea20148fa4275884609ce02d893083fb106c4a941d38e4215ac2b3856903a613741c6919082d7016c5ac40d184923bbc016400d801a07f40008421063a4e3c0b5804101a241a443a883710e61fe44368807107a1084358831d096a32f20fec0d120d221b441e8421063a07c413d805b048a085c51740d180b600340fe8273042e0342139d06910da20f421086b1154507f60008421032607f4834886b1faa109418e8a4f145e573c00d844083fb0004210800d063a01049c7816b03fa10748838b4c83fb) (ReplayFast.packedGroup 6 0xa4e00b831e81ab0c7c06a863705320a4c194802700560c44972875d086e24a2194c0d9063e1bac02d8329052603540c9863705321cac35885430e963f6c81b8873170a543c3b486b3174e4fc4382429380b60ca406c831f0dd60a4a194c0d90d62036418f86eb084223ac58c80ed8e5643ec4358fd52b0e21d441b8543290e4214aae86250dc617fc06f818481ab036418f86eb00b60c7c00b80d481b30d1c1948c7f00b62e2406c8c290a7a1ab423c827b01da0c7c11b8c831d0651921a3c0d918520ca463f847901da016c5c4841b17fe1ab429e82cd135e57d41b9807919fa1b74641433ba82248d4800432981da03646148915190631e429f829701660ab40de884d10b2566c8df40d981b231fc18f93cf01d9036619d80d917fe0c7c1948b2101ef024c9be80f719f90cee06c8bff063e320c18ac6ad06290cb612693bc821b1b6436f810c8653016ca954327959200345c143259e9634642528f5486470ff41d7431f80b628ec1938323063e108c5c4832517060ca41b080b3170a24dc6b643298e56429c0df86d90c062d72192c649064e0c8c1928760863f2aac18f8a3b0ec22a94194891515510ca651d831f14c61cc4466831d14fa1b7435888d11f321d2410e842f10e61da40ed80c4863f0c9c191801b15522aac18f8324864f106c9db4325a0d221ac7ea886d109a0e5c1928aa5042e2aa495794eb154d0c96834886d109a108c5c1821724aa0d8417a8870864729cc2118b4c863f28ec834886b1faa21b44268397255e02cc553842317090c6e071823d0c490c560b3801686171a9c35881bc860f1ac4834866709710bde36e8c0e85e70c0ca678340853f0a7c30c42f18722480420b84270382312a00cc5f900310bae08d92fa85d315247b341298e6604a2171c0e305f10b66043808d0bfa0e5caa68efd225207448b042d5801e526a167c54303250ace36e82b28583585c05542bb87e2339215cc5590bf2176a15ac65f053a0a2ca7795a68567213c4428324855b02cc6b688a903790a6614e865e85230e748d2428d892228248a242778c9e005c44f4275859e38ba11dc2dd047509ce4b0919c84e350d48ce426f974a2d445fd8beb13e21cc49e3408394a6020c4318192848f095405d9359010e0774068424180b653b211dc2d908b108b64da8a9a844f57e40c98acf288a10745a9804116823f4443a8837044e08a611a93de844f010440f82270326099c009913916c5089e5c291050325087ea6a9670832f1b7c34f8629076e41a401f923b055a43d47cc8873142a21143b487bf090e52d428680e3032d08162fc95c883f715a48b2415582aa111a0fcc72507124ba42c741f59dd20b0c7b94003800620ea0f0c00309ed077e00190ac83b7000cabe419f80064d520cbc0031e85062600190be830f000c3c1418580061f420b9cc3b16020bdc5f141638ba201942e941619c8a390c2528cc882bb3d346f78f5682af4f3c48a868323b505560d6847e82870afc7e68271195d0436af081bc81ff308460d923f186103b602d935c81b3016c7f340d5813e0a4a05bcb8308362fea054c123274d027e2108d0480ef0a5ca2b406f88ce11bc34d4055863a0e0422c80a9013e011406a80ab229602dc007908b051201bc4bb902d002a423477e926d00ee015205bc5d1013e0e0406a8045016e4c8a06ac09f00b603fc0a840b7850e0bac137833e813f534c04f40ab80b60552054c38115d635b414b81c9043d027e8458381063a4a4410382c50042027c6d48f191bb645d494e882a813f016c67286b120cd01de03b8f1b0e063d9a03bc6fd0dfe3c4a03ac6dd157901c602d808300e201d4210842313a226fc00785d1132501d603a8a2d00ee280c51294c3143901de02d808300ee027c3f8407780ee0dba04fc077145201d42b88a2d00b6059c00b832710f620b203bc075045a4f3c503407180b6020c3f8824100ee024c03884bd0a0901de03884bd00ea4444102822703e61af40ea8dbf1c4e15b407794e50dee1734518407180ea28b403b82f50482282c02d808300e2213c4298839101a108c4df809f271a44c4514409f944a01e48fa95ee80e301d451691ed114e01c45144077848201dc13d958c80ef09046b68241141601d4516805b010628a43158381084626fc97e8a0309020d0403c865280eb01d4514805b0106245412340758006016c04188b70842108c20d89d1137e07cc1848e8311fa09ec03981bd10762892039c30911fd01c605981bc80db18f40b1405f993e363a00cc1f926fa20c490a400b899a0062002c3cb24c1000e0a1800327621cac0a14003800a21b4005806d028600044358fd5100e1f9403b8071000624ec4d0873100e62534184809f00be109c2008093131e47d44ae405f8eaa48ac02f407380e601d4203409f91ae016c211892080bf1b64af081f48007002c436806d10d63f54403805b00061b6402f8361120e0a4448481bf04e6243202fc003001621b4036880700ee01c402f93cf122a265c8fa896280bf378ca0086d910e61da40a181bf0d62108c382853d118d000e001800b10da01b43f2809f0151000e0a1800b00b621b4036886b1faa1c8c31b8635047607d4915842708261bac9c682970006029402f40a980b601cc03a8361120e429c2038908813f21b4403807700e2106c04f91f50156108c05440aba79e))) (q (ReplayFast.packedGroup 6 0x55629e8477244641fc0aa87ef034d05de0bb805b044a068c02d874d10da201c00981a503761b6436f855316c612f40aa41bb80b61d344398769059e1c120d2c1bb0025068e02d874d10e61da4041801316b224d43168b6e82ef004c02d81a901060a5c0bb91710062441c6198267013d05de00981a905160a7402d874d02ee18dc069c72b0326034c842809f0bea0ed20bbc05b0449055623b94f08263048c05ac5bf274d020e05a81a905be004c14b81a300b6467404141158c6e09ca079c297035102d60d48013052e004c0d4829d05163f3c05a81a300b628bc3588c130a8640dca6085f5013e337c0ec93e881071ac404140cf8f4a139c31b919d05ba0a7414b828b121618b413882c72b4e04548a9953919ee00846238109020e133423f86850696058407985370e5217448ac80bd019e169c17d82830df206940f492f907fe146c85790b8816b004c0bb82a102ee068c0098131268202d2098c01302ee068c46781551e4a04c4113c5e50a425372098c01302ee068c46781ad02aa3c94b7a94e3064a016c0d48131045a22fcad341559e4a13f4804815482ef004c03b82270a92068c009817707fa11fc81886b312b1089e11385692125089e2a482650352004c113835d0b8e04c4521844705161acc9a242278a92004c0d181a9044e01dc0bb42278ace264c4a78bb904da06b4135874508fe4044818417780261ac4395874910d63f542a4805b0c1e08b4146822702ed09960d4829d0025089e1138264845b08b42118922851b027c1709421220e29920d1c013051a068c0d482971a6d0a360d1801305ca152431b81a900b64674a6982dd028e04d416f847f267e089c2d685a10b4a592c2d5826b07420a345ba82231fe613ba172c0130dd6016c35882e504490c6e16780c485cb1ac40d18d410e62106c3a4842110e61da400b8ae7263a2bd20d1c01308f6068c35982d99606002c15a84d11aa9089e4dc88468347004c0d4827b00b64f3c25b8017166a068c87d91070a8621b404f80ad0fba253c1b0811b27a106a611380130f1606a49e786b100b61d3400b88730ed24a0c151c1a3214257e20d4c1a9044f03ec009420f8092029499541a98026016c941872b0d621d1c439876901060c746b682f503520d8421188db01da2ac20d4d0f30dba1c142a18a78816f28bca1092af2bf1020ea10820f182500562a1863721f640dc7ed8873166a17d42fc85fb0ed2027c382802d0db2313c172930d174e089a009c013002a000421088f70d6203b45914013802a004c04181a900020c74211906910ea20dc43688070fba060c0f8827b14ce2ab454293d10a76379c632811b298217fc2fd809f153a49fc548873d024e02da0d4c013010607c413d8001002a016c834886d0fba535c883809f0846299c9e8811b129e0a8a041c0130002016ca6b8083220e027a041c01300020054b2b86b10846150c0568ab7066619cc2148a768027005400083810026024c02191cd052a106c0418381063a00045e4898b04ba33f435881db190d020e049805b010614d49be4083a0d221d441b872b29821f8c312809f0bea17ec11a92851c12003c5fa40138d62152400a90fb07020794000831d1126020c11f80131856256c18e80ec802702b487d8875106e21cc3b4872b063a24d4970955d0db21b8437181a9220e379c6328293013e106c2fa8235133e004c4a541a9990e3214ab381a88527379c632831b0422061211fc8af13fe0fec50f408383ca060c12983fd08b239ec789842701be188c7ec82110dc608fc3eb8378802b016c16c80010d622cfc39893b110e61da448f886b1faa0c740f08361070221d441b886d100e064c2a1831f01060ff484286250bea17ec2fc823516f2027c2b689a31caa17ac00a8b61097a0a4a18fc1930702000418f85f50bf617e45bc809f23ae092458e84db20a90c7e0c9800129a22cfa16cc00100b62cfc39893b110ea20dc43987690d62064c2a180ad1fb61c141b08b930db20b64882809e85b32b342128a53213e2d846f38c650bea08d400994ec81e30ccc078429380f213d20b7d0f9246a504206cc2d90d1503562138970816f1fec27c409f80b603540b780b701b205bc06a805b0526027c193429381b241a443a883710e61fe44368807107a1ac402d831f07020a4c0c9832904f647341dc432982de016c06c800120d221d441b88730ff221b4403883d0d62035418f82450772029e1c0805b058208e40498253014e560a149c0d9000241a4436883d0d6205bc06a805b063e0a4c13d8287052a106c96a868917fa046c1948bd924a60b0412982388653206c8a98be685270e0406c906910ea20dc43987f910da201c41e86b102de0c7c8e6841b04ba12d45ec416f81aa016c06c831f06520a4c1c083470d6243ec436883d0692000492a843501ce560c0b7904b060209ec14a80ab02a6091496a8c4925f6160c613434981b20d1c35890fb10d63f54439876905260c7406a897f03c231f21a3c32905260e0406a80d9063e085c1848c7b18e64bf4611834721f621cc3b48ca2868f085c3528c7a8527035402d80d90526085c58d432981aa036419480d929d6000406a834718fa1ac45e1897f063a076e87d886b1faa21cc3b4872b133a29f406293bb086210bc0ed4347863e1bbc06c94eb0002035402d8b1a8653016ca7580011635) (q (ReplayFast.packedGroup 6 0x2fbc34790c6808f41a44368811013e53f40c5803b107a1ac4006819d04f6011c14392d50836454c5f7419d801a00ec1d1818b013e0004358819d21160e0419f912d127e109c9a780f8833b00340c593eb005655020c5c18b001a0a5400085870d6241a4436803b04f61a2408d883d042e1944313819d01260bcc97d419d8d6241a4436803b2bee11f4344811b22a6431a0c5c00d000219241c091cd031602ac053418b801a0e0419f8303239a00048878217078615ec00380010076065cb0c40fd8702039c13e40b583aa0f02053c03b07461ac400680b5083659dc8808217014d02d601d80b501b7108c06b40b580760004834886d0d621a2413d841b001a02d421180e714dd02d601d800120d221b4358868904f60e8c43a883710220034969809f0afe155459c80e72cee4082053c0fd03e500ee02d800120d221b441e800d0c920e0401d8093239a09ec12282172612029a01dc05b001a1ac401d967706c100ee000805b001a1ac4834803b07020fc443a883710d63f5410b8197007e109c22c8235016a0af431e8d7f187e2ecc110809f072a18842fc95cf0e023c5a05acb53083e295201fd06910d63f543588f9920e64d3c36c818a801b0034000864901b600fc05a81b929d62bd201fc6b120d221cc3b480db007e0674062403f801a0004834886d107a1ac43248663249200fc05a419d833a106c0d141b9883606720dac5eb013d068e00680010a860974a758b2481b7067410b81a301b6106c2a1825c8347065c00040dba0d221cc3b486b10e0a1b64006870b069e085c0ce84bb00020fc4006906910e61fe435883b70e820af431e80210d360abc24287bf0faa0de406d84b8833b00041f8805b001a41a443987690d620edc0cb8acf0e820af4a758021158206741b0863d03461c1438586d90dc61a6c15784850f7e1f541bc80db060d068e02d854301b90676000906910e61da4436884d0d620edc062887105c629f20cdccdf013d062e456809e82734a4c04f412197a6530c5d84063836a068c02d8b9703360674644806300e2027c0c5800f024231645da8c3480c7016c5cb819b00c6062c1258bcf013e415c1298c590ab2005c8b68c91013e222c9dd91c311060704a8c4063813e062c031905718b21564129824b179e1cdc644916d02b604e41848e83021a3bbc3a981fd110612f49c2418b833a062c6488c6f050a32220c5c05b172e31bc00d8bcf0716062c04f83090e6a32240dc86d90da612f490486270df506e62ae8f1d0046220c0e0882314fe275a0d1c05b0317018c0ce818b00b632d40498c8903aa175c8e181a304a628a20d3c1d50f5a1af40d280ef16760aa4152418b9912062c0d38c0a836b062c60541af90ba05920c5c41b0315069e61a853f03aa0694648868304b631bc94987eb0bea182c25e940b11e209a40de869d24e906960ea8309082a23f452d8902834704840d0c093013e0cb40ea80ef1676470c2bd844f09964a9a090cc590242006455c419d965a016ca98418b80b62e5a0c4c1d50eea1052056c579015a01941cb818919121ac483486dd11a221b4435928118c221347ea842724ba34aa0c4c6dd031230d4637853f02d1062636e86b129c232a460e40ad872e02b401886dd0312027c62c906929c249544368c4105ea213498f862727c9062601885f90f723162056c065072e02b404f95f3132617441f982b106161b743788842815b02b46448c6705fa0962056c543050a31bc35880ac82ef19d433f872682c31ab40b34159909a20f43158dbd2631049e6f3905d212a14741a78292823f048c4ca40fd823e29bc0918a4681c322d42ee40df861e071a031c19b172d00fe318906910e61da41db90f30db646fc8e9825f007e038c03140b5965e065c595406385f21f22025c0a90352012c03181af2601018e02581a90152018c0d0930080c706a404180a900961d3443987f900c614d4162802105ae060c05a8f6b1c323a041f68f192a1a172410680e10696376c2c985a501fa06242878f6e816b02d4025406380c612e498081a103560d9408d82d7030606e42e4859301be0b7c7b240df858a00848a682df1ede38647408f190a32084407e80df0696062205ac2df0351012e025858b1a2e4a9429080a9030615242a884e701d636942108854809702a40c18083035209ec009804b21f621b4439886b10ea1f743b487e1106e049c34280310842108c0b0838b016a05640ce81c3084e11641b98caa82c32b6452f81df279e2eaa093c4850106012c87d8875106e21cc422886d0fba02a40d4827b002600c42e485ad0b4202d438a8389071634b42438bb6816b0ea408d82290369012e0d4827b00261d3443680b5009603b632c903102ba18e431a91b48097004c0d4865701061d3443a88370b92108c054805b024e03b49ef811b030608d482681b51fd216b4838847f064a286c10884210ff61ca4025896f090503b608d80130352195c041841b0b9202a40c1825d02ee06d407685ad20e2090c23f87b10a921e8c3be84e722c61dac0b08729081e102c025896f26d505de054825301ad03b60da85ad05f502a63588083035209ec0098177052e02a4af5874d10da1f740d18875106e21cc3fc80310a8618940c584b900b2108407641a3a7a24c6a054c72b0152068c21089c283471d3443587e1071610841e280ed1395) (ReplayFast.packedGroup 6 0x4c05982970f16255407991db232619840f5871b0b9201aa009c015063a00b4000842300262354395874b10e621ac3b48fd500561ac40f08ab68057000402d8046802700b420d842303060054000802b07020ff41298459084e004c358843f04ba252c395803f04122f72015c02d08360054000838107fa094c22c8427002641a421a886b18123f54b144015802a00b41db80a90d620ff402540158d62005402f906910d63f54436884d00b600ac1cb801729d602da015d069005a106c02d802b084221ac7ea88730ed223940f0406b87ea162c03582d3077d017e02f809b002b017c0d4829d051600b402d808108422cd456f8015002d0206627802c80bf004c02f802d00020104578405f805a000451f402d80b60004016805f234600b402d800100be0204023c0470025020602f831d0d6243ec4358fd510e61da402d83610002045a03fd12d284d017e02f80f30136016c83488730ed21ac418d836080c303cc14b805b01ce432a02fc05b005a018402f83610c6e0a64619872b032641a44368807102206a42a1828b1fb6034c0aa8c2c80bf00b435b86b121f621ac7ea88730ed221b4426806100b628bc1ff872b0dba29f49cc899d018a038c10e850f00fe511494186b3053a0204190832f0d8218cc0cf81f524da025402f8d9681031ac402d8abf11c2076a03fc6b121f621cc3b480c514fa038c4228d5f04c243ca030c05b145e026ca75925506c224dc74d402d80c2016c0c99107013e01fc2fa802d0d620862016c6370532464c016407f80b653140c9406180b6079400082a7123e064c8348875106e157c5bc807f16a2029c0308b610a7e31946f394ed298208d42fa8381013e0344143824880c3018404f86930101029e834886b1faa21cc3b4805b0d620d8420e81e0810341a443a883710d63f5402d861d299614d4040836080c341a443a883710da208c408806080ff000402d819303ca157c5bc906910ea20dc436882301162d8403f95f30025022e8348875106e14fc6f394c10bea04e203fc2b9013d018696985f90ab2046c0704047803653a201ec0cb01bd00ee31e80bd018e0c3c2214033870a4d6448181d7082900be393912902ca514c0b28309287900ae1b094210842005c57a40278dba2082006c5cd088d000601d802b0d6241a4436883d000207c413d8c9c8003003401d8033005e074c00085670e3a1924105802700fd00be019803b001a192402d802f03e2003c0008edb00c100be015827b0d621192015c0330076003432486ab000241a4436883d0fba011c9c7808b005600bc03f827b1a1209143a081f9007901fe1c080ab0426560a017c02b008e0004019800d0ad2159c2b5905501ce06da015c0010066011c006864900fe1c742b380278056009c00e80ab07e20a1c017825320b6039c6e2407f801a011c000807f0065022e0198047001a00ec0e9800100ff192476d80aa808f41a4436883d0d5600ec0f8827b25aa011c20d842314da085c544404780b600ec0f8827b20d221b441e8a49048a085c6d8403d90321c9a019c001006641a4988886c806700cc01d803d17aa106c0b5403d832e305c395906910de00341cb82b3183217f406a95668067011c019803d20d221cc3b4886d0d62065c0ac94eb18b500f61cb800d20d221b4411883d0d623bf406c81a5038206bc13d809f097a38dc32840338116016c02381e520d221ac7ea88730ed221b440386b1001a0c74019853f20ba425436c834f014e243c5a4872b0aee561c1b091e1097a47d42788541007a01fc3bd8187085a17fc47640a7a0d221cc3b486b1001a011c019905d212a0d3c36c853f011607944368807063a106c2bb8bef23c212f48fa93fd09e1022e02d819717d9011e02d90cb0d6200ec834886d107a07c413d92d500b6085c9c382448077022c023818b00760e8c000800d0c92509492a83010172029c04980b525f502e621a83970ab60fcca7580b881170034023800101fa011c01d906910da1ac4006808b239a4bf413d830105d61a22045c00d008e062c01d906910da1ac4045827b0d12046c750894f0b1e4fac2b58091027d022e0068047000201941cb803b07461ac43248345067e024404583051f9e454c2c48e89027a3e2c0b1413d88ba49bc0d689550d6a057207ec0fd066e495207ec5052576141a023c18b007641a443686b1001a011c07e813d08362fdc00792df17de11f4afb413d81fa062c83e803a81fb00ec211800120d221b4426862b001a1ac441e92d504f617cca18804701fa29bc0328a7081fb106c01d4047a0d221b440892ad008e062c01d883d0d6203f408d92e70836253c5f740fd81fa41a4436818b007621cc3b486b1001a1a2420d82ff25be29ea07ec4230075011e01d841b00760004834886d0d6204f408d868904f6062c006804707e203f209ec03b0346067400686b120d221b40c5813d0746163c810862b00760004006806507463fbc2aa803b20d221ac39783a50e31068e00686b120d221b401d818b033a04f41d1883d25aa408209ec093027a3a849f5413d82360b2a023c03b20d221b4358800d008e046c0228689083609ec0ce81a3027a0a220d1c001001a41a4436803b008e046c20d819d0d621a2413d83a31cb2011414483f503562d0c2c482d3124d0676834886d1022027ca7e818b0076213441e86b1001a)))) (q (q (ReplayFast.packedGroup 6 0x3c030841f0295069631e84d30ace0ccc2a3800f0e7e28ca036c1930a86018cae4813f0c7a069404f84d300da159c83c95890a8e069e39f8ada834b018c2a195c9027e18f435681270262006c0548737207a1b64086899123c20c4425e94a120a2034c2aa9219174d068e20e80aa833f18b409f419d80b605720ccc06101ba107c00c814b800602aa0a3c14701ba00649e780c50a7e2ed4053800f01a605a45ca94a081bb530c06280dd279e051e0308147083e02aa06ec0dd014e17e49ad8062828f000c00c8147039202a20a3c5f92776220c078c84d02d503762fc8543050a034c03280a90e6e095c2b0869d27ce160403140038612000c086801b01521cdc06e809f01e618f40b284bd01e2220c3a985f9032503ce1c0893904f60c246b68063027e2c440a5400386120c74079891500c623f4741819300e609ec001813e81e3208c06e809f27da034c078800f014e4dec0c940f19046201c06e809f061201840c99229038207b477e841501de47d43918439018a44a4935857a81bb0ccc078404180f2049ca3780c500d60cbc198813101ba0574020819d015204fc39b863d0a7e06642a486d9059a018cab585532af20c440cf82070406051c499932329222b6a0cfc2550552113c22a91ee833b0574098801b01521cec035832f024e037436f853f03331c2481d81399e3a1d4c06985f50bf204e20cbc6ad0a7a4b8442c880708f226bc13d83812cc60d12019c309127244a47418033146a0e4a0c8c4b703171ab403140f183221a2c0d28939061203c4894803281e3062c03c80f100c618f4147813e832306940c8827b01e2018c0c592090db226ba0c8c3090e46190c20b81d920a906369f2925f1339062e0c6818a831f17ec78e9667027a1b64ab38018831b108c05a418b80b603120bcc1d902f1062625e84c1013e33344a741878c560bd4968417983ae41549ac817c824302cc09f400180020482031c00100c5057e000815e821b0004086417380020bda08cc001023105ae00082ac82bb000413b4159800205ca0abc001241503fe00080fe80eb000403a4071800201c20aac001033101f6000807c80a7000402941518002290209fc001037904f6000818e82630004327412d80020dd2093c001113d048e000867a822f00047e4410f8002419a07ec0011ad103e6000949281e7000449640e18002310a06fc001178103660008bf881ab000463540d380022dfa068c0011835032e0008bb0818b00045b340b98002308205bc001186102d60008a8a815b000452240ab80022d5a054c0011689029e0008b72812b0004586408b80022ca2041c001179902060008be280ff00045f8407780022b92037c001162d01ae0008ad280c3000452c405f80022a82027c00114d5012e0008a96803300040258001009e027c02f806b191a4d2400c8c3b0a764f1462f800f0a9231c43078fb72666098c2e840198002017c0358093009e027c646838125224bf414a801924ce0b5462f404f825a00049cd800100c2017c0ea95f3191a03bc59d8bd300fe01bc288808d21a20d841969237009e15ec0a38071021e317c40b8c7080df018402f806f02f21af4182914080df000402f806103aa03bc70486f70bea2cec646807700c614a4154890305de470c0c496410e3e30eca0584590a7e57240de806f05a2589203fc1d5167603bc3fa90331c12450435e85290552240c1018339082901de030805f02ae01ae0008abd00b619b2030c0010095017e02d80012875012e607805b28cd011e00086dd17a500fe0008fc905d100b624784c927a500ae4c1848f177613f200acb1d013d004e2b3809e8003004c00a8001005a1bac015402d80020054009808307e2072400d843524aa50941cb82b71f26327ca2b83df066a4eac0c8894e8003004c041802d07020054009800120d201941f8801b086a21d422c80ad106e08d4643922d18d900b6000805b23460054009802b8082020a00ac00100560054120402b805641a44398769002a026c316805b054500ae0418012802b004c041802b002a004c032838100b6000407c803f083600b45bc403f8056005400980650702016c0008bf5005b4b3c213958329d100ae00a80ab002500561f8801300ee0a5c6b6809b00fd004e01f80150dd6018400a803f008e00b4091805b00261bac0a8802a808f005401f906910d63f5443987690d621bac009831d005a108c44c81e1002a00fc3758013005a108c48a89bc807f004c00a831d005a016c0008381007e011c04991cd1ae609ec11c82350d621d34436887310d621d43b48fd50f42012c098818d03c2315a025c015007e016c02380130472000450f822b144d011e01f81e50002004c3589069047e011c834886b1faa21b4025884d007e000400a831d00d610fc1cb94eb00be315c9578c5480d741a443a883710e61da4358800104ba2f744a58126808f011c000801320d221d441b886d007e01ac02f8a1f13fe022c10d406b808e00048348875106e00fc0188c150116379c2fd8c4080bf204400a8013005a016c091946d25a615540d3809e808f00040099069009621d441b802d00b603e40238ba517d627c45ee88171bce36bc5fa404b883600b2023c013005a016c000841b04dd00fe000801300b60544502802b80260aec0544013802a004c375829701e61e2c1fa83e3002a) (q (ReplayFast.packedGroup 6 0x460008017008e00bc42d8201040600e40288067037e02ec0a784391b2608bc04c80110eba0e7c6aa80ab019a054c0d8803508b101460008017008e00bc42d820300a20224036844903a600e2036c001002e011c01782030402216c02880e901d6022405d82910072104c22c8723073e1bcc6aa806d01f201cc2e881171f6d01ce20982010176080c07484590de606c43e1405180024ae404c40398002005c0238039035606ec0dc85312181011eabc8417082a1c8cb0340398002005c0048291005e080c100885b265e28248c88417002a050c083815b151a01ec0dc807101ca1b3462385a708920d7a017c24d0f9500260a381a50371000600081a102f2018c00480190c5600040a580ef284a2cec0f88025005e109c01c81bb037217d42aa8725028e050c781841702e20bd414f927100c20e2c0234039805e00040a580ef167607c40bc89030a52066c096402f80120064000814b08261c940dc809f00e612f42fa92dd027d0026000814b0612275c20a81ab001100060178133005e05e4031803900321b7400080b70982522c1b880d5109e003c41c8813053600c469f951104f6046c1d3923900c1000600c86dd02f2018c31585f92986014405c800f01a2156400082f5294a542c05780ca800317e420a8417084e0e241cb8f030e6e0002028d4c30aba1cd40c78883109a219425f93e4807300bc1848efd082a1c8c0e5402f82f2018c0e081cd03a200bc1c08087016e03dc00c83091d06217467e88fd021a00e482a91290daa072c028802308ce06fc0e3845901aa040c1fe80bc81ef18ac1de86dd098203e4a7b81f4810f00bc1c0817900c603dc0f692fd003200c417a86ad08fa093a017c17900c60704017808700320c5400c85f90002530c36e93bb0046220c05c8823001e4a6406840878bf207340e08309027a4ad4aa984bd0db248a441488890ea61ccc043813e827b21740e5402f82f2018c017813d104e212492a801b030d04f601781c1245207e425e81af003100be2fc81c1005e003c09e80b9031e407482c413da4aa585c0e281630b2100be0e0817900c600bc07b8315003100be1cb85f901a24a6441388291092222409e874103fa006431e802e83fb1b74438925f0eb107e6260922927da3f1406a81f5801e00c2039c0ef167607c403981b9013e502c9cf92cd055214a431f82031206185c20a871f2c4a0cdc34d82d108b107c6088816b013d021e31e81052252021c9ac834082f307d40a581f102f214a40dc8725028e050c2098a6102e21134046834482f3052c0778b3b0af60bbc481832d0e46105419c865e82d705ac0bc857a83eb048448a866301fa006431893cf052e07246b6938d05ea01e433081170d821a7442981f3101a4d9a0f9c0b704ae032a0e9c549022e074c7ad41f1829606ec00a809f0e4211b4530865e8377052c0dd41eda58a003c049946f0ba20a1c2c841e9819202fc4694187830e0062056c421084602b20f1c4210189078697a8f4e83bf029c0edc42101290766444875502461b64ab3807483af04440da41d580b604c20e9cf630bb239220e7c4210115070e02d8126837f175430a41bd8baa078a04fc5ed013d06ee2f7809e837317c404f41b78996027a0d6c4d3013d06ae26c809e8353075c04f41a589b6027a0cfc4d5013d065e267809e82f3182c04f416b8c1a027a0b3c1d9013d052e0ea809e828f15cc04f41438aea027a088c56d013d03c61b5814281bb190c2e040bda4aa044201ec0bd0079033639f8610815715a4238406d8ede088a030c06d00c6018404f80ab018a064c06e85f90a7e00643568215106a1872055c061013e01b4031819301ba17e400c800301e10186036806301560314066819300060184078d35b014d033605580c500da018c00c80cd02c2048a066c019015603140368063062a03c405580c5032603340a381d90296034c2b685eb0bea059c39b80a9043e0244282416780da1584031414b832601b403187350bf615820a3cdbf29ca13f2066c193019a01b403184bd06e221244438f1d01a6051c4d194250bea4eec05441478996133c0bc40f181560314066806d00c604fc35680f10032059c1fc8123110e4e240c985f50bf6505c069932d0ada268c2f581d7097a133c9ac8cf904f605f2078c4d30666477c09140cd8db21b7c220909f027d02ae036806309ce052c07880ab0246064c0a386d9088257846b1830323c2136c26c816b019a15ec069824d039e216c10091412322231405481350676029a0b5c4d916762664123414b818a01b4031813f0dbe065a078c0c501e2051e036819700c503c636c9567088101b6059814700da245409f80190c621b7c06280f101a6232c04f814b102a221c9c485f502d641fc053416b852e4844acd84bd0a7a4e520a5c845050103c600c80f1052e04fc062856d029612f435e819303920e049c68d6d02d63f34675884d05da216434e857682974bfc429880d271a38cc0c9414780da03140788123016604fc0c9853f11e217d458e938d011a504a078c09f028e064a036c06d088200649e781230326150c0a3809f01e220c442c861d0e0a17d434e9417059101b69e781bf0245000e0c9800300c317d42fc85fb013e288406940038326000c119819e8007064c2a180632b9204fc03681a5013e0184069862f2666000c20180aa80c3) (ReplayFast.packedGroup 6 0x3ce4017815080733d94213908d2b561c3c01c84450da211341d840398d1a006201bc05b024600267b2802b0aca163c008800900b6028c01a814d0092141a01ac0110d6a15940858109193205dca13902e805f09fc0d1402b80b60086008800b00c2003c00880630042108c23c80b480430044031800b0246214411b8018803b003c0054011a7063c94038802f009a00448d9801d005616040b69521233a196409f9539020e1c6cab98035006e0b6c22982c308920a5c01c84550a0e172c0f3896b094212941f28020806f3d5c7a680ed09421b1c7b2403580561604185402b9e4a00bc00e902d002246cc2b2865705be00ac09b82dd019e592c6968017827e1bc407e82c7002d00ae792802f003a0134089401d80223c94017804d18d211ec0d9800305ba007409f82b505b20b1c01586f101fa005e0f08036802300d401e814900221a748ce815c8023045c2a485650b1200f409a8149005e003400b8f650cae0b7cad380030022587cb254017822e15242b28589007a04d40a48035005e003416e82db28fa46747cd8d47002e12941d08fa9160616ac393403d805e00d4792902d009a152408b805b0146053422e8109007a467464c8cb9022a0b74008403da05e048a01ac297005f00bc01a92830cbe07ac07d813f0e3654e400c95730bea00e427e84bd25b900e67fb80eb271a067201ac03900e2016c01a800d00770c8c09340398aca152408b803b01f6257c6968038807700ec4af818300b600d401e80a5271a049a01ec449082500ee02d8123006b000c0a48034807303f4a5f4035801e04c2017c02f000600bc0068f2528ee452c8978dad018e028c07d895f083100be4af800d020e15942c49071242e0124792912f0c76553c88d819b019203ec31c83132a3a2c0c854959b0a0a526400c800d022e04643db818903e5007600685650e7e48cc623826d075a0e82005c00b02610036792801d007201c4006805b0e86159401a83f10076163c0a6902d06a205d418682c5005e54d201dc00d003a00e403892830cc207ac1f8803500b615942c7814d02ea1ed49ba82d3005f113c01780fd1acd00e604d800c806b003404d83f1001a0074017898101fa3d3c01f8c6903660ad401592f6805f18b4378401d801a00bc04d801c805f01940a2401d803200349c1804d0092007428392830a0a14dc09f84bd01ea54542139474803b01940248045003a0c642a4811707e20044779940b1e8a0562010c0190dca3522008cf471a2a12947a8400d80b601940988065001700240934003801a016c00480010022001c210800b002e064c0e080030bf218dc2a1933301a60084207812b0da9008600b803d0c6e0744919856512524aa4206802f03d63a84a9081f704750026000801700b6002401080310005002602d800700c6002423c81e28013001c210800d00b6000400b800700c6064c06280090a7e17e4356901300820cacafa400d800e108400640318842001a017d1910622443436a852b23e5001e0038001005b150c04540078002022c00885f9000e025400581c127ae4a62014c5f908ee4f02003c001002e022c0038317001200a403186370016070499985f910fe01bc47884bd0aca04fc83c81a7230900a60008017000e002418b8029005a04fa004c01324320022016c001040a022a004c14b00120a44a798fde8053000400b801b00ee1cdc0038d3700e20c5c0458011001617e40e094ad00de326420786ad021a40f2003c001002e006c03b808b0322004400585430bf2074439b802900c6081481e813f0db218f401d800703fe00bc12840298c5a0b62010c00b001a00040e78001001a076c00885f90002005c00d81cd0382030c412882910262224210875b271201dc038813f18960ff4129811d084e544a006c05b0002005c008806b014e064c00685f90036002c05481c1039a074439b80c3105222249c48139027e1b6431e811d000e07fc12a8089070e06fc77780690ba63ae2008c14b0071003602d80a70ab2064c2fc80c50a7e000400b801b01521cdc4788de720a204fc41784bd0c7a3f5436786d90271002ea128001002e011c1488039002202fc00682030402216c9858007057e00c4209844900a2002c0ad8feb22c200b2005c0210e36002a010c07122961f64003813f019200d43938029139a54e4845802080a3000400b806701f200d409a815b0ced00d68b0800a80631c8c005400d800200340649425002e011c148803903ca0ffc227825308ae1154209852f0e4a1c7c39181e90d9e1bb429882bf0b8a03e470b8f171e7a39341b18101069a445a006c0c9017e50940008017099a135c28f85270a524c2c227825308261d7429787250e3e434490c85c500190046a128001002e011c148803903ca00bc101820110b6046c00884bd12de00d405d808901ca06fc8f980290c86119c22380310826105c22486cb00a203e40c0906526de01c4419946b03bd01461ff85931a5e41c409f80f10042045c13a8eb31c9100866b38021006e19a49b18e0e8063000400b8047005e080c42d801112de00d40728039011247cc233846d017606fc07484bd0402046ca12871f00a2112401881031a9a44ba018c42701f2283c832936f00e220cc07f803101c214fc2ce40518e3e080c4b78467088e11b410084590de606c49c8403585220264177839f011d))) (q (ReplayFast.packedGroup 6 0x213436082f51ada018c09192fd08360052010c05b00c2003400fc4230041005e1fe800d0de203f400f937900020024ac89457004e0b7c00b401f801a03f437883fd007d005600080090056055cae4400d8002007c004801500e217440bd890b21ca341c35a8195001a057a00ac01f0002002400a849b027e0ff41508d070d6a3d5c24580d5001b150c0008009005201ec0338ff7001900a6031813f0002002401480f92b9100a60d68010803f000400480150936007c1fe8549022e00a404d80c0805304fc35380010012005424d801f00b600a41c08d37024d00a60008009002a126c00f805b0052094c016803b0d6900b608b8549027e00040048fa90916014c21180d28053045c0008009002a126c00f83fd027e11642138d70803f04fc02d8001001201c42e8817b0a92045c7d280590912122c06980b901aa037c47886df0d4e21842fa80f90bfe3eec6b88235047a00442958ff5084210bc0c294a8802b00040048643002a037400f81fb0d9e355468380010012149429881170d6a004407c8fbc803f000400481e909390056000805b001200540bd87451a86000c2e8858c802b0004014800909a2069403380f9002a245408b85c2802b00042b48edb07fa002426881a500ce03e4ac9801f027e027400a402989a2152200ac00100123d546d3848b00f9004600981b48017031c836400180b6000400781308003004400583a30002048a005c015000e0004211804f0e6e0084184802901ae0e8c1c080f30682559c31e86ed00f200b40b28427120612f40ec926b101a47d40054029802a108c1c0801500420004184810d000e013c39b8341127200b413d842715fd00560568001805e000420d825d00fe00c49e780b3271a0204015813f011a00a447885f5002a504a018c02f0002106c03f825d0702018c0188081005600cc03883fd04a61164213816f01b2120401a85f5007217e425e81d6807312046f0884a806b18742be936c8067018c0178001083601fc0188081090200ac12e811f1cc62054408880b106213c46f384bd0bea075c0ab403180c600bc00083a3006208e40b0801880630e048e68295012607741fe82530086494c22c91c306ee04243c69055037a02840a38991079206d2017c3a3006204c2015c25d0a7e0202013d00909fa089c2a44007a9d6495400d80fd063a001c02d806100320bd40e480e700c609ec41684230555008e004817a80430064000831d00ea035c01394250382008c02f80090496012c038805b00c200ac031802104f60074b26875a80570e5ca75802e8047495417a8f1d0046220c43e8062804f000403a80350002035c03a8019004e0bd46b68019000201d401382f50012012c02780630c5600ac2fc855905e24eec76981988057006400e827b00c6062c2a18a3c804f00040278737004e212444387530bf2007413d829700c61ab4416402790e2229c09080628043000403a8019072e509492a81c105ea008c02f80210fbe1f6c4248027114e00ac09f4023a4aa0bd4a1281c1072e008c78e801d02ce220c530884d028e49bc453813e8043495417a83a30012092c025810f07521c5438b928b27c9007600e81a901760324177872508721054184801905ea04bc0308723284a031c00081b9013e05ac25e85f5004a197c03191ed1092108c44380750ea5007600e837d28650076010801d07021c8c01e80330e4a0cfc20781b9259a027a00ec381003e0084392805b0002010400e857b012e067c01c833c803b24e400c806112be018c19f872500020bd420781b9013e12f403d91ed0012108c42980d7016a00740a0404180421c9401e819703de06e201ec39f0e4a28240be809126b20d0c0db8039881e06e2010c05b00c21f3c00c80010dba008401c8063084600d40008009009653ac0278737056620e48984039805600de211803581ae017c2a181688057044469640218032000409f86310e6600ac353813f003200848df402f827e18c4399802b0dba0ffc15986ad107220fc0948d5f25aa46fc383848700ae0d2caf680e30a1a1f540c287bf086233b2016c30908220e741cf9553256a14ac20a802d005e06a401a8091014100d604b801f23e500be1848411073e554c95a852b082a0414ad78ff5035a507a016c30908220e7c20a92b501760214ad781a5141100ae42c8857109a3f540c6401d8096120405a401180b60182007c003038500360d684fc8017034409280b48013004403186ad23660074005805b00c23c94007800904f60044031800d0aca05fc9c19479023640b40a68689020e0424441802b0d6a1cfc69d81232ae6108c99585f5297a013a015c05b00e2048c995844f00aa04ea00ec00b00b63c94007800902fe4e0c2249055205a042420981228017016c0054009803a003c02d8061001200862a180da803b002402d802d08420b3a004c05b1e4a008400e817f001200342b2858927061b1c05196f5203644bc005812300e20e041a2817d041e112401a813a8017004400540099e4a016c0178123002200ac02d8009005e00dc3d28071001601841c09291067e112422a83a72116024410783051b9601749b240378f4a01c475b82e719de048c35a800b252208c422484550122083c730805d26d100be02d801d80220072004c05b0022018c00685651eca3a8c0048037001e055435a873f0072) (q (ReplayFast.packedGroup 3 0x7c0304005801a000400487410016001c002400b802a045c1f88015001a1d040008009002e004c2a4801b0022002c0588df70a620064b798f288037000400680170012006c15e959f003a288c0cd401d8026594c2c7401b8046000200bc3f1002a1524000800901f2019c7b14015801a18b400081d500b60b040914005803609e421a9425072e00141f99502801b003402d815d00b6003407e8017003204fc0008009002a17d407c819b002605ec0108003003a059c14a93e8804318c4000800901f217d400884bd0d7e2124443947502ae10a4041966701bd0056010805b00c20e0400680fd027e006431894611106) (ReplayFast.packedGroup 2 0x30002002400380f9000a009402d841b032602a416796348007000400480070006003412e80d90a8605a4a5086d9292e05ca003c0010026000c02d80092936048a001c05b001e018400180010012003400395670db200da003c05b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40353 : (runProg 6 (evenMask 217) (s40353,get4 s40353 0) p40353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h56 h63 h64 h69 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u120 := (R u56 Z2878 56)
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
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s40353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4855,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u30 Z1449 30),(R Z5566 u112 112),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u63 Z2413 63),Z7222,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z884,Z5003,Z884,Z884⟩,⟨Z1729,(R Z5830 u124 124),Z1729,Z1729⟩,⟨Z2649,(R Z7451 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),Z4239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1051,(R Z5266 u124 124),Z1051,Z1051⟩,⟨(R (R Z1973 u98 98) u118 118),Z6822,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u56 Z2888 56),Z7668,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z545,Z4630,Z545,Z545⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5390 u112 112),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6931,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3376,Z7780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z4884 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5723 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7270 u98 98),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z3989,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z908,(R Z5027 u124 124),Z908,Z908⟩,⟨(R u36 Z1819 36),Z6726,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2668,(R Z7518 u44 44),Z2668,Z2668⟩⟩,⟨⟨Z453,Z4291,Z453,Z453⟩,⟨(R u30 Z1078 30),(R Z5290 u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2010 71),Z6849,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R (R Z7708 u44 44) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z581,Z4679,Z581,Z581⟩,⟨Z1282,Z5421,Z1282,Z1282⟩,⟨Z2217,(R Z6995 u28 28),Z2217,Z2217⟩,⟨Z3437,(R Z7815 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z4932,Z780,Z780⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R Z7349 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4059,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z997 84),Z5194,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,Z6763,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7589 u28 28) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z481,(R Z4363 u124 124),Z481,Z481⟩,⟨(R (R Z1126 u94 94) u118 118),Z5322,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2045,Z6869,Z2045,Z2045⟩,⟨(R u121 Z3059 121),(R Z7740 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨(R Z1363 u28 28),(R Z5479 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2239,(R Z7032 u44 44),Z2239,Z2239⟩,⟨Z3503,Z7848,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),Z4957,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7406,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4189,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1013 84),Z5216,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1921 u69 69),Z6791,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7625,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z514,Z4537,Z514,Z514⟩,⟨(R u71 Z1163 71),Z5367,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z6891 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R (R Z7759 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u69 69),Z4794,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1389,Z5538,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7145 u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z705,Z4864,Z705,Z705⟩,⟨Z1484,Z5573,Z1484,Z1484⟩,⟨Z2423,Z7241,Z2423,Z2423⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨(R u84 Z892 84),Z5008,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1771 36),(R (R Z5841 u112 112) u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2656,(R Z7463 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z4259,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1058,Z5271,Z1058,Z1058⟩,⟨Z1977,Z6834,Z1977,Z1977⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7682 u44 44),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z551,(R Z4643 u124 124),Z551,Z551⟩,⟨Z1235,(R Z5395 u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6955 u44 44),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3386,(R Z7792 u44 44),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),(R Z4892 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1566 63),(R Z5730 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2509 57),Z7276,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4011,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨(R u36 Z1825 36),Z6741,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2674 36),(R Z7529 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z461,Z4298,Z461,Z461⟩,⟨(R u30 Z1084 30),(R (R Z5296 u112 112) u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2018 71),Z6854,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7723 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z4715 u124 124),Z585,Z585⟩,⟨(R (R Z1312 u28 28) u58 58),Z5427,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2222,(R Z6999 u28 28),Z2222,Z2222⟩,⟨Z3447,Z7825,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z784 u32 32),Z4941,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5764,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2560,(R Z7357 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z4081,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1001 84),Z5200,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,(R Z6769 u28 28),Z1898,Z1898⟩,⟨Z2758,(R (R Z7593 u28 28) u44 44),Z2758,Z2758⟩⟩,⟨⟨Z485,Z4391,Z485,Z485⟩,⟨(R u7 Z1132 7),Z5330,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6877,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7744 u28 28) u44 44) u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4776,Z625,Z625⟩,⟨Z1368,(R Z5488 u112 112),Z1368,Z1368⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7075,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3854,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z843 65),Z4962,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5797 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7424 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1017 84),Z5225,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z6797,Z1925,Z1925⟩,⟨(R u63 Z2839 63),Z7632,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z522,(R Z4561 u112 112),Z522,Z522⟩,⟨(R u71 Z1171 71),Z5374,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6895,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R (R Z7763 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨Z654,Z4816,Z654,Z654⟩,⟨Z1393,(R Z5544 u112 112),Z1393,Z1393⟩,⟨Z2339,(R Z7163 u44 44),Z2339,Z2339⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z714 7),Z4870,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5709,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u112 112),(R Z7251 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z292,Z3931,Z292,Z292⟩,⟨Z899,Z5015,Z899,Z899⟩,⟨Z1803,(R Z5858 u124 124),Z1803,Z1803⟩,⟨Z2660,(R Z7470 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z4275,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1067,(R Z5278 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z6841 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z7691 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z573,(R Z4654 u112 112),Z573,Z573⟩,⟨(R u121 Z1268 121),(R (R Z5401 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6972 u28 28),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3415,(R Z7801 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),Z4922,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1572 63),(R (R Z5736 u112 112) u124 124),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2518 57),(R Z7287 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4026,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R Z5038 u112 112),Z943,Z943⟩,⟨(R u36 Z1834 36),Z6750,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u56 (R u36 Z2683 36) 56),Z7547,(R u56 (R u36 Z2683 36) 56),(R u56 (R u36 Z2683 36) 56)⟩⟩,⟨⟨Z470,(R Z4307 u124 124),Z470,Z470⟩,⟨(R u30 Z1093 30),(R Z5305 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2023 71),(R Z6860 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7729 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z591,Z4737,Z591,Z591⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5462 u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2226,Z7017,Z2226,Z2226⟩,⟨Z3470,Z7832,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨Z795,(R Z4945 u112 112),Z795,Z795⟩,⟨(R u96 Z1649 96),(R Z5770 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7361 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4094 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1005 84),Z5204,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1903,Z6779,Z1903,Z1903⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7605 u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z489,Z4407,Z489,Z489⟩,⟨(R u7 Z1141 7),Z5334,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6883,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u63 Z3231 63),(R Z7749 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z631,(R Z4782 u124 124),Z631,Z631⟩,⟨Z1373,(R Z5501 u124 124),Z1373,Z1373⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7108 u28 28),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),Z4970,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u98 98),(R Z5812 u124 124),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2640,(R Z7440 u44 44),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z367 71),(R Z4225 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1021 84),Z5229,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6802 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7646 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z529,Z4573,Z529,Z529⟩,⟨Z1177,Z5378,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6899,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z7767 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z664 30),Z4820,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5549 u124 124),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7178 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),Z4877,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2453 u127 127),(R Z7255 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z3973,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z904 84),Z5021,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u100 100),Z6719,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2664,(R Z7483 u44 44),Z2664,Z2664⟩⟩,⟨⟨Z436,(R Z4285 u112 112),Z436,Z436⟩,⟨(R Z1074 u69 69),(R Z5285 u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),(R Z6845 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7695 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z577,(R (R Z4666 u112 112) u124 124),Z577,Z577⟩,⟨(R u121 Z1276 121),Z5408,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2208,(R Z6982 u28 28),Z2208,Z2208⟩,⟨Z3427,(R Z7809 u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z769,Z4928,Z769,Z769⟩,⟨(R u96 Z1582 96),(R Z5745 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2541 121),(R Z7316 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4042 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z948 84),(R Z5045 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6757,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2731,(R Z7561 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z477,(R Z4342 u112 112),Z477,Z477⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨(R u56 (R u36 Z2036 36) 56),(R Z6865 u44 44),(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R u57 Z3032 57),(R Z7736 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z595,Z4745,Z595,Z595⟩,⟨Z1355,Z5469,Z1355,Z1355⟩,⟨Z2235,(R Z7023 u44 44),Z2235,Z2235⟩,⟨Z3491,(R Z7844 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z806 u112 112),(R Z4950 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5777 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7383,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1009 84),Z5212,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1911,(R Z6785 u98 98),Z1911,Z1911⟩,⟨Z2825,Z7613,Z2825,Z2825⟩⟩,⟨⟨Z493,(R Z4527 u112 112),Z493,Z493⟩,⟨(R u7 Z1148 7),Z5363,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6887,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7753 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,Z4790,Z644,Z644⟩,⟨Z1384,Z5534,Z1384,Z1384⟩,⟨Z2310,(R (R Z7133 u28 28) u44 44),Z2310,Z2310⟩,Z3550⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z859,Z4974,Z859,Z859⟩,⟨(R u36 Z1724 36),(R (R Z5821 u112 112) u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2645,(R Z7447 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z386,Z4231,Z386,Z386⟩,⟨Z1038,Z5258,Z1038,Z1038⟩,⟨(R (R Z1950 u46 46) u54 54),Z6811,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7650 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z540,Z4603,Z540,Z540⟩,⟨(R (R Z1203 u20 20) u32 32),Z5384,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2136,(R Z6913 u44 44),Z2136,Z2136⟩,⟨Z3357,(R (R Z7772 u44 44) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z680,Z4849,Z680,Z680⟩,⟨(R u96 Z1432 96),(R Z5557 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u63 Z2404 63),(R Z7205 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4857 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u30 Z1450 30),(R Z5567 u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u63 Z2415 63),(R Z7223 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R Z885 u20 20),(R Z5005 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,(R Z5833 u124 124),Z1732,Z1732⟩,⟨Z2651,(R Z7452 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z401 1),(R Z4246 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1053,Z5268,Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6829 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u56 Z2897 56),Z7671,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z546,Z4631,Z546,Z546⟩,⟨(R u84 Z1220 84),Z5391,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6936 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z7787 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),(R Z4885 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5726,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7271 u98 98),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3991,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z909,(R Z5029 u112 112),Z909,Z909⟩,⟨(R u36 Z1821 36),(R Z6727 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2669 36),(R Z7526 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z456,Z4294,Z456,Z456⟩,⟨Z1079,(R Z5292 u112 112),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6851,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z582,Z4695,Z582,Z582⟩,⟨Z1288,(R Z5424 u112 112),Z1288,Z1288⟩,⟨Z2219,(R Z6996 u28 28),Z2219,Z2219⟩,⟨Z3443,(R Z7817 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z781 u32 32),Z4933,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1605 u127 127),(R Z5759 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2550 121),(R (R Z7354 u28 28) u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z998 84),Z5197,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z6764,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z482,Z4379,Z482,Z482⟩,⟨(R (R Z1127 u94 94) u118 118),Z5323,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u56 (R u36 Z2047 36) 56),(R Z6874 u44 44),(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R u121 Z3060 121),(R (R Z7741 u28 28) u98 98),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4769,Z620,Z620⟩,⟨(R Z1364 u28 28),Z5482,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2240,(R Z7043 u28 28),Z2240,Z2240⟩,⟨Z3505,(R Z7849 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R u1 Z825 1),Z4958,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z5791,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z7407 u44 44),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z4191,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1014 84),Z5218,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1922 u69 69),Z6793,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7626,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z515,Z4539,Z515,Z515⟩,⟨(R u71 Z1165 71),Z5368,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6892,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,(R Z7760 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u69 69),Z4795,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1390,(R Z5540 u124 124),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R Z7147 u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),(R Z4866 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z5575 u124 124),Z1485,Z1485⟩,⟨Z2438,(R Z7244 u44 44),Z2438,Z2438⟩⟩,⟨⟨Z289,Z3895,Z289,Z289⟩,⟨(R u84 Z894 84),(R Z5010 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1773 36),(R (R Z5845 u112 112) u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,(R Z7466 u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z4269,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1060,Z5273,Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z6835 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7688 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z557,(R Z4649 u112 112),Z557,Z557⟩,⟨(R u57 Z1239 57),(R Z5397 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6961 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3388,(R Z7798 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),(R Z4896 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1568 63),(R Z5732 u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2512 57),Z7277,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4014,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z938 u20 20),(R Z5034 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1828 36),Z6743,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u56 Z2677 56),(R Z7530 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z462,Z4299,Z462,Z462⟩,⟨(R u30 Z1087 30),Z5299,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2019 71),(R Z6856 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7725,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z587,Z4734,Z587,Z587⟩,⟨Z1317,Z5454,Z1317,Z1317⟩,⟨Z2223,(R Z7000 u28 28),Z2223,Z2223⟩,⟨Z3449,(R Z7827 u44 44),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z785,Z4942,Z785,Z785⟩,⟨(R u96 Z1640 96),(R Z5766 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2570,(R (R Z7358 u28 28) u44 44),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z4083,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1002 84),(R Z5201 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z6770,Z1899,Z1899⟩,⟨Z2761,(R Z7594 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z486,Z4397,Z486,Z486⟩,⟨(R u7 Z1135 7),Z5331,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6878 u44 44),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7745 u28 28) u98 98),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z626,(R Z4777 u112 112),Z626,Z626⟩,⟨Z1369,(R Z5490 u112 112),Z1369,Z1369⟩,⟨(R (R Z2290 u100 100) u112 112),Z7077,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3858,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z845 65),(R Z4964 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5800 u112 112) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z7427,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z364 71),Z4221,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1018 84),Z5226,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1928,(R Z6798 u98 98),Z1928,Z1928⟩,⟨(R u63 Z2840 63),(R Z7633 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z523,(R Z4562 u112 112),Z523,Z523⟩,⟨(R u71 Z1172 71),(R Z5375 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6896,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R (R Z7764 u28 28) u44 44),Z3337,Z3337⟩⟩,⟨⟨Z657,Z4817,Z657,Z657⟩,⟨(R u96 Z1421 96),Z5545,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7164,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z4872,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5710 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7252 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨Z293,Z3939,Z293,Z293⟩,⟨(R u84 Z901 84),Z5016,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,(R Z5864 u124 124),Z1805,Z1805⟩,⟨Z2661,Z7472,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z4279,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1070 u69 69),Z5279,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),(R Z6842 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7692 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,(R Z4655 u112 112),Z574,Z574⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6978 u44 44),Z2189,Z2189⟩,⟨Z3422,(R (R Z7804 u44 44) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z754,Z4923,Z754,Z754⟩,⟨(R Z1574 u32 32),Z5738,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2525 57),(R Z7288 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4030,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z944 84),(R (R Z5040 u112 112) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1837 36),(R Z6754 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u84 Z2696 84),(R Z7548 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z472,Z4325,Z472,Z472⟩,⟨(R Z1099 u54 54),(R Z5308 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2024,(R Z6861 u98 98),Z2024,Z2024⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7732,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z592,Z4740,Z592,Z592⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5466 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2232,(R Z7018 u44 44),Z2232,Z2232⟩,⟨Z3471,(R Z7833 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z796 96),Z4946,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5772 u112 112) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7370 u98 98),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4095 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1006 84),(R Z5206 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1905,Z6780,Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7607 u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z490,(R Z4415 u124 124),Z490,Z490⟩,⟨(R u7 Z1143 7),Z5335,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6884,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7750 u28 28) u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,Z4785,Z632,Z632⟩,⟨Z1375,(R Z5504 u124 124),Z1375,Z1375⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7118 u28 28),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1714 36),(R Z5817 u112 112),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2642,(R Z7444 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),(R Z4226 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1022 84),Z5230,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1947 u54 54),(R Z6808 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7647 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z531,Z4575,Z531,Z531⟩,⟨Z1182,(R Z5380 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z7768 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u30 Z666 30),Z4821,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1426 96),Z5551,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2347 u125 125),(R Z7192 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),Z4878,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5715 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,(R Z7256 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R Z297 u69 69),Z3981,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z905 84),(R Z5022 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u100 100),(R Z6721 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R Z7484 u44 44),Z2665,Z2665⟩⟩,⟨⟨Z440,(R Z4286 u112 112),Z440,Z440⟩,⟨(R Z1075 u69 69),Z5286,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),(R Z6846 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7696 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z578,(R (R Z4667 u112 112) u124 124),Z578,Z578⟩,⟨(R u121 Z1277 121),(R Z5410 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),(R Z6988 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3428,(R Z7810 u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4929,Z771,Z771⟩,⟨(R u96 Z1584 96),(R Z5748 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),(R Z7322 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4043 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z950 84),(R Z5049 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6759,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2735,(R Z7568 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z478,Z4347,Z478,Z478⟩,⟨Z1114,Z5319,Z1114,Z1114⟩,⟨(R u36 Z2041 36),Z6866,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3033 57),(R (R Z7737 u28 28) u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z596,Z4746,Z596,Z596⟩,⟨Z1358,(R Z5471 u124 124),Z1358,Z1358⟩,⟨Z2236,(R Z7027 u44 44),Z2236,Z2236⟩,⟨Z3498,(R Z7845 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z4952,Z811,Z811⟩,⟨Z1659,Z5779,Z1659,Z1659⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7388 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4105,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1010 84),Z5213,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,Z6786,Z1914,Z1914⟩,⟨(R u56 Z2826 56),(R Z7614 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z496,Z4529,Z496,Z496⟩,⟨(R u7 Z1149 7),Z5364,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z6888,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7754 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u69 69),Z4791,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1385,(R Z5535 u112 112),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7135 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z864,Z4975,Z864,Z864⟩,⟨(R u36 Z1725 36),Z5823,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2646,(R Z7448 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1044,Z5260,Z1044,Z1044⟩,⟨Z1954,Z6813,Z1954,Z1954⟩,⟨(R Z2877 u127 127),(R Z7651 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z541,Z4607,Z541,Z541⟩,⟨(R u84 Z1209 84),Z5385,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6920,Z2145,Z2145⟩,⟨Z3372,(R Z7774 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z683,Z4850,Z683,Z683⟩,⟨(R u84 Z1434 84),Z5560,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 Z2407 63),(R Z7211 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4862,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1461,(R Z5568 u112 112),Z1461,Z1461⟩,⟨(R u63 Z2418 63),(R Z7228 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R Z887 u20 20),Z5006,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,(R Z5838 u112 112),Z1765,Z1765⟩,⟨Z2652,Z7454,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),(R Z4247 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1054,Z5269,Z1054,Z1054⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6831 u98 98),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7678 u44 44),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨(R u96 Z1222 96),Z5392,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6939,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z7789,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z740 71),(R (R Z4887 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5727,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7273,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3993,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z910,Z5030,Z910,Z910⟩,⟨(R u36 Z1822 36),(R Z6738 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u56 Z2671 56),(R (R Z7527 u28 28) u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z459,Z4295,Z459,Z459⟩,⟨(R u30 Z1081 30),(R Z5293 u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2013 71),(R Z6852 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z7714 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z583,(R Z4702 u124 124),Z583,Z583⟩,⟨(R u30 Z1293 30),Z5425,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2220,(R (R Z6997 u28 28) u44 44),Z2220,Z2220⟩,⟨Z3445,(R Z7823 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z782 u32 32),(R Z4935 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1637 96),(R Z5761 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2551 121),(R Z7355 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4077,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z999 84),Z5198,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,Z6765,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7591 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z4383,Z483,Z483⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5325 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u56 (R u36 Z2049 36) 56),Z6875,(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7742 u28 28) u98 98),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z621,Z4770,Z621,Z621⟩,⟨(R Z1365 u28 28),Z5484,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,Z7048,Z2241,Z2241⟩,⟨Z3506,(R Z7850 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3835,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u1 Z827 1),(R Z4959 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R Z5794 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,(R Z7413 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),Z4197,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1015 84),(R Z5220 u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1923 u69 69),Z6794,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2836 63),(R Z7627 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z518,(R Z4547 u124 124),Z518,Z518⟩,⟨(R u71 Z1167 71),Z5369,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z6893 u98 98),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3324,(R Z7761 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z652,(R Z4797 u124 124),Z652,Z652⟩,⟨Z1391,Z5542,Z1391,Z1391⟩,⟨Z2334,Z7153,Z2334,Z2334⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z710 7),Z4868,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5579 u124 124),Z1487,Z1487⟩,⟨Z2440,(R (R Z7249 u28 28) u98 98),Z2440,Z2440⟩⟩,⟨⟨Z290,Z3899,Z290,Z290⟩,⟨Z895,Z5013,Z895,Z895⟩,⟨Z1791,(R (R Z5848 u112 112) u124 124),Z1791,Z1791⟩,⟨Z2658,Z7468,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z4271,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1062,(R Z5275 u124 124),Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z6839 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R (R Z7689 u28 28) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4650 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1248 57),(R Z5398 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6965,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3390,(R (R Z7799 u44 44) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z748 71),(R Z4899 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1569 63),(R Z5733 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2515 57),(R Z7283 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4022 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z940 u20 20),(R Z5036 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1830 36),(R Z6744 u44 44),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u56 (R u36 Z2678 36) 56),(R Z7541 u98 98),(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩⟩,⟨⟨Z467,(R Z4305 u124 124),Z467,Z467⟩,⟨Z1088,(R Z5301 u124 124),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z6858 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7727 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z588,Z4735,Z588,Z588⟩,⟨Z1322,(R Z5457 u112 112),Z1322,Z1322⟩,⟨Z2224,(R Z7011 u98 98),Z2224,Z2224⟩,⟨Z3452,(R Z7828 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z787 96),Z4943,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5768 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2576,(R Z7359 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4089,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1003 84),Z5202,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1900,Z6772,Z1900,Z1900⟩,⟨Z2764,(R Z7595 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z487,Z4399,Z487,Z487⟩,⟨(R u7 Z1137 7),Z5332,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6879 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7746 u28 28) u98 98),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z628,Z4778,Z628,Z628⟩,⟨Z1370,(R (R Z5492 u112 112) u124 124),Z1370,Z1370⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7097 u28 28),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3859,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z847 65),Z4968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5803,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z7434 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z365 71),Z4222,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1019 84),Z5227,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,⟨Z2863,Z7636,Z2863,Z2863⟩⟩,⟨⟨Z525,(R Z4563 u112 112),Z525,Z525⟩,⟨(R u71 Z1174 71),Z5376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z6897 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,(R (R Z7765 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u30 Z660 30),Z4818,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u84 Z1422 84),Z5546,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7167 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z719 7),(R Z4874 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5711,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7253 u28 28) u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R Z3947 u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z902 84),Z5017,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1808,Z6713,Z1808,Z1808⟩,⟨Z2662,Z7474,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z430 65),Z4282,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1072 u69 69),Z5281,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),(R Z6843 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R (R Z7693 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z575,(R Z4657 u112 112),Z575,Z575⟩,⟨(R u121 Z1271 121),Z5404,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,Z6979,Z2202,Z2202⟩,⟨Z3424,(R Z7806 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,Z4926,Z758,Z758⟩,⟨(R u96 Z1580 96),(R Z5741 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2535 121),(R Z7297 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4031,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z945 84),Z5042,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6755,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7557 u44 44),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z473,Z4329,Z473,Z473⟩,⟨Z1103,Z5313,Z1103,Z1103⟩,⟨Z2030,(R Z6862 u98 98),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7733 u28 28) u98 98),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨(R (R Z1340 u94 94) u122 122),Z5467,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2233,Z7020,Z2233,Z2233⟩,⟨Z3472,Z7835,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z798 96),Z4947,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5774,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7373 u44 44) u98 98),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4097,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1007 84),Z5208,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1908,(R Z6783 u28 28),Z1908,Z1908⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7608 u44 44) u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z491,(R Z4525 u112 112),Z491,Z491⟩,⟨(R u7 Z1145 7),Z5336,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7751 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z635,Z4788,Z635,Z635⟩,⟨Z1378,Z5532,Z1378,Z1378⟩,⟨Z2295,(R Z7131 u28 28),Z2295,Z2295⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),(R Z4972 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1715 36),(R Z5818 u112 112),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2643,(R (R Z7445 u28 28) u98 98),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),(R Z4227 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1023,Z5231,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z6809,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R (R Z7648 u28 28) u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z535,(R Z4583 u124 124),Z535,Z535⟩,⟨(R u56 Z1186 56),Z5382,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2128 121),(R Z6907 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7769 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z674 u46 46),Z4822,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u84 Z1428 84),Z5553,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z7195,Z2401,Z2401⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z725 7),(R Z4881 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5719,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7265 u98 98),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z906 84),Z5023,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1816 u100 100),(R Z6723 u98 98),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2666,(R Z7491 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z450,(R Z4287 u112 112),Z450,Z450⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6847 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7698,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z579,Z4675,Z579,Z579⟩,⟨(R u121 Z1279 121),(R Z5413 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),(R (R Z6993 u28 28) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3430,(R (R Z7812 u44 44) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,(R Z4930 u112 112),Z776,Z776⟩,⟨(R u96 Z1585 96),Z5753,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2544 121),(R Z7333 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4053,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z952 84),(R Z5052 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z6760 u44 44),Z1871,Z1871⟩,⟨Z2738,(R Z7578 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z479,Z4353,Z479,Z479⟩,⟨(R Z1123 u94 94),(R Z5320 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 (R u36 Z2042 36) 56),Z6867,(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,⟨(R u57 Z3034 57),(R Z7738 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z597,Z4747,Z597,Z597⟩,⟨Z1361,(R Z5474 u112 112),Z1361,Z1361⟩,⟨Z2237,Z7029,Z2237,Z2237⟩,⟨Z3500,Z7846,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z4955,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5781 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7392 u44 44),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4107,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1011 84),Z5214,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1919 u69 69),Z6788,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7616,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z499,Z4531,Z499,Z499⟩,⟨(R u71 Z1158 71),Z5365,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6889,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7757 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z647 u69 69),(R Z4792 u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1386,Z5536,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7136 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z873,(R Z4977 u124 124),Z873,Z873⟩,⟨(R u36 Z1726 36),Z5824,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2647,(R (R Z7449 u28 28) u44 44),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z4237,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,(R Z5261 u112 112),Z1046,Z1046⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6814 u44 44),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u56 Z2884 56),(R (R Z7663 u44 44) u98 98),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z543,(R Z4615 u124 124),Z543,Z543⟩,⟨(R u96 Z1210 96),Z5386,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6922 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3373,Z7776,Z3373,Z3373⟩⟩,⟨⟨Z689,Z4851,Z689,Z689⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5562,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u63 Z2409 63),(R Z7217 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4863,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R (R Z5570 u112 112) u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2420 63),(R Z7238 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,⟨(R u84 Z891 84),Z5007,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1768 36),(R Z5839 u112 112),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2655,(R Z7461 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z4255,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1056,(R Z5270 u112 112),Z1056,Z1056⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6832,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7680,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z548,(R Z4642 u124 124),Z548,Z548⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5393,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2166,(R Z6942 u44 44),Z2166,Z2166⟩,⟨Z3385,Z7790,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z4890,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5728,Z1553,Z1553⟩,⟨Z2507,(R Z7274 u44 44),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z4010,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z5031,Z915,Z915⟩,⟨(R u36 Z1824 36),(R Z6740 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u56 (R u36 Z2672 36) 56),(R Z7528 u28 28),(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩⟩,⟨⟨Z460,Z4297,Z460,Z460⟩,⟨Z1082,(R Z5294 u112 112),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6853,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7716,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z584,(R Z4703 u124 124),Z584,Z584⟩,⟨(R u30 Z1305 30),Z5426,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2221,(R Z6998 u28 28),Z2221,Z2221⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z783 u32 32),Z4938,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1638 96),Z5762,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2556,(R Z7356 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z330 71),Z4079,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1000 84),Z5199,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,Z6766,Z1897,Z1897⟩,⟨Z2757,(R Z7592 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z484,Z4387,Z484,Z484⟩,⟨Z1129,Z5329,Z1129,Z1129⟩,⟨(R u56 Z2050 56),Z6876,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7743 u28 28) u98 98),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4774,Z623,Z623⟩,⟨(R Z1366 u28 28),(R Z5486 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2272,(R Z7072 u28 28),Z2272,Z2272⟩,⟨Z3517,(R Z7851 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3837,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z840 65),Z4960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5796 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z7416,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z362 71),Z4199,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1016 84),Z5224,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1924,(R Z6796 u28 28),Z1924,Z1924⟩,⟨Z2838,(R Z7628 u44 44),Z2838,Z2838⟩⟩,⟨⟨Z519,Z4557,Z519,Z519⟩,⟨(R u71 Z1169 71),(R Z5371 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6894,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,(R Z7762 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z653,Z4815,Z653,Z653⟩,⟨Z1392,Z5543,Z1392,Z1392⟩,⟨Z2336,(R Z7154 u44 44),Z2336,Z2336⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),(R Z4869 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,(R Z5582 u124 124),Z1490,Z1490⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7250 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨Z291,Z3915,Z291,Z291⟩,⟨Z897,(R Z5014 u112 112),Z897,Z897⟩,⟨Z1802,(R Z5855 u124 124),Z1802,Z1802⟩,⟨Z2659,Z7469,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z4273,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1064,Z5277,Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R (R Z6840 u28 28) u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7690 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4651 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),(R Z5399 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6969,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3413,(R Z7800 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u71 Z749 71),Z4921,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1571 63),(R Z5734 u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2516 57),Z7286,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4025,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z942 u20 20),(R Z5037 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1831 36),Z6749,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2680 36),(R (R Z7542 u44 44) u98 98),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z469,(R Z4306 u124 124),Z469,Z469⟩,⟨(R u30 Z1090 30),Z5303,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2022 71),(R (R Z6859 u44 44) u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z7728 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z590,Z4736,Z590,Z590⟩,⟨(R (R Z1336 u94 94) u122 122),Z5460,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2225,(R (R Z7012 u44 44) u98 98),Z2225,Z2225⟩,⟨Z3469,Z7830,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3805,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u96 Z790 96),Z4944,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5769 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7360 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z334,(R Z4093 u112 112),Z334,Z334⟩,⟨(R u84 Z1004 84),Z5203,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z6774,Z1902,Z1902⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z488,Z4403,Z488,Z488⟩,⟨(R u7 Z1139 7),(R Z5333 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6881,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u63 Z3228 63),(R (R Z7747 u28 28) u98 98),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z629,Z4780,Z629,Z629⟩,⟨Z1372,(R Z5497 u124 124),Z1372,Z1372⟩,⟨(R (R Z2292 u100 100) u124 124),Z7102,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3528⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5805 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7437,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z366 71),Z4223,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1020 84),(R Z5228 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1937,Z6801,Z1937,Z1937⟩,⟨Z2864,(R Z7639 u44 44),Z2864,Z2864⟩⟩,⟨⟨Z526,Z4571,Z526,Z526⟩,⟨(R u71 Z1175 71),Z5377,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6898,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R Z7766 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4819 u112 112),Z663,Z663⟩,⟨Z1423,Z5547,Z1423,Z1423⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7168 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),(R Z4876 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5712,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7254 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z903 84),(R Z5019 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1813 u100 100),Z6717,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2663,(R Z7479 u44 44),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z4283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1073 u69 69),(R Z5283 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),(R (R Z6844 u28 28) u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7694 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z576,(R Z4659 u112 112),Z576,Z576⟩,⟨(R u121 Z1274 121),(R Z5406 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,⟨Z3425,(R (R Z7808 u44 44) u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z765,Z4927,Z765,Z765⟩,⟨(R u96 Z1581 96),Z5743,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2538 121),Z7300,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4041 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),Z5043,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z6756 u98 98),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2719,Z7559,Z2719,Z2719⟩⟩,⟨⟨Z476,Z4337,Z476,Z476⟩,⟨Z1105,Z5316,Z1105,Z1105⟩,⟨(R u36 Z2035 36),Z6864,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7734 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2234,Z7022,Z2234,Z2234⟩,⟨Z3489,(R Z7843 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z801 96),Z4948,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5775,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2590,Z7378,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1008 84),Z5211,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1909,Z6784,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z7610 u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z492,(R Z4526 u112 112),Z492,Z492⟩,⟨(R u7 Z1146 7),(R Z5338 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6886,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7752 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z641,Z4789,Z641,Z641⟩,⟨Z1379,Z5533,Z1379,Z1379⟩,⟨Z2306,(R Z7132 u28 28),Z2306,Z2306⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z4973,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1723 36),(R Z5819 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2644,(R Z7446 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z4229,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1032,(R Z5233 u124 124),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6810 u98 98),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7649 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z538,(R Z4594 u112 112),Z538,Z538⟩,⟨(R u56 Z1198 56),(R Z5383 u112 112),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2131,Z6910,Z2131,Z2131⟩,⟨Z3355,(R Z7771 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z679,(R Z4824 u124 124),Z679,Z679⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5555,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2402,Z7199,Z2402,Z2402⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),(R Z4883 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5721,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7267 u98 98),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3987,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z907,Z5025,Z907,Z907⟩,⟨Z1817,Z6724,Z1817,Z1817⟩,⟨(R u56 Z2667 56),(R Z7508 u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z452,Z4289,Z452,Z452⟩,⟨Z1077,Z5288,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z6848 u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7707 u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z580,Z4677,Z580,Z580⟩,⟨(R u121 Z1280 121),Z5420,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z6994 u28 28),Z2216,Z2216⟩,⟨Z3434,(R (R Z7813 u44 44) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z779 u32 32),Z4931,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1590,(R Z5754 u112 112),Z1590,Z1590⟩,⟨(R u121 Z2547 121),(R Z7343 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨Z1874,Z6761,Z1874,Z1874⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z4355,Z480,Z480⟩,⟨(R (R Z1124 u94 94) u118 118),Z5321,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u56 Z2044 56),Z6868,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3058 121),(R Z7739 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z598,(R Z4749 u124 124),Z598,Z598⟩,⟨(R Z1362 u28 28),Z5476,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2238,(R Z7031 u44 44),Z2238,Z2238⟩,⟨Z3501,Z7847,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),Z4956,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5784 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7404,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4115 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1012 84),(R Z5215 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1920 u69 69),(R Z6789 u44 44),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7623 u44 44),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z503,Z4535,Z503,Z503⟩,⟨(R u71 Z1161 71),(R Z5366 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6890,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,(R Z7758 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z649 u69 69),Z4793,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z7140,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3568⟩⟩,⟨⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z882,Z5002,Z882,Z882⟩,⟨(R u36 Z1728 36),(R Z5826 u124 124),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2648,(R Z7450 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z392 1),Z4238,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1049,Z5264,Z1049,Z1049⟩,⟨(R (R Z1972 u98 98) u110 110),Z6816,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u56 Z2885 56),Z7667,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z544,Z4625,Z544,Z544⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5388 u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6925,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨(R Z699 u94 94),Z4853,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R Z5564 u124 124),Z1447,Z1447⟩,⟨(R u63 Z2411 63),Z7220,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40353 ok40353)
