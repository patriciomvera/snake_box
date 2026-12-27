import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s39959 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 5903633718300100444168) (lf 90117)) (node (lf 1368227) (lf 1117015861950873696) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 1080958476085837868) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789637) (lf 1144026463994593356) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 3309935) (lf 6493920523659648335884) (lf 352267)) (node (lf 90068884532267570048622602) (lf 9150449837458353291292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 9371900851529957670964) (lf 13893198023) (lf 13893198023)) (node (lf 16175177933) (lf 8855491115348650704982) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 1035920280117379083) (lf 7231871356900223533078) (lf 14026940553)) (node (lf 106114751766697) (lf 9371720700947792756776) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215052822) (lf 9150593969139103825978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 679987) (lf 1130512367248523272) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 1053947874981527616) (lf 8191237165519779430438) (lf 85231410240267290920763402)) (node (lf 1532063) (lf 1144006672785293352) (lf 1532063) (lf 1532063)) (node (lf 630813) (lf 8855491103254022799424) (lf 630813) (lf 630813)) (node (lf 3318163) (lf 1130525562998865952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3457353) (lf 7305631303900850290696) (lf 1335431)) (node (lf 11611218053) (lf 1080992560946429959) (lf 11611218053) (lf 11611218053)) (node (lf 99740291179273090748661770) (lf 9372026947921477763116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 8412679184486756958292) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3424633) (lf 7453205258689818394636) (lf 112711552966797)) (node (lf 164929764409356) (lf 9150503880653881835548) (lf 164929764409356) (lf 164929764409356)) (node (lf 101553310987325458780586000) (lf 8412724202890844700724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324303) (lf 1053968763756265562) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8486340035802906968104) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1026926274868215872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 1130514566540247052) (lf 1728691) (lf 1728691))) (node (node (lf 2214830093) (lf 126450682888203) (lf 7305793452179133595690) (lf 2214830093)) (node (lf 14161584323) (lf 9372026945722454507560) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 1008922871206674504) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 1130514568553513002) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122437) (lf 3359063) (lf 7969759126551875895304) (lf 1122437)) (node (lf 10846892702916925472774) (lf 9150341751067296202780) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996997) (lf 8633941016587685855284) (lf 5167996997) (lf 5167996997)) (node (lf 16711999657) (lf 8855446078252865290324) (lf 16711999657) (lf 16711999657))) (node (node (lf 1187979) (lf 810733704162213916) (lf 8191264172823892541452) (lf 1187979)) (node (lf 3154468903) (lf 1053928081825939484) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9371999930721760002100) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 9150621011627589025888) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087519248516) (lf 1008905279020367883) (lf 7453232287984164061210) (lf 954862087519248516)) (node (lf 1466519) (lf 918826688061177896) (lf 1466519) (lf 1466519)) (node (lf 6510288981) (lf 8412670166292385923136) (lf 6510288981) (lf 6510288981)) (node (lf 2040055) (lf 1103500665894404116) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 1080980467862077524) (lf 7674755358550294872112) (lf 6375596055)) (node (lf 55531042086981) (lf 7896071249239915102252) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738332016672) (lf 139646433181768) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3457381) (lf 7969885227341442498568) (lf 1122313)) (node (lf 11879653543) (lf 8633886960198017777692) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027648652) (lf 7896125296833490157620) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1630361895557480490) (lf 1008923970718351446) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 7969786154746709934100) (lf 1140957193)) (node (lf 62125695672361) (lf 9150638988642703196188) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 1144016568389795898) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723467824) (lf 9372026979807314968678) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5972877321) (lf 1035930175722176523) (lf 8191264183819008819232) (lf 5972877321)) (node (lf 1531963) (lf 8634031081983163662376) (lf 1531963) (lf 1531963)) (node (lf 136354476007638) (lf 1053947873035239488) (lf 136354476007638) (lf 136354476007638)) (node (lf 16779215084) (lf 1130500273828397082) (lf 16779215084) (lf 16779215084))) (node (node (lf 6510092321) (lf 126450683035659) (lf 8191327260602071187536) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 954857685043019820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 954875277229064268) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 5903588682303826657288) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 7453160220494521352200) (lf 286731)) (node (lf 11476983971) (lf 1035953267949748324) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8486511174787770613804) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8855446073854818779212) (lf 15906676933) (lf 15906676933))) (node (node (lf 1400971) (lf 3441009) (lf 7674512144379207122956) (lf 1400971)) (node (lf 129204227498147) (lf 85767947354140) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 8486466143189543338036) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 9372062999808240975958) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1053934678895296523) (lf 6494019608349008805910) (lf 1204243)) (node (lf 132504104607917) (lf 7822230227550390878248) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 9150620990736868098106) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 1130522262853320712) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 1116998270033264704) (lf 8191246172719034187814) (lf 102814874558611)) (node (lf 1144019870952046750) (lf 8855446054063609479208) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 69825498701915) (lf 9372026958916594040896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3482023) (lf 1130511269750145062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3244363) (lf 6272640657369000624136) (lf 1597579)) (node (lf 15369314437) (lf 1117024658043895920) (lf 15369314437) (lf 15369314437)) (node (lf 129206509478091) (lf 8264979113515059462196) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781927) (lf 9150548947436481200212) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7231889365801174908940) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 8412670146501176623132) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 9150593965840568942644) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361574202983892762670) (lf 1080992560946430042) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5704687637) (lf 1116987274916986924) (lf 7969903249436533407766) (lf 5704687637)) (node (lf 12148170915) (lf 864783492264230952) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1116998268757803072) (lf 1777753) (lf 1777753)) (node (lf 2007253) (lf 1130485979774369812) (lf 2007253) (lf 2007253))) (node (node (lf 88521223348365) (lf 139647305891912) (lf 7674737340853250474026) (lf 88521223348365)) (node (lf 15235342531) (lf 7822230229749414133804) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579599) (lf 1117009263874179144) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293455) (lf 1130534359763107882) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 7453277314084833198088) (lf 13221601413)) (node (lf 11342766243) (lf 774704903854850076) (lf 11342766243) (lf 11342766243)) (node (lf 12248998395249496195084) (lf 918833285130944564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712081577) (lf 9150611997831264501844) (lf 16712081577) (lf 16712081577))) (node (node (lf 1695889) (lf 85771235688476) (lf 7305586274501646270484) (lf 1695889)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 864793387868880954) (lf 5839151171) (lf 5839151171)) (node (lf 140203773452463) (lf 9371999954911015813216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777031044682629126) (lf 1035926879402246196) (lf 7453277323980437848090) (lf 10256777031044682629126)) (node (lf 135251876954262) (lf 1026913080728682536) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769417) (lf 9150539929242110165056) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 1130491477466808342) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595743) (lf 117656804606038) (lf 8191327243009885143088) (lf 14966595743)) (node (lf 125908377182403) (lf 9150449846254446313516) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 1144037459110920264) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 1130534361642156102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 8191264170624869285896) (lf 40134926016521)) (node (lf 11342766217) (lf 7822257242551085383708) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 8633995059783214399540) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1080981565830021206) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 774711497837576203) (lf 7674737328758622568468) (lf 2214731785)) (node (lf 62126769446929) (lf 6641602578033813061672) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109332) (lf 8633995063081749282874) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16175194321) (lf 9372063010803357253738) (lf 16175194321) (lf 16175194321))) (node (node (lf 172041) (lf 1116994971229945914) (lf 6494019617145101828134) (lf 172041)) (node (lf 12550824107) (lf 963862685274521640) (lf 12550824107) (lf 12550824107)) (node (lf 6107521051) (lf 8412724209487914467392) (lf 6107521051) (lf 6107521051)) (node (lf 210015244697694) (lf 1130514567479771162) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 123708011454623) (lf 131950455947354) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 8634031084182186917932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 8855392030659290234956) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7674476113383164837896) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 8781325793804024987656) (lf 548899)) (node (lf 15235113123) (lf 1144039659006836836) (lf 15235113123) (lf 15235113123)) (node (lf 12101424440460528091144) (lf 8634112148975479734316) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 65428391780391) (lf 8634103159368411021388) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 7231799293808627335180) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 9371909858729212428340) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 1080987063388209242) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 1116985075893731368) (lf 7969759134248457289750) (lf 10403094675)) (node (lf 132503030800529) (lf 8412526037910170271784) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 9150666026733141884986) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 1130484879725854732) (lf 2023651) (lf 2023651))) (node (node (lf 837755303000948874) (lf 116557561364552) (lf 7969930279830390702118) (lf 837755303000948874)) (node (lf 12953460897) (lf 9371972902526925963304) (lf 12953460897) (lf 12953460897)) (node (lf 69825364451415) (lf 112156226453576) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 1130517866820010022) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7674593206973476683784) (lf 7158066364012550996100)) (node (lf 15369412741) (lf 6346436651858344083484) (lf 15369412741) (lf 15369412741)) (node (lf 8634004080183119200394) (lf 864790089333997620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805726941383) (lf 1035944469373599828) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 3408255) (lf 8781442889593360089100) (lf 385041)) (node (lf 15906250925) (lf 9371900838335818137628) (lf 15906250925) (lf 15906250925)) (node (lf 123709085556881) (lf 9150611980239078457396) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090799) (lf 1144046255204073562) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 864790093561856052) (lf 8781587010278994346006) (lf 99516339626117)) (node (lf 1466515) (lf 864783493472190504) (lf 1466515) (lf 1466515)) (node (lf 5973401685) (lf 918839883140268096) (lf 5973401685) (lf 5973401685)) (node (lf 8121147495) (lf 1103475377126588436) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321998758028) (lf 1026932874555457612) (lf 8191264189316566958122) (lf 86321998758028)) (node (lf 1613893) (lf 9150395803058917769260) (lf 1613893) (lf 1613893)) (node (lf 1144037465621381278) (lf 1053959967663112264) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 1130517867491098672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3277151) (lf 7305793433487435923464) (lf 73735)) (node (lf 15503581351) (lf 7084360458003596869660) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323589) (lf 1008905279020531764) (lf 130306155323589) (lf 130306155323589)) (node (lf 136354878750888) (lf 9150621005030519259220) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1302663) (lf 1008892087766876188) (lf 7453178241490100633620) (lf 1302663)) (node (lf 1433771) (lf 9150593952646429409308) (lf 1433771) (lf 1433771)) (node (lf 14430134467) (lf 8265006138411358617658) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762365821102) (lf 9150621013826612281444) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214780949) (lf 1080962875676033076) (lf 7453250305681208459296) (lf 2214780949)) (node (lf 434217) (lf 8265060171711282511912) (lf 434217) (lf 434217)) (node (lf 123709622509781) (lf 8486466149786613104704) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307161176) (lf 1130514567211335702) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302679) (lf 1080981567373705302) (lf 8191327254005001420868) (lf 1302679)) (node (lf 1026937276964839618) (lf 1026915279751938092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1013431976446263456) (lf 1080990361923141704) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195179) (lf 1130534361910591562) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79174032212100) (lf 3359083) (lf 8781587002582412951560) (lf 79174032212100)) (node (lf 11879653513) (lf 9150422815860589019164) (lf 11879653513) (lf 11879653513)) (node (lf 7449731147) (lf 7896161325630509187124) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234301610) (lf 8855446079352376918102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436088337) (lf 864783496492089384) (lf 7969930269934786052116) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 7822194198753371848744) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 8265096210403906191418) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 1130484879457419272) (lf 16175177905) (lf 16175177905))) (node (node (lf 729121) (lf 954868683179196480) (lf 7231916401692590342182) (lf 729121)) (node (lf 1581243) (lf 8855401018067335692328) (lf 1581243) (lf 1581243)) (node (lf 745557) (lf 9150593972437638709312) (lf 745557) (lf 745557)) (node (lf 17114718431) (lf 1130534358689366042) (lf 17114718431) (lf 17114718431))) (node (node (lf 123708011454609) (lf 136348770959450) (lf 123708011454609) (lf 123708011454609)) (node (lf 963883583311200390) (lf 8265105209906579554348) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 8855401037858544992332) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 6493920521460625080328) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7969687068957837836296) (lf 1204357)) (node (lf 12148121763) (lf 1080990361923141643) (lf 12148121763) (lf 12148121763)) (node (lf 1663051) (lf 8855491092258906521644) (lf 1663051) (lf 1663051)) (node (lf 13208400238163494748198) (lf 9150666036628746534988) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479126669) (lf 3506547) (lf 6272586616372495335436) (lf 112710479126669)) (node (lf 1417261) (lf 8412634117704157593628) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1053941275965472820) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1053967664244621402) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 94564040146951) (lf 7305793441184017317910) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 9150395800859894513704) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211661586583) (lf 954868679756546112) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 1130494775330652172) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 9328869448) (lf 8781650069469870669862) (lf 18143888236557)) (node (lf 5033730115) (lf 8855491090059883266088) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1117004865827602504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 1130500274902138922) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 7231889363602151653384) (lf 1409392645)) (node (lf 1026919682362589316) (lf 7822176177757792567324) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1679437) (lf 864790090541957172) (lf 1679437) (lf 1679437)) (node (lf 16711999717) (lf 1144030862041104468) (lf 16711999717) (lf 16711999717))) (node (node (lf 385055) (lf 3539327) (lf 8191246158425383026700) (lf 385055)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 9150620987438333214772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735759) (lf 9150612004428334268512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810733704834072708) (lf 954862086377865268) (lf 7453205266386399789082) (lf 810733704834072708)) (node (lf 169328347856916) (lf 8633941009990616088616) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973401673) (lf 9150503900445091135552) (lf 5973401673) (lf 5973401673)) (node (lf 7986798679) (lf 1103490770289606676) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 7674728336952530599984) (lf 2214846487)) (node (lf 55530505183301) (lf 9150422824656682041388) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338129) (lf 125351037190216) (lf 6510338129) (lf 6510338129)) (node (lf 3326235) (lf 1130514570298343492) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3514795) (lf 8191237149027105013768) (lf 1122439)) (node (lf 26940786663433) (lf 810733700873879580) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027697860) (lf 1080962874132201524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 61030076604459) (lf 9371999948313946046548) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 1035913685531148316) (lf 7453232284685629177876) (lf 1695903)) (node (lf 1958063) (lf 8634112140179386712092) (lf 1958063) (lf 1958063)) (node (lf 5973385299) (lf 954865381221662778) (lf 5973385299) (lf 5973385299)) (node (lf 62129856716849) (lf 8855491124144743727206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214780937) (lf 1144013270727770164) (lf 7453376406470775062560) (lf 2214780937)) (node (lf 8120705065) (lf 7896161319033439420456) (lf 8120705065) (lf 8120705065)) (node (lf 1117015867454570708) (lf 9371909865326282195008) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056427) (lf 1130534358420930582) (lf 2056427) (lf 2056427))) (node (node (lf 53328528793629) (lf 123154362794074) (lf 8191327255104513048646) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 918828888023990316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181475939) (lf 1144042956669141064) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 1130534362850115672) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92368641532036) (lf 3539307) (lf 5682263784414951669772) (lf 92368641532036)) (node (lf 58827831894059) (lf 7896071240443822080028) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 8486457135990288580660) (lf 14027448523) (lf 14027448523)) (node (lf 15906726117) (lf 9371972927815693402198) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 92368305602600) (lf 7305631311597431685142) (lf 11879456909)) (node (lf 132503030849709) (lf 8486276985408123666472) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 1035930175722438714) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 1130494775062216712) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 1008911878707740736) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 1581231) (lf 1035920280117788712) (lf 1581231) (lf 1581231)) (node (lf 794701) (lf 8634112159970596012096) (lf 794701) (lf 794701)) (node (lf 3219847) (lf 1130512368859136032) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453079184) (lf 1035951068658057312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486466157489704943750) (lf 1008900880974168108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848542276) (lf 1035940071327088716) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227961) (lf 7674512142180183867400) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 6272568599774962565128) (lf 286725)) (node (lf 1400995) (lf 1117015862219309152) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 1116987273641672748) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 8412724216084984234060) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 3342703) (lf 7231790286609372577804) (lf 614411)) (node (lf 90068884532267569981440010) (lf 9371810766343270563868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 963869282344288308) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 9150639020528540401750) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 1035920282600914984) (lf 7453232285785140805654) (lf 11879587985)) (node (lf 97318390276241) (lf 7084360464600666636328) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110882003) (lf 9150611983537613340730) (lf 122610110882003) (lf 122610110882003)) (node (lf 1666396739890462770) (lf 1103492968507588616) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 1080969472745799744) (lf 7453376409769309945894) (lf 85232590831888008332066826)) (node (lf 2089147) (lf 8412724196293774934056) (lf 2089147) (lf 2089147)) (node (lf 12839366270349736509468) (lf 9150639008433912496192) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3350935) (lf 1130534359092019232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3490121) (lf 7453205256490795139080) (lf 1597575)) (node (lf 15369347241) (lf 1117021359509012586) (lf 15369347241) (lf 15369347241)) (node (lf 99740291233317385855918090) (lf 9372062976718496792620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911047) (lf 8486466160781729382484) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 7969714092754625363980) (lf 6346382602072256233604)) (node (lf 164929965760524) (lf 9371864809538799108124) (lf 164929965760524) (lf 164929965760524)) (node (lf 101553901283135817486237712) (lf 8486511179185817124916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110620845065368920025317422) (lf 1080990361923141722) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 7969885235038023893014) (lf 1220629)) (node (lf 3959857203) (lf 8633913988392851816488) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1035933474257174592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 1130517865075179532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223397525) (lf 128652189450312) (lf 7453367404769078444074) (lf 88521223397525)) (node (lf 15235326147) (lf 9372062974519473537064) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 1026937269984591944) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211535) (lf 1130517867088445482) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 8781415865796572561416) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 7084324429206577840156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 8855301945472603127860) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081637) (lf 9150593983432754987092) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187975) (lf 837755301926486044) (lf 8781587004781436207116) (lf 1187975)) (node (lf 7449468971) (lf 1080949679992815644) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 9150666023434607001652) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485263) (lf 9371981940512506298464) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 1008905281906409524) (lf 7674593216869081333786) (lf 1237015)) (node (lf 1368215) (lf 954855485617012776) (lf 1368215) (lf 1368215)) (node (lf 66526426865737) (lf 8486457142587358347328) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 1130522263658627092) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829787) (lf 1080980468130512980) (lf 7969903263730184568880) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 864785692495446060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1026943867054456904) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 1130517868967493702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899020805) (lf 3506533) (lf 8191246156226359771144) (lf 4899020805)) (node (lf 11342766217) (lf 8855247889082935050268) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 918833286070501428) (lf 1695823) (lf 1695823)) (node (lf 131407546245347) (lf 1026938369496268886) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 1144000076588236828) (lf 7305793440084505690132) (lf 2214731789)) (node (lf 62126769446957) (lf 9371999917527620468764) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 918836584605384762) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194349) (lf 9372063008604333998182) (lf 16175194349) (lf 16175194349))) (node (node (lf 729111) (lf 1053944574500093959) (lf 8781559994178788212768) (lf 729111)) (node (lf 32439015923739) (lf 8855392010868080934952) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 1080969471202115648) (lf 136354476007636) (lf 136354476007636)) (node (lf 2089087) (lf 1130511268944838682) (lf 2089087) (lf 2089087))) (node (node (lf 87046201075363972919820304) (lf 126453166162010) (lf 8781650096957661364312) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 8265096220299510841420) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7231754255613330292744) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7674521149379438624776) (lf 548875)) (node (lf 12013854883) (lf 1053967666459263076) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 9150593961442522431532) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3457393) (lf 7969660049559096819724) (lf 1663115)) (node (lf 102816082649251) (lf 1008892084880998428) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 8634040095779488186420) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 1026943867054456922) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812111379) (lf 1053934681110429736) (lf 7231889371298733047830) (lf 1812111379)) (node (lf 132503030833297) (lf 7896017203845363302440) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 9371981919621785370682) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 1130525561388253192) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 1144019867529101376) (lf 7674755353052736733222) (lf 6862900449933387776138)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 9372062987713613070400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260747) (lf 7231871349203642138632) (lf 1335443)) (node (lf 12148121733) (lf 1117024658312331376) (lf 12148121733) (lf 12148121733)) (node (lf 129206375243971) (lf 8633913994989921583156) (lf 129206375243971) (lf 129206375243971)) (node (lf 15503777959) (lf 9371909876321398472788) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7453250294686092181516) (lf 7527046286980775231620)) (node (lf 11611234445) (lf 8486457122796149047324) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595533) (lf 9371954894725486215220) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090855) (lf 1117021358502264922) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626131) (lf 1144008871808172039) (lf 8191264178321450680342) (lf 99516339626131)) (node (lf 12148170899) (lf 7527136365566029725736) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1144019866924679232) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007221) (lf 1130488178797658132) (lf 2007221) (lf 2007221))) (node (node (lf 720662262378037388) (lf 954875280517398604) (lf 8781541985277836836906) (lf 720662262378037388)) (node (lf 14161633475) (lf 7896017206044386557996) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621446862) (lf 117653784674376) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326223) (lf 1130512369932877872) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3473755) (lf 7674638242969750470664) (lf 1220741)) (node (lf 11745435815) (lf 8264916049926136627228) (lf 11745435815) (lf 11745435815)) (node (lf 114912724082885) (lf 954862082686779444) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549855972) (lf 9371972926716181774420) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302667) (lf 918820090991050759) (lf 7453160227091591118868) (lf 1302667)) (node (lf 1450159) (lf 8486511165991677591580) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 7822284280641524072506) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 9150666047623862812768) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 1035926877187244043) (lf 7969903251635556663322) (lf 14429642899)) (node (lf 4362510377) (lf 1116985074618269736) (lf 4362510377) (lf 4362510377)) (node (lf 6510288969) (lf 9371900858127027437632) (lf 6510288969) (lf 6510288969)) (node (lf 2023655) (lf 1130496975025029142) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 1008923973335646294) (lf 7674737355146901635140) (lf 10671579287)) (node (lf 125908377247941) (lf 9371810775139363586092) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062288) (lf 1053967664244621384) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424553) (lf 1130517869235929162) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899282953) (lf 3424615) (lf 8781559980984648679432) (lf 4899282953)) (node (lf 11879653513) (lf 837755298638151708) (lf 11879653513) (lf 11879653513)) (node (lf 7449747535) (lf 8855355988668131672116) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 1117010363385856086) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 774711504212951080) (lf 7674755343157132083220) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 6862963506918730334248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 9371864826031473524794) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194289) (lf 9372063014101892137072) (lf 16175194289) (lf 16175194289))) (node (node (lf 729109) (lf 1116994971498381370) (lf 7453250308979743342630) (lf 729109)) (node (lf 12550824091) (lf 8265105207707556298792) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 8486511185782886891584) (lf 52232909840411) (lf 52232909840411)) (node (lf 210015244632158) (lf 1130517866014703642) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 106113677893777) (lf 131950724382810) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393151171) (lf 9150539918246993887276) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442819) (lf 9150539935839179931724) (lf 15772442819) (lf 15772442819)) (node (lf 3326257) (lf 7969624018563054534664) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 6272586614173472079880) (lf 77978150488493595035746308)) (node (lf 11611218083) (lf 1053968763756265479) (lf 11611218083) (lf 11611218083)) (node (lf 12101460469257547055112) (lf 8855473077860397006892) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61029808136231) (lf 8855464088253328293964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 7453160222693544607756) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 7896125283639350624284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 1008905279020679220) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929871) (lf 1117015860944044122) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 1144006673389568040) (lf 7453277321781414592534) (lf 12013707411)) (node (lf 132504104607889) (lf 8486313014205142695976) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 1130485979237498892) (lf 2023635) (lf 2023635))) (node (node (lf 837756402512576650) (lf 117656804573256) (lf 8191291208715307974694) (lf 837756402512576650)) (node (lf 12953452704) (lf 8634112146776456478760) (lf 12953452704) (lf 12953452704)) (node (lf 69825364451407) (lf 1008918473160097864) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 1130522264866586662) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969741112153366380552) (lf 1089541)) (node (lf 810742502202294404) (lf 6641584557038233780252) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1053955576194228362) (lf 7527136372163099492404) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407143297191) (lf 1053958868151517268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 3441023) (lf 7453367388276404027404) (lf 647185)) (node (lf 130304007577741) (lf 963856088204754972) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 9371972909123995729972) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735783) (lf 1144050653250650202) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670533) (lf 864790093830291508) (lf 8191327228716233981974) (lf 117108525670533)) (node (lf 12550824099) (lf 8265006128515753967656) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 8265060184905422045248) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 1130496974890811412) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971467526284) (lf 1035940071326973963) (lf 8781587021274110623786) (lf 87971467526284)) (node (lf 46734143692867) (lf 9371756731943835041836) (lf 46734143692867) (lf 46734143692867)) (node (lf 9371954918370892693662) (lf 1117010363385823304) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3490073) (lf 1130522265537675312) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3318163) (lf 7453367386077380771848) (lf 188423)) (node (lf 8486285992611741450374) (lf 7527082315773431414812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 1026919677798449204) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355549855912) (lf 9371981933915436531796) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1433735) (lf 1026906486007955484) (lf 7969687075554907602964) (lf 1433735)) (node (lf 16040452267) (lf 9371954881531346681884) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8486367067296275890234) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 9150639028225121796196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675913) (lf 1116991672695062580) (lf 7453277327278972731424) (lf 1543675913)) (node (lf 8120606761) (lf 8412634124301227360296) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 8634040102376557953088) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130777) (lf 1130517865746268182) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966579351) (lf 1080981567642140758) (lf 8781560015069509140550) (lf 14966579351)) (node (lf 954875284410613892) (lf 1035922479140896812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709555343520) (lf 1144040757645852744) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244331) (lf 1130525566220091472) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756683911430455428) (lf 3391851) (lf 8191327221019652587528) (lf 756683911430455428)) (node (lf 1400875) (lf 864776895194464284) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 954862083089530932) (lf 6375989319) (lf 6375989319)) (node (lf 9224435015574619766954) (lf 9150593984532266614870) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5436219409) (lf 864783496760524840) (lf 8781623037976501747732) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 7895981175048344272936) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775720983) (lf 9150539925943575281722) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057660081) (lf 1130485978969063432) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 729097) (lf 963875882433953856) (lf 7453277330577507614758) (lf 729097)) (node (lf 12953542831) (lf 9371909852132142661672) (lf 12953542831) (lf 12953542831)) (node (lf 745549) (lf 9371954901322555981888) (lf 745549) (lf 745549)) (node (lf 1148555360443678942) (lf 1130494776672829472) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 864779649745649808) (lf 139647037456474) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 8486466138791496826924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 195719848542276) (lf 9150548943038434689100) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522869) (lf 7231790284410349322248) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 6272613635771236352008) (lf 1335429)) (node (lf 15369347235) (lf 1117019160485757030) (lf 15369347235) (lf 15369347235)) (node (lf 58829979623499) (lf 9150638997438796218412) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911075) (lf 9372062994310682837068) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 3252619) (lf 7305604284502109274124) (lf 112711552868493)) (node (lf 26941055131661) (lf 8486421093999130017820) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 1080962874132348980) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 1080989262411497562) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 94567060422700) (lf 7453367393773962166294) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 9371756729744811786280) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976533143) (lf 963875879145504832) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 1130496974353940492) (lf 2056371) (lf 2056371))) (node (node (lf 2214830107) (lf 123154362794056) (lf 7305703380186586021930) (lf 2214830107)) (node (lf 5033746499) (lf 9150638995239772962856) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 1144026463994478664) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 1130511270018580522) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 7305676339897124077576) (lf 4630618117)) (node (lf 1026919682631024772) (lf 756690505345335324) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 44535388921925) (lf 8265006135112823734324) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023721) (lf 8412724220483030745172) (lf 15504023721) (lf 15504023721))) (node (node (lf 647199) (lf 9060286475) (lf 8781541968785162420236) (lf 647199)) (node (lf 3288719403) (lf 1008892084881145884) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 9371981916323250487348) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735727) (lf 9371972933313251541088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954848892909928580) (lf 963869285364187188) (lf 7969714100451206758426) (lf 954848892909928580)) (node (lf 12148170901) (lf 8855301938875533361192) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 7896161332227578953792) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 1103492969312894996) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612447) (lf 1008922873824018516) (lf 7453376415266868084784) (lf 6375612447)) (node (lf 55531042054213) (lf 9371783753541599313964) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 128649974726728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 1130517868833275972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3375461) (lf 8781532959386884407304) (lf 1237127)) (node (lf 2751782921) (lf 8264952078723155656732) (lf 2751782921) (lf 2751782921)) (node (lf 936861435992506508) (lf 1116991671688036404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545429098570) (lf 9150666041026793046100) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 1053928084040663068) (lf 7969741118750436147220) (lf 1695919)) (node (lf 1450033) (lf 8855473069064303984668) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 102260621770810) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713616) (lf 9150639029324633423974) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 270359) (lf 864793392096739386) (lf 7674737335355692335136) (lf 270359)) (node (lf 991297) (lf 954855486019764264) (lf 991297) (lf 991297)) (node (lf 123159866687700) (lf 1008911876090445888) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056379) (lf 1130491477735243802) (lf 2056379) (lf 2056379))) (node (node (lf 4362346525) (lf 123154631229530) (lf 8781650087062056714310) (lf 4362346525)) (node (lf 1630279) (lf 9150503889449974857772) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 1117024657037197384) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 1130534363252768862) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3162479) (lf 5903624713299868942348) (lf 1138699)) (node (lf 58827831861283) (lf 864776896402423836) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 8634031088580233429044) (lf 14027448519) (lf 14027448519)) (node (lf 15906726093) (lf 8855473100950141190230) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 1008898684568207400) (lf 7453205264187376533526) (lf 14026940557)) (node (lf 106114751783081) (lf 8633850937998068514856) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038939215151174) (lf 1053944574500356154) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 1130496974085505032) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 1026926277217255488) (lf 7453367402570055188518) (lf 50029859676187)) (node (lf 1581215) (lf 1053934678895706152) (lf 1581215) (lf 1581215)) (node (lf 794653) (lf 8855473088855513284672) (lf 794653) (lf 794653)) (node (lf 3252619) (lf 1130514567882424352) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453062800) (lf 1035951066443415563) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453701) (lf 1026915279752085548) (lf 44535120453701) (lf 44535120453701)) (node (lf 23891583044) (lf 1053954470105006156) (lf 23891583044) (lf 23891583044)) (node (lf 3277113) (lf 7969660047360073564168) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7231799291609604079624) (lf 548869)) (node (lf 1466531) (lf 1144037459715145824) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1144008871808548908) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 8486511192379956658252) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 3375473) (lf 7305577262904345001996) (lf 1155211)) (node (lf 102816082665643) (lf 918820090991411228) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 8265105214304626065460) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 9150666042126304673878) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 1053934678895296519) (lf 7674593214670058078230) (lf 14027071633)) (node (lf 132503030833321) (lf 810740296735686696) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 8634112156672061128762) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 1130514566271811592) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 1080969473014235200) (lf 7674737338654227218470) (lf 85232590957989897410068490)) (node (lf 2089135) (lf 8486511172588747358248) (lf 2089135) (lf 2089135)) (node (lf 1826911) (lf 9371999937318829768768) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 1130496976098770982) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3162443) (lf 7674566185375712411656) (lf 1204363)) (node (lf 12148088965) (lf 1117021359777448042) (lf 12148088965) (lf 12148088965)) (node (lf 99740291233317385788735498) (lf 7084387492795500675124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 8634040113371674230868) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 3473785) (lf 7453232280287582666764) (lf 7526974222789667537028)) (node (lf 11879686315) (lf 954848888949997596) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298487312) (lf 8634085131775761973300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332567638062) (lf 1117019159478976602) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3557007381) (lf 1080958477897957420) (lf 8191246163922941165590) (lf 3557007381)) (node (lf 1482931) (lf 8855274917277769089064) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 1053947873035092032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 1130525561656688652) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 136348502523976) (lf 7674728333653995716650) (lf 88521223397517)) (node (lf 13624729795) (lf 7084360466799689891884) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 1053958868151468104) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 1130522265135022122) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 7231916385199915925512) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 7527046286976412385308) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5167996941) (lf 9150449850652492824628) (lf 5167996941) (lf 5167996941)) (node (lf 16175112361) (lf 9371954912317672259668) (lf 16175112361) (lf 16175112361))) (node (node (lf 1302673) (lf 864776899422322716) (lf 8191327223218675843084) (lf 1302673)) (node (lf 7449468967) (lf 1116978477548650524) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9372026952319524274228) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 8855491120846208843872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659603) (lf 1026919680147488820) (lf 8781397861293667696666) (lf 5838659603)) (node (lf 2023591) (lf 92365017120808) (lf 2023591) (lf 2023591)) (node (lf 5973385289) (lf 8634031095177303195712) (lf 5973385289) (lf 5973385289)) (node (lf 17114783959) (lf 1130534358286712852) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 8191264192615101841456) (lf 10805829783)) (node (lf 117111747289283) (lf 8265006130714777223212) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 1053965465221333064) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 1130522267014070342) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2751602697) (lf 3539301) (lf 7674755336560062316552) (lf 2751602697)) (node (lf 1384615) (lf 9150395794262824747036) (lf 1384615) (lf 1384615)) (node (lf 5436465227) (lf 8265060178308352278580) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 1035945568885227606) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 774711497837576199) (lf 7453367392674450538516) (lf 3288473613)) (node (lf 62125695672337) (lf 9150666010240467468316) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 8265060181606887161914) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 9150666053121420951658) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214764553) (lf 1053944574500093963) (lf 8781587015776552484896) (lf 2214764553)) (node (lf 172627285327898) (lf 9150539916047970631720) (lf 172627285327898) (lf 172627285327898)) (node (lf 6376087627) (lf 1116998268757950528) (lf 6376087627) (lf 6376087627)) (node (lf 1720444884563640414) (lf 1130512368456482842) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 106113677910173) (lf 128649974726663) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821732469624815622) (lf 8412670155297269645356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772475619) (lf 8412670172889455689804) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7305541231908302716936) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7969669054559328321544) (lf 286739)) (node (lf 15235080355) (lf 1080989264223535204) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 9150611975841031946284) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365639) (lf 9371954907919625748556) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3482023) (lf 8191020978444014092300) (lf 1155085)) (node (lf 129204361715875) (lf 1053928081825792028) (lf 129204361715875) (lf 129204361715875)) (node (lf 8781650092566125297862) (lf 8855401024664405458996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1035951066443415642) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1080956278606266408) (lf 7453250300183650320406) (lf 1812127763)) (node (lf 106114751733905) (lf 810740297943646248) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110881943) (lf 8855491099955487916090) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 1130534357481406472) (lf 2007219) (lf 2007219))) (node (node (lf 711654513434574986) (lf 112159514787912) (lf 7969903258232626429990) (lf 711654513434574986)) (node (lf 4362477601) (lf 9371954888128416448552) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001951) (lf 954875276826345544) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 1103492970520854566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3293515) (lf 7305658325498614562824) (lf 1597587)) (node (lf 15369412781) (lf 1144050653854679160) (lf 15369412781) (lf 15369412781)) (node (lf 1053955576194228418) (lf 9150422829054728552500) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407143526599) (lf 1008922871206723668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 3359103) (lf 7453277316283856453644) (lf 139275)) (node (lf 15906218155) (lf 8855392004271011168284) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353743) (lf 8634103146174271488052) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1144042956669141082) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 1144008872412823596) (lf 7969930271034297679894) (lf 117108525670547)) (node (lf 1532083) (lf 7822284270745919422504) (lf 1532083) (lf 1532083)) (node (lf 48934106603593) (lf 7822338327135587500096) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 1130491477332590612) (lf 2023543) (lf 2023543))) (node (node (lf 87971467575444) (lf 112159514902604) (lf 7674755355251759988778) (lf 87971467575444)) (node (lf 15235375299) (lf 810742496966901804) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 1008923970718318664) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 1103492971191943216) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3178845) (lf 7969786148149640167432) (lf 13221666949)) (node (lf 15503532199) (lf 8486276978811053899804) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 963869282075738164) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664420122792) (lf 8634112170965712289876) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1433739) (lf 954848891969896476) (lf 7674521155976508391444) (lf 1433739)) (node (lf 16040468655) (lf 8634085118581622439964) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7896071256936496496698) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762366017710) (lf 9372026976508780085344) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429708439) (lf 1053941277911760948) (lf 8781587012478017601562) (lf 14429708439)) (node (lf 532533) (lf 7822338313941447966760) (lf 532533) (lf 532533)) (node (lf 8120967257) (lf 963875879414054976) (lf 8120967257) (lf 8120967257)) (node (lf 2023639) (lf 1130500273559961622) (lf 2023639) (lf 2023639))) (node (node (lf 1302683) (lf 1026938372113596502) (lf 7969885260326791331908) (lf 1302683)) (node (lf 117111747289221) (lf 954857684640268332) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 1117018059967332424) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522857) (lf 1130522267282505802) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 7969930263337716285448) (lf 79791760605864921497911300)) (node (lf 1450153) (lf 8264979100320919928860) (lf 1450153) (lf 1450153)) (node (lf 5302214727) (lf 9150503893848021368884) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498250) (lf 1144031961552732246) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957257) (lf 810740300963545128) (lf 7969903248337021779988) (lf 5435957257)) (node (lf 91882494649641645491191848) (lf 7084324435803647606824) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098995421161226388) (lf 7896161328929044070458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507191877809) (lf 1130480481410842632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 270345) (lf 105562176553024) (lf 8191120071929467584550) (lf 270345)) (node (lf 12550758555) (lf 8412679160297501147176) (lf 12550758555) (lf 12550758555)) (node (lf 12765570287405265141786) (lf 8634085138372831739968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310388959) (lf 1130522264061280282) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123705863938193) (lf 136347495645191) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 9371900847131911159852) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 9371900864724097204300) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 5534689829625983565832) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7305604282303086018568) (lf 1106053)) (node (lf 12148088995) (lf 1053968765702455398) (lf 12148088995) (lf 12148088995)) (node (lf 12101460473106039095304) (lf 9150620983040286703660) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13208400242012121219142) (lf 9150611993433217990732) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 7674521151578461880332) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 918820091930968092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1026919677798596660) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 1144037459110920282) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 864785695515344940) (lf 7969786155846221561878) (lf 14161191059)) (node (lf 7084346957107568115856) (lf 8633886966795087544360) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1130488178260787212) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 117657073008712) (lf 8781587019075087368230) (lf 1286173)) (node (lf 1597507) (lf 8855473075661373751336) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1026932871938015304) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 1130525563401519142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3211601) (lf 8781397851398063046664) (lf 872488965)) (node (lf 1026919682631073954) (lf 7084306414808068325404) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1053954476615417994) (lf 7822284277342989189172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870067985174806694) (lf 1080980466318393428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 3473791) (lf 8781532961585907662860) (lf 253963)) (node (lf 15906218125) (lf 8265105201110486532124) (lf 15906218125) (lf 15906218125)) (node (lf 132506252353681) (lf 8634112153373526245428) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058063) (lf 8486529217773582450784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 98965106786356) (lf 8781623039076013375510) (lf 117110136348821)) (node (lf 12550824083) (lf 8412580081105698816040) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 8412634137495366893632) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 1103478675661520916) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1053954472319729740) (lf 8191327239711350259754) (lf 1302559)) (node (lf 55530236715075) (lf 837764094731173932) (lf 55530236715075) (lf 55530236715075)) (node (lf 1144036915261587614) (lf 1144031961552699464) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195163) (lf 1130525564072607792) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3342687) (lf 7674728314962298044424) (lf 319495)) (node (lf 1384489) (lf 7822230220953321111580) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1035926877187407924) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355549839528) (lf 8855491114249139077204) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 7453205263087864905748) (lf 1695879)) (node (lf 1433767) (lf 9150611967044938924060) (lf 1433767) (lf 1433767)) (node (lf 963886882651390098) (lf 9150449853951027707962) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9372022478413690945710) (lf 9150666049822886068324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 188437) (lf 1116991672963498036) (lf 7305793446681575456800) (lf 188437)) (node (lf 991285) (lf 8855355982071061905448) (lf 991285) (lf 991285)) (node (lf 136904298930391) (lf 8855401031261475225664) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 1130522263792844822) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1826975) (lf 1117010364392734806) (lf 7969930297422576746566) (lf 1826975)) (node (lf 1026932878448541828) (lf 1116987273641525292) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 1080992560946430024) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 1130534362313244752) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92368171745412) (lf 3441003) (lf 8781623031379431981064) (lf 92368171745412)) (node (lf 32438747504683) (lf 7527136358968959959068) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 8265096207105371308084) (lf 7449731143) (lf 7449731143)) (node (lf 9224444022773874507946) (lf 8486529212276024311894) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 9731940489) (lf 92368037019688) (lf 7453178242589612261398) (lf 9731940489)) (node (lf 97318524526761) (lf 774711500924616744) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 963872580879171642) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174948529) (lf 1130488177992351752) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573015638220111880) (lf 105562176700480) (lf 7969786164642314584102) (lf 10330573015638220111880)) (node (lf 12953542815) (lf 1008898681950912552) (lf 12953542815) (lf 12953542815)) (node (lf 745501) (lf 8855464081656258527296) (lf 745501) (lf 745501)) (node (lf 3187075) (lf 1130496975696117792) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837821505680) (lf 139647305891930) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 23891583074) (lf 1008918473160212556) (lf 23891583074) (lf 23891583074)) (node (lf 3178809) (lf 7305577260705321746440) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 6493974564656153624584) (lf 1597573)) (node (lf 15369412771) (lf 1117019159478976523) (lf 15369412771) (lf 15369412771)) (node (lf 58829979639883) (lf 9371999926323713490988) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504007367) (lf 963886874530332756) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293049477) (lf 3375481) (lf 7453178237092054122508) (lf 95118293049477)) (node (lf 164929965760554) (lf 8633995046589074866204) (lf 164929965760554) (lf 164929965760554)) (node (lf 62127843385361) (lf 1116991671688183860) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324327) (lf 1117018059967332442) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 94567328858156) (lf 7674728322658879438870) (lf 12013756563)) (node (lf 8855301943827497287824) (lf 837761895707918376) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804653068439) (lf 105559156654144) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 1130500272888872972) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 123154631229512) (lf 7453277332776530870314) (lf 15944730714125)) (node (lf 13356277955) (lf 9371999924124690235432) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 963886874261880904) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244301) (lf 1130512369530224682) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 7453250292487068925960) (lf 9463472261)) (node (lf 1026919682631073924) (lf 8264898035527627112476) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 5436448843) (lf 8412580087702768582708) (lf 5436448843) (lf 5436448843)) (node (lf 16712081639) (lf 8486511196778003169364) (lf 16712081639) (lf 16712081639))) (node (node (lf 647215) (lf 774704907143184412) (lf 7674755338759085572108) (lf 647215)) (node (lf 3288719399) (lf 1026906483659063324) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 8855491096656953032756) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773485287) (lf 8634112177562782056544) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954862087519248530) (lf 98965375369268) (lf 6272640667264605274138) (lf 954862087519248530)) (node (lf 134152566751380) (lf 9150449844055423057960) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287332425) (lf 954868680159297600) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 1130514567077117972) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 1026937272601968724) (lf 7674737344151785357360) (lf 2080595991)) (node (lf 46734143692805) (lf 864785691287486508) (lf 46734143692805) (lf 46734143692805)) (node (lf 53332689952801) (lf 131948912263240) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1130525565414785092) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7453376393276635529224) (lf 1368199)) (node (lf 3288670217) (lf 8412526031313100505116) (lf 3288670217) (lf 3288670217)) (node (lf 1062963875027697804) (lf 1144013269854912564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1630363545429098538) (lf 9372026969911710318676) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 1080949681804935196) (lf 7453250299084138692628) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 9150620974244193681436) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544182333624451366932) (lf 1035930175722291258) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 202317723713584) (lf 9371999958209550696550) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5972959255) (lf 102263910105146) (lf 7674755349754201849888) (lf 5972959255)) (node (lf 991273) (lf 8265096200508301541416) (lf 991273) (lf 991273)) (node (lf 1117015867454570708) (lf 1026926274868363328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056429) (lf 1130494776270176282) (lf 2056429) (lf 2056429))) (node (node (lf 6509830173) (lf 125353386082394) (lf 7969930299621600002122) (lf 6509830173)) (node (lf 56630151028807) (lf 9371864818334892130348) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 1144046255204073544) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 5460866824533992112136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106507) (lf 3244399) (lf 6124985642184786214924) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8265006121918684200988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 8855392017465150701620) (lf 14966989007) (lf 14966989007)) (node (lf 15906726061) (lf 9150621006130030886998) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 1026913083346157608) (lf 7674566193072293806102) (lf 10805715081)) (node (lf 132503030849705) (lf 8855211866882985787432) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151126) (lf 1116994970223067194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 1130500272620437512) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 1026926277485690944) (lf 7674728331454972461094) (lf 50031738724379)) (node (lf 2089153) (lf 1080956277062582312) (lf 2089153) (lf 2089153)) (node (lf 696397) (lf 9150620994035402981440) (lf 696397) (lf 696397)) (node (lf 3285391) (lf 1130517866417356832) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 1080987064931844192) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1035922479141044268) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789637) (lf 1080976068271882316) (lf 15369789637) (lf 15369789637)) (node (lf 3359035) (lf 8191020976244990836744) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 7305586267904576503816) (lf 286727)) (node (lf 1859747) (lf 1035953265466703883) (lf 1859747) (lf 1859747)) (node (lf 48933703852101) (lf 8412724198492798189612) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876165) (lf 8634085144969901506636) (lf 1876165) (lf 1876165))) (node (node (lf 1269899) (lf 3408241) (lf 7453151215494289850380) (lf 1269899)) (node (lf 129204361732267) (lf 954848888547246108) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 8412679166894570913844) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 9372026971011221946454) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1053934680841994280) (lf 7969741119849947774998) (lf 14027202705)) (node (lf 106114751766673) (lf 7527082322370501181480) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748119) (lf 8855473085556978401338) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 1130517864806744072) (lf 2056437) (lf 2056437))) (node (node (lf 102815008792731) (lf 1116998269764829248) (lf 7969885243834116915238) (lf 102815008792731)) (node (lf 2089119) (lf 8634085125178692206632) (lf 2089119) (lf 2089119)) (node (lf 53332690034775) (lf 9150666030031676768320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 1130500274633703462) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3195211) (lf 7969714090555602108424) (lf 1335435)) (node (lf 15369412777) (lf 1144042957541720170) (lf 15369412777) (lf 15369412777)) (node (lf 113813212455107) (lf 837768492777685044) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781959) (lf 8855401042256591503444) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 8781397853597086302220) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 8855446060660679245876) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110621361578709332299202606) (lf 1144040757645852762) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704491029) (lf 1116987274648551468) (lf 7674755344256643710998) (lf 5704491029)) (node (lf 12550840499) (lf 9371783751342576058408) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 1080969471201968192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 1130534357749841932) (lf 2007269) (lf 2007269))) (node (node (lf 86322065875085) (lf 139647037456456) (lf 7453376411968333201450) (lf 86322065875085)) (node (lf 14161600707) (lf 810742495758942252) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 1080980466318344264) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 1130525563669954602) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3490135) (lf 7305703361494888349704) (lf 1155205)) (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 9371810779537410097204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711983273) (lf 8855464092651374805076) (lf 16711983273) (lf 16711983273))) (node (node (lf 1433745) (lf 85770967253020) (lf 5903633724897170210836) (lf 1433745)) (node (lf 11879702699) (lf 1144000075715526684) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 9372062981116543303732) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452495) (lf 9150639026026098540640) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5838725143) (lf 1026919680415924276) (lf 7453250302382673575962) (lf 5838725143)) (node (lf 2023575) (lf 1008898681950765096) (lf 2023575) (lf 2023575)) (node (lf 8120901717) (lf 8855392024062220468288) (lf 8120901717) (lf 8120901717)) (node (lf 2089207) (lf 1130488178931875862) (lf 2089207) (lf 2089207))) (node (node (lf 1319071) (lf 1144030862645379156) (lf 8781587024572645507120) (lf 1319071)) (node (lf 125907840311491) (lf 8486367059599694495788) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 1117015860944044104) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 1130525565549002822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899086345) (lf 3359079) (lf 7969903241739952013320) (lf 4899086345)) (node (lf 11879653543) (lf 9371756723147742019612) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 8412634130898297126964) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 1053959967663145046) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 774711503944515624) (lf 7674728321559367811092) (lf 5435957261)) (node (lf 62126769446953) (lf 9372062967922403770396) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109380) (lf 8486421110491804434490) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107185) (lf 9372026982006338224234) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 270357) (lf 1053944576715079738) (lf 8191327234213792120864) (lf 270357)) (node (lf 1414162721943142426) (lf 9371900844932887904296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087579) (lf 1144019866924826688) (lf 6376087579) (lf 6376087579)) (node (lf 210015244697710) (lf 1103492969715548186) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 123705863954589) (lf 128652189450330) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 8486457131592242069548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 8486457149184428113996) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 7453115184498247565320) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 8191029983444245594120) (lf 548883)) (node (lf 12013887651) (lf 1117018061242564708) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095364) (lf 9371972904725949218860) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61029808365607) (lf 8486529206778466173004) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 3506545) (lf 8781316788803793485836) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1116978477548503068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9150548929844295155764) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 1053965465221333082) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 1116985075625295912) (lf 7674611229068567592982) (lf 10134659219)) (node (lf 132504104607913) (lf 8264952085320225423400) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804250415303) (lf 9371999934020294885434) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 1103463281961631756) (lf 2056439) (lf 2056439))) (node (node (lf 837756402579759242) (lf 116557292929096) (lf 8191264187117543702566) (lf 837756402579759242)) (node (lf 175926222913568) (lf 9150611973642008690728) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701855) (lf 963882476215304264) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 1130514568285077542) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3342667) (lf 7453232278088559411208) (lf 1597603)) (node (lf 15369347205) (lf 1144050654123114616) (lf 15369347205) (lf 15369347205)) (node (lf 927853687049044106) (lf 9371783757939645825076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 127008828350631) (lf 1026937269984641108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3383707) (lf 7674638245168773726220) (lf 253969)) (node (lf 11879686285) (lf 9150539909450900865052) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353741) (lf 8855464075059188760628) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 1117024657037197402) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 1144008872681259052) (lf 8191291199919214952470) (lf 117110136283283)) (node (lf 1466531) (lf 7896071247040891846696) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 7896125303430559924288) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 1103473178103300116) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971467575436) (lf 1008918476045942860) (lf 7969903260431649685546) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 8264952087519248678956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621446814) (lf 1026938369496236104) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 1130514568956166192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3211615) (lf 8781442887394336833544) (lf 1613957)) (node (lf 15503515811) (lf 9150359765465805717532) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 98962086887476) (lf 130305886871749) (lf 130305886871749)) (node (lf 131956832239784) (lf 8855473099850629562452) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1695883) (lf 954848892238331932) (lf 7969669061156398088212) (lf 1695883)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 864793389076840506) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 9372063005305799114848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963857191810515078) (lf 1053941278180196404) (lf 7453232291282698944544) (lf 963857191810515078)) (node (lf 8120705077) (lf 918826689000734760) (lf 8120705077) (lf 8120705077)) (node (lf 8120901705) (lf 8265105220901695832128) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1130512368188047382) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 1035945568885194763) (lf 7969930296323065118788) (lf 14966579355)) (node (lf 125907840311429) (lf 94564040376364) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709957996704) (lf 1053968763756265544) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162411) (lf 1130525565817438282) (lf 3162411) (lf 3162411)))) (node (node (node (lf 756683911430455428) (lf 3506535) (lf 8191291192222633558024) (lf 756683911430455428)) (node (lf 1384585) (lf 8633913981795782049820) (lf 1384585) (lf 1384585)) (node (lf 6375989323) (lf 9371864822732938641460) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234498218) (lf 8486511197877514797142) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288604689) (lf 810740301231980584) (lf 8191264177221939052564) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 774711499716657192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070629994644) (lf 954865381624414266) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16175177937) (lf 1103463281693196296) (lf 16175177937) (lf 16175177937))) (node (node (lf 5972959241) (lf 918839886160166976) (lf 8781415882289246978086) (lf 5972959241)) (node (lf 1126002723126591642) (lf 8634040089182418419752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794715) (lf 8855446067257749012544) (lf 794715) (lf 794715)) (node (lf 17114783983) (lf 1130525562596212762) (lf 17114783983) (lf 17114783983))) (node (node (lf 123708011454621) (lf 136348502523994) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023109831) (lf 963864884297777196) (lf 127008023109831) (lf 127008023109831)) (node (lf 8634112179769926238370) (lf 963882476483821644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 5903624711100845686792) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7453178234893030866952) (lf 1138821)) (node (lf 15369314467) (lf 1053968763756265483) (lf 15369314467) (lf 15369314467)) (node (lf 12101460473106039078920) (lf 9371981911925203976236) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219110) (lf 9150621000632472748108) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293082253) (lf 3473779) (lf 7969669056758351577100) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 8265060165114212745244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 1035926877187555380) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 1035953265466703962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 94567328710700) (lf 8781442895090918227990) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 8855247895680004816936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976631447) (lf 918839882200711232) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 1130491476795719692) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236565) (lf 9060433992) (lf 8191327237512327004198) (lf 18143888236565)) (node (lf 4765294659) (lf 9371981909726180720680) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 1053954470104891464) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 1130534359494672422) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 6494019600652427411464) (lf 4630585349)) (node (lf 1026915284316078212) (lf 7527028272577902870556) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1053955576127045770) (lf 7896071253637961613364) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175128805) (lf 1117009263874228308) (lf 16175128805) (lf 16175128805))) (node (node (lf 253959) (lf 3506559) (lf 7453376395475658784780) (lf 253959)) (node (lf 1062946280693907596) (lf 8855401011470265925660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670284) (lf 8855473082258443518004) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058031) (lf 8855464099248444571744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 6272613645666841002010) (lf 117110136283269)) (node (lf 1482805) (lf 8486367057400671240232) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 8633995066380284166208) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 1130500273425743892) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 1117004866834595916) (lf 7305793455477668479024) (lf 2214846491)) (node (lf 46734412161093) (lf 8486340038001930223660) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 123151745499208) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 1130534360165761072) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3490145) (lf 7969876220142187741192) (lf 581639)) (node (lf 3288670247) (lf 7896017197248293535772) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1053941275965325364) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 9150639019429028773972) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 7969714097152671875092) (lf 1433759)) (node (lf 16040452263) (lf 9371972895929856196636) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9371810782835944980538) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 9372063007504822370404) (lf 1974385) (lf 1974385))) (node (node (lf 5972877333) (lf 1144013270459334708) (lf 7674728328156437577760) (lf 5972877333)) (node (lf 532521) (lf 9150503887250951602216) (lf 532521) (lf 532521)) (node (lf 136904298930389) (lf 9150548936441364922432) (lf 136904298930389) (lf 136904298930389)) (node (lf 2089211) (lf 1130525562327777302) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1144031962157006934) (lf 8781587036667273412678) (lf 1318945)) (node (lf 1026937276495052932) (lf 1144008871808401452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 1117021358502264904) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 1130525566756962392) (lf 3375405) (lf 3375405)))) (node (node (node (lf 92368641532038) (lf 3457387) (lf 5534689831825006821388) (lf 92368641532038)) (node (lf 58827831877675) (lf 7822284264148849655836) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8412670159695316156468) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 8855464093750886432854) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 92368305455144) (lf 7231844335302459260950) (lf 10805715085)) (node (lf 106114751783085) (lf 8264916056523206393896) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 1008908577555562554) (lf 52232641470487) (lf 52232641470487)) (node (lf 1085498367919390896) (lf 1130491476527284232) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 105562445135936) (lf 8781442903887011250214) (lf 1269787)) (node (lf 17114341563) (lf 1026913080728829992) (lf 17114341563) (lf 17114341563)) (node (lf 794709) (lf 9150611986836148224064) (lf 794709) (lf 794709)) (node (lf 3195139) (lf 1130500274231050272) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079196) (lf 1026943869403299936) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035945575865442438) (lf 9371909854331165917228) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 195719848542276) (lf 1026932871938129996) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211577) (lf 7453151213295266594824) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 7231844327605877866504) (lf 1204359)) (node (lf 12148121769) (lf 1144040757645852683) (lf 12148121769) (lf 12148121769)) (node (lf 99739700883462732043010058) (lf 9150666019036560490540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007335) (lf 8265105231896812109908) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 3408249) (lf 7969687071156861091852) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 8855355975473992138780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298487368) (lf 1144013269855060020) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 61030076833871) (lf 1144039658134208602) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 1035922479140667403) (lf 7969876227838769135638) (lf 14161240211)) (node (lf 8855301943827363070096) (lf 8264979106917989695528) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804116066455) (lf 1008911876090298432) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 1130512367516958732) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 125353654517832) (lf 7969786166841337839658) (lf 18143888187405)) (node (lf 13624713411) (lf 9150666016837537234984) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 116554273030216) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293453) (lf 1103492970789290026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 7674611221371986198536) (lf 10000343173)) (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8486367063997741006900) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175128745) (lf 8634085149367948017748) (lf 16175128745) (lf 16175128745))) (node (node (lf 81605370723245044590002182) (lf 810733703893778460) (lf 7969903243938975268876) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1035913683048022044) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 9150639001836842729524) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 131407411994831) (lf 8855473106447699329120) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087049461892) (lf 1008905281637974068) (lf 7231871359099246788634) (lf 954862087049461892)) (node (lf 1466535) (lf 9371810772940340330536) (lf 1466535) (lf 1466535)) (node (lf 66526963769429) (lf 8265096213702441074752) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1103496267847827476) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 1035944469373550603) (lf 8781541988576371720240) (lf 6375596059)) (node (lf 55530236715013) (lf 7822284272944942678060) (lf 55530236715013) (lf 55530236715013)) (node (lf 6510223393) (lf 136347495645256) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 1130534361507938372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3424613) (lf 7674737322161552801800) (lf 1630343)) (node (lf 1333091880732508168) (lf 8486313007608072929308) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062962225558880396) (lf 7822338320538517733428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1630363545428901930) (lf 9372062998708729348180) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 7453277320681902964756) (lf 1187857)) (node (lf 35737416605737) (lf 8855491083462813499420) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 1053944574500208698) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792661942320) (lf 9150666050922397696102) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 188425) (lf 1008908580172857402) (lf 7969903254934091546656) (lf 188425)) (node (lf 1405189058732654632) (lf 8412670153098246389800) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136354006221012) (lf 1035933474257322048) (lf 136354006221012) (lf 136354006221012)) (node (lf 2007277) (lf 1130496975293464602) (lf 2007277) (lf 2007277))) (node (node (lf 6509830161) (lf 125353654517850) (lf 8191291228506517274698) (lf 6509830161)) (node (lf 56630687899719) (lf 7896161321232462676012) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 1144050653250650184) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 5534653800828964536328) (lf 3522861) (lf 3522861)))) (node (node (node (lf 221195) (lf 3285391) (lf 6272559594774731063308) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 9150539922645040398388) (lf 16040730831) (lf 16040730831)) (node (lf 16175177957) (lf 9371981935014948159574) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 1035920282332479528) (lf 7969714098252183502870) (lf 11879456905)) (node (lf 132504104607919) (lf 9150359772062875484200) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 1144016568389943354) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811059) (lf 1130511267736879112) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1035933476472012864) (lf 7969876236634862157862) (lf 50031738740763)) (node (lf 1532079) (lf 1116985074618417192) (lf 1532079) (lf 1532079)) (node (lf 696349) (lf 9371981922920320254016) (lf 696349) (lf 696349)) (node (lf 3293443) (lf 1130522264463933472) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 1080987065200279648) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1053936877918961708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876195) (lf 1117004865827717196) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 5682272789415183171592) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c0db81b91ee23d6494bc08718353efe3ad81b50eae09540ab8389071602e405a80af0eb20b6c17583930fc21f8c3ba87790f7e20443cd9297019e0a4c7df8fa91fb611f42418fd51fa24a7c7cb83431eb206f47b8818f034606947a28f27087e00e404a529f817202dc94ec1ff04814a5e0da80bb017202dc3ab92971ee206f40df8f591fb60d0c2da92051f2e13c4286851b1faa09047ec8fc9002210041f05297836a1d5c04392971f7e16c47ed4157836a02e405b80b5015e1d6c3ab80cd01b60b5416582d11f7e3e5c7db8fa91fb607fc2da85b104821efc3e087750ef21f843e882eb04fa4a747b88193022e04447ac8f4503723e0c0ab85c51fb14a763878707037a05fc7ac850d0eaa0d6c60152978eb6063c0c981ef022e3e0c0dc8f589f7f1d6c0e081bf1eb23dc460dc11703252f7617587e7817e1f8445387a08f7b1d6407982eb0fc21dd43d080bf08ca119c3c4477d8eb61d5c07782eb0fc21f9c3ba877d0f421ef405f88ad1fb616c42db81e3032a2f6c0c78f7090573dc47c18bdb115a01fc3ad87590ad62ffc5da82791492060c0d781ad0f6a1edc02280a70ef21df421c87a31056107c05f839901e23efc2298fd497b706540cb81991e8a3c9c577c045014522b63ac847308de1e267e492431fa112fe25f876680eb016403a43cf879e191c3c48f0d1117016494e4789879e1d643ab86430c721e2457e8aef16022be494b8afa8f13096c7cb878780ba0b5460746178f12222a1e7c3cf0eae308c3ac8c1b17aa2f6c786929f15fe22b431b8c150bb61cd430b886b0f0e22cc3b346178c2a2f7430b48ad95fe1d5c6118c1f04ba3edc36e82cb0632221408181070f1a3f54456849b0ed6302c2c285cea53f191431d8c1f182a4a5e2ed87350ece22b4459878d0f0e221443586db080618525edc927008201d41388fb7243e3e0c1c9838d17910f3e5ed85290eae4a4c49683cf0e62305c31d8b01252e3c3494ec04100e94a6e06380ff25330e4c1c452978eae01ac5eb43cf97b614a4949875717ae1d6460e892d0eba1d4444e878d10ce0f3c61086450c6e2c0460b85db0c2a185c5ee8f0d252e123c1fd86f71f7e03fc0218072a52f3c347ea8101252b01040394bdd880609647ea86f51f6d0f3e5ed85290ea222843c38889113a1e34949875717ae24b436e86db05b6125c5ee9295182e18ec58082e717960f3c786840304b23f243158f96879f123c3ac929724863f241fd8fbf07260f3c90f52978eba116422e83cf251d4a56247887110ce1d5c5eb8759183a24b43ae85db0c2a196c20183fb08323c347df845d008603d403852938e5e1d9c944d1ef0ea149fe9098fb697b74a243ac927f17b6306a948c01d005e08ca5edd2891fb21d5c5ea8c2317b6307c3228637182a1cd42ed929111661e1c4358615080a10041fe8f0d1faa3efc0219206a5231d5c3b38c2297b74a24601875718461c643878bdb0db622143c68871115a1dac3b385850b221be45fa865b0a4615ac0e8814b250e3dc25edc92717aa3f643ae8759091e1004203840d092e126c7e48fbf1e1a2f6c6059243180e010c22e863b251f03d4039528d81fa01ba944d2891fb14a2e2478458a5130d741aa854f174e089c57752878eb64a160438192a507121c2da527982fa3dc2607c20104a5301e1ce920907e6121c2e54bd1980e30343ab8c0f0e5e1d9c456878d113a49e47ec854f17a14a0638d870f069149e63ab8c0f0e5e14a43a84c07980e2fec93f855724f149fe38787070ea949f62aa8754a4f71d6c3ac875705b21b5406c8388a4f315c45f2420d8e52154c3aa420b8416083439152778e521d8293ac09908c149ce3988750a4e31cbc3b447ef91561fba936c72b24d949be39c83df09f549b6192833ca4d71d049325269840a00c2933c7250996154c09a84e8980f301c2b78bfaa4cb1c943aa47b388fa1bd406e810507251e2e3c587b2909322bc4244841915e2102931c31305fe0372930c6e30ec1497e015802d0bdd497604c81ed035d496e0f58099035d496638b87090ec1495e168828ea4ab0b3c14852538d0a0f2c22c52518eca12fe36d88ad115e221225bc4b7019212fa927c72709cd49361b7924b8112080c1688290a493146c28a8120a48f01641378074a48b0cec0898138a487022c24083a5086d49060878138a47f0bbc91ec7bf2477229c3f0436f8eb60dba91cc7570ec1205e06480d903e91ebe40b887f0f5d48de1f992358c3a189c3915233819e03540184205840a081c391523180be12041f8522f81161d64785922d890610da915c059020a01c2914c0fd038a07ca913c48b01b9489608a84d4a4471c4438e8522a44303f40e281f4a43f03f4908521d8eae481490541fb821e04ea0fbc1fb018a07da90dc7250e761d5290cc47d0979485e3ab87590eb6343a90ac6550c9e1cf43aa521380b203fc1358072a42301641378072a41f2044906c8a71065482e782856b1e1547fe045839f23fd482623d85af80be0e741f945ab8b5e03642d5520780b2040403952058392171c901c47d0b61480602c810100e147fe2258479085d47f623d83f0a3f708c410e8030a3f3082414751f7913e47d6455885ca3e71a243b051f1822a047c0d651ef913a47b645788aca3d713342678030a3d30b8c37051e785c60a728f2c4970936382a207c3df081d) (ReplayFast.packedGroup 6 0x59c0b8816d1e8a3f64786803f021e053c2868fdb115a246c48c806f017e095448ecbf10f51246e3ad87572535230e3ad8759010a021c0d788db04ee230a48ccf83079e038c07492aa90573e0c3dec15b1eb11df63ad841d810e063a1e7c71b0e1e016c02e834882af073494340b7914e1e3a01cc03904aa0f3c38d8707016e0cf4025823704023e5c12b825b24fe3c3205bc255016900e601c82ed1f5202043ad87590eae1c3c383815712322ffc5da827b04f2107405b83891786031c06d82d505963e5c7db82410f861dec3d2838d1f061df45f781f906b649f4601477d8eae246c48c84f10b6a3f6c45692ad017d107648e891900720bb47d487590e321c3c06281d503a207340e38fdb1eb23dc4086882b1fa2490c20e40b787160bb47d4875b02ae2ed43ac8bff04f2246c48e8919007202043ab80b7018e036c1658fb70f7a1df47ea8f83240a3f6c45692ad17b902de0ab891d016e306c7b882ed1f521d6c5da875917fe09e413d891b123200e404092b306863f6c7cb88ad04821f043e187790ef61ed441387a5017e037c95780dd07223e0c07180e901e22f6c7938f0d1faa060c01e8479001e029c7e88439083d02de05b871b0e1e0d244958267072524ae7ac837907160bb47d4875b02ae2ed43ac8bff04f2246c48e8919007202043ab87190e1e0e447db87bd1faa48140828fdb01ba11ec20ecfc90a4e13e45f7415782ae0de4495415785da3ea40ab841d0eb61d5c387870707122f2c06380db05963edc958838d1f0624b45fb81f906b649f4611492d8eae24bc60d8f71125a1d6427885b51fb615ac7e88437005a053a958c75b05da3ea40ab841d0eae4a9e1c482d525014a964578892883b1d643ab87190e1e07540e881cd1fb63d647b8856b1fa2490c20e8fc892570bb47d4875b0eae055c5dd8759183a09e413d892f125624b405b803901021c6c38792a5061a0e447c1837b01ba118c1338f970692090460d87c31ee21dec3d280bf01e23f54959847925623f6a952c38b05da3ea43ad875717761d6460e8279125600e40408fb7254a07540e38fdb1f0622b40778bdca54b0e2c1768fa90eb61d5c5dd8759183a09e4495808100723edc3de8fd5125e24b438c870f072648140828fdb01ba22b423d8bdd1f924abc7ac841d8a4e13e45fb42ed8eb61d6411ac0890469055e176838b254a055c01c8757010210747ed92b3018e033406d82b905aa0b2c7cb8fb700aa4a9a959c0810716016c05b83431f2e01540ff82c104821efc3e187750ef61f843d292b31f6e4abc17552b380720c341c88f8325660374231847d017e03c47ea52b39f0602140438f27035e3dc40cc88bc883b0204176838b254a016c0ab8039115a10741a18f9700aa07fc16082410f861dec3d280bf01be4abc1c88f8301c603c47938fd5010a306c06e8f7108f24ac62b58fd0a55f037c02d8fb7255b039407592ab9e4e3c345e8c03d00e110764568759019a036c15c82d50596306c7cb8fb71ee201545ee856b0f7a039420e8fd0889b113421942eda54a055c01c83cf17a21d6c3ac875707120d0c06680db05720b2c1688f9718363edc7d4805503fe09047b880810f7e1f043e187750ef21dec3f087d10f4a09fc2ec82ed1fb622b42b580bf1fa203cc072841d88663f542268f2685db3e5c02a87570e2e1c3c2c285b50a3618d4176838d083a3e0c05f920501e63f52176c055178e1ef417692a98e6a4942953c77d0f7a3e0c9028fd4a54b3d6405b871b0e1e4a941a4522d811648b2952c26302be3c325f8c24115e71e043e34a4783de173a0abc7590e321c3c06280cb01b207540e881cd038e3f6c7b88f830b2216242b58bdb1fa2490c2198527148e2fc40d7844d0b9d02de3ac87570e321c3c5808af502ae02dc0ea81cd1fb63dc42c8856b15e63f449218526816f055c3ad87570e361c3c05b838911cf0b541a4441d915a10743b5865b10e722c411ec8ab10e502de47381571eb21d6457d875b15d623ac11e8fa904f202dc93cc15b1f053efe00c802b046d239e475875b15d62bd4518818f24f1055e3ac8afb0eb62bac475823d1f5209e413d88e511ce23a457a803903a2306c7b8817d02ae28c47c181af035a01147df839303a20b2c07c80dd014e0c641a1846309563e5c7ea824101e24a8e3e380bf0f021ea27dfc8eb03a2306c7b881571f061d6c3ab8aed07120b2c1c68fb698371d6c60d415783a223ac11e8fa90686055c7cb423d8eb61d6411ac2d10525055e57a875b15d605f451888e511d223ac3ac8afb0eae2c0401c81ff04f209043e1877b0f4a02dc576838901b60b2c7db81571fb622b42c4856b017e2bdc7e882e901e610cc57e84af1fa9055e3ab870f0e0e16c42e2875506b62bfa05bc8e511d22bd43ab8b0100720e2c1c881ef1f6e2bdc3de85891faa48147ed40398eb61d5c05b80b9036a4a847c180391ee206f47ac823502ae4a8c1c487e106860e443ba8f971f6e1efc120929f1f7e07f47d488eb24ad08d69508f8300723dc40de8f5900b60f3c12a823506863e5c12d8f0d00964a3211ac2550e361c1c19e80b5846a006c11e4039a5423e0c0da80b5015e0f3c3ad8087031e064c0d18195034a00640158f451e4e00e4048879b0ef21f8c9518255046d4a8e9508f83036a02e4057875b0eae055c1c4838b07220bac7db52a1836a)) (q (ReplayFast.packedGroup 6 0x7fc162825500aa09043e1877b0f4a3c7403e80e708d602fc0da928118263d840df81b71f6a2dbc7bb4c13810e306a5b7c05500fa11ac16287c30ef61e9407380bf036a1f1c3c088190f821de4413892f0906121c7d78fab0cb210fc592c39b084124be23580550eae16c42da85c509e2146c7d98fab0802184c1f3400784ca001a491c7590eae304c5928c1892431d643ab892f12461a744904b258d3a30823d9c03f243d01be9218fc6800f2dbc5ed82ed00ba001c3d983431e96057c77d80fd00dd290e084810d02ae3d7a037c15500de00fc79947b39eea0d0c0ad8f4a800f2dbc5ed82d500ba1d6c3ab8f37000e0e4c1c48343018a07340d787b305362c947a48f47071a06645214b2582aa056c79692e3258d1ece78b815b1e25001e79b803916de2f6c17682d500ba1d743ad87590eae071c1c48343000e3c4c3d992070dee3c8c36c92951dda09745cc82771649481e0af8eed0082481a3d9c05307160b0c04087b3259a3c8c08292d704ba4b4c77652d78eb223ac57d80dd0cb211e479052d380824842966c0f308d64b5a178c2f1017d1ece0de8f150efa068c0aa8f10800f0e2c161808100ba1d743ac87570536039400392cd11d62bec57a8b0125a61a442ca8afd1eae1ecc37b52cd80ba4b3494ac0fd25294b4e3ac875715f62c0447286a117b9001e072829b0716020402e805325a605dc0de800704ba4b6c08280fd25b211ac78352db85360e2c040875925b6037400b808b124619640378f04a5b706f40298463252a4b6c23d92d8a5a7039402e92e5000e097477a80fd00824b4a003c38b0eba1d643ab88eb15f62c0434886a115fa001c37b87b325914ba604882eb25cf1e6c95ec8a90fc53cde95e83431e6d4b9638d870725c93cde79b8f4ca5cb4a1c3be81a3003200ac19e8232a5c700fc0374f3782aa057c79b8efd007e03f403c52e181164b0e23c80dca57b3ddc1a192c296df0b5401c9299257a06d40ea81d1039a071c1328b6ea5a3056c963c15f1ded4ac644d87ac96e31d643ab8d891b021a746bd4b6fa5a20e4c04292b125820804023805d0e321c3c12992c7057e18ac2938b6f0c6e08dc14c8b7100a64b847c08fc708ea2dca970c47700a60afc9608b731eb63de427c856716d12dce077838d17b92dc67a48f5701de0e3423b800696df1c64387852725c22dbc5b88b7309f20e347a44b73871a3de25b8c38d1f012dbe3ac875716de2dcc3488b70a5c31d643ab8b39167e1a4459d52df8f5a4b7644d87a4a5a3011c02e8255258e01cc966825d02b63bda963cf772587056c7a652bd85aa4a641008047010a4ac402e80390eb61d5c1c480dd07160e4c1a192af257a0a6496092c304aa094c96892d325ba4b1c7a652dd84aa01743158073259a097496dc05308c61d6438c870f1e023bec96c847908fa487478285271e16196427c8e66a5b30afc95f8f0725af02fc36c82f18f520bc496ac7810fd14b4e12a8f6104ba01cc77a52d184aa4aec03992cd037a4b3e12e8ef4a59b097477952c38eba1d6c3ac875725864ae495d92c9240a120c37b92cd037a3d4c7a886d90cb234340bf8ea8a59b1d647b58f690db219641328b98a5934b147b781c11e8d4b160de81bf1ead4b0e9618f4d2592098c96252cb800a0f8a964c05d258f01cc962c15f1df94b0e9608463000e03ac96192111df54b0e13280eb00ba1d640398ef5257e11e490e8f050cb22dea003c2bf0eb20bac5ee87e1000e014c02b87751e963d3c3e7924304fe19647a852c180fe02047af52bf81e603ac78352bd8402011c38d870715de0cf41328232a5773d840de8f4ca5733d7c0de8f4a95df02140d48aeea56f209c21052b589f205223dbc87f0f6d4a663ad8757018a03dc94c4b278eb61d5c13b8b270d3a2c82959c7590eae2bec580869d15f14ac63ad875904120a5a955c38b25354a8605f927d8f4a49e63bd87c325393e5e290814e9eb30af4793c055123b247405f47bd8f86090201cc03903a23d640e39278816f02dc3df40399e4e00e41578fb725423c34028927d1f060aac7d482bb0f7a0a643ad875725620e2416a8f9704b24a743df877525554ac6793927d1f064abc7b88039055e3edc9508f0d01d601441558fa90576020404287bd05320e2c1bc83cf04ba4aac06e877508c61efc5ee929d037a3e5c1a18f58a55f06943be52ab84ba03ac3f082eb071607cc0d481691e894a86793804700b21ef4038527da4fa034c16a8f9725424aac78652a1a4fa0b547cb8f2700720abc7db825905563ea40ff805501de0aec14c92a0a55b0e3417552ab9e4e00e41558fa903fe01541578fb701de0aec02387bd053201bc12a92a1871a4a6e175923d048149fe45387bea4fb075c7938039055e1d6c3ab92989fb301640374f2780722f6c48c8f8302ce05b47a28f0d17ef012c9094bf191521ed25edc75d0eb61d6415b8bc381120b445da47bd80721d743ad87590eae030406280c707120c1c3de82b7176b080c14b47bd80721d6c0628757018e0e2418380f7072500e61768fa900721ef448c8fb705363c9c07b82ed1f521ef448c8fb700720a6c7938085008e0f3c05181a91e8a011c0b480711e1924b64538810925722a43d14919838e1d6c3ab82cb10570e441c447bd9f0620ac0e887bc90570bb47d4882b06863e5c16081ff00aa3e0c95083cf0102) (q (ReplayFast.packedGroup 6 0xe43ae875b0eb21d5c5fe8bb71822305c491827b0cb21a8437b80fb089a3e3c7b4817f02fa3d6452680ef01d64c2c90e8f7a80e33e6c040800725ca1c3c38b863503a2304c01c80ad057e09543ae875b0eb22f6c03881af17a62fcc14d80e517fa2edc6088fa51246293413d80db0dee05f44908f5d1eb630240ec8f5897e7020478c8f151e2e24bc07781b7254524863ad875912422ff45db8c111246293432c84af02fa10cc7b44bd38eb21d5c231846b08ee11d49838f1f1f863f1c0458433053616c4257892280e3074405680390eae01c45e9846b08ee11d47e192051f8d01c6609805b0eae1c6438780df01e603ac0728f231dda48149858071244200642e48f9697a72f6c7cd8081000e4b9438787170c6a07446098039015a0afc12a875b0eae2f4c06380c907123e940f8829b0b624be25e9cbdb1f36001c38787170c6a074460980ad04aa00e43ae8bd30dee4bac491829b1e3e3c5479186d908062b6c9858eec92471d643ab8c11182e1a444914bd381024b940e88c13057e1d5c38c870f0e0e481497c829b17fa305c5e98fa526221d542908c1517e6164429b8fd6a5f3020478c8f151e4a4bf44974fa5857e1d6c3ac875717fa2edc6088c170d224b8a7cdc00725ca1c3c38b863503a2304c01c80ad057e09543ab826f25b23e147af8f9d1df611d407592f91e3600d49848403080a0ffc7d18fa51f3647fc7d09313020a481498893011f4e15ac4f153139e363d7c9608759035e3dd40cc930f15b2106c55f531183a217241bc81f8a61f06dc0cc80bf01261e844538798a5f34c3c13792d91df63e7404292f908060ffc7d18f9b01f6114c02480a6a61f02b4137800725b23bec07580391f3a11d47c292e503a2304c15f825517b6088c04292f9008e100c20283ff1f463e947cd80fb08a64c041ec80a501b6139425c85c903594b663ad875901120b4414992d917b54c36042803d0145342e3ad87590eae342c3488d0495b71d6c7518d0702fa2b6a985c05b00e200f401f81b0a61300d4965806d04861e3c008877510220f8a226c47908994c1e23884751f813c4e3bd817f25f51e06983892f0f8e4b2c3c08f0510323c4a983c75b0eb23d747c786590736341475083e302fe4c1640d9303817e1e0c3d552cb8f7e1f1c3ba87810f1e206496552f9800e4b6404292e50e1e1c5c31a81d1182600e405682bf04aa3e147ce8efb08ea03ac97c80fb2602036c2268fa107360f8c40888190eea1e043c787c700da000c121530183a2304c7af92c100b6037423e92ff848a3e9c97ec7c3037e1dec97dc7a5017d4be63ae86f725ef4afc15f875b25823d7c7ce8fa31df611d436c8ea31a0e05fc97ac0bf0f421e943ba877b0f1e2054965d2cb00d94bce44d8814a5c70744609875b0eae0e241c582f30fc21dd43d087bf017e091497152f18b621482977c7c710a62062975c08125ca1c3c38b8635057e1d7437b92db25d624bc3df87c30eea1dec3f087a525da1b647e18f6b1fa611d40df80bea5db1d6c3ac8ed91a0e09dc17752eb81020afc3ad87591f223d747ca846b0db206fc76c8d07017e09dc3d492d505dd4b9602a80571f154b6e04082bf0eb61d6496d846b0db23b647518d0704ee0bbc3f087750f421efc05f892f25c705fc7ae52db8eae3e447e1892f08ea1f1c3c0881907c60f9c1cd84f11f964b5e24185b496df07f414b492f83fe090a056c00700722dbc49780df1e66016c5e880ac9e270e6c1f140ad9f0e074496c8f9903fe304c7b080df015a021416282550eae3bf407480ed1eee3ec49028fb5008e3c4c3bc87c124553c4e0428fb30fa2209c789844d1f5e19642b5827f08460a64966c439014d1136042875908994b1e02c8bd0a45309dc6834f33800e4a02610c39b09f20fa2497cb6f010a00e47d980071f0e0b1402a8255125e06d40e68f6100fe4b1a497cb6f010a001c7c3803925ae4b647cc92db01a6036c4979229259924be0ff8fb3058a015412a875918263d8449782430c16184c7d592431e663ebc05f86590f461de44138c1b1f6a15ac212839507e5306e3ab8c20925f304c7b08fb3058a01543ab87c30f8e1dec3c087a5103202fc60d81bf1eee3ed4902892f1f614b6e0038f8700722dbc96c8f9903fe021496b8fb3058a015412a875b0eb21c6c38b870f079e4a641a4824101ba304c3e18f610ef61e9405f81bf1f6a121c24186351f563ebc30986591a0a05fc75052d9810a1d6c3ac82d105560a4a96bc75b0eb201fc0408f611f324a1c168802b052d4b367d982c500aa0954963c0bf0f4a1dec3e1922b80aa1d6c3ac8241253a07f47cc82d1052d48a60428c1b2576481e9578f76983706dc0dc8f6118363d32799c75718263d840df8fb51843146c2da4b6f800e3e1c5ed82ed1f3207fc78e80391f660b1402a825504821f0c3bd87a516de01f40da81c7017e038c7bb4b6f96de3ec47c38bdb05da3e640ff82c504aa015412087c30ef61e943e08779104e3c7403e8fb30e361c3c61080bf01c63ddc79983489f671d6423884751e6f3ebc9218faa9e67304c7b0805b17b60bb47cc8f1d00fa1d5c90281051f6a11dc05f80e11dfa3c4c799837901ba005c9154f33982648a43d981b09e2711dc23c847b1f5e3eac32c839b0ad61092610c7572502304c7b081bf036e3ed49028f7696df3e1c5ed82ed1f32) (ReplayFast.packedGroup 6 0x1d6c3ab869f0d1e1a743c2844d17b63c7c6028bbb01ca1e0a3c2c0ad04aa1d743ad87570dee3f0c7588d1301e61e0e0bf8f588ef300e430980ad057e09543ae875b0eae0a6c78f826f089a1bdc7e192bf08d61b643bc869d04ee344a3bcc0550eb61d647548d0d02fe4a82306c7591eba3da430992431ec90d8e0c081d118264b04038860b015a095400380390eba1d643ab84710cb20d8c7ae80550c263d940ec8f6f0c1a0a6414d8f1504de011c77a80eb0ef21e0c37b8ea91dce16442c48e811d8a14442e54783810a016c07d847b24120fcc1fb80a71ec60e542888439006e3db4210840b105e01b43c187968ef3021414c87590eae1b5c36c869505c63dac6c280fb08f6248c25e460d83fe01543c24363807206040e88071015a001c1b18c13258219643bc8f9503b23e2c306865914991de6238860b00b60afc3ae87590eae1c6438381bf0ad63ab434a8ea90dee191474c8dbb0ef23e2c23d920907ee3e2428883bb0f691de63ac8dbb13ca0e6c1ef8425104e1de43d1884f017e166406f80ef01d616dc7b98ef926164882307c7a10f9e0a040bf80bf04de03ac77c43638072060432c80710c1e0d8c526c5690eb21d5c75686951d5219243228eab1d3217d4938885da3da216a40ecfc303b23f4a3c6d21d1ded1e1615f825509b11dee3e887790f824a72308c5f508231c0c952885a86c701c401c86130c1e18440c0865908e2074460992c1015a0afc12a875d0eb61d643ab81bf0ad63ab467d869506c63aa437b8645091e3a646dd877b01d6104226cc27f0fa21de43e0824088231d6438c87070bea216c42e878d0f0a224c40e87030822105426c83b10a521ed62738e328ef70154950418183a2304c9608071007202b415f8255000e1d647c28f5f00aa184c7ce924303b229347d08fa708e206fc2b580bf0f461e943bc877b0f6a209c3e1818117e60902604c6950d1e3ab25f9c2990eb2184c7ce92431f4211c43ae8757001a00440c18425083e0654347869d011e3ac44fa8f1b0dee03ec5e8c0470145060602a8471057e02fc3d18779104e1e843ba87e11eb20bbc008868f084901c60e88c13007202b415f8255000e1d64038924303b2060496c8f851f4e3d7c7d0847715b7020c526805503a2076497f42e985d202fa526c05b01be03ac0728efb17a23c6a174c7a50ef61f0c122418183a201c40ec8c13007202b415f8255000e0604172865914423d741748f949443020402a81ff125e09fc34cc7c108a722a43e842e98072001c12a80ad00e207440c082e50cb211c404082bf0eb206fc2b589e51d422ffc320863f043e3aac754826f19320ba41a78bdc85d31d644f381d100b6037c17492bf1ac211ec1bc80dc85cb02040e881d90eb2490c609805b1ed23e3c7e781bf03fe11dc7ac80df01d603947828bd11e41060604081d90eb2490c60982bf04aa0a6414d81810dae1b6417182e508a63da47c78fcf037e015449784772545163e96e87c288a709543ac84710cb2114c2c780550d3227922c7c25508e2196422980810eb24be4042858f0ef61f0c4978f911eba03ec23d856b008e12f46b0892381461aa60f783928b1f02143ac87a510fa02fc35481bf0b1e06ec2ca8f6b1d1e3d6c6b0804701f607bc051445381023c947ca8fd3010a011c02a80fb014e24bc21c84530f823ef43bc8399256d06060ec8c13057e09540c084710cb21a8c43e877b0f86248c7ca8a1380aa24ba491c2550eb2288431f8a1312463a82510c75914423aa4491c92f0d3315ac7ae418185360a6404081d90eb2490c60982bf1e423da47c78fcf00aa24bc0238477037e1f043e187790ef61ed43d2887d017e1a8c079827703023f2a0ecc4871835060604287592486304c7b482bf01f611ec0518c1b032a3f3c23b81bf017e0604077810b1ef62bbc79e407183a2304c01c80ad057e0954003875d0eb61c5c38786351f3601c404281d905321a6449186f701f61134526865904ee3f0466e804704de029c782845307fe3ee2526d30725ca1d6475086a310fa1dec3e1892f1eba15a47c746998532020497282bf04aa1d643ab86d91a160b8c17282771af23b747508a4d0d3203ec2268adb017e05fc2ca8f6f176f48141c94adb810a020497287a30f4a1de43bd88270f8624bc7c58f8f0736108402392cc949b02049728f911f863dac49784751e261f0a491c75b0eb248a476c41d980e23e6c040800725ca1c3c38b863503a2304c01c80ad057e09543ae81d91eba07fc49787bf0f821dd43bc87e10fa209fc32c8f69089a1bdc7b580f30db24bb20ecc75d1f3607640388081000e4b9438787170c6a00e405682bf04aa1d5c52686f712462edc56d86d91a163e447e181ff125e11d413787c1257e1de47ac87d102fe09fc5e9c6911d4d2b6e04281d118260afc3ad87590eae2b6c76c8ea31a0e3b8404b930b01421a8495f843301b64b8a5dbc0810eb63f2c9838f8f01e61b640ff8f591d4605fc6834a4d9f3601c4040800725ca1c3c38b863503a2304c01c80ad057e095407d844d260e29344918f8f03fe24bc3e087790fa209fc13e8bb715b64c2c4904bb784aa1d5c3488ea704de05fc78280eb1eb1248e3ac8922949b0afc12a87590dae09bc49089238cb215a475049219f1e3c1449780eb247d07660388f9b0102001c38787170c6a074460980ad04aa)))) (q (q (ReplayFast.packedGroup 6 0xe2476e8343018e0ae41688f611eba07cc7af84d903520a6c78a475582a61d643ad826b12161d547a381c30326006408888b692c724645ed48b79e5205a490f8ef28eab304c3ac826b16f61c1c387835517361d5445b857116c122de3ac826b16f61d5c5ce85570aa62e1c2d58f8882a71d643ad826b121622dc7ad8c131dba07340ab818f1e923cb400c81b30eb2241c94781531ded22de0ad875904d6241c0b3816d0f9e304c416cf2b1dea00fc60747cf9e8e3b7479447bd908e216445b47918f9e48ec17544d980aa3d7c96081ff09b10d8e02a87590eb64a741208b6f1ebd09ae416826b0eae1d643ad8afd00e22bd47b082651eba015415e8363071249ec06c81c70c161b447ad82450dae03bc91f4363905a09ac57a8f6104ca3d7415e80550f222f6c042807115fa1d643ad838b079e4a641c981c701ba121423f8f691ed6020c079836305d63d7c3f28297113607f43de482d84d61c6c38787570eb21d6c57e8965105a304c0e6838906920c04187824d18321b3457d8c10905b09ac4b28afd0eb220b4180830f05da30647af82670eae1d647ae82c11442182c4b1482d95fa1c6c38787570eb620b24b2cafd0e361c3c3ab87590eb63074180882d871207443bdc261069109ae38d870f0eae1d643ad826b242e20b457e877b182607341c48349061e09346868d0512c71b3457d477b85320bb4416875b0eb209ac4b289631ebe09847ae82c103fe1dec1414aef8eba12bc37b482d85320bb457a8f5f1ec20a6c78a804700e22bf438d870f0eae1d6c41683891e2607441a4482d905a0e4a135c71b0e1e09ac6098aea905b28c47958169243e3bd213ac7370b161da2135c29905da3d7c13a8afd0eae1d6c57781d107120d0c7ae8055253a1f1c429882d164a0e441358f5b02da3bd2592c29905da4b047af83cf15fa01c47b0829b1e2a02140239299014e037421c8463090a12247b48b251ec947fe19e81c30222064a7dcca3107253e9601e80f524213e262c48f6e9827072c6094b0182da3d6a57ec2d9059601c257dc69500712bd60e68c1315df1c6c3878aeb84ca0d22518c0f715dd23ae0ac81531e5a4abc78848e98eae1d6416c847f11cb1ba4368478d85da0b6c38d87170e1e1d5c3ae87590eb61e444758039000e0afc7c48b0115d62bd457d88e911ca4acc34886a10c6a2bf492186f714621e347cb8f9b839a304c1a4478d82fe1a7c07580ef0f193e5e7af86591ed128c61e787070e32246c0398019007e00f4021815709da06c4578857f14613e2616d88eb000e1e447c44c0f80e6246e06280fd123523ae3c88c0f11d63e2612b825d11163be279ed20b1de93c8612b8f9491d70bb4790870f0e361d5c16c875b181e0d2460992c10fd20b6c1c4839307161e441e7875916022bac57a88eb11ca3cf436a86d101ba182c36b80df03d607c49718a310b62164c0be8f6e9e7b118c242847f09163ccc5ee80f31fa63f2c2b58f6a9e6705fc2ca8f6e981f0b643c883cf0c4a303a790c2d90eae1d6406c81d10daa18949404925821a1ed23c8c2ed04ca0b6c03882d9079e1c6c38787570eb21d6c1a481d107120e2c1c987910912188c36a479198264b043f4825525ca1e4406f80b301ca03cc4928f1f019e121423f848b257e3e447918f6b1fa63f2c7e1929d007a029c1cd856b0f8e10e4429882d083d3c7e3ab87590daa18fc36849259e363e8c042883988fe03723f4c2bb057a3e123c8cc1304de095417587e511361f0c3c892e525821d5c3ac87e9048a4a74120860b1df63e7400186cd00da1ba42018fa28fd30bac3f4885310724b943ab87591eba3e2c77c89250dae1b44231848b17ba06fc7ca49259e3e3e4408286e908fe249406e4f1f8eae119c201869f094e06fc2db8f951e33122c2d84a4380a63e9c7ce8a4303824ad2789c24d24f53b9e01f80749dc303d49864edd8222055a76cced91dba3c440cb8f149dbb067c0cc8f2a9db33cb47ad819d1e2d0bc63ab87590d9a1b5436b846305e13a0616c82bd00aa1d5c3ac81ff1eb2118c36a86d10c161b5c91f892e99f73dec0dc8f5085cb0b947a381b71e9106d60da8f75036e06e47af8c131e95337645387ce983701049234c178eb23e849218f9c97e7015415f92a097770224168875b0eb20a5c0fe8f58949b07fc309824693cb226c3e1492391361e42427c7591e0a490c78047fd8eb211c423a8f8f24863e2a3dac053017e4b7c0a44785915e1ff23bcc1050b9207e23bac39f08c1183e07780eb1ded0d8e0ff805509b10b960dc81bd1eb506063e892bd05dd01c679992d900e102b67c786131f8101c603881d1182600e405682bf04aa001c3ae8759258206041b1860d05ca3e3c045924325ca3e2c23a87750c1e1a3c34e87790dee113423c91ff1e3210cc7c4829b007610e417792e701291e0e454879a8ef31d6c3ab8eb11a2609dc0bf869f8fce0bba307c007015a1dd401c869f0c1d1dd607980e51f22113478c460f8072001c3ac92431f1611d497280ad057e09543ae877905de1f843ba860f17fe3aa45ed844d0ded1de63ac92431f161d7414d8f1904de113477c86f71f22100c6ea469f8eb21d5c36c86951f2211345ed8f1905363072172c039000e0744609807106c618340c092c1015a095417280390c2607fc02a80ad057e09547e0877909b200e430980ad04aa) (q (ReplayFast.packedGroup 6 0x1d643ad827d0ace3f6c97592431f8e4c4c95792a3036e05fc7c089191f6a001c0388f211f2a18d43098b20a5473f6c9868f95000e24641a192a2a61b0b0c23a807f00a207fc9668613261a4832957c0e101da4aba689c7570eba1d643ad848f0db21bdc689869d1a194c4e2b39311a6123e9a986c2591f694c2e31a8d058c263412153c2c7054d4b3603f805112323e040db92cca6131d643ad8bc2a60f1d5c3ac93038d1e3762980d2ed12323df297fc91925fb05b47b952ed81161d6497652f988f24a9a97ac0f908c14bb623c810711cb239421b52b58eb21a4434a8d0b02fa2b627dec03501293c9607480eb256a3dea189c05104b64a7213ec07f247601443ac83130ace4bac0459243090a10cc95b84371f8e10e47d38395073e3ef401b83ff25da3f4c2268f2501c24a3c15c82cd05ae3ed47ca829b03fe096413e806d12461f4a947c08b090a1d6421b80230eae4a3c36852ed85b2119c07687570eb21b4436a86d70c16128c90792e2a5d7159c2b48fcea5cf0964179923d25394b7e232805107364b7a971c05125bf100c1f152dda53a1efc9658a3f914e182c3f08a3f0d993c7607580e11e394ace95980bea5b320cc25152cf84b24832953c759254d4af61e79262a56b24647d752a7811610dc011928f8eb2022c95e84329e271d643ad8f129eb3057c7ab4a3f8dae0bca189c2d90625239601180dc86270c4c23f87570eb22392189c2d90eba1d64189808b090a10cc21b839f08c20074011802f24761d5c36886d501ba026c78f8637046d0c4e189815f254d0c4e0be817f247601443ab87590eb6016c51f82d907120d0c1c58f9504b60c4c23f86d10daa1b5c376860b1eb23ed2189c25b24761d5c16c875b071201443ae87591fa603b494783131f9d4a3e7e9807f08ca4a3c7d382c125414a3e7e98465083201fc0bb875d0eb21d6c044829317763ed4153891906023c9422e81af087e28da51fc8e9147d3d6607582bd241528fe3ad805b05b248ec3ab83890ad605fc03f875d0eb228fc7ac831381161214219843701ba1b441cf8313253211827accfcb08d24b3a51fcf590ad605f40bf8a3f251e11a495b8fca9eb323a40bf817d0ad611cc95a82d90eba1d6403f817f0ad611cc967808b090a10cc21b839f08c2016c91d8f58a59f01447e580ed06863e3c16092cd83fe096c48e52b580b648ec3ab8759147e11fc95a8fa1011610cc16c86d1257b12cc06e4a3f80b648ec3ae8759147e022c2428433086e0e7c16c84611eb3037407c9298947f01fc0bb923b0eae1d743ac875b1f423f2c04482d10ffe0a4c1c480ed052e3e3c0fe825b1eb23ebc153830912320c040d7845d147e173c51e8499146d4ade3ad80890eb20b4c14b802f090a10da95ac47f0eae1d6416988e4a5671e94491806ca55f3c942268fd28f571eac05f52a79eae15ac7a852a5982e11c47d452a39eae05647c052959ef605647a847898eb21e22947cc170ad63e9a946c16d1e91491e27c8f509f2f054c7cb8f70a47f19642124b6f8b7a2dba91dc16d038e0744914c15f1e9118ce3ab87590c653f4602892f48f6b13e43da4fc9a60e3f242368fd0a4431e8405f521da5823d7c0ff920ca42f188c7d5406f80de3f3a906d2a30485482e122923d05e5225645588950e0547fe37a831c9f13248c3f24f7f89e216dc2d546338c661b527b6c5bd094d22b623b88ac9eab1bac7c14f33905a3dd2796c2af1e571bd418c492b85320c523bbc013017e24ac3bb4f2990a61f5278ac7590eb63e64789c089176920b6101882c983b016c0e9850d029d203e44d880e9833080c15b4c119006206a153c0850eb21d6c1538292981f011c155820304652f463d180be96df02fc253920d0f4123ae04487fe905b1d643ad8089114105760ae882c86c70b2c1c4415380e6054c1b181c3255e258a383d287022206ca0a9c073010e054c12a87070e361d6c4758905046647fc1b149058056055a475c0870eb6006402580470322064c0e181b291430b1c14b47ff8eb21d6c482418f91561ffa0b2c0870eb6063c943811103660234609816486c72284039815304aa1c1c38d83931dba073419e836282cb23ac79481651e9122860398c130e361c3c3ab875b0692073416a838880e7054c0398f61259e2284795815304aa3b9a039c8a11e56054c12a8b6f00b200fc07f807296df3bd448c8b00964b1f54429879e964703e4157831492cb021407c82af17a1242648c8f60920f4c0c41d490584120b3c14b48a182461dfc0a9835102a609543ac894d02d2059c77a92951eb51dfe383871b06790586429877e82bb05747a4816f1de505760b0815d1ded20b67aa8f7f02b23c223aac6ed0da1164e0e389190e0e1c6c76e8157255e0cf4015801917b608ca1b1c0870eb6064c0c7802b0032044411982af036509ae2b78ca482a71d6c0a9826b0386164c3ab836302864a9a2c9c59304d70d8c3ac826b120e057c0aa882c8b27054c3ac826b16f6242c3ad81c3031e07bc2b78b8689b3228c450436389b21d641358755162a1c6c383833d0096048c0a9875b16462dec3ab8b9d1212241c482890b1232071c3e78edd021e4a347b0814f1dea0de41a1817301d63d747b682bd06c614343e38f6f1e66214c2c988b78f5202fa26cc75904d61d5458a871b0e0e0cf409181530eb61d5c48c81c70f9e) (ReplayFast.packedGroup 6 0x206c17988030fd51a6e1ca839b1f263f2a216c17b04fa1d5c91d87810b6216dc2da84f100a2100c216800705ae2282216c40308ce05ec13e875724761e042d885b70b6a13c403f80510d3600e4674879b02fe02fc675842c8f371c3c1ed87170c6a344c685469b8806014416c88a082f70f6c13e875724761e042d885b500fe0144387871902f64bd434d89190f3600e47e48a2705862e8405f8b9710223f2a5cbc659172d2e860bb834305c92e5e1cd82c900ba13c491d80510f461e94454889b104e205421083e107d210e41ff860b04c2094c00d8027005e3f5408385d31f7615441e94a2791d61d5c2d885b50e1e1c647d188118b860d0c292479b85921d5c3ac86d10dda1e6a34dc17b059248ec13e87570f0216c497a88eb0b6e16d4278807f00a2119c20188a100721a6c7d0891905863dec1a181b7124a3d4234dc0510f0209f43ab923b0b6a13c42d885b702f60b2420188a10072119c03f87590eb60e6c1f08811102a229c44d88330f4a129c250843f08361a6c05f817f19bd1a6e47587570eb20b0c34d8f1b144e03e47ea48a188ce1d5c3ac86d10daa1b5c3058ba082f71e0413e807f24760144957803908ea228468780ad102a226c3d280bf036e05ec48c8f7b14df0b2c980417b8f024abc01c847500fe48ec4508d0f00a209f4056881511361e9405f817b02fe06dc40888a70f3205dc3ab87590eb61064682931b011a00d4049841b261629bc90281ae815b11d41ed8757247616d427885b100a22e5c1ca839b1f2602b47e683e69f271d647bfc08b086d343e15c82c3058a3e147c88089020e2e661e780dc972f11d43ab923b0b6a13c42d8805107c20fa420286131f2522863c092af007211d413e8757247616c42db85b509e201fc0288403173210b45cb861311420b0c48c80bf036e3dca5cbc0510f0209f43ab923b0b6a13c42d885b707b64abc01c8403173210b423a870f0e2e18d403f8b971a1522861ed87590eb602b4309808b086e3e1401788a09a1711d46858ba187ce483c253442d88ea0f6c3ac87a10f4a229c44d8833102a12841f083e708720e5421680ac9733100c1ed8781255e00e423a870f0e2e18d413e8757247616c42db85b509e201fc028839b07c2204440a88a7113620cc3d284a70942106c5c98b9782fe02fc16292fe97271b5c3ab87590eb6343c34a8d068f0309f438b870f0eae1d743ac847d090e122c01c8781263a2e4c7d586f7000e01c436c8f8b0c6a09645cacb9517321a745d04b9384fa121c3c0891902da3de23c0c27d091600e4243847d0e2e1c3c3ab875d0eb21e047bf8fb10dee001c0388f910c6a184c12c8b93172a1a445cb4f7f84fa11f43c089190f3705b47be478184fa122c3c0800704fa122c23e875d0f021bdc01c879b0586100c241848708c601fc0bb80510e2e1c3c3ab87590eb618d4789865919d602fc0bf8d071a1e1a546864f13a47601447d78f8f015a096496d4ceb8f4a226c40a87a1114e20cc20180510eae0e6c96f83e10c2613c47c385ab0db24baa3c0c27d09061e04675834302be3d42675cceb04fa122c01c879b08063c4a675c78104fa120c675891906864a52675c46300fe09f424580390f360b0c028817f017e1e9444d88150f42229c41984030eae0e6c96f83e109e216ac2db84a70d2a4c1a3c0c27d091600e43cd82c30806120c243846300fe05dc02880610e2e1c3c31a8ceb1efe3e3c056825b0f013dfe13e848b00723c4e3ac875b0cb2337a675c27d091600e43cd82c308c601fc028817f017e1e9444d87c3149a4bfa3cdc27d09161e6c003827d091611f43ae879b0dee100c01c8483090e118c06d80cf02ee1c5c38787590eb618d46738293053233ac0bf8d071a27184c6898f869a0f1d6c6858d0699d733a403f80511e263ebc7c782590db21a7a674c2bf058a3e1a673c05100c23e647c282590c264bda3cdc79b11d60d0c0af8f4a8f3709f424580390906121c23e846301b6033c03f923b00a21c5c38786350f3633a4673931f054e3e1448c82c51fb606d49824ce78eba023421f845d19cd33a63ab87590eb63e8405682931a160e241848d0699cf1d5c3ac875b19d233ac34e8ce68f3709f4231807f02fa3dfc3cd931f054e2464990c16d1ee94c7e4168f1a9eff09f4241882d1f411e6e01a839b087e024c3ce879b113622a440a88351efd4c7623e84871f853f5602e82c901b93e0e3ab8f23240a3c5a682c3db0e2e1c3c3ab87590eb64abc31a8fd5240a3dec7c18f730cb234127eacfcb1faa19649854f778eae3ddc9028fb0a6371d5c98c92051eea0a9c78b53199e460a9c7d152af8eae1d64957530b87b61c5c38787590eb64c2c7c853178eae1d642358789262b0b5c96753138812128297ac08b0eb210dc1cf802308661d7416492ed25ea0372319c2d70c654c3640e8f529f9b10142018fcd0b863f2a975c5b7094d4b3e31286d4a55f0b3437586d09eff01443ab840307c23dfc2504f1380fe014405f87a51136205491d875707364abc78980db0b6a16c427883e1080a100c7c9cf930b863e42957c39b0112014405f87a51136205491d87570eb21d6c30992df07d213c42da80db08fa0a5c7d881fd259d4a8e3ab84870b6a16c406e8509020e040c2e94fdba47601443ab839b0c260fa496f84f11f4611f42da4f2185a63c4a13ec7170e1e))) (q (ReplayFast.packedGroup 6 0x18d45da81bf0072339c36c8f871f6a2edc30984831d4219647894ce78eae1d647588ea90d3a3a8a5dac79b06262fcc247875d0dee02b403f8051017e2ed43d2889b0f8600e40388a4d1f0e337e36c825d16f92fce6748038976b1e6c3ac80db019e1d6c0bb848f08060c4c5da83db0e1e1c5c31a875d0dee339c7d4431381b6100c3cd923b00a21d5c3ac875b09160c4c05c81bf1f2a3ed41c48259071628fc96e8fa6947f036c06787590eb60a5c14981fd05324a6a189c48b0f3601fc02883131f2a3ed412c82bd017e49f45f943138f3628fc13983130fd2206e1608f86862728fc91d875701b61d6c1c4838b090a1e6c03f8051017e1e9444d87c319be0bc41898f8e85e301fc02880bf0f4a226c40a87a31152209c3d088a71066100c05687570eb20e6c96f842507c2182c27886cd05e21b5c13b84a70b6e206a66fc0cf1f0e096c9154a3f8eb6036c91d875707120e2c06784030f3601fc3ac8bb5147d2fce3ac80db019e1d6c201923b0eae0e241c58a3f05260a642428051017e1e9444d8815176e0bc45ee860b04b24b7c7c74bb781b63c5251fc0510eae1d647cc8f85057a096405f816f147e1e825d0cba108c60b241ed846d176e4bb43aa8fc8976f4bd47e54ba188c6119c23584650f1218cc97a8fc0972b11fc2448fc29643122c23f8fd28f371e6c48c834302be4a32513c48902be3d3a47cc39b247d003e1f0800f073605247a8481d9d5a3a3c2c58e6690371d5c3ad8cff19ee162c67a479ba4761c6c38783491036118c3cd92af059600e4456847508e220749768fc903b23f3a3cdc463091e119c3cd806e90370b2c91d83cf015a1d6440d8b2111f23e4408392ed0eaa03747c780390112279c32c8f8491f32c8440d82cb24761d5c1e7870f0e360d2448c80ad0e2e23e401c8b95036e289c7be85b50a36041c7bc863501ba184c4f14b95815a206c47c8ba1007123e63ad82cb24761d5c1c4875911f12c8640d875b059648ec3ab8389123202b43ac848f0f36173c5908f731f2a16f474a8e8f13b64af43688e910d2200e2590c919144e1d6c165923b0eae0e240568759172a00e447cc6d1257a0c3c12d88f890372464590881b036e289c23e8f7c9643033c165923b079e2464590881b036e289c9518f789037206c01c891925fa2e8603f8051058a02fc3d2889b0f8605b45cb4b95858a01fc02880bf0f4a226c3e18b97091e24642e78b95259a4c425cbc91900a2096c94e8f32972b01fc02882c5017e1e844538833015a1d5c3ac85bd1d2a3a3c34e869105d201ac7b64b21903600e448c805108062c8405c81b71ee6184c12d92cb04892c8640d803912324bf403f8051058a184c12d82e89037033c91d875705961d6c1c48919015a01fc0bb80510eb2122c23f8a2710363e447be825b0d360ba416093191f4602340cc8293035e0c0451d481b9232122c513847f0b9e1224067875b059648ec3ab8389015a1d6440d8fc71f163de42de825b19ee3a3c5ba830105262fe413b8f9c944f06fc0db8f809037246497e848b1232206c0b68f80924b0b0494e481b80fe206c1608919105a4c8240dc40300a202fc3d087a5114e226c41988150f86206c9718011048d206e346891905961d5c3ac860b0d9a3d5436b8f6c8eab1d5c3ac82cd0ea91e06083830a8d371d5c3ac860b0dd61b32219c8a9104d0c2e04482c701b909f6045843280df1d64234846500dd05be02880bf0f42229c3c7806d000648320aec30b01b902b691d827d015a037c07480eb01c203b47bb8f83059624640428f7d08fa2e62056c7570eb21e040b780ad05aa4b3c00340ad82de1a6c056827d0eae48ec3c085b10b6a018448c83431036170c0ae481b9f8614242e9416f8d3602b413e875724761e042d88585124a289c59092050b86206c0b74b2180fe48ec3ac8f911f623f0c9868259248606f47e5847117e62eec7d14a27815a09f43ab923b0f0216c42da871b0e1e24643cd85c30692146c0b7cf7902de3f12492c69b015a09f43c08039255e22847c88fb1057a05ea450c0390eae0b6491d875b176e0e2234dc7810d3610b4003878104fa1d5c91d85b50b6202b434d842d007211ac475848f09e201fc48c83431742174c2848f9d1e9e0b0c492469b891e02b413e923b0f021a6c01c879b00e2204440dc1d925012046247875d0dee1c5c38787570eb23e2c7d5863504b21b645ca479b8eae16c42da871b0e1e24642e9850d06911a6e05687810eae1d64957869b05721b543119217057a3e2a34dc781255e02b40bdd23b00a21d5c3ac875b05b20e2436886d507161b5c3058623242e3e2c12c920a815b1e040bd80ad000e10b63ab8759262902b6216817b07b61e0413e807f00a21c5c38787570eb61a6c01c863508ea02b4674881511361e9405f81b702fe3ddc038879b240a3dcc309825916411e6e38783db0e2e18d43ae8f910dee184c683469b885a05ec13e875724761e042d8875910362044236869b07fe3f34045843705b20e7c36892a71f751a6e3c0817b085a09f43ab923b0b6a13c416c881b247601443ab87590eb61b4436a86d70c161ba47c88fb10d360e2412c83e507161e6a40dc7570eb20ae436886e91f220af47d84811885a05ec13e875724761e042da84f100a21d643ad82d907121b4436a838b0dae182c374869b1f223ec41f482590f37) (q (ReplayFast.packedGroup 6 0x3c77b80730eb206bc7768199158105860078ef91df60b0432c80ad1e19004e00981610f8d091e0209212815b020c02a800f0eb21d6c16680ad1e0e054c23280bf0f4a226c3e1869b048e07f40ff82971df51a6e166869a8d97071406e460d840208da2c9c5931efa039c78b459381e2038c791443780824802178c7a7017d0b96083847b01b90a9e083827988fa03720dac5bd1d1d064e5c98d0c82cb00f490f4153801e3bdc0788f0680f3010c1388078801f48ec0b2800f05aa0d0c0a981b512320b943658483032506d60a98755001d054e007923b0eae1d6c16a838902a606d41c98af50b2506d60a9800f24760b541a188eb1232064c0da86cb091600e20a9c00f068623ac0b292c90f1209e2007c7a3054e022c3cd8165015e02e4007923b0eae1d643ad8f5d1ec2054c7af82d107120a5c1c5802f05e210da0a9c79b001e3d847ae82590eb20a9c9218f650832059405d80af0172054c02887170e1e1e8401c80710c6a18345938af9125e2f6c965844d08063daa3d0c165015e02e491d87570eb21d6c16c848507121b441c586d702f50a9e3d182a6836b05940078153036a196467d46cb98260594365815903823e02365cf4903763d5a153c79b02ca02bc05c800f247601443ab87590eb63d747b08259054e022417682d1052e0a641c481fd25550a9e12c800f1ed2059405780b924761d5c3ac875b04f23d7c16c8389071605ec94f86d70f8e1b44366885308fe122430588191ed64b7c7b241658f420a9c36581650eab1d54003416582ca1e8415387ad0d950a9e91d80e901da1ea453782a68d971e8c3d0879b0eb2490c00780510e2e1c3c7ae8f651ec2096415e86cb007201c431a84750c2648744808bba8f431e840af8343001e05a43e74165a47624640b247ad8686003c0af8f468f431c6c38787a11f361ea607580e9001e24247ad47a18e361c3c3d08f9b001e3d7415e82c11ec220b47af47a18f421e8e60992808f431e6c0078f611ed23d743d0846f08e211947b788a11ed51e8612c800f1ed2020c02880bf17761e9493c8f5e8f37003c38d870f12320d246098b008f13122c216477d8db2128a3aac48508591b2e3ac9243001e48ec0288757090a4adc7c9802d073e4a1c7b18f611eca3d749608f5f006e0ffc075825900da1e3c45387a10f7e02fc49784670c163dac37486ca8627171429242a7a47603a407592071e39064e3ad819284f3003c7cb4193810e1df40c9801f0222037407c810303650436496878e815b11fc3aa406980a2020c98292de801f48ec3ac80ad001e037c07580ed021a3c747d88085089a3c9413c803900e24c247cc865900d22dea13cc2d908fe2e62086c00f01da038407480b30162037c056807f24760b2c48c8a6f1efa3dec78b8085054e0f3c06e8f7508f611fc7bc803911f220a444d87c3172e3dcc1a1922880d301a46dd40618c263a82007c0ad0f36043405e800f0072001c038831308ea1ff498492a504b20182007c8e9001d05ee02892e6801f1e6c007810d02f61d643ab846305b21b4436a80bb015a01fc3ad8fb1085a3e4431f82591d022c7413b8b7a82f70b64346923b02f63c8413c928f1f4211bc4508fa68c6706540f943139f663eda0bdcf211f3104363cd80ad02f6043401c800700e22fcc189825d00c3014403087170e1e1d5c3ac875b163a2e045bd869d04ee19643488b791242490c31a43138f3604340038bf300e200e40bd80ad00fe05dc02887170e1e1d5c3ac93091f0a09645c08b7b0d3a2de431a83db182e2b6c95c82e885e3014412c8a3e84f33e8c1688278821b05ec00782f105760c4c474807f1f220d0c2168f53172a2c8408681bd0f690c4e0bd82f1057648ec3ab875b05b20e241c5800f00fe01443ac8259253a1f1c3df8853114e1ea43f080bf05e606fc36b8b210da10bc616c817b001e23a413cd23b0eae1d6c1c4838b00a21d647d180890ffe0bb414b8f91053207f412c82bd253507666048ce682f7003c3cd80ad0eb23ec40bd8fb7000e01c47c3827903b24c247cc865904b62dea13cc0071f0e3edc38b870f0eba1d643ad83db0c2618d47508cf9062609cc32c82771f5e2ff422682b682f7003c3cd88e91f61003e3cd800f08c602f4233846b08ca1e2498b817a83b31d6479b400f891e1e6c056875d04f21bdc01c807119be003c3cd8279000e00e4038881117e6123c3ae86f700fe05dc91d805105e202fc0df92bb03b23ed2178c7a31152209c17883139f320b4478a42f18eb2490c7d780ad00fe19642118ea9092e36ea13cc00f04f210b41a18a2684f31e6c13c82f102f63c843f442f180fe014424584891f163f1c12c82bd037e2eec05f927d1f3909e67d584891e4218cc0bd881b1f31003e247879b015a1c5c38787570eba1d641ed800f0dee001c01c863504f2339c7c3861317a63a8213cc6d919cd003e00784030f3602b421682d91e3e2d1412e825b1f0d003e3cd8313000e0c4c245800f06864b12007c48509160c4c47580db08060f6c3cd80ad2476014438787570eb21d6c38c838907160d0c29387b1001e0aec5218e6704f233d2007c4030f3601fc02880bf0f4a226c40a87ad001e290c7ac82f1248d290e7da84f91e991ec61ed8fa71f423d2c1cd8a4309f21ec460883e08627100c1ed848f0f3602b40bb87170e1e1d743ac83130dee) (ReplayFast.packedGroup 6 0x2bcc49247918ee216d205bc16501d602540ff8081038e03dc57c8169016d0ad6102823a816f03dc0e380eb001e015415d80811e7605cc8768047016e07e42db85c90b8a43ac8778761037e11a415a8ae310b2029c8728833087222ba05bc00f1e76011c07b80eb03fe02041c587910ec20a6457180a721ca115401b90eb081201b405b884e9603248c0364165812a07fc15d81651639163e0ff82bb160242f20b2c1651f4a408a0b2c0f70b1e03cc0b287c71e0641940238b250ec12bd616c87728b1f03dc042809502ca1f1c78183f91fee011c57a8299014e0554804858f00b610e40e3805505760204832884f0f922bcc93f883b0fc22e5483586d908d60bcc5c984a4972b0b6406e8463091622dc0df9068972716dc1c581f896f30e5c1f14b278d4a41aa592c2b508aa029a590c0df24212c7658e8b0121412c760ff82bb00823f9c580c29b15bd2be651881a905321e441c581f283030aec0c0827e95eb07fc15d8adf84fe1f4c4f2824094df06fc492c473116d1f8e0158119067a08ea04ac09518362bd23cec60707ad025604a914f0f3a05b4817479d812a453c0778fa5214a06641c6829b0576020449280030f21124633e82b682f30244592827e812b29bc04a8af504aa03f607e8076812b025486c804115bd025685287b3205e00d402580e50536071c7c78f8d012a0e2c0bc80c1018604148c5815f2206043c0a7834709220654048879d124601b40b98403231a14448c14491821e012c41381f703f6132c2a882050e46139c1d1803082f300d40f981f9032a02443ce892300da05cc0af918d22061724087814f231614442019182812b00d402880e505360aec04082eb124a1f943f187e1032a248c3c1845300da0254140817302be05e48c6910310b2043c0fd814f092215448c5810503e92bd612e902e87430e8c1d0872295c7011c15a8457014d29be53790d902ca2b7e0b4902e95b706fc23492fa94df3e3c7c683f8949b0ad43b04a438e8a16843b94a3f820a12e2513c6050ec128864f2884e925f163c25d43f9808a0fe23c8c2bb0f21249603e92e89243015490642e980aa0ba2484c0e3261d23e602f9236918700fc908406988da01a20bdc2bd02f522f602b92ca915f03b498948ab80be4a8a453c083247d228e04188f89137015c526489988de308244bc05f180d223623392e2910701f47de48818582288243fc00f1e7921ee063929880db0144036424180aa090204ac07d012909fe040827e830701fc0c1418580fe06121f2c05707c90f8e02b83e2812301f40484421810610821f0c05707c10fa602b83e887cf015c1f3424380aa090a122c055048905260298148883f020c20f44238106108a049c07d01250a0e0408282884b020c212428181020a02435c8a310d521164518844903f228c40f47cb91461f2a42fc8a310bd1f6645587d88ff3226c3fc4859914e4882412c8a710f5202e45388249013202c4044801901620023f9c80b0fe51f7e40587de8f9b202c3e6485790b2215a423c859108d20fe42c883e904721644114877911a21da436c88d10d92086446882090c32234430484d915e2132438c8af10e1219e45788669007200c44148559006215241dc8031075214e429888090a321fc42847fb90fe1fea381c8990e05224e44b8702909b224c3814583909a160a454c2d10d5a22861bb8296909f015449240f581ea00f47ec420d8e7e0832417c08924a920b60449256904f012c922481b80be47f2217c08b085d02ae04280aa814f02140534431811610c221ac08b086919be3ac866e84a70174129429781120a5a147c089051d0a460448290852702241494815811247e214ac08905291dce3ab877289d31ca427446738eb219ca1f9c05f07e501de02c8076814b021405240a3810a028a054c0850151053e02d814e89df1ca427744eb8e5213aa273c72909cd13b639484ec8ce31d6433846758eb219d2336c7590cd90cf6395833c831b021c0c6418b810e062a0c8c08703210fd602f83f487ef017c1fb43f180be0fc2030c41900c101be233806e9023003c42747ff874a48c23fec043243d1f760078f0c8fab003c78547d1801e3c223e7c00f1e0d1f1e0078f048f87003c78047bf801e3bfa3dac00f1df91ec60078efa8f5b003c77c47a9801e3bda3d3c00f1de51e960078ef08f47003c77647a1801e3bd21fcc1a907f11e6e16c88388f231e4413f47898d0a1d823aac5eb00611a6e33d87608c6722343ee458f88aa1d821fcc0f7010a02948f980a285cb09fc3e887d51152214c3f1879f05d602441c586328083010490f41b580be0fe20c9c25704b64122030c71b0e1e3e6c03040bf817e01ca0b0c58b17dd02fe3ab8759017e05843ab875902fa2b8c95a8ade82c31d643ad8192817f3ab467386951d4102b6401882e80c3091c416800f1df2015477a89191dee06dc3ad82cb0eae1c3c38d834903a20e241e780831df60b040b0869b010a03e405680dd0072118c03082a72546054c78080bf0b1e2932030c039001e3be448c82cb0e2e1c3c3ac8f3d036a0b94780863500c106d60078f0b1dee1d6478385cf03691a6e48c800f1dee3bd4165875d0eb206bc776869b03323cf446d82a71e0e117421f8a9c82c3003c77d8ef51dee06dc3ab875902c2196404280cf1e1a06bc77686d103320c2446188bc8d37))))) (q (q (q (ReplayFast.packedGroup 6 0x21407a8d1304aa33fa01ec179007a03c40ad9126807b05e406f803d0dce230c81146e78dda05e406f8b1d058207fc04882cb0722071c48c81f919ba17143a383490ee61c343b086e715bd00f6376803d21f6055486a403d82f2037c0488efb01ce0b2c1c88af9038e00f466e4af9848e402201ec1f90b8a1d1c1a487730e421c7c197833102aa3fdc84380590ffa021401e80dd006212241d746ed82f202440c986ed21f6058c8af46ed81be0e440e381f303521bb40b191dd01ce42fa376d12701ce424a0c9c19321da0554894419382d6058c8654179832605e4376816d22711bb60bc81930dda2c723aac5ed0ea91bb6160825b02da2be2318c62d0c621c8a2e3c16902da43520bcc193163a02442e3816921a23d9c081800f058207fc1c882cb038e07cc0fc81950352337484e817302be05e43b0914b21ea0a642e2831b068e3c322e3c0910206064c58e82c103fe30241c882cb038e07e466e85c90b8e057c68783470ee61bb456fc31b063a0a6412a8ade9a1f05cc8944c0981222c740c98d0f0206003c1658391038e07e466e815f1812043c0a783470b421dcc2e585511e263c56025813e9e271cac3b082b10dce0c6a604c25b02e644a42e28c09225606fc6824f0d8dce1dca785c2af1461343e08182cb0722071c0f981f919ba343c0d84f0982d243aa687cf070596021468984630b4a343c0df816921dd343e1658d0f1a093c1e0af81692195302689384692255064e58e82c103fe015404080910326302480b9023036e3c14783810702e2056c16590672012043c0e88c1d029e41a4288905d08e62f4445b845315e609fc427889b0532095483586ed06313c1e0db82c103fe0154040906502e2056c8339009021e074460e814f20d213c423485bd17a222dc42c82f108a62bcc3dd88510506213c2cc835702fa078a782d02302ce3fda780c16b20cd342e3a387728327024408181930f661f1c781839105961d84158826d0629339e2d085ca832702440c98ce71a1606c277dc24720c92c7658e902f1df605b48a74eff87520e9c3914efb81222c748178f8f1f1a05a486c817302be4634881810f038a053c28891831df6100c1ff918b22f63bf62e486f5096e11443b04efb963a40bc0b9918d02be440c048816921b2043c60e81c5029e141c3a681031f1e3e341658391068207e4391855519ba1d843b986631bae0d6c6924ef998220f8258ec09101fe230c86c819302ce453a0c9c09101fe064c1c881c716390f4e1d083d2964311ec1f9403f807e2c8277bc4cb09cd3bd677a80e301e242f277ad0a101ce4572593c2551e5902c605980b101be1f4c43e827f05320c6c36b86ed164d33fe1a385a5109e1dcc3e086b908a633fc18d4ef38d721dca778c48907e53bb608391fe9d031bc43b04d1380b6074406e4d0f84aa2c8a686c67b0ce5342e78187c717e5341e36b86a29a0b0b040ff80811e4d33fe14c827e99f70b34375831899f3095442746cb80b61b2a673c10319cd33d6379876099d70c54674c2b10ec12fce1c882cb01f2011c1578bf299cf0e440e381f299bf0acc3b04cdd87123086196836e86eb0dd406e42a7859607541534bb583aa2ed260bc5e50ce530261238090980f1abc06e4bfd89e2053a5f9c0a7063624963408760832703fc9634091812245cc8a4919d1f5e3eb402a82c100fe306c824819302da05cc0af816922a6470c88990df038e0fe408790ad183a053c070884f238a144457981bf124a46ea3cdc1d100b61e6a04ac60b07e5024604a8055057a02447cf8fa1228e01fc12b8c1b207a03ac0b6817302be05a48a891af221a43740e383f9021e42ac1a38341029e307401a85070a2246c439191a7037e11cc42c878f00da0ffc8d1804b0bfe13945e9c3a107ad0b9624582e497770e741f84bb7868e0d043914bb585b2489a457c5df0ce5059697783e6812302540ff82bd01220a6c13f87d313ca095c4274091812a059484e8257115e02440b68fa5202d22be7b38f6901ee0fe48688169258e405a0b2c081012a0af402a816501de06dc5da825702e2056c0b390bf2126421c0e8810f029e307428890c1109e22bc85b4bb582ca02547d2816d036e03bc04082bd00aa095c0b8815b02ce419c8048ff703a2043c0a78c1d0a2241a442788af20b90b963b882e482f300d4070817897331b5c3274095a28202548b54b978a360fc25c9c47b097124be07b892e95b71bbc3b04a6f805e0f523cfc8590f561e3c608879e8123024489c4883840a08da3cfc06d000a0f823ccc7250ec1163e42c92d885cb0b643694181825608540184165812a095c04840b7873a06d2048c095057605940758af9016e059404a82e5020a03ac0ff82bb0122163c3cc829b006a09fc0c087d31e52248c3cf806d092e220a3ccc055010205cc0af90bf2126043c60e884f2182279456d409183fe0aec592829b0122337413f40918f1e1e64075829b006a220c048818100da067424b90ea85cb02dc0b280951726071c07581ff00aa0aec04082e502e6057c85f9093021e053c60e884f0a2243045798a6f216d2e5628c88f89727071c05b8165012a07fc59282e581d60aec040829b006a0b92592c169210d2c760d881f2816f05940758095057602dc57cc08102d2435402a817302be457c87d81d1021e053c60e851122c2213c8ac81bf115f) (ReplayFast.packedGroup 6 0x11ec25d4f59858e0a947abc203051d3d560168a1923d604ea7a9c551115f132c4574f518bb217e27a7cf1b01ba021c1b74f4d887e10ec8414f4b8dba3d2630b88a49e8f19d433d842e9e7712243b94f37820a03dc8444f338ad6107a796c2bf22dd3c762068409223d3c6e04482d101b93c2e33d866e964f11546044adf823a4a1250fd0110cb2402250ec04f006128662f38a178e961c8a503c3070d1227ee04d82b693c31b6417949bf8a1226ce24383f687b312041ec49a186da20b248fc2b3063f03e40534317863e031c18b4901a3de1da246bc0a10365212e1c982a70ba51aee2eb85f48cbf219c42d46118bae18420a0c111031504f60a08019027918ce348876685f30be44f086330ade27ea319c8d7143a27842ab8f32889319dc3b043d9874a0fca17cc3d905f2247a1ecc44911ae287439283d9140e1a1c3b086bb0e32139c4df43d99342235c50e8725010601f432f87610d121a0c33e89b31432285c1dc83d885f3268422482f9140e197c593807d0102139c79b884b0c660a8232fc44913421c6456f84e7077626fa17cc8d7143a1c9417c8a1f010601f404086430c8e286448082e1053e1f5c4388f0b0cbd2c9e59389be9063139c38992648893112435d89bf0796281c418891f0d120ec446b8a1d0e4a1d8456fc759142e176456f8f178be63bf642f8874964b04140fc483188922c941e58a071dfa1f5c41888710eb23c6a77ec07d01020a82418c8d7143a1c943eb88711e39112677e89b287b3125c56f883108910f461e8801d07b1302607d80a6964f15f44d98c090cf62c9c3428a1710ea281c2ec885f15f30eec2f9465f8cbe3cb24e7c73f24c9235e46b8f17137e2be429484e90996268429b89ce9e2f3c5c57ccaf9113e0be450f8f218e5e1d4257ccf21140e08f478d8f3b047a2be43ac8c0993c215c46044f3d864e0dba79dcf210e9e192a79bc2f9143e01fc04184c1099627844e785910ad93c8646b8f21113e3bf44d98f37047a3c2c67c4f379e6e27841e58f329e170be450f8083010219fc33c8f0b14313cde38c84ed16493cce2b889be9e5b285c795c7590ec13c9e193833c9e4b0f2c2764f238e9a149a790c2f9143e1cbc4d0854f0ea13c7e26584e891af235c4f04f1d964e1d8278dcadf142d235e2ba857111ad3c5e2a189a091af235c4df4f138e561d82786c5290b953c2e50b865f8d22197a4a5c5df0cd920c6438883091af235c09a835512953c2639587c49e0f0c3c1c94f0585a20e22781c7270f11258609984ec9003178c2f0803085f32784400884b10ee1d5c17c8a1715be281c39387610d0a15cc4d942f98eae25820aec2f902b9343e43c85ce964b26fc35dc57113c11ae635d86b901ba21e425a85ce90f307b40f380dc90032c944fd88790eae20044f089618ae615c44d989bf0cf649da43cc07f010616142d089e1139e131c2b64801942e3bf44d988010e0a1cb43a2873b139e343c50e4801942e01fc04180810ee61a3432f887910020d941c189609e030b643674d0f8eae3bd444f823d1a1d3bf62b989e09df71d5c34d4ef58a761d42687cadf0f12281a67fc30907252c9659287570aee302267cc7270ec1302693b89be97ef0c2437b4bf384060a42593c67b0d0a285c5038adf8106020456f4b25810601f4040857913661a2433d8685123e285c50385d90cc221e43ef82a0963b136443a4af98106020433f8677140e285c56fc5d90cc122be09a84e88f8b19f43b0400980aa20649798af325f6002412147b3810611c442c47af810a03dc06e4775803208ca379d25b01ba02140d746ed80920292373c27d0eea3dfa2fec0ed01c203ac85745c787c60436086806c84f3072408282788acf014c27c88990f5e05220efc72b0e4e08e20c9c5e50cd905e6344845e82cb09b4795407981fe01e2059c723040a00c42f0823a812304440e181a30315019605a823706520cf201fc679115d00f6048803d22d6091c81e803f02da454201fc247207a096c0b9815f02d246bc88690dd038a043c0a78c1d09e21d3428885072362469c2398f0b215600d403280e1007d01967d08f9f08060ffc8d68efd234500fe7d08f9f00da1e3c49683e1072a0e5c8d18341009a139439185fd07ad00f60488b1d02f2037c059803d00ca019c07480ed01c200fc8ae90a1010a171c0af90fb021e0b2c3cd8d1303a2458c23d814f22b213c43098165109d00fe01f81931e1605cc0af90bf212617240e2839103f1064e0078f07164a02140e2805b05960e443cd8d13054e07e42568cdd06361dcc15980b18e0a1d8201fd0bd1e163c2201ec17901be00f401f90172272038c963909c807f00f40bc80b3015e037c58e80910162064c01f902301c6077c165815b1fce2c9c804808500b6043c0e882a7029e41a4278884f0f8a21442b38598807f00fc0bc4193848e3c12058c03d02f202440588bf7204603c483240b19dea037c9638f04807b00f40bc80df163a07fc04882cb0722071c48c8cdd0ec6064c3d98f0301621d844f286f319f20c720c9c17901be024401e81c7072207cc0d487b31fce039c832403d82f2037c58e8091007a1bb40c981c5072207cc0d886e71e023fda376c5c90722071c0fc403d82f22c74048803d1df6039c48c86ed1e062fcc7f346ed838a037c1c881f303621b9e0e2839103f20b2c66e82c103fe)) (q (ReplayFast.packedGroup 6 0x46a48d283ff207d49e6023823aa4b70e7c276525787aa139a92ac6132179491e24582d301b90be6309863505f149162ab9264a47f1ccc3a8523b8056006411c4f479e8e19ba91bc0eb217948c63908348a17b171c85e513b891607543b885b09f0715c42bf857d1529065e0cb8f8322753fee863900d02aa3fea915c7390e661cdc7714fed82d63fb26e9d2292606374a914c6950d22373a913c36f054a4932910c35b06aa30c290fc3c107762d0290ec5152505485e2fd92139f7a1b72906c26d054a181c905c203046d481e39183a1240b17a401852018e5e4a243b251ff873a206a8fec6231de120be43c859f029d0826104882ea3f3047c94251ef9a160e228eec4830b61471633d85eb085619b28e1c3150d060c728d8c10319d546be38887090e2e1c74133820b0592094a8d6c0490145433e7fd815f219d469e2988535234714ec72150b78c2642da8c1c05b23060ffc201911ca0df0fec837509f8b8616b20cfc4d50e45065e0cf8197213d46762b18561099613b28c6d01f204a0fec810518380b60164802917b87f6402a8b7cf490db545ae06a80c30dde12ec3428654a2c7241c25251618d2a18528afc6951ed945760ff892094270b0450951518d061d82301c4e522a21394301406180c21f1a8acd06508863fa237ec6fd0c2945568aa840322ad454e38e87110a49454600f80151e2604fa484c07f1211453e2eb85f28f3b1d2489b4701804600543ce46fb8e021bec27d4f2589963c92894c6890142118286cc023002a1a0433f83d4a1a347d44214ffda1b23ff486891290c92453c8a3834d12a2126c49f514f92f2126c4c151299ffa451c86f50d19ffa451c86845c78022000c2e350c1898649ba7fed0d90e4a017c02d8059003e00548a383cf1ffa04fc86087610c063fd40b4912907f60554803512980b601640aa90049feb017c7fa90e3880610248714ff580be01647f9cff507f63fca807c05b00b244a27fed26b06fa436406a80d10aa616cc7fe899b0ade265a7fed12500b6016420183fb201e41640aa84e51ff9452e3c7892d07c1180e01180150c060f5a892c05f00b60164831815f224945267e08238a28f1d0487651398e7e44da7c4cf8905dd44de02f805b09961492897c1f521ad443602f805b00b241cc80784f520c543f60b19000a1b3436488690fca253431c89481672257056c7f6512980b6431c02c8fefa00205547f750c782da05a40af90c6a21b035406885b0a1fb01643ea872521fa1d84881c0d5018612f434084b8a1fb016c02c912f02be41ba87dc809117143d600a80210d0a1a2411d50ef8d0a3c4a86ec37d21bd43663ab872521ba2b6c86c50ed80ba016c1928348a1bf437c478834d11d9437e1ab83511261436606880c321b1437606a80d1018612f486cd0d506fa07e286ac05b00b24354805815b204943560b6815f21f943464b690cb869a24d2860c98f0aee266a138c27100ed42fe15e8920a17b22f412150b7858a090a580cb01106d42be0218074901f203c41450ada4660fca852c62b1ee9428e06c80c903f10aa61678209055220bc33b8318885f0e7c21750958ad606127e4c053038222da7d7c0f7034a028a751c4d11cf70eb43914b1986ae0d3458c4df18e5647ca55bc1f1212927460d781b302224a124e0c9d114861684398872d0c5a27024e9c4850cca0eb4218462d8b42290c3ab85511f5e172c1a084cb0e52148427392090c5a1c8a4e0c2d913a615cc2b885751bd2270c4e08e4f155a0e1c36388790b9e12c406e49d385b23a8c4f48e3513d60e1c363857f0afa037456190a11bf927463998e690e621ccc73d8385070e0e0c85185a513a6274406e85731be215c42ba8e27156e026492e8fc92509428e4e989d10e5a1dcc36380dd0ae615d46f88ab7214312c468750958962173a466c8cd024a04a455448cd94ba049c63b48bfa12a22fc09488cca12b049c0928936a123016c0a7802501b941ae02e8253004e0372834c89f204747d42f950178eb61d82359c6b30e861dca808c4cb20131d343914ff787763d427edc3b90be53f4e3ab875900721b3616c86cc9f9f06bc0d68045014d3f363a685209f971a4478bc5d91e2e196a7e4c879025a06ca7e3c68f0bb6196a7e2c68901420ada7e1c2df0545305e0458089182d3f0634387609f7b217c4444a03940615bc4f84fbb892e1b6a7dbcfb7212a10ec8484fb7887e110c88e4fb586320e4a7d9c15f20a93ec62aa89ce9f5f132c2d087450a453eb68f687669f4f022c044803f010a00a400b867b1f4d3eae33986750cee1b4a7d4c68d0ecd3e6e3408f9a9f4f0f5c22f4fa38b0215d44d64fa190c21fc27c7c08501120c247c74f9f8cb21b727cbc085010e3e5a7cec5511e3d3e6e0458085095e11727ccc5d90be93e5e0f781ae92731a342ec82770cb9233e4678127024a24e2467c8c10252233a7cac8e10aea27c27c8c61b0e453e3e34182b69f1b09dc89b4f8b848e0e4a7c3c4bd08b93e160428087035d3e0e0ce90a29f030b3c10482529efb19fc3b04f7b8592080413082529ef32d7c5a683b916851bf637c86fd09f5083e10782110e453dde391821106dd3dd6100826504a53dce238839b0c260fa27b7c08308de21622cdc5bb0b353db639a87669ed7040c7b3c1c701b9113e22787609ec7040c0e480dc9ec312241fb4f5b8dea) (q (ReplayFast.packedGroup 6 0x4ba29e0c5731bd54ef671b856f1c854ba61c1887518fe3204974938d0832172c2949289277a31e29dfc57514a94ef643a8c350c7e4c8a944d28926cd4eee639857318bd4ba643a92e8a76f15c475553b38d021e6243ac38310e94e66341901699f319fc67c50a18afe428243ac8750d0210d400e8683005e19fc11d53098ae215f46fb4875a6ca15fc43a9399271a15c498453af86b63102984cc991d562b045239308a74b15bc560539990ea4aee2b885771d1d42862b88577157521d69b288749f5f4e3452392ba90eb33e49d2938d0afe21d47d790a0a71b11e49cc4faf88324ebc2e785cb1f5e14a406d80c9255e4ecc2b893b71d3a2b149c681ef0d3a0c5431f8ea4a76f3c8444f91f5069e4eec0f793b6a7774aec53d53b79a3a3fdc6ae53b38ae23acc9d98ac6a75f15c42be8f830b9e37fc0f793aea76b15c42be8e00a1434e942bf92b9095e173c2b893b519393ebe98a808b1efe1b9c00e80f7202e3ebc051870d06de079c85053b594b207bc9d5c35b18714d5e1ad8c46a57315c495c4875a74a15fc20c93b526ae4edc25785cb27561a3424286e7014215c455e85d90cb621d442f8ff715114eae2948bf70dee0c142b893ab1e42227c8fa834f1f3235729dcc39f25814ede13e8479090a2fdc2b8857d275e4e9a9abd3b5274a15fc2b8857d192a327452c8c63014212bc23085cb076214a49ab8f50a76b4e942bf939d0ae215f47598ac71c0212bc2e793b383de4c729d8c69d0e6a1d929d7c34f1a614e961b893a4a75315c474e52b98afa318a142cfc5050a4ae29d2d3a527524eb62bb85711d254eae6b2834b16fd4ea62bb8571069e356a9d3c57d1bfd4e962b8857719254e8e2b8857d0aee37d29d0c5710aee3a529cfc5711d654e762b88c9ea7370d6458d5399895e09f295dc4af2576173c1c892b4a72f03dc0515345865a4d129cac73f0e454aee7bf801d25762adc05153938afe29829c8c57d15414c4e2949312a71f15f4637538d8bb2196c77e8f98a7170f6c30a53898bb61a7495353878af631d29c2c54918954e0e19693818e960d229bfc57715a14df62bb8a5aa6f70c3c37b5379895e173a9bbd26307254dd625785caa6e71cec3b953718b02317a9b7c57d14e94db61a783711a894dae02380aaa6d30d3c53f4e7b875639ea9b3c5db0d3a196a9b2c725202d2a469b29367152215e455353678af616046f153658afa15dc2bf8a96a6c7011c0525361955e16046f5535f9a5a160453b535d86a62cca9a3c34f268d4d6e07d80a4a6b317cc9abd1f71e414d563998d58a51b4a3463d53538ac63f3259cc34f16714d461a58b56a69f0d4c59552af88f24aba9a6c52f0a8636c29a5c75b065a28629a4c69d1ed94d1e1a58b8a949b1d6c18482b7256a29347bf870d005a4d161b781cd03194d0e16c86f6a6831d5c3a28722a67f11e425e533d8e7a18d299dc7490c694ce63949238a66f1ca480b5335811647ac27384e9073e04b401852e39d563b947418ee91bae4b8c76d5333a5123f1a998cf7f08f2118292dc08b006204e492d532f83ba29fa5cdcb9b1b054cb61a68d82a657162c7314961879a2582994c87510be3d42993c1ef13a14c96016801d027d4b8e34a92e2a6470d645845321869e0d4c59f4e978d3a3a5a98fd27319754c761a78d66a6370d346c5531580464c5298bc4d100614ae698b830925724ad40118f7ea6334bfc65453178142022c2428f7f00460e7c89484b301ba061c0e381aea62b03547bf4cf98eb633e295cc0a101160c245fb92b508964ae2989c7490a414c461a78d3ca61f1cfc290530d907e218a985c70f0ec14ba69748c72a6130d3c6b053078e3a1c4429053058d2a4a4a981c10509794c0624286d0a5ff15bc64e52fd9d463dfa97bc3fd0c294bd644386daa5db126c36d52e38b224b8a975c7350d2a1d92974c56f18e94b9e294926aa5bb4b7472a52e387be476a96ec6951c993746348869d1ba13afe348869d1d7d393e348869d1c9d4b6e348869d196d4b669128722a59f16f48b152cd80620cd4965c4d30e454ab62ec92ad1fed4b260588ef29cdf164473752c7821e0d22962c4d302963c8a960c04f07ad2e6e1a5834f17354af61a78d44a57712bc37352b7850a022c18492b51efe008c1cf92b7257311842598374a56f0c2495a808b01360dd295ac4ab255f121437b50a185a2428478d52ad9dfa1982729c68f1ca54aae29b9292a54f0f7c30a52a58d224802951cf210ea21ccc6485229a452375294fc3f10c694a762949264a5371a449495299869e354a94ac877116a1d9a946d28d1a894a3e1a78d68a51b0d3c72b5289963a49ca59cc353167114ae29e853f0a5636ca917c2d30da1483629e853f18b5060611281808fc7043c3f151618e6a45828eec75d07f1278607989e08b3711a42cd509581de4ab22b3c1c10acd404608088c280d303b4034417b81d605ea7b8c1bf21292c661ad8b189ed71ca48084f5b820e3d6a7b4c2cb1ed505960838164914f11c445348a388da228a44dc2c31135226602b88989ecb013c90641cf839e47727afc1c5029d18b63a2862c90f703e443d4f5d801e48ba17cc07f0eb2020c7b492431eca02047af88eb1eba4adc7b887170e1e0be2941c75b039a10724a5c679129547e60e791f8a35f187c8d751398aa644e240ac2cf102949f602783d4a34b) (ReplayFast.packedGroup 6 0x52c62bb856f1b3d30062b78c00a95f15bc6ae54ad8ade2eb2a53c577294d52ae2b78e2e9c6315bc71854a9891e116aa53c56f18e53aa674c8bff1d5217eca52c85f0fb5528e01784d4a9430d34629549f869a3262a4ec8631046105aa4dcd4106ae2d7aa4cc3a107a9525e3ad93ff06de00ac01784d5041d52562918525090e16c2a49c1ad035e011409f54918a9614d46ce548f8a8a14c46d6548d8a9636a2a45c4d123f552261ab8d44a68313449a0528b88324a2aa43c35d17015216241827ca9070b8436e548189a21c8aa3fc47904f951f620c83b108b151ee193924ca8f331d42b88c9290af215c44754779c6a0b8c5f05475809206c2a39c5850a4d51c62b7946f8aee38e2a36c2e323d21b7424d8dd2a8d70b8c36e546990ce2212a33ce450afa3832704c57d1c1151963478ec2a8270b8c1708b32a7ef504c9fb8de0a8c722148f6876a900f221c442823d23da201a62fc5770af2317aa07cc750afa31929d1c48308613d26a078f4924e537869d18de0a8c306b40d880f7014d378e68e83b71a6137866f185790ade37826f1cde30ae638b2a2fc7270bba285aa2ecd8d0af23682a2dd2430a4151662a085451b8d4e16a2c8d3ea41b483462d8ca90a7a31fa906d45b241a4e12a2dcc510a8631d2a2cc5491a31515e9108c5b069a34a28d3c5770ae2356a8d1c34f06a62cb27c3c085011603040678f868a5b15bc71a452b8a5a14ac2a691a71c5114b68d194530a59468e8d18e1ea8ab14dc6d054538a5e150c6d65451810e009c9ff452d9b8e14b4739543da87a1182a27c54f18a1513664e85331905512e241848526e551262ed868f0cb9504ea099447864e511609a833ca887510c64f85871921504e9fb9413286d510e2c58589190551062b78c4ea87f125c8b7543d884e12f2a1dc15b09f950e62a6853b190950dea189156a86b03e418c539ba736311aa19c56109cd4c7e790931ea86315e42b78c62a85f030406581f91f0950b61998031285706249ff54298a76153c6d64335819216b2199c333066a00c2a13c087010a06c2a12cd650ae634e2a11c49b23d150860d681b101ee07e2998d33108bd507e1d780309efb1c9c7be541d873e10c2a0dc499092a36f2a0cc2e31a99505e39794158d2a4942222c58b1a99110622284412169178e2f185dd2159504e9fb834d06e24fc2a08c4cb0aa6139aa07c6950db5503624483f0a8171a4439b8766900f1a4432d86f90ecd1f6e17187db100e0a8c04681b303ae0e3aa04d40728054fde39393f6a80f15dc2b78e32a8074aec71f53f98eb600c41999206a7930f7c8b0532ba7924caa703d3e11c0e3a3a92dc4cb24b5381e2b98e06a7ef1a1480b53e5808a028a135c26b19314f862bc856f1bf54e962bd93a4a7bf160463453c98af615e454e532b9c0e160456643778eb64f92142c28506ee4f7c9e453158b124caa987c5790ade37da92dc553261d0dde14287290eb64c541bb938d0b9e4f7c13e843501b60364017802d003a0eac1cf93f924b613b40d187610d060a449ff8cdd0e2a3bca1bbc37727c2382a9fac34d1ac9382e9fa85730ade382a9face930af237fa37fc6ff06714f463a585e90e454d9e74e856f1d714b262c885891ce54a2658e8e930aea2b4258ec56f0af62b121bbc2850eb64f8413e843508f200bc1d5839f163a3bcc38a83772512173c9e884ed03464ffc34192c8a5130d6c9f8515798ca15cc6494b1d86e24f8421a839f075600bc13e847901b2036c14287290eb64fdc9fa93e1086a0e7c1d5801d005e09f423c80d901924c54142872908322c749fd93350a5207e48ab9289269650128abcc4718de32ac0f08c5d077212548ab4b1d850a4fd49f0843507560e7c20c93f327fa139c31b940326ce2c749eb540586b630fa9f1c71d0e264f8aa01cca30ade325a9a2c32d268a04441b75401993e15bc65553ff86de0b4414853fd992a15bc65053fba7f6296c2ba8c92a7f715bc2bd8a58a7eb0dc49fa53f9948e496a9f9d3f30ade15e470053f587064f8421a839f075600bc13e847901b2036c14287290eb64fd49fbc5cf27a213b40d187610d060a4466e53f5a7c20d3c9f853f39c1a15cc74a53f1a7de34cc2b98d5aa7df15bc2bc8d30a7db34749f5c54927d317d49f3d1f70ea129f653d856f14f94f961968f6aa7c7093c31a53d181b24f429f0c28527bf1ca49eec681202d4f6e1d884eca7b335c42bd8a80a7af14a493953d58e921c8a9e9c35b18794f46064847903e6173a9e5c3b1024613b29b6d36d154215e4568536d8b0215ec70552e9a5d215e42bd8a98a6cb4d94699858114f94d962bc857b14e94ba6701858115914af63a59206a51b4a34706858115a54a362bc857b15453ebe02584ec90eb4af463d4285a6da1a049b2887525d24db43408e33050a4a347d7856f1c7d4a3643a92e925190a1643a92e91cae21d49748c7b26da0a1495e536d90ea4ba421a83ad07564f2c974887526da31ea9e5ca4d1cad4ba69e5868126ca4ba29e7ce310ae6379a9e6c69d26ce21cc7b653cba5d24f2621a83ab075a293295bc5731bd92936392875b065a1d0439142858d020a1495b8a4c850b0c243408284a5d30dc497453c7898e2f7a5fbc68317ed2a96552856f0aea2a9a552ce2d0af62a929e1cd3d0ade34fa974c87525d24f0c1aa8d48a78b15cc69653c3869a)))) (q (q (ReplayFast.packedGroup 6 0x47d42cb8f51076a107a3edc75b276639b47568c051c72359c75884c31b820eec7fb886310be20fc26e81230fb551562da84a90ba54f0606485b4a74f4e9c2b893c0a74f4e9c71b544588221aea9fbc3bb1b311ae635c8772a78f13149e34189896212a406e4161865a06249fb945502c23ae4a22946d86aa3282a22d445031251549fb81811c7551561b8832d28aa06249fb856f28da3574a22834f27f952fe2bb8d40a8ab06240b093f726cd06261968188a8a731747ed8c6e84eb0d6c498418986e209d41aa818884eb062413a8161069a35c2902c7490e4626ee2f39204888b1a4417184450ec906261b889bb04ea30ec1ad8188a89b4f440184e2da3da16443b449bba88a0dc413a89bb03120d6c6b649bb937609d4a3c49bba97e0624a268275285651443ad8e2d28a60d74a608f9910b647b49a485710e5626ec71e93f1293d38b6a5f818904ea151c7165453a8a6515470f54c18a8e2d72a5fc189289a52be3978c74a89b513413a9445070632aaa54c3c509d9513613a83830dbd062613a8161031232a29f6c04f07aa1ef6017823689fb1ef427e4189a88a062213ac56f04e94fae1a78bc0a7570d7458d427586e209d298ecc631fb6313a988c5d724e647dc2fa4275a95e52a413a931127564c74397875b1ed617549f5834f1a394c76a5494af263a4eaa988d4af29524c44a53427584ea5134a57872f069e35842ec93eca62315dc988544d84ea52bc98ec383263909d6a5794a902c252fca268c830e5e53044598274a98313643a854bfa9520e0c64f54b587064c6aa57c56f06e20584a5493f5a7ea3272a54d44528db15dca36549f842a0894018546d86e251b2a4ed24d03460cf2a36c1890ade0d6c69e53ef869e32020c4c18927dd51962228766a8231a0423054038ae2300a9f8c4d114314fbe0b093bca51f4a3c65053a18aee3922994d4b523cd455e2d487729f5b2ea41a78bbe994b4ca4a5e4c758ea247dc7cc4189a75a05861b88160830315c4745416182c24fdc0c08d691d1615c40c48e3a98033eb44424189830205849fb832d288a0d34650418186e205840c08189194a0d346b64189864e51140c08161280506060c48181041a37820c0c371030206240b0820d18024fbc2b88c74980350446ad4181831205849fb832724ce3004a28838317c6499c3ad93b322ae06042b88e408303455c93383270e4a451c19e86df0ae21a4469f8e4505c62d74222818109a24d2c9a48e3ca2af0c9c3ad93b30e4a356c4ec8e951d220b8c348833d1c8a11145ba818109a24d2c9a48e8c9c8b0b9c9098f9883130dc40c446dfa74239120c4c16103121b7c9f8834d22ad1b7e0b0818907061d6c9d994650dbe51b41a68baf190a329c2c882e30d2251eea3186dca8db0d34655542b805650aaa32cd731ab6353c6b7940b8e6e1644a6946df97f23a4474a940b05c61a44222c5d9116222d48fa87d9047a185c7a882a30cb6111436f540b9cc23a44a058e9498eb0d3463a5411869a324a0c4c327288a06225f1cbf90ae22f8a0c4c3270e4a4fdc3a08381292e0cf40c4804b029e0d249fcc2650c194fbe2b88d3ea7c32d442b98b7491cb022c4724ebf9d7e5194766416186e2058298ac5771c954bb62bb8e589cc701aca4e85fa98031cfc392875b064e499ca3d833d034e04c40d18393202e0b2c13681650de208dc3458319005e03241eb92fd08b521cea6787648a5b52f4439876a82c315bc600852d02c24fbc2bc8c631bfa19241a58b4e98030c9c0b094451bc12ffe025860c8a5b058429693ef069a50c2296c16127de14b49338de08a5b05841c193f30ade14b42bc8bd88a5b15e49f094c1180237ba0b0d3f70a5a0584a5793f70ade2ffa5f0c34d18ed058629693f702c2499ca55452d8eb64ecc0b08be10ade358ca6892670a592f862b78be1262a398c1a68bac9cc74c545f08161285e15dca4f873f07061c9473184cb0aa6504478f812d227204cc1d883c527f252a4a364e63869a31ca5f0d3151cc60584933856f17c215dc71981e10d2222449768d9e9123532444853159cc605842b78d610d224c54a088d1d07624bb4a54cfbd1ea14c562bb8d3c9cc7398c0b083830ade4c54a37c34d193d4c56933946e9cc70e0ca6141618eb64ecc9fb81611cc615bc74d4e6382c24fdc1c194c7295e15bc98a8bfb1d32398c600c1e10d221cdc3b294c911712ffe1a68c94888b02341d88419295105863ad93b3297e111460081610ade2fbc5ff873729a7176434885bf8eca22c48fa85f4888b52fc3ad93b3088a15bc2df852d288e53461a68c9a8b7f15bc17194c10b7e399c34881e10ed643ec1c745bfa9820b8c2b7873729a2527c3488765116a22e430b88090dbe16fc1c754d1864e5344a229406a9a30b8c34894630eca1b7c45c85bf29932024a6454c185c615bc2c585b91cce1a4436f889110125302a65c5890b1639a2a60c1e1299111163ad93b3088a53042b78d612996533e45894cda3ea3e62a65cd4d1ac21cdc3488764a97f0e0ca5f83270aee15bca228e38a9930b8c1c754c78ade3a7aa62c56f17c315dc5f041618b120582a61c56f1acd53062b78d62888b162422254bfa80215bc1a68d66a52b4a54a5ec5d90cb952ee0a78348a9730d346ae54b7854252d6a598f989eef1d6c7bb93fea9671f7c432452d8aee14b2a55c5772955) (q (ReplayFast.packedGroup 6 0x38a429c8da88ba32fac2988bf488ab38dc2988e6a82ef0dc40bb41a7a23a4014201911882ef0cb42e881770e52399c9ee81a71e960e0c6308e2d08aa4a8c44f889d23ea47b463781a309de0ec47a88e6898df058422a81e727fe0dfc0108f4f0b9616149388c6e9c5b1ca40b093dd0eb63aa2630c1610aa2487473492a3113a227c8fa85d928a64c747ed8e2d18c1487662785731891481e2ec8fdaa3ef3c843a8834f26a9399e73385d186aa069a0c3c18703460dfc2e84ead8e5e1ccc7434e679d5a069c7a581770706399a7fdc57318d1399e9d785d91cce3c7c27792a3076241a2733c5d928565144394875b0266399c265874d09ce44dc1d892070be647dc98f4ead834e0d540bb81610aa2069c7a593af0706399e1ad8c391cce30dc2c88c469d533e74265813309ce1d34a4c41a782ee1ca40d393dd1e963aa45144e6998d215cc64c4c6f993e15cc637445582c217342e981d5095a16d20d3c4551e9605dc39481610eb60cb4a28942b034e02ce7ce84cb0e9a04cc89b80b28ba306242e941a7834e05dc345933687034cb465f41a7865a50ac22a921d034e06b40d981871f4a053c7fd41a7a43a05840bb83831d520cb4a2884550702061c0d38e69124e0dfc0c485d125ae11721c0c32d28560dbc1c08209029e3ab2734d4551cd148760b0817707063aa4196942b28a211540f3814f243a13a42778713099a0f341a48927285a093c325521d865a068c1b782091d5b4e0c3254ea988aa49aa228c4510ba511567a581770e5205842ab845527ba28a6514834d2849311639a8e7c945332742b98c6c94472c646224455865a50aca28817702c2155c2a883830e521d6c3b0868b08aa25841c0837f1d520dbc49381891d5a13b41e2844f08ae4af40d986cd07ea17142468878924f28b451489ef1446261c3ed89269d5b154427281a3034e173c96b845a9d530db49264b9b973632fa402d31b198d11563ad816102ee1ca43b0868b2856155c1c185510e26133427092a5030e3aa40d98455013e16142da921d2466122c9f188051dd23a0c39b8eac9d530e0c0b081770aa2155c38984e1254a061c1bf942b029e137c3bc85c5034a116c921930106924a9c971816102ee155c38984df08b60d249538419070615447a5856d1d5252d466352a7849a1952952d42b02c20dbc0d6820903ce52ea372c5cb0dca1dca90bc1a30ba539a673490fb834617327e1c5cb0ba6169443c4f9f873a0fd27a7c4ad096a3d3a32dc5d90cb5239624288e49e97511c0bb4ead8ed222c48fa8f990d763b6a716c7371c5920164028ead1dbe533c9d84ead8d223e6442e876a9d534f3473e940b1dbd20166118eeb100a362a2b6c56d1d6539a627784510b9505de1b881769ccf310c9528c469cab0d3c6394d618ae2326a5f7c34f18f905de0bb8bef070615c41ad8d67295e3582262c4c5098635325f7cbef1c670d6c6a24bef87060d6c5f74c058d223d2c7904befa95e352a1e0c3c127ed2fa62d086b282ef0cb40bb44558ec211542e749e98afa31ea4e3d2b927751bee2b88c98850b1a3c953417782ee0a1437d93a6850b05dc37d8371050922e68fa92f4850b0e0c41e93b7070620f40b0875b11721a0478982850ae202346b28c031d6636fc1dd8f5110b621948f687df26923f0c752863f16fd22e61c1883d28060e0c41e8873909215c441e8eb31d5e0b8c3488dbf10bf0eec90b48498ae2359241ece5f1a92395c71b8beb0eb61f6c72d86811e26201e1a68c7e8fb70b8c34888070db91bee7d8816089f7201c36d417782ee4e9c92681870eb61e64345942b029e13ea151c2a30ae24ada27dc74106fe0d2431e8f7485474ed471c4177870605dc1b882a3071f4edc72b42a382c21d6c1c786811e260a1434084af09f615c404682a317d513ee0468c03054713ec0c381a50b9e16d424586f705b63e64a5982a289f70dbc13994b6871f13ec1c785710adb35946018e6b1d5e0b8c39b869128c90e3e7148beb1a92396c39b838f1c6d13ee9cf8e5e850b1a04257845d050a120c373417786e21d6c9d987db0ae205dc6a28e591caa38942c884c70ada389439b8be905c61da445888b3116a47d442286170bf613ec1fd86e08adb15c46d241778ae21d6c9d981770ada389c2c894cf1c4e1cdc3b4456d8bb215c4348856d100e1b7436d883d278e2f7c39b85910eca22c445991f5112a21147a883fb0df520f6a0582e31a75201e34894630aca201a404c7370b2221ca2b6c5711a3236745e684458e6e0e3e2c8844482ef05843ad93b30e4a51446a58bed1c56271c72e82e3098e0e3c3a0837f0702525c0c481770b9e16147cc885b10ca47d442487df110e15b47cf91e6900b52947cc438f8eb64ecc72e8d4b17da0b8c0eb838f299a20123edc75b27661f6c7338d611c66130c6dd83bb1d52048c26e883d10c217ea3edc7db02c21d6c9d9872528a2217c4048e6913d236f439b84c307761d041bf8381292e062445c85cf0b0a533c3b448b983463d44431883f09ba04a419e8c9a9013514434888091fee216c8fa91ed110e1b743b3873728322fba404c1611a3a265c6d58bcf0e6e130c1718c0506fe0e043b38189116622e42e7884510121614a1d838e980b36ac39b81d7071e43ec3b3485f8eb64ecc21c85b7032a160c70e8d3d1c6a202ca3b86911b3e1b744439463100e) (ReplayFast.packedGroup 6 0x158c3d2816b0fa133e60a887270cfe1d8402380f5014208cc015802f120a158c3e8852b29260e440f28637079e1c3c38c8d9d19f21ebc25586f699f344ec778852084ff196413f41518c0e054467c92b7826a483e2768f2b8e420cf267cc1510c0e18dc33f872706961d8438c875909ce14a495b453d89da3e743898721099e47ac10084db869207440a742098e4e38a43938e672915054667c860701ea19fc36b8727041214f479587610eb208c410e853f052a1ec40a8812b0352174c2e787a9183a127e0ad87a682a31f3c3df87590f4a05443e8840709b633646d28277179905463e787bf0b6e05440f685c50abe029c03784f10872116420c8811072e0fec1f0920f093d05463d287a9035a304c0a887a69e573cac90ed45713a2150c88e4c45818a4f02604d22b188914fe2578c088a7b021429f92bd243a14f295ec53f010a19fc3938f2b008e3a141e78760a43b49b4297921c9e5719fc3938f2b069618dc95b52b985aa094a95bc9d125322c0e1aa835d16054a9e2b187d0a54b15dc5de529d85b21b52804c48707e53aa67548c229c530c94804453f841219fc714853f06b62e8a714c02f003a38a411952718e363c4a8dad073236a47240bd91969c5303d42b18de38fa23c4a34cd04b23720ffc8de42098c6e03d433f87270532028410487610eb210d415582af1c521f1c3d886f70f6a1f7400382bb164219643d687c303fe226c34c827e9b3b035c06d83f325e1082605086070c6e03d433f8727005a178411682ab055e08243b087190f7e1ec41a59271075e38a43e387dd0cb2055c5cd911d1b3a1f444df887f1bc64a661a7929306b22c5434e8b12a4e34abc13e521d825647ea742d1fb1caa3a1290bc74b1a521c8a906d20d1a913616438865c99af335c13b8d84a41b15dc6b851a38a9a50a289bc577223b468c9918c348dbf51c436f502386923eb608d87229eef031c06283889d533ba413b8d149d0b04ac19e4e678e9a4b2a72fc12b00613956194832b0061240639789011e4134a61978d288a5f034c2974e29a4f61d8270ec5130a0e1c8a6efc0c701921b52694c3310061318623e84b897eb151c2a68da097df1f443b04bd58b1639aa5d1d459291a390a404c2d1052d1f6e40487da93af15dc2bc8dec8adb19fc2b6483d940a27cc2c389d6869720f49908ba30696362a5a5c74d09a60cc43914927a3d600c409684e88a7b14fc906834f241a14fc4938809069614f45a54bbd924e35225d5c76b1eda3a942c48ec096d3028422e480597562da44024bab9b160d546234b69869e4d5a29fc53f1a52352429e8d708a7f4e142a1853f1a3d2c6e1a68b1a8a831504a484a238b1616245b449d194462c641a88b3c924f2d941a58c7e90eb05347914113822604543914873838e0e2241ed39b198d20be08881ae90134d1c9ae8d708fb732a45878359187515b63938f2a8a5f03441c44097812e06ba27dc87901ba025c4e844458b460534293438f9872164461b43758ae22cc21b9c7311cfd0a2e24d941b1b2108263938186834b0dcc1ba41878cfa3caa059c37102ee14a40b0832d28a250ac0598681095e4f742e985cb0e0a079c7a581a506de4ffc104828b004220bc1a440b382ee14a41c7818701661114a238ea9069e354c29b8d24888b05dc29480b3071e061c9358e830a72375a059c1770a520e3c0c383830166511c22284fb0a5e14dc1a78baa8a5f0d3c5d344fb978214dc5de40b38bb205dc294838f030e0e0c059926b17ea2f542b68c23183e1cdc2c8869109f61d9420390231161061e394832d28a2061c0b04445888a14bc1a78c8d0a6e3162297c34f1cce1f6c6418537189d1116222872f1f32216c8f686331a4e14dc6aa44459a5614dc6ac40b382c205dc294838f0e520cb4a2880b3030f3e74265874d1eee44dc0c340b382ee02cc88e8ddb0a723a12059c0b302ee0e0c88e856d0fb6377c29c8e88816705dc29480b324d6361a059c177071e11140b085290e520cb4a1594510eb602cc0bb852f0d220e0c88e856d1012355a297c529070649ac6c54445a88e0e3e0bb84451b3a0e3c3a684450a5e4edc94e81768a5f1d340bb852924ca395a222c177088a14bc2a3835b177d14be2948547070614bc630883d17de351a41ece1d1a961cbc2dfcf9910b647b4319452f8a5e0d6c6a3452f86b60e0c19681611a9634f434884fb091e0cf490b924c888b0e3c3a681770a52111429794030e9a4a72297d26517d511162228177071e1d341c1929d10e511160bb838f0e9a14a41c1926510790e3e0bb8927088a44741c788750a5e4a6437d444582ee249c1c184450b7e3eb429793eb175516fe2df85710a5e320c1a78d4c8b7f31842df8bef1c3b1f6c9f745bf8bb2352c6a38d3b0e5e1a442c885be98c3395469e444582ee0e0c22292e70ada15c45f54445a23a1112493c383124e2f7c6308e24888b0e0c22285710ad931862a38c611c3a38a43ed853b1c4d38a629d8e2a888b15b472f8d491cb61114714511da5ce05da493c52907060584935832d28a2249c19e818724993d2e22e86e7084e48b2754c54f18ad399e2a78c5c9c5b22c48fa8f509b3b151c2a78da497bf151c29d8bde98df36746374e25a69a369429b8e249b3b15c42a7853b1b39387668c85371a7531be63085430a5e36aa630ce1d0a6e367a22ac4550ae2))) (q (ReplayFast.packedGroup 6 0x2b44397872b11a213cc8ed8aa723d644943488acd0eb2179450b512593f244945684a17864a285a8edc3bb0a86460e9f385faa233217456545f78d1a089c5648a8b0bee2b2c3208ad10e5e18fc88c8ace8bef27e42fb8ad0a26727e4568510d947a443456783550c922b422fbc5d70e5e1d9c94988b1116647d443592f70bed443688690c8a24b1cbc88cc767116222cc45a91f509b2185c2fd8751080e1b6a886ca3d0c822b2c34a87250dae3f4c3b050d5a3d6139a864c35515a12f7695786af0cd9281643688b4940347b48af49fd8d1a2fda4fcc641159621743248ace90bb457c42e86ba93ef03cc2348bdc93b3176443085f4939748b4a2d49c9809e05aa290c2bd246d09e613c847b0a41070e0e18087020a4b0a3bec0f30ef920ae0e3882a92f3014495947eb90761faa167c089059e0372149c46d07360f82108c293051e084433649518cd248ba49ac0150042191411d483d907a13cc06a80d1018643744e4837d03f224fc4a9864912a212f44bc893493930344061837d03f213cc06a80c306aa0d344c38649130612f44bc896c933703ac036495f8776439a41ec83d12bd25e624d90d492bf257c7fe856092bf20f47fe895f107a035406885b309e6016c886853502be44ca4afc93b06aa275239dc4f3130e3ff439d873f1316162c4b9493f86aa09d2299c53306aa24fa299c74709e61d3449d89570b1624fc2998900907b13cc41e858b0b12272249fc74d09e61d1c49f8741145a162c4ea493f81aa03442d984f31ffa28b44ea89a5127e0f7c3a58a1a927f162c89246038e9a43b2279c4f313961d34876893f0c060d5450048938b0a2402279c893127e13cc8ee89f891f717542fa489389e627e43018a0100be01743a5834f09ee25e431a837d0d1a2814955899a89ef017402d84f58e3e1c441a444f38c06280427a893f069e13cc4bc837112bd13d63018a01269a23ec11389f70bae17d443088a5133614dc93944f39126180c500873309e24d3447d80d501a20d3c191897906fa28142d984f313fa19144cd89f70a6e175c9398901113e13dc44a44f38c160354069805f0dae1a5498286d309e613d48ed484d86462132449c8930a52180c500934d11f60d5449f90ed044e1d2c4fb931113f1224e278860314020354068805b0a760d6c4bc837d140a16cc899859113b1180e7fe8585269a23ec02f805d00b6180c3a08649069227f432086470e420c844fc89f713363c8c2eb89cb0e720f7c27b889310da18548b0868d26e62812301d34d11f60f3c06a80c300be016c02c8649133612f48c19121200e10240b4840d223243243019122a3074d3447d864901aa030c25e899b0c8227e43238023002a460c1ef83d72272272a9a6c35d1402451c9a6534fa3ea1aea9a6c351127d47763a590ec8dcf09f4340938d0dcd1d7e3af91dc93c30afc4f046ab8cee1aaa850c0a102f12a968508aa4a5df043c7af4f55805e3d527b9c6131ee64bbc1225347860e0bdc06e4af58e762bd277ac7331de94cde2e19264a65b057c27f4839820a20e2991c35506ba2c22990c049009a06aa98fc0c701921b4240ac66f102a18d298ec0850116117a98dc3d916421162973c14b0a4a402429152c98e960934952c14b06914a661aa9404a43b34a473340f58c8a03d289bc989069a255288ec1ef1e0d3e4e98d8d310afa34f24cec54d0a9e26724cac53b0a9e2652604c72f18113bc60f781b29d2707541c44d93a8ba15dc2be8d928adb07ac1c940f581ea08b42b64e8583864a12607c1b3035e044478a4bd5809a04fa5ded2c917aa3a4a58cc0c301aa12e2581c4d1075d27463a6948086e748ac1b940f581ea15b43edc13524d915b660783c793a22c6458140f58c6e03d21a5c2311d0903d607a8c0f069619fc39390170ec208c403a8ef10f450d2e607921d181e03d43ed834b0cfe12bc22e8461078e4b9c7c98f7c8697303c2b6834b177a4c74952434b8696447494c857d226d4c762be935118d94a962be8d38a26f4d3c61947db981e1f6c9528c0f226e1f6a50cc32514313bc618a8ef0853b09dc14e531b8ae24f1297ac06b08254bc620d93cc9b3b1ed46ce87a2a5cf33e49574ce5879213342764ce399c633dc2b98ce499c715bc2bc8ce28d571aac33752cb8e924b2a4ebc9d728cd05ae045816aa5c715dc59652cf977e15dc5e252bd88fa16ca383c7610e0e06ba67cc0db19f1433e0e5814e862b3ddc165831499f3032418a4c0f81ea19fc3938761181e1c9c33f876119f207ac03b87a312323bc63da8d9d85da1e3414d87b099f31c9c2268760981f0c245ed4905a19e05a40aa900c8eff16c47e64775839a4a1229fc02b0ee911360d78edd036505ae1cf803082a30d549d540f58cfe1c9c042815102d6113407a81ef0ec20f3c023822d0a7e291c2e9855f0b46167c9bb444d8cfe1c9c09a87610e32241207ac16b01ea19fc393844d03521dfc3b0444d8cfe1c9c3b087a90ac605c43e8416b82a21c9c33f816b0ec21c6407a887b089a06a4482c60709d9113660787b10102011c3ac86d70f5233fc1c98233014e00bc100890508721eb403087a100aa0b042268f7f1eba06dc3e7815308c64b3a0b5c04702a203d433f87270ec21d640b581ef19fe0e4c119853f005e0804523922d00c105ae0a887270cfe1d8402380f519f221ec0538cff0352) (q (ReplayFast.packedGroup 6 0x42f2a6bc2471fb95356239908508ee11bca69d08f210e0e948fe54c1854a0592107c20f052d0716a60907b00820714a67c44f1fb953060ad94c0a99b036406284bca99303bc075945ca98f420c9049084a98718ac12954c183a241daa5dc4f907cd52d6152831897772eec84154b39fb23f72a52c4890369525e08186caa92715ac0c1c1830b02107aa48c46507321082a46c2d9038e20e291ed23d109d522e1ec9086a9030fcc1ce9082a8ef0b648fe848900520372a38c5b5211942fe04081ff217e095412c80771fb9519e84780db08ea11c4842908707da490c2f28f46823b41dc0de90790e92036c06980cd1e223c3c29283ed040a00c408e88f8a8cb48447ee4fad82323eb2a31d07702b6057ca2ed07b00823f725b7c46916dd1e460ea8790a8b7195c14b40ff80b203fc06e545982b641da50ec403080a42242e1908a8f030af416090810f0241fa3fec3a11439073e0e784a68b1f03b4036458d88060fec7ee87fd2105073e2018475111a4b7c1f3858f210e16340e7908c80870e640219082a8ab01fc174515d81024572a29c2591fba44cc21b9088a8a3184c23a92f313ca0f8c00890b6a26721f44d0cc1b1fb9248691e824490fb03cc16282591067100c92a4825889644ca3bec44b21051a9e15e8055124222dc34f81fd03fe214c14c907f0d462684416865706d24ffa227c15f20ed10be7888f0f0ec1073e23381cf10fa2094979883307c61df41cb8439085e420a0e7c2bf0db203cc23386a30d4e195c3b1844f07c64bcc41b84a70b6e073c83c81bd239f0d0c83b444f9e223c3c1ca83972746113c841458f80160afc36c80f308ce015c3d5858f1076473aa1dd081057e03cc12a840324aa099483e51cf8af2129a7c8c613072e11d41f443138626149a310c6211f212fd65fa90570806473a5fac3fb07fe41b25d1cba30a9e2fd287fd26d21fb012c09d4df78aea37da636cc6d06aa0d3469c4c6d98660d6c6364bab8ece1cbc5d54ad795ae15d474f5027a1fa409c0af90fea1fb05cc87e542d8bae186287bc51f0e4543ae0a685238e9a148a863c16d02be43da580cf4d21cd110e58090eb08864222580c4470876421a52dc0ed1602296a779c5a51de520d621d8a5b0cb220d4219842094b710ec52d404380863f627f7c39f07ad2aae0e6836e94bf2aac0948a5e94cf04a40938a6683bb3fbc0f081dd14693fbe59981db1479062e08e818a82cf431c0b38feea7ab0d3c47750d389964f5284cc135284d26be34289ae92cf09dc04580850112021c04790ab2132106c0be8966832f065c86949db921600fc47e49af87964c724d6c9db135e15bc4d649db8ae615e44ed5425802e009ca128238a8570d6c1aa893293d727ac2b889c293bf15c44de48d593be15d446a542993d615d446e4491810a02242485425860a08ea81ac57313e1361633e8c168faf0a7413b8d850fad400e06780cb0aae154c2d64a1f943e400a7d5c0cf019a022c0448faaa05340a432c9034a83b13941eb4f3d8112021c79e4c21810e022461054198d061e629bfd37f155d29ae2bd8577155129a653585750ae229a2535ca6b0afe33ba536ca6d19ee15ec5354a6d8aea15bc5365417958e15ec74a53a588c211741d884191f9529f653e857b0aea356a01fc089011600fa747c0f901492b369d28acd0aea3a3aa02c6350ffe19b2a01ca530afa2952721c57b1c854fde64f857514cd4fbe31a864aa7d7323424d8c4ca7cf18d432853c7857a0bca9e2c1ef0b99104620885f288831104569480d925a20329e0caaf02522992385c7050e16016c02f85248fcf03cc3f34367864609dc1b353bb8c6a0cfc39153b78a121ffa9dac387029d4eae394834903a2408c7b5814ea73f083c1484a6f803629ba9cdc045015548761e584e699a748740184bc7978e35e413b8cd2a70b01449c2502581d603bc0799024a70b014c02b900689fb1cdc27e8768901f0e64210880f07854e0e7ce855126ef013427352a989164d22355c5e50d5539f634a92a89ca312bc22c45319cfa14c4728525588ea49529aec0e100d94d5e1698296a6ab11ec1fb53518b9604142e650d791c2238c46e941711b1434e84590d30332435a9a6c65913454d2616c86d082e3056c0b6817120194bde01483d4a587083c14752b38aae49aa217c483085d4aae3128252a46f0a6c15d82eaa45f181c50c522da5061e82901c0c501b212ea899c4792839449600c9124a2571e943b0416782ce075c863912a93c3020403f90988fcf0afc3f389e0a24b00b41ea5119a47216d2886c67d0f31074e0e99202a19f045c86750c989020e940da4f89816a18345efc32500960cf2565c00b00222482553c0eb1f1201b252dc46509452866027823a8ba32f7c2e84a178e5628624fcc7590cf61e62468c69111723e622fbc49707721b6c7de85f2888328f422085f68c6722c43194441888227e452d8641219111065658441159e19fc4688ac888832b2c3b186d70d2a21748af8ac911621a1c33c82290d0a182411e8acd0d9a2a5c05584411f8d27e61138ac9226627e4397822715923c8463a889f159a47d433d85fb152e0ee454549f98a9e2a2a468c6bb10b647b4468885d159d234633b9349159917de51e910d14b61cac2fb826d11a22b3c37b807115b5234651e82271592446451e8227159208541128a8b13f2) (ReplayFast.packedGroup 6 0x4214309818320f606dca2a418381be010479b858d24aa3f72077c043005a0fc4077876301d2423c2388025003e071402180dd01be0d0c83e8055022e41e403f8119017213c4924908d037e15ac17888510b3903be0a580ef210a03a4847847100f2009400f81c50086037406f834320fa045c83c80b9005a06d4305818328e103be074908f068641f430983e281d301e4012801f038a010c06e80df068641f402a811720f201fc08d8119017200b47888f0f01de195c2cc90870cca0d1c28e87230cce41fc0a581ff109e1f044f2845308664bec141817f01d119967878f110232046c0778599210e182c31883e32109166633283470e4503be0778043023604640168f111e1e4a743058631210a0f8c7bf908687c701e4012801f038a010c06e80df068641f408b9079017211b4a2a81b720f6010479b858d217a3f720c1c07f01ff06fc17440ef80f2009400f81c50086037406f834320fa015408b907900fe046c08c80b9021200b40158f111e1e1d8c3b787710e4642340df8907210e11bc2b582f1116e1eac3db885115e602b47b8859d06c213c40748297109e41fa074c6570bca1094a52839b210901e6021811b023200b47888f0f00f223e48424079804a0714021834320fa01e48479453210203fc2cc4079805a045c08c811b0086009400f81c501ba3c44787834320fa188428e80df00aa41e403f80b902120d1c39180e90ee242340df82f10f561edc0568079120e421a074c6d30dd6095c8404079837e0e6ca494043868641f402a811720f201fc05c810908c603a40778043210a0f8c0c1404381de09541a1907d01d201e483f84630192015408b907900fe02e4243848109124234843908f037e15ac3d580ad114e010c2ccc25b1fb903be1a1907d01d201e483f846300aa045c83c807f017203bc8428487211a06fc95040ef81de42241a1907d01d201e483f846300aa045c83c807f017204242cc8183a11e122c242908d210e06fc2b5839b05e21eac3db80ad030516660ff8463022e41e405c8019216e184c3e4915d182206fc356908d0736120c84340ef81d201e483f846301920d0c83e811720f202e4012847b0f3611f4842908f211a184c0df915c81d30714078908901de3f7407580e9210241ec1c887791fa2422a077c0f12112010483d80ef04e242021f1d4532102096ca6b407988c60d0c83e811720f202e403c81bf036e423483d848b090e11f4020908f210a42247ee86130b1a536203cc46301920d0c83e8055022e41e403f80b900323c4478782f1116e4bec3d587b715e6214c97980ad0b32423c1f1848108f2421484486130d5a00441cb90b721060954a2990810eda195c35186d700f20c743c8c2811fb91db6016802b052247cc21a46ad81922234a3243e3822e41e403f80b908c60d0c83e805505e21edc3d580ad0b32423c97d92f30192042400c802b210e0f8c14b83611ee24234243847d210a422430992df28c90f8e843908f08c601fc05c80550f5602b497d92f3116e214c32b894b0d5a15ac846848708fa4214844861307361a8c1f1849708411ab6231802d00321094211839908720f54841459988c60424015848909161214842908d210e15ac7b8839b0b3114767888f0f0a3a4234239846f210a421ca528dc521ed14760e28f111e1e1e4484284672112147423690868a3b1db425984b52746274c35687230a3a16ca3c8c51b29491db636786d30cca1db439147818232045c016847708d611d48469089210a492440d4599884a0d84a2d40b981720cce1a19462817b100c4d040b9805a006400f802520fa0af4160908120fe48ec199836d244e41f4160907f24760db40168025003e0064199882b058a423c0158f111e1e199c05c908d0f22134c966851d024102e683e82c120fe0b148478669210e195c91d836d20f20d8415e9081004a20ac00f8f6920f61e0484480bd0172042401685bd0ad63dc43dc80ad10aa10942cc839b09e25034842523ba0fa0af484081c5004a0ae441580ff1fba007c7b4907b01ba0b0483f82c5211e00ac7888f0f052e20b41838f05066248ec08d815920ed20ae83e82c120fe0af484082c5211e0ae40158f111e1e4f8ca5d882b052e0cc483d866720460d1ca2c54bb858a423c2429087091242141cd848b211a007c160907f057a420405e8109005a0064012836106660db483c856b1ee21ee405684250cae489a9f1c2c5211e0b0483f82bd21020ae401586c3054a0a423c0c2c5211e071423f8780a4771dbc33387229b8b1214483c6651efd16562dd846b00a210346e28a431ba637646dd84a70b2a241a5b7c1bb16dd46c619793e327a1266e12c899a84e3041c1384fd180823e060b98fdc91470b2ca604813880603c41618813037641ec16582811146095492a826120f9228e7888f0f2361204e04082c308ea204c02b80f1116e2bcc7bd889b20f9204e02b80f10f56304420181c51e22182c7e894bb07ce095483b84f1029e0cc408d945f24da48ea140c39103fb05b483d40698592099c18c82990d1a46bc1ed8f111e1e120ca6f908725be204c229843303fa18a4152907f05861964451806905020d840bf907923f24eea0fecf8104a641fc0fe827f858609faa6fc60b29be3dec83e54df8c16184ca6ec2e5211d536e78d907ea8bb144483b40f181da03c4a2e54d984b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c842825d01e1073e019908900ba071423d80dd005218ac59040f18066422402e81c5083203c4846847d059e037483f8101211e19640e7847d18363f7425e8a1d04ca23da0e7c1010dde19c4132890a81e300cc84480690202423c2b582bf08da020ca648c1b1fba014497d92f301e222648e74179857e17243bc838b05e61b5c34784b708721082078c60b1ee900ce03482db18363f7485290851eea182c312908f28760afc36c80f104ba532460d8fdd0cca00cc0028037111a420c40c860704024b5411b829905dd03c636c846718363f7420194c90f1e1e5c496883b039d01a6840806901e241f43158f7a81e3306c7ee825b210201a402f8179038a03c483f8a130f82114c13f8271210e022c2ce427181e241fc840817914261f04229827f04e201a402f81c508320b2c06e89030c3a188c33a908f0cb2242a13fc1ff04e242040348c1b1fba036c2408489210e423c13f8281125503c613880f121124204034805f18363f740e2830b0b8e3d9424086d72106421c166c0370812296a138c26d210103c684086f500d211ec13840699e223c3c03480f10dea0b1c0b2c2cb02c90b1e8f984ba84e7112c25d40f180d242140bc8c1b1fba071484480f10806119c166908725be4bcc41b827320fe0c2c16b82c70dae128c7b28f4c85af0e44807427384e60b34843908518363f74844840300d20714199907d04ce46bc16b8fd50cea4d34847433382f2306c7ee92df10322bcc12d8a12859b4214844846718363f7420180f100d205e40e2808b1faa41f419982cd058e19ac83f42c7858e0a9418d42cd80d207140458fd520fa42140bc842f211e0b3406e80210d5a41fc33488a112a11ab62338c1b1fba100c078866b858253622e3c2c729690cce03481c501163f5483e9089210a306c7ee86eb0666423a217cc1b1fba0cce162825b18363f74078883285533dec31b8f8880d309b406d8c1b1fba3c4403482a906321bc4789825b20fa02d431b8f7a85530ac4217406984da3c44787806919d233ea034c463210a306c7ee8179066642240788403117a171c1368f111e1e423c85b907d00d2421c241908d102641fc154876080d3118c842817918363f741999089080603c42e388bd211e42dc83e8f111e1e10642468e8100d10cce0bc826d01b6040437a8479211e0c648438299066641f4451907f0cb22202332c4030b1d05e613681788b2b123c204844314b60e642c7868f0f1e202c21041798cca41f4305866b0d5a423c309908507b2165484486f51eb648240bc83168b2b19ac7888f0f0b2a0b1c675459581e219ac356908f0cca41f430990850c160f64843847101060b1460d8fdd20fe07fc32c86e921060e742d783f52012036c67c908d23860a64338827f0b2a3ca48458fc928b91ba632c848f08e200dc20484430732203c41a85f117311ab637582cd063919ae60d87908ccb182c7bd459d85960372105c20b04a50bc602181c5029d02f623383fb16f101b6842907d057a015c0788463019244cc84784850916421c8468083017a0bc445b885915e61e3c03692d31fb90bc60dd81c120f641dc02082f11fba0a4c40c8c1115e61e5c0364599837641ea2b5c1c1239d147e15e892313ca02e21f1c39d2992129c36c91fd211d03a68418037081a09640748a5b29150d1e202840b298d0b5e16b862520d504061f1848f068e3cdc08081fd1fb90d1e1a38437a11610dc7c0451d873a47f21a3c6e908fe12f425d9081038a170c2e4908d20f653540dd851f20fa1474305856b05b21b3c1a380dc8ad7016402d94ce8a3f071416b862504ca41aa28ed4c9038a42fc0b6907f1fba0224169805901b90f8e374847f020e09c61388fdd097a05cc84585c903f90d1e01f8fa70aae192a178c043038a2ff20dad28520f1060e0a7907682df010c01380170052022c843846d210a188c85641198cd24d5a08bc61328a600260048acb07d103be23e909e8087010ca3140e98dae1b64a6e406d812a01b205cc25913360256001824080f3121c240908d0ad6421a021c04300f20b648474079808601e4165908080f3010c03c82d520f901e602180c7003201e412a8259296501e6a648079211a11dc04a811720f201fc05c80e9210a184c17440e98086036c08d8119005a3c4478788f8815f05bc4bc860b006e520203cc02d00f211ac23a908905e2421203cc05529920254021811720f201fc08d8119017200b445b8af301b60b4483f81ff216e01e484240958086036c063811720f2046c08c80b9005a007c01281c5015e06fc0db908d20f62ed40208f6905aa423c7ee908120fa096403c908524aa21f4202908921160de43bc40799e223c3c28d92350369010e08b9079005a010c0c1908500f206fc5cb908c80f3009400f81c500860374077907b1e6e03a4847949721021b64235807901be0d0c83e811720f201fc04a86a681df03a4847878101dd0bc628d881a812b060c8428043005a0252077c11720f206dc0218183210a00b404a834320fa02e4012801f038a010c06e80df03064214077908700f2046c08c802d1e223c3c8ae907f1efe19ac391851f0c4e06d20c1c0e9211e01e4012801f038a010c06e80df068641f408b907900fe02e43098475030641ec0db82e881df03a48478079004a007c0e2804301ba037c1a1907d022e41e405c847101de) (ReplayFast.packedGroup 6 0x47606b8252822f2fd42049060820717942ef864a820317ac4e840f180fa0aec14d869e8007017400140e98582457205dc171204d02e6191836704ee0a840ce8338816f132c90e40af8d1e1b6a056c75b0eae2bf41c4409586020e4a03cd37f0afe390a036c03123d652a2034d3ad2779010e07d80a280671a245b440118d1e176c3eb400d920a058c0b98fec80170b647b340098d9a1b4c2428672800b19ec0c9400198363f74000844e800708043fe40018006306c7ee8001020607f2000c2f100024214288908b18363f74004840d000a4222004c2f10002421428d908d0a22422c60d8fdd21020d0c83e800301be147c41b8005211211a42dd84a1094e0f8c7a686d929a500161788001210a144421b4001a1020d0c83e82bd18363f7412c82f109e200043c7892d24fe00140048095048600441f2400985e213c4000878f125a0014840834320fa0af460d8fdd04b249fc844846707c20044120400580021e3c840834320fa0af417884f118363f7420184052112422c04a850d00164232000d081068641f417884f10002423428681172115000615e8c1b1fba09640018473000206ec83d8f370b1a199405c80051df21f22000c00301be306c7ee80510012025484484030f3e0004332400b88e624b400180df18363f7402883e707d2100c0058f370b322162001c043038a01b4842800d0006121c84681c120ee053c006806d210a000c243908d038241dc1f78078800703a40569089017601b4842805f00d200cc83e82bd18363f7412c81c5015e1e3c93f884f0482091483f80030c16022486480b701ba421c84182d30b2a423a057c0e9015a4224036908518363f74034803320fa09640578bba81d301b48428c1b1fba03a42888173211503a660d8fdd00d200cc83e8259015a42240e2806d210a017c78d907f01d2182c509927f0f1e02bc841800d20ee06f40e09079211a021c28a850901ba013c08e40e9801a02b4844806d210a306c7ee8069006641f403c907703824234284908b0b5e03a203cc0ad211202ec0369085006641f403494c918363f74288851b2116423420685bb07b2147c843883709420f8c7a6400d815a422405d806d210a017c034803320fa0af460d8fdd04b253240e280f120fe00348418037081201e44bc400d81e241fc05d806d210a017c034803320fa0af460d8fdd299201440e2839d001a4bec03cc083210e120478d400d81e241fc036908500be071478d89e5015a422405d806d210a306c7ee8069006641f412c94c90912120484790870db2020c00683f50c161a9a006cc1b1fba014403494c9017600cc83e82bd00da4214240908701062f445f88259090e42347b787e1015a4224244908f0db20bcc1c580f120fe071408087631e0a0d841b6824120f2003403c8184820313c4034803320fa0af4a648c1b1fba014405d806d210a120484380830f56200c42a8259015a4224244908f0db21a7c14c8487211a036c078907f1e223c3c2cd86a52116195c282850f273d03c605d8069006641f460d8fdd04b2532468240af806e10242c740ad820201b4842847b00be306c7ee8069006641f412c81c51e3641fc0568a21105102b6036908508f602b430583f3072a03c4843908f038a017c78d907f0cb202ec7888f0f084210e456d84ba815b03c4843908f00da421423d81c500be02b478d907f0cb200cc83e81ff017601a415e8c1b1fba09640218a130f821f24229843310060a0c35183610dae12ec21c842302fe06d2056c06d210a11ec05d805f00d200cc83e82bd18363f7412c94c9038a02b48ae94da815b01a4019907d057a532407890870106306c7ee805101761eac056908f0f661f84036908508f6096405781c50c160fcc9aa8347072a422c288907702b205e483d411798363e02078c06d210a0e9423d80bb00be306c7ee8069006641f412c94c9038a3c6c83f881b07b2182c0788a13217e420c93f80370f1e266c205908b0a224edc83b81c1211902ee03690850176422408b816f211e11c4a4540bb81764234036908500be11ac232908f210e022c5da416f838a01b4842805f022e423c238908725c2118c78d94670ffd045e05d908d00da421402f816f176902ee036908500be0714234847708de4224847908705b24b82036c043038a01b405d811680db073c036908918363f7403494c9006641f415e8259012a040484790bd07fe420c12287c91006060c7b9908708f2209413986571a0d060e02181c509e2051c0c141cf8086071408bd46317fa045a04ac6130129045e08b846d08e6421c0e7908c822f01b48448069006641f415e94c9022e02520e7c06d211211f460d8fdd039e0ffc50e877d0971073e036908900d200cc83e82bd18363f7412c94c924aa0256080908e80db0f6c034803320fa0af460d8fdd04b253240e2887d00da100c233908f217a182c0e7907f01120b4c06e805b20ee09c445d805125f625e44f28094839f00cc83e8c1b1fba01a412c82bd08ce532420190bd0c1621f484783db00da07fc16c81cf04e241dc6898087011641e484381bf073642343b8929d0a3e195c3e98829050605fc21242719e223c3c0e0908d24c20b920e7c03320fa07fc040846718363f7403482bd04b25324028891c80670b5401940f184e61aac412403380ba01a460d8fdd038a00cc84492e1210e)) (q (ReplayFast.packedGroup 6 0x22cc42286a7091e174c29485570aaa31ec64590c118ad1a9e0398cbd028e161473e8cc08d4b165465f8741028e171435246a38b2a1a8c65f46a58b2a499465f46a38aae15c463d45998aae13a22cac59906b631044a7894d028e212c29485951982224c0a3469f8ae615c46348c7b0b771a2493b459d89161b420aec0b31959051e2ce8073197a057466085bb0a521a7c65f8f21114a185c37082db0d46310435481468d471a7c1ad8cbe8d3f16ec335c5570df631ea334c5910fa9170e0c183d48b7716ec62093c5028d16ee1ad926b197d167624786fb18f6172c2e78557197e1666335814685fb1a2480b414794c215d464c4145828e05143bb415d82ba25344a78595197e155c57a8c7b05fa15f4634838703110bf60ae8595197e155464593730d1a155c63d8c570b3a166417e459d82ba165465f855718f62bd44a6894f1a1e4e4a2ccc7250eae112465a873907be1e2465685d7077616ec32f85f28b2b0df49d74417a2de1d420aec94f129a4d442e685cb1a1611fc00540739cd201cc20b8cbe80e7057425786810b2a310452380730f31165632483571629105e9d7841714c20df4660815d0b2a16049ba8c68882f0df4660815d03de173429484168b2b14a420b8a610b02165463444179e42229441087630b321d3c62b815d01ea07bc5238cad26f2123c63483b90afa105c63d800f24ed166662b867f0d0232b463486690b8616642ce45c382ba170c53085cd0cd707bc9d7466998ae19fc656868118d20ee40ae86b3196a175c7ed8863104619a42e586e5091e1d146458537081d19a633f8cad0d0231a462b815d0d6632d42eb8fdb10c222949eb45c78e7a49922e1c68127bd165653085950b5f15fc63d459580e6163e394892480e729843ad928300e630ac0be8c988a8313340c194a885fb15f4634415d82ba12bc63489e903aa1ca42ca82fd02ba12b488c42fd8e520bf40ae85c3096a1654265938324222fba17ecc570b5e153c65f415d98ae057429485af197e14dc2a18c8b05fa31ea0aec5950b5e32fc2c7889f23ea1504322863f195a315c65a85d71fb631a42f983b10776394463d84830e524c2c0ae4541962a16bc1ae8cbe85fb253c4a685950ba616bc2d0859f09963e749c182fd0dee4a743a486230d6e0c4c43c924085fb07247b1926305f905762ca894d129e05742a085290b2a16bc65f85852672240466045418ba616542e342fd85fa15022e3c1c90e5244620aec4cb1f3a15449c18f4b09ce174c0d483c5146249040ae91fd0a4916be7d8863d191616bc2ab8c7b0986315c2948585196a49bc42191f50c8632b42eb8af88b77175c30a45af98ae16bc3218cac8b5f18f465a8c8b07be26cc2d78c69095e174c3248b150a7201ac07e90608b5f18f465a83df0bae0ee47ed88631046192458a853925e916762948cc119161cdc2cdc3b9230516662a889e88b2b1a04734458f9e4233042d0923f1915045e08b91d48b1b4d4425d85ca8ad717d47d083388a832e6c59c8b1506b2310228dc51b1dbe1a74772451b8d221a5476d45159dc63bac3478ee884ff0b8413f450f8e8e4ed41a445098bca17a414b45058a8e38aa25cc5d725d628148b044a78d2222e47a844a38a82523c6d085391c3d1286272842e89130134a0e433986460ce2105c34905aa082a240c4cd099e47ea104c325041111ee33d901688df47d43f786ff0be911b605a82390d063062229c3710ee9113e09984e5283d112e0c185ef24be006c09c44498e8616943638772887f1ce442088670df907f624181fc886f415421f905287d33edc88d43e387c60fa45a9442f809a4c941eb44259dfe0fc2211c01b005604ea1f4cf7907c60edc5a443e7826204ac4dd43e5809a2f4a1f1d21f1ef10f6652f8127024a31e2054c0f701510eb60248bd2874b1a44a5e410d87fe04321b3c46f1e650d86332846722950d1e0d7804503590a4e0258047036104360868292866709dca24430b822a4c5a178c325142e51320c6c11103190b96022935a85af03dc052c04501490a861a88c9e85170a84145941b1bf90a866db82a11d210b4e9f58c84859f2ef476742a18936125c7068e0310ba3812141c7050e1e47ca140c02f051e0a5416991c482bb12bc2a885d30b961bdc0e4815c84ff1a5490986ba84e70eb421a42719d3e3a5c74c42438eb21122120c6b1180d073e1e684ec838b06ec12081ce8377073c0dd8a430389073e0dd872f04861cbc39689f30e6639b43988ea713ea0c940e78271049a4a94a4f42718e5e521a0e7c5e707da18d4132948683771cbc0dd8e950e5e073c121c355193d073e39787311d4e073c758863f290d073e39783250e5627d43988ea70e6639b44f981cf0eb217944e88e6706ba527c5c041cf8e5e27cc3998e6d0e623a9c4fa86d7263e0c94396835b06ba359c5c08227049a087c11283490fc62ed43cd85cb148e154487f41bb8376073c120c37d06b6356a0fec39f1efd073e36386c906b6071431685a106fa0e1c4bb89751a7a073c687857f14f5073e4ba897703123e4a0e2c35b0e660df46a641bb8e620df41ad8d5e836b15f46cf419d8afe2a220c2c57d1bf1060e016801d027105fe0bf81270252298a0bfcaad024a31f20aac155219a05a4805415582aa057c7fc41798b0e3a1a0b8ce650b163a320b7ce9129963ac20acc7271f81) (q (ReplayFast.packedGroup 6 0x286a498c3ff22b5245698685f291bf3c1c06948c586fa269a3bcc68f28d51cee36787728b8307842e04697826a13ba297c68d28d51016343879884eb017c02e805b07fa3c8a069c73b04ea101406983cf01a2030c02f805d00b601641fe84f721da1a5c8ee87470a5e3c9c1ad89a513aa286c1ef855f026a07cc46f81db2042057c87c473b84ea101406983cf00ba016c1fe84f70d2e47741ad848980be016c02c89a513aa286c29c83df20c210460af912284eb1014208827512a510461a680d2880b034c8a3874100b601741fe84f7149a14bc1a483212196486c39d8fb10aae43743238641080a0d344a44405869a24ec4a2893709861ce42eb83bb082106862ab91391079034e0d080d3127e261a069c4890c8e25ec0d0893112da034c068805d00b6008c00f80150e820ff427b8a4d0712486c39d85550aae04fc4b883d70252403c7fa840512bd1cee02f805b107a51cc7fe4489a1be068639d81a1228e477432941a192da0344061805b00b2089c4bd926d034202ec0f9813512e21c042a283bb223e057c82b41a1a4da089c4a8873b0186034c10f831b122a25ec395896d079e0164011801509121de44ad83bb12e204d446280a3034225bc0af901d1fc20a6c80d87610cf62fca4b7c05f00b6016480083ff21f1068602d805902da056c0d08fde92b7016c02c90c7200a1fce0ad901e8ef3008c113926d091214a44a8896d12f6087c48a80d101861de40f98a31026a116c2308971083219ec4c081770fe64ab24a8c97b12da1cec4c180d50186017c02d8059004600544b784bb07aa0ee424b8fb3034d23c63418f128fe709dc4ad473b8fe61cec876893e8fe71fcc3a5897e8fe71fcc3a689728fe725b439d87050a6e1d1c4c592930d3a090c4c0473b930e1d044c3873b1f6225cc4b6805f00b2008c00a92650aae190c31e864912e20f5c4bd897f11e201ac1dd83df20a11cee4c3805f00ba016c39d8ffd0b0a451c1fe85271079025e0f580968f0b0134a3a40b990b621943c287df0fe602e24a7c751113e47d463a86bb1429253639084e8929709949f7420f85a2083a349c69309261b6a44cc0c9014d1f9ea218899192511ae23587e692571f7c14e48dd88d611dc23891de901b15dc71843c39d9615bc75742bf848e03f41c9426384c6222a05ec44700760fec1cb80bd101a0f0a041c083237e0b0c8cd408385760afc8d5407d80fa020c84e48db91b6237434888e29247032c79e838885cf1d3429291530e321c8448342df85be0b9c60f491d810201f404190aa921747ac276490793a2334a482c4c71a79240e88491170cb2444a1d5c3ab142d0fa67db83e92126111c89348f988ce11ac23291d291ef2e7c57f82e3167907262e981c90b95239e2e6948d0b9522f665483391a0122ee2bc8581088122e61ad8355188522de25a86f6914f361c1a68cc291470d5465748a19d7e3b121b5c089248d062e0e6836b03151486201852081c3038492a489999561644642488d8b12161c6da48039006488a440c5810afa2a1a43ed3610afe4e4243acc0d183e308c42e8c1490ab0d545d94535820e12f228dc4f1234614d46e345158a361452429c4cd099e527a428d1a31b66152c739484388ba46b422c483b8bae3f6a41bcd29006217b47b54833802e4bda415c3f310e920a61aa8c389043168c875481b87120b2c9a1481985b20e22409ca6715620494640480f829604823e0c35b0f81200e804915285ab0b541fe47d3819a34a43e947e3a5aa3f223ebc213044200c23e9c74d11cd1f269a881f30b99049e9e08127024a31fa3e0c34d18591ee61a68ca88f671ecc532835b14a11ece1aa834d15011eae3d987aa8f6f1edc59d835118851ede1ab834d162d1ece1ab834d16211eae61e835116691e7e3cb879b86aa4f4a3cbcd77069a32c2107c7150e1a1c6c390820e8b5316a479d47918d7a3d1a3c7c58115751e065de8eb2868f11ec1a3477d8e52434a3bbc0e5246d1dbe398942c8edb19dc5ee40b38be202ca0bbc5f102ed1bfe21d9490837716dc0dd46fd97b6367237dc77125511bbe3408e508ddb1d6488646e9806a4d72372c48512a11b463b18c0886e71d3c1b942d783520b5a35bc07d13c11ac626593828397072c94b46ad80523d52355c33120451a9e39e929e8d4b0b147b946a3864e527234fc0190fc51a5e3958e288cd750ac89b43738e5e0dca222c74d0889115663784548bc717842f145af865e4f422ccc68125690e9e1ce83a709d916566d58dc10b1636da206c7ff23fe1172205c0f70dd9101e02592688203016c0448203021e012c01882d1105a07445f983690202053a202c5c909da156a1fec7132461045e08b8bf5080a10041fe9054822f045c206840b080e417a206d1cb081a414208bc117239915b6099812d13750b7616e86970db912fe24786e088db1a0c93b434785fa0582135c30d0ad90576184846c828f1a5425f407384d6051c0398a610b2a32fc93285570b5d051e2ca8741197d01ce0a3807319321a942ca8cbf0e4a48e433581af068e1a8c59385d2828f05740a380731932169c2ca8cbf23f24a142b881110b3231ea0aec0731932165465f8725247219ac7fd868502b919ae0398c990eae1a7a039c073196a165465f873d028e4cdc35285d30b2a19ac65f407399821a942ca8cbf028e16140398cbd25d6) (ReplayFast.packedGroup 6 0x25a402482748a670df41c185328aab06243b8453392ae256c0ce855512be3324618832306a208345948d1b0c82348c29984c71a39257e1a6895712be256c0ce896d8aae486a2aac9570aa925a63c283d492bf5104628495ba8ae255e3ed819c92170d5462948819102363200ac01512150dae00a836a85cf005417348e7802a239a483c015120d20de00a8836880f00542034853802a214a3ebc0150fad1f4e00a87d289030054240456d802a15b2425c0151095113e00a844e861700541854953802a343a4a8c0151375253e00a920487cf00541f342f1802a0bc2120c0150481253600a94769293005497047fd802a1ff249dc0151391002e00a800a80db00540364937802a485a400c015100124d600a92cc9257005486a4927802a4d1a41cc015107109e600a827882d700540b5453d802a14f21a5c0150695082600a8208834b00540d2491f802a249a489c0151ca9062600a8188921f00547a7490d802a34a227dc01509f523fe00a93348d5b005435648f5802a3da23d7c0150f5d21e600a88788de7005437948ed802a2ed2153c015054d237e00a926291a700548fd40dd802a0372018c0150061231e00a91ea918b08f443448bf84da1bda428c34d18a120f62f59340833b0e0c0ce4771802a3f0a17ec2fd08f602ca3aac57f0afa2a1235cc0150e8e0e1c35c47058e56090a2d3c2c310b114ce2eb873928890a7e13b829e8387005405088d7225242840e181b0836b0d6c539419d833a06d4299875727651556a508d20833b06d4299819d1b521a043ab8f1306aa312a0cec19d036a14cc2aa85a70ae215dc6db45a79f3600543ab86810ec21c142578ef3148e169c93187710ded15560da85330d021d5c2aa8da90eaa346240ac75711e1155629981b50e5a15c42aa472d8eae2512385c5e5102915566df870b1a3914ce1be872d0a6634642aa8769869a312a2aac757036a367c6f8856f0aea3684543832524d649b42aa812b02624fe42874533836a14cc3b485710fdb34741a68c4e8ed71c948f9419d8ae206723b4c7690ae236e46de8d1d179e0b8c3ab8f130cf636ec380c7011f311cb61be872c8ed31d5c6f8472d836a1d5c3968cd91b4e368c6d48d190ed236943b58bcd0f3b09dc994476b8d121d523b4c7570cf61d56789834f18951cb639685711b7236fc6dd8577038a151c63a472d836a19ec2b88dbf1a3a1d5c789870b869e313a380c92b10c9106e20d8f168c0700aca5145338ae2336a28dc5e50d7a19d20dac1b51b2215c46c644f78b0215d46c841b58ae606d21e0cda907823732279c723086f00543aa43cf802a527a1b6c51b10a109d674281b283431a1423040d5878a139a069c36d0839034600a81311cbd030ea1f875080b32e3c1aa8b108047043c0a740219f5a053a00fc4371fc50056010802324d6451c3a081a100b23ec400a801f1325016601191471ffa25c441e402180b2008401181a104e901668a380228043008c8a384f1004620f402c80150e82007a00ac02301a60f3c00a879903de1aa460790f5123d007e011870124ca005400f813f0e4a0f3c06a80c3004222fc4ad80d11276237c32382c70475016600a801f027e13c441e80d3131e403c0f7805889130ffc8be42858bb60a1213ad26b0045077e48f81b281c30d54039402383be09b4011405b858a038202cc57f118d008e01180d300b2016c35484890ac5016e011805900b6034606880c30b9207d202dc39301a5016613a895100b213cc487405980b209d401180d3079e035406186a9107a12f458c870b23e624d202cc27500b6016400f80150272003213ac02304ea0f3c3958adb044e13da244c3cf220649da13ac0230e560f3c8b5876080bf19ec789405d8bae4d62011c95f00be1ca402e805b24da008c1fe84ec80470f3c01180150c0e0f5487a876080bf09d40698951079e007c00a805f11ea243c35481390a9e0df48ee891311fe4c144868f7d1291017e02f80d304ea1aa400a801f12be04e411383cf0e524774325892513de15cc4db405f92be09d406983cf003e005402f85290ba607bc09c8f130c0a12242a7853b132512263ce8ef721b2192a02fc95f04ea034c00f801500be291c09c8827044e1ca402e805b06924774396864b0486253c4ee857511a5017e13a80d3079e017c02c801f002a1614354813907263c4c11385c51202122408b90d909ef47743254489918a034a13ac95f04ea1224265926d079e008c00a802109da48bc30385bb07a913ce1aa88ec891309d44af8561107a253419e427589e6048c13a883d23ba1584244427581a601741b8896906fa28b427b805f04ea180c2c2895306721fb48f687690ed61cd4346893689e713cc4af80d300be016c4b984cb12de15244b685330a4e16141aa837d1202255a4b6c0d301a2030c4b6496f89e615344b7497392be034c06880c3107a25b609a81f50725257e4b680d3003e00544af86a90275257e4af898f0ae2265a4afc05f00b2158c4af49718b0a09d24b7c0d306fa09d444989a692db25b402d80590ac600324b6c05b00b2403c00685c504ea157a4afc701022d256e02f80591fea43a487383ff1ff1254612a81df879e005401081df0ec2181432a8949879e0054010893b11e208da49dc015004224ec11949458d023c4a49fc7370b7d24ee1e780150042077c8a44937a676)))) (q (q (ReplayFast.packedGroup 6 0x254454548198bce4d022dfc0cd1245136640c863485470c943a5824d0692074426c82a31a0e0dc4531869f046a16fc949929b12021a343ba89b70116279c2b2803c936f2f7c126874b136e25441f686348b7f0c943a5824d06920744531872f0a5226a42a785be935308545ef926d061626a22dfc9a30b7e267a4d4cbdf0e9609344db895107da3f3437d933a91c70c943a5824d06920744056872b02964fc44718f3d079d238e192874b049a0d240e880ad0712033467d42a3864a1d2c126834903a2341c1bc8a630d3e26a42a788e321fe1b7c151884b1f2e06242868a4691c71d2c12684cb0fb6277c2a884e707622b5c8c181bb0aea15cc4718aa3078a26da4d4c371046a37644d48bd719c233ec13b826f0f61341e192874b049a0d240e880ad1a163cf46834d0b864a1d2c126834903a202b41c480cd1a0f298c67dc3250e9609341a4872b19e3052c9f883ce99cf4bb47644ad39c9615c474f49dfa82e15bc2ba8ad28be717542f385e90be627d49ed44d989b209341928743070e299a26cc3250e8609341a4875719e2290c316868d19f634146738977091e1b6c443888923ea13643a886f9037617d44ef4d058e56141c3104cfb8a9e0672678c72b064a1d5c9f8837d19e22a9467cd42f193133c61be87db19df0d6c53e4abd8ade15ec55e4ceba13232641e292b697c729fc2ba8d5c92270ca44fa81cf1225297e5f18ceb257609dc52f4ceb99d609dc677856f19e133dea558e3a99d7501c71f4a799a7615fc53c4905920a34ea674ccdb158215cc54e4cdb8aea16046fd4cd9935a139c2778cd7899a27d2417c1ef105e3bc2669c21f02c133061ad8d7882af07bc3548c9906020c34016801d0d16029c7898157035d32fe5f8831f855e0c7a54cca990b0237da65ec53b0a8e389a54bc56f152d30b6a01857f26e1306660c8c2c996b32d4556857b1c8132d62bb857f159d32be7808a42995b1a0c5a44acba61237942b98e2e939352fc6b4417182e21624737418b93922b2c7014141831607340a0833c98bf317ca074bcb99ae2f2a64cc225042a322e48980d1067931ee63d8ab10afa2a8a63dc57f0b0237b25a6d35f0afe4dba535c33d1f7e43f251bcb4d0afe28da4d2ca6b134a38ea637c5730af23a32634c7270cfe48e407a4c5781ee0ada629cf9d0306286a54fcc53153e15cc5614c538b0215d46fe4c43988a173a4b7c72912dd31064898c3d93ea0cf254ccabd0ae62a62616cde90b022ab2615c57f0ae22b0a60cc57f0afa2a7a60ac70f1e2530462b88d5c981330ec2bc8c32980f08041294bfd86b6350a5f1d4c517c52fd61d7890c97e7044c09d4bf1808e012c0d94a15942a4e1c52a4bef8e3e082a5eec4d316a52f46393868524712f3e2678bb4979b0c043544b19963238142be8e3c97772eec72085791bd12eee2bb8e08976b085c1148030854f173415385d2969b2d342c08a38946f15f451b4bb381ae031418c42c98592041c18c4b9f971215dc5b14b9b8ee2173a5bcc35516f12e662ba85811bf12086265855110412e5e39387590bbe2d2a5bcc35b18692da60a5820a96a71d349734b49a6c60ada5a1c57716852cf61ae8a349677234c2f08208967319fc93b4b358e4e2fba401c5e110052ca625984ab01b92c9e29d85471c412c862a3853b1c452c662bb85791bcd2c5692f8b4a8d930d74364402f805e2c4600e8236960b3e0c554ce2f0aea2aa257ecf83279d2be61aa8cba95e700640534acb8afa38ea108c2110ce12aee1bc80dc951b3e245334a8b918e1c8a544c3550fcd2a1e1aa8b0480b31d3c1ae8058950b018437e45098e52231c49b42d185a21422540c38501b91ab600e86ac94cf0d24531c325029e043c19e4a618e3a179c27489f5826e27d21d6c459075a117252fc5710aee33da52dc71d0c5e149a516c0d124d9286e3588a1a94434ddc2744a1d8d62154450dc3d51ded141629d8504942f010478349dd93ba0d2250ac57f26f927064e08eac906f1d6441b4a13a1fe108c0a582e692ef16844bb49f5825e00c24f9c35514b913f62c884c70692050c27e49ef8afe15c455e49e986b635d2364c35b16691b1e36486c701b927862bb8b5e93bb0dec0a749d586aa321a4e9c12d002927262bc85771bc926ee9b48a5c936f0c9493692c7079d269e35584da934b29ac2bf8ac8934312bc01993b92251266e268894e932f07c44b8c30d07252206088813a89ef13dc4b88a888eab1d5444049939b2e1604546498f8ade36fa4c5c5511ded261e25785d2930716542c485911b5919d613b9294809301240508674909707bc7cb884b2789017e3ac805e93031d64784497f8d7e1b0406e497b92f630c41a88b2892f70d341ab8b0492f31d5c236495f861a0bec06e419d86fa0672299c85b10e252f20cec19d0a66257a4b7c4cb129d06760ce921b0a660d6c4b78a8e92ef239c3b949759b9a15346e149738e424eaa4b8c573150906d63a189510e4506760ce81b50aae14cc4b8857b0aea36da4b8ca8b0ade2a220dac533036a257c1ad896f8aea36fa0dac533036a2a3a4b4c4ed099e1334115821900610c0e17a830301b9257e53985751a39256e90185ce92af189430d93aa8ee3032406c81f28ceb13a42678274887710dc33a43e987d2057c00fc01f22b210ec2238fe684eb09d40d8404989d213bc26784cd07aa) (q (ReplayFast.packedGroup 6 0x12c1028723080e178411b48c9934626344ae89171192259c4cc4dbda2fe10248c84dbb85820b14821425d84ba095c12d904c84bb40cc12e91749b7340cc8c38403232136d638d94188d4f3d841d7448989121a9a6d9d26d17be0c941a48423046e18e495c47bd8f7a0f5a6d6c02d003a04ea6d5c0c701ae07d26d4c7d10c0a3c4a6d3d0a92166196485a4da58ec206243454da38e9e192c08d86549b3b2d942bf8a4099b701047c542bf864a30f2089c2bf02262d161138b4184ca192c313c32506f6189a533c3250c4f1d2c53342bf857e044c32a8605168110963138eff246610925a0c55f130711546f1488d8e56336a195c55f08aa1f42089c32b1116044a353cda32061186e5a285731681165622d8a908653260c2ca888d1b91044e195872b1b3a1cf431c83290726369411586a70c36189493692ef02764a040894da58e7a2a32353cd9d065249b439e86a707260cec9778348962341c40af91308d4f1cac30f800724da044c87f432986563674194873d0c722a34312873d056249c430ecc3d06910ca631c873d0596127c30e831914d6032438f832916221a9a30ec2b10c3a49c419e461d84560ac439e849f0e5604ec6d287ff0c3a01840894da5a67a1c5c789449f87221cac30f834324da43fc089849f0f51368e81583fb2059367e8278659206d36761958cec89131224204840322f1122624491849b2f3f8c7f483fb1fc9363682090750cb2419a6bad04507f6411a65ecdd319793576814902e86570cac9354399a0ba418c80a839906cd230e81c905b0cb2414a195cd3d132e49b44618d3d24da1d4c4cb82270c822f7c19541a782be35740d347f38fe6069a6aec40907fe4482195c21f0e56028c09d832b022a497c13686fd0e4534f62ad926a9a631c6c3cc4d29a34a1a643bb8fe88803343c2008fe5208e1ddc81d4d0fa0e2419432c903e9a171f3c3df83fb0f8525c651889710145244e27283c51225341e2a585391ce5341642984e709d20f1409783ce99f31a1493b4cf781b6032440b8fb482f31cac0bc4ab38d221a3c73f41799e7a0c9c79382a3156505be0bc816e951b0c941bd8a8c99db0c943a0837906f6301c53345e7844e08545cc42a38e3e179c1514ce193663d849b94cdba4da43fc3a58112918b0a144628332997b37446ee4cb58afe15c45624c6f892a3862631c53526060e4a0b7ce711d9a16440b74179a99605e40b74c3d867a012c0fd462f8c5e0d22608c21f045a19525ecc81726052e663a0832517be08dc1bd826514cd2afe4df83ae956713843914ab1a4523762556c5a10d712a6e71a8575155929ee27b81bb15362a0c5498a7b271215d45514a939bde15d45494aa998de37e42b78e04953715cc2c08ac715664e2455f4a8397322a6a3c7c5790ae61e3a53dce011b224e246fc40fb935e0f2c3428ce52662011c00a821b0146032407d8f7f24a529d655885751c71294e54185751acd17ce52985810be5291652285810ae62922522ca450aea2f620ddc733037615d42b98a9294b329ec698857514e929565548a590ae22952554c57f0aea31ca51cca3b0ae228e253bca770aea34f232dd1f5047a3d44a3e865a93df30446a0480b93de2aa22c1c4af1e964dd220fc5831016107a51eca3d0aea2dd25ebc7310e6635425dfca31014612c42e94b21845e005255ac57f15692b5e3418089010a509415b4a7b8b0215cc53d418199ee52ac0c04ac99d1615d45644a5394a615cc52c4ab58ae229ea482c6911f75131626289049227244c19e4a97956a15d47304a958bba1df2318c6310a4d2a2e95b909907920d2a0b5d129006608640b54a61826604b44004a5ba25205ac01949ff977e351c6a18333199527ae24d80ae93d30d545d249e78936380a21ecfc7087a02ba4e0ca97152925de09184c109d924d64e081db265e35a213cc0db04f1244e39089129007177440148358e22296a2d4c74512ed0aa618482a881a707340694369895e504203fc7450b5101f603f807c841f0da41074465899a52a20a2c0530289113e270844e86c3119441a42ed8eb624d2080c2ed020103c607280f085e31cac1784279819e09e20d2cf3d034904362018360806f00dc08642a984da0aa2298cb210a61270e1629254890300fc24042858e720a124e0ca7f03c22b222f9c57518c5055e09a8227213217cc88e8156936f151c2a78d18935335b42bb8d44930b151c29d8cec8237087c08d494f8e3649da491ccdb1539239e3a187571245238e395822b2931046e113863f023517ce42994a9193117a639584cb1f3a1ac4097894e854717a461e411b85461d3c3a58325049a0d240e8811b06f2298c34f85f321fe238c2b189a9138615dc4ff48e390963e5c0ab81ef183a06242e745f3864a1d2c126834903a2298c3ed85f30aa250a44d445f3864a1d2c126834903a2298c3ed837d13be17cc566872f252631d43468a0d136d17ce192874b049a0d240e88a630a5226744d4411b864a1d2c126834903a20a8c39580ad11c6053c4d3802b004a00b408d85d50be6279c65e89c127d227a22f9c74f14c214a42b089c10ea2227c8fa85f313d1238e192874b049a0d240e880ad0e564fc44c289e711c60c943a5824d069207440568a430b4234144f588e693cf33e465a49858e960c94126834903a202b49d585e702960f3c1ad89849247) (ReplayFast.packedGroup 6 0x153c6dc8d8d02e7057c352414182820d7c3fc87e502e610020a0cdb91b1a17f41af87f50ff249fc3f2884f278e467a078c6810b05007e081926d025e0c94055801f044e3df431b870f0f0e277200fc11302060c94395801f09ce1c4c38c871d134e099454640e587d2039200fc01b020602ac178811324da059418786fd24ee3c1c2e28371028204bc7af85c9042a02f41b6825506d20e2c3718265003e13da073c1bd01e103966cc8d9b0cde240200fc6b706d21b5c2db801f0ffe1b9c9c2848908c6069c6cb89811b76039407381c110b2458c3f0844705e641120e0c1bf03823ffa00fc01f08c623741fb88f91621007e00f83e91245007e1948d0f003e35746dd839701e60bcc3f584a4872f367c824432982be240c1948409220205ec8854329a20a05ec88742f18206006c2ab81131f1206963138650815702ac303810301560fec935815a8157040c00d80ab09ce1c4c93284cd0e3a1c64907833b025e04dc395837d134e08041bd92330b6a1634877815a817b0a4414a80c701b60692055c1030036155c089920f02ca02ac05e40e59b2e41c48258d29201611dc07287e2817b056c2f882270c0a194c789860b0c4e1efc3e787a3017a18ac3e1416592ca3ee20adcb410ca902ae2e48165072501968c687f302b645ec803401b80ca0994055863f020608541128f07038e07d40608c4106520e741cf802d029e006c2b0825d0fa2163c40b8a3f0226492c6d5830f04aa1b5c1c5837d0daa0bc46e84329820601940558f07038e07d40608853003650ca032c01b0ac209743e880ab1efa02ac081801b0ac209743e8858f022600bc93e801b0ca2044c08185611061006e05586490156044c081801b24ca190c389870f0e2a00bc9d9833d026e495a00dc0ab0c7a044c321802f07ea02ac08986431f7e1044081820f0ea61cac032819d0b560ca43ea801b0c861092076d1892302464c8c7919922da0e5c076836080cb190c10787530e56342c27c801b80360814270806489f3190c1078425846e04dc90744118c7a1bd41c988171ebe28fc3c39281276502ae0558411084a13ae113864a884b10440558652882349ac20885610226179a208c0ab19da1582055c0ab06db099431342f19b7216ac27c841102be44b2055c1130156013c303881084bb260c1b640ab85e2044c310887b043a040c2758137115202ac19d812f0b8e1cac4a48629084a045c1b6825d0c35109637e84249153139c4d788c68c531774395862b0c52045c1b687d10e46231c79e89af119121ee081883189d604dc408c60d0c4d188617885c70226040c2058621009e195410e873d87923102310c1030226102c17885c709d604dc32a821d118e493a205c0c1019a0c62178c1130ac2190439e86391519083e02784e500c9044e081821f045a044c178820f0d0649dc38792450ca10fee272926c85e3044c10c820f06121a0c67f81c71b56205c0fa87af020a0adc37b88a91bbd083e089822d043e193a0bcccbd1561044e0818113011605e410783090d0633fc957938d03e2002c37b420f845608640458c41073e231c2738557182105e60898103043208ac0458c41073e05e41848965041d05e608182190456022c620839f118e139c0bc83930eba071c50b420f843208ac04588c709da0c1c15882190456022c116821f0e5604bc19d89f511ce50f425b9215083215843cc88110f7e1f3ca4283fb06521f52089c22b0432040c395811305e23e3c3418cff118e083c93b901703e21c6c4048b49067a21ec377420f838e1a0c6d5881703ea1ebc08282b712c61bdc107862085e3044c1158219045a040c418840b0eba1a244199125118e0bc2205c21902061cac3b083930e36258c19e8085081621ee1e289f49063044c1168103043e21ec3ae8393038e285c5ec88310ca92f6608185570ca9285e11582190e5607d406082a312d2231c19d84e70e461cf42b0487b82260864081872b142e1d841c990170e32258c43d880909ce2d242e48458942f044c10c8179045a087c2e3865482f3040c2b083930e7a36ac40b81c70f5e0adc4b181791011260e8d18d0689d73cac275411385620c241168103043e195439e926502261394698833c82270ac4395923912ca040c18482b1045a087c32a82a50432044a446c0610f31044e39e926505ee0c249368627268a04bc27091af298618940c88799075e1e844b187a90f461f744fa819911b5040e089872b0486040a352d11502f6444227cd061201a41d4839906709f21a9202dc88d02e6057c891913500b6425a446c17302be441a081c103044e22343258103043e179a446c1130eb21794446494997b20e4a337cd9b1b2216446c7443b897611fc4a480cf0875104620184108207044c395824302050026004866e930341648379062857f19bc338808b086d040e0898759057e194c081888c857f49ac15f81130ea626046d9404d809a0f5a089c1131306285c44549839b8a044c60a8dc108aa1f443958adb1b92191431f822513061a0493683d1027600b41fa81170ea9374640b85b3065246d26e4c113182a372433f8dcd864a29aa6e4c1131b8a30544c18dc18c92370260acdc502261a0c4c181130d06371460a92649b8b044c2af86490c7a33b26e0c64324ca1c545354dbd9e3a44b24cccdbd206525768a0913f228a44f41b09142922f))) (q (ReplayFast.packedGroup 6 0x1c6c3ac82350f620cf40b289190f52043430387a3245a06643ab875d0eb21efc01d86f50dd61f3c23087dd088e232c5518a9d0d420b0c484410d821a0dec17f871b067a0594387875d0eb21c640178dcd1f12018497c84351396083c2304143806e1c6c19e81430caa08b43ab816519ee1e8c63187cf06f616c43ea81630dfa24643d44163a45a1d5c0cc85bd15a20d742204143806e1c6c19e804b043e25c413686fc821b1c6c19e804b043e25c418786fc806f00dc00d80ed841a2a9201bc037003649b45ef80ed043e08b40a18f8f0b1e19443a681d70219056e60b816282873044076c01b0e9a0c945ef926d006e050c076858f03f62baa0a1c74d064a1cac0a1872b099604bc1028917135e08da076c4eb006e25141928bdf006e006c07686851f0e056a076c655064a006c67d802521fe039407641df896603dc22d415b8e56056a0e6c1910a6905d65b28577171503b608d9288806f006c395926d17be0c943a68037041a2fcc61e834904ca187c3c3403780361d341928bdf24da00dc39581751dfe03b40e681df2012158c5f98c3d2445077e00d803724da2f7c0ba80ed039a1d340ebc3250e562fcc61e862e839b0c947b5812f0bc61952076c32500361d343958eff17be49b4113821f042a03b48569009025e134c34f85630a4505d601b81cd0ca6073400d8bdf24da00dc0ba8325152a19520e6c227006e03b432541758276009408640ed843e0df41138325003609341b88cfb270230f407288c9023628ac5128a2f141e4794468403780361cac01b873f041a18f4324832521fe30f4269820a806f006c3958037061e0c249368bdf064a1d3407681438ac630f4535880317e504363958563142503b63a683250e56132c7b58205012317fc11b407d8e92254431a40378726071c0eb86d7003613c41c5872b1b56205c0fa87af147e030406f81cd0a52158c265926d17be0c943a6837d06e23dac102812309ca024409782a3100210dc13985ef075223c436a82350b6201f41ca802f04ca3c8c12a814302ea0144173810d01da25740df8037059a077c23590a6859b45dc8b9916906c245c201bd17d231600dc8c2410d85e2043415e82f30a3e1f92086c10d236e0b348dd410d9386043401a90b085e30bc415e82f302f61f948d9945123510bc68e091b9006e46f2173c48905ce100c20491a102f646da173d1a502f61a620bad2e911f6218c3c5817483bf1ba43ca92d505e61ddc79641cd8726071c0fa80c1102e36ac00d872b24da2f7c192874d06fa07340fd814b0686132c9d5840707521dfa0e6c74d0692080485282e6837306dc0dc87a118261e9a0e0c8af17461f420b9ccf502e6291a0d2c5d30b9a041c67a847d0975064606d80c9063105ce2d1859f11bd05ae56a85751d39058e3ac85e502ad056e10e85dd02af4b2c4cd80308283438c87383ff21d1044e239846920bd040e2048403236d03c67f98ff881cf110c58090e481cb1d642f2877c817b2e2c2b78b7e803f007c24a849b16a9007e5c4849716a1006e66d801b01ca007c073855b03de02f4793833d01e206b205ec0bd0206089c31c8cec8207006c07280bd003e039c2ad813102561aa41658f970e820dec136818902d62a32073d09912264ada00fc01b003e1cac07381ef0d520b2c08981310206089c116831f06320314302870682271aa40f78cbf1de1040e00d80bd01ce1aa47cb80e5003e1cac0958131064a0c7c136810312a2193a081c6a90aae1d4c13686a903de06bc0e68edd0e0e1c8c158802f09a903c60e68ade81cf006c072855b026a4adc5459447067a449438d8f1301ce07ac571827481cf04d419e871b1e264adc02781df072502f605e80e5a4d6039c30380e481cf006c34b84551b52039600f815a80b7376c6cc84991b8d007e02d80bd0c86007c00d805b017a18f40729099026a244c19e86491b6a4fb205ec01b0fb6157a02dc01f0036016c93286430e1e1c549d9833d026a0f4202dc01f003631a405e813500b613a205ec01b18d2007c22a83d10fa2251200fc01b017a007c073863d256e26cc9aa8a470ab5039e3ff801b0abe158484c8135074e07bc37789691de22fc444c83f0803f02f400d801f0c7a4adc072c55b223a33b200fc72b0486006c2af856118d2055c84c813509da07bc4b487130e321c745f88f130c1a007a05ed26b24da03c43ff801b256e212c25187d11e261bc41c9872b048623c40b082350d022b6c7be813103461d7c97780bd01ce067407240e78dae095431f826507ee2664231805501ce057c6de40f180364adc42584a30fa23c4c340872b15b6006c95b884b022e364a02dc719099a013c2c783d48037336c395801b0486016a055d2030875016e02d8b450155016e081805b003502ae00d872b048602aa05ec60d034902ae081801b00b60c943ac86550ca61204a2f405b864a49b43ac872b24d61d042708723040a1bb42ef8b98803f1b8c9f3401b81561b5c081801b02260e2c395833724da2f7c192812f02ca007c27184e524d603c43038a6f27da0f5441980bd12760954783830f132e0e8c1ce8371032207a497783790dfa1c8c06e9277068a118c25686e3028205cc02d8dd70a7636c202dc05b02c6287a0b9d38500b6039a0a0c14102e6153c29c8e8282e74e146dc817301cf40648208feb209a039c80641418282) (q (ReplayFast.packedGroup 6 0xfee44e91ed114a185c6a083fb1c8d10963a88c75113e47d435d8cc08847006c20883f1038a0d6c4f7442197ca15c45fd41c588421cc440681c50ae22ff2210c75118ea227c8fa86bb1d4215c47264411830a4c445654185a79e15c40c2440b86b62f5a204c01b06b60b12200c0af25164cca1d3ca750afe0e9a1ffc9ff1a890fee02f946b17ce457c5f643f98db6123c32d43f598562a6a167c01b285e0b3a1f8c72b1df5001633d87430d7a00143ff870a837319ec0dc43e99da638547688ed725e23a721f0cddf116d0f5601e91d0876f153c4ba43a9899603544fa8f1e831b4ffc06b818c852346348aa84091261035e06b829115550e9e2b88ac683fb139402640f783fa210c22e80f718850e8e25784611fde210a1a2d31d068901366d6804c873f144c97e4399839207cc2e943978bda024a1b6c13712550d864df935517360fda0fec39f104a07f45cd8f7e868b214c276433ba67e117a15fcee12022484415f845d01920f147bf42bf9dc240442304093886e024c04482be80834b4c020901118850ca672d85711d5d0c4e268939485ff175c30a865f0be905ce02f857711423afc0b98ce680bf017c72792dc85e328148af42e78e261c441d742cf99320b362f582cb85020202158c0c701921b4a049c6cd086e199c33180cd0125017e72e8e531cb1015602f805485530aa41588e48859332d471b8575155d0b1655a8a7685630edc1dd8e1485530ee41dd8dea80b7479402d42a38e3a3eac4634273838e1732107c7590d35069e0d385cf290a2afa0d3d355034d08162ba857b1be907ee106936c83c719242b141b98eb249da0d3d47f075d068e3a286c322ad05ce34a8ebc82e30a3c0044165954215d46ff41478e6a051a0b1cfab120d054e28a8fd282871d64366826d00e1024e2f582bf24661b4a041c51523c502062158d0c80cf391c2b88e9a80c7385c2c08adc80bf05c475385871cfd01560b88ec280a32b942ba8eae807b2ef416787810b0e3a2200dccdb003500de77f85248037006c395803717be00f40f78f970d520dec1bc80510eba1c1c07c831f01ba06242cf8a4680a30de41bd86a91f2e49b409583250e561d8459d81730562050c64c899713a203742f5859f1b4a291a01ec01b0e9a00dc3ed832517be49b401e875b021a273c0288f5904da1ec4040805f06121bac15486f50dae190c01787bd0fba1eb41a480610f9e0e4416280550a223d740a987a91a162dba02fc01b006e1f6c01e810d24da0144136875917be017c116863903221e1c030837b06f23b741c886f304f9017e136805f055e2464226405f8eb20644017860d1efe0182028c6fd03520e4a01ec0370fb600f44a28de0807b006c3a680370fb60c945ef872b007a08b45e98051011642846f04051864a006c01b872b007a08b410f80a527e2193a01ec72b144e006c3a680370fb60c945ef838b0e560cdc5e98051010e009c0448029010a022c06080cf046e12f412a845b00ce1d3c132805f0ec21a2c32b803d00c626342be899080c712241af87f70fea1fec219927f0f26213c8d286ff20724684031866480cf0214045874d17a6030406784bd08b600a42b18d93022e017e3a68265172a0d22028cbdf064a006c3a680370e5649b40958051122e183438e83491c3a49ac02f405197be0c9400d874d006e1f6c3958bd306fa49b4095819509e20e2c19b8255193233ec1ca89d11dfe3a8c2f58cd3046a1b3402f874f139e09b4132837907260d241fc81eb03461d84365850d0d16118c21c805102f2019c1af87f50ff624b493f879307c2069c37490ba80cf372c6e78dd510ba3762028c6cd04aa0e2c19b835f0fee1fd43fc84330f0624b493f816302ca01446ae88c31f220e62028c91d00a2018c03380931b4e0ffc04190b9213606fc97d416582ca069e6ae884f208505960318067012642ec1ff90b482c7108401e41438e563e5c35481730596212c18c810701f2291c778882f0a06142c19d8916821b158c0e040e3811602141f4898c814b08641158c8a80bf1cac32a864b1336326201dd4b11b6e15c46d04037803600dc7d8805f0e360cf401d821f045a19541848cff17b607c40f483790ca202943d786b515dd00ee02f871b067a012c3ac875b006e006c7d8803b02ca08d43d186fd0f620434113821d0322102c0a180e32486018448c837b06f20b2445585ce81c74a0c17c922d0e1e1c642db87c301c607ec18940e380ae1d5c3ac838b0f5206e407181992692078c3ee87bb08ea169a086c26d0ca9017e01b801b24da2f7c086839302c6017c7be872b124a1d3419281a5187a2bac53541a58aa2262c1d08a1a82c71d34192872b1be2087c116816321fe30f4269831303ae082a0b1c8e31315017e01b801b0e9a0c945ef926d0e56017c1a4820102c6089c95c85dd0efa2fca0b1c01b0e9a0c9401b805f069209947c4405f80361d341928fb10e56052c61e84cb13163dac10287fd0c0220cc02f8da31f2904361c8803700361cac1bd810d0e9a0c945ef926d0e5643fc5f98c3d004a0d241308f7b0bba20d46e6859f124d04362a8898b021a11443b04065834e01920a1c73d131504362a881a4806f006c01b870f0e360cf4086820d084630f41a482652572189424f8006821b00dc00d814300760c2467f8bdb01ee0dec0fa403b8e360cf40b286fd0eb6) (ReplayFast.packedGroup 6 0x3ddc90841a580821f6c17241a395ea1b3a0b1ce150af23ae203fc7410821018e24b89e6808301040318f27042a0894193821f031a0dfc79e812f118e10dc5264063808a01fc3958041064e085410f8f27031a089c1218a9f1532058c42e8062833f0f7c17f41639c361604573404182c6087c936939b044e067c020874d0e56068c87f826304c21bf458a41a3864a18720b1c07f008209940b1419f80820834020801b064a01143958227034a4db2020c04106fe01043a0926d02cb0c9409784108083011443e801b008a01fc0d1822724da087c09b839d042a231c09783cf064a1cac0b2936d055201040cf836d08220d8438881a705cd067e27b819f0a7207f43e88adb038a172a154c3e905ae47d4443851514b22a7ca358a4482cb0fa427b83b902c9069e0d3877104f90a8e15483c08347068c151837f8e820c9461e8aea8547068c1d141fb90e63a4c4ad838883471d641bf807f24da04dc00d812f0b7e10dc1138759064a1cac10a82a30e461d04325407f80fe0114324887d073201fc02286490c5a4db203fc07f152201fc1cc804503f501fe1cc862d0b42068c657807f0759068e1cc862d0e560c9441e81a30b420fcc1d6d2c521fd0e8e022887c873b2894470896b125226e44b389f087330c9419e8747070e008c575437f8cee49da1a2c1650b0215cc56242e5808a4e9a16bc5f91ea2175c76d42cba75239220e9c2d705ca174a0cfcdf30ae639aa080ca4f0aea300a022c21f044e011206bc3c913e9019e1d0819e808b019c31f81d3008a3c9c1928101042a019c0c6874d06fe0c9410a80d71e4e493408886a302c2243c2e985cf183a2baa0e9c04500ce1cac9ee82ca808b040419280670036074c1a280450732009c01480cb0bde02b47b543998fb61d3434083250e5649b409b812f051e404402183cf078a117c75186f50df90a3e936812f026e0e743ed801b079e0f14a088f770145011603381d3008a0436340801b095e3c4c93d88be808b0d1403381d30d021d3c0228f1304de0432022c34500ce074c340810103c649b46d6804d051e4cc4022813a86e73a8c1d64273802e09ca1a2c06703a60dcc3ed86810202006c1d184af0e5a0c441cc8345026e07f40ea8368868b1f6c03384af0d020404396801b01ee0d121d1c1d306e61f6c3a7801b03ee15846828017004a03040659211029e02ea1cec68126710dce03381d302021d3c1b9852b095e1cb4211437380ce074c340874f0036157c1b984af03921cb440d43738202006c1ce818106e61d4444f91f51f320d6c4d4439d83a61cb4033439783aa0e8c188c31107c1075605180f907c1074e080832500ce006c3958441084a0b2c3a684cb034a10ec294926d025e26741e78397073a0e847e685250eba074c0ea41a58e9a208405681a488771f6c94692e9295e4caa165c2cb08821f6c21d42cb80360404220842506e60b2c3a888a510da227c8fa87db153229ec4c9844306b634da221c58110762b62165c7db251a4cac165869d1551109622084250fb6006c3168442884b040419287470eae1104395840b0492109439583250202102c11f84410fb6111c0ce81bb15321d4444f88a523ea21b422685810ae6481c560444d95262a0c1ef876e888f11043ed801b08870d6c9b2444180360d6c7c944238e9e14a42e88531130a38942828b270b961a7413b85850a59102e3a387570a1e497c4d344098b7e046a0b1c225042a1d64192801b0e561d340b183490bd6052c20542cb86e61d3c3a8889d23da2eac9f941d583aa206a139c02907ae4c7208dc437059600c2080c70500cf0c94204811b064a1024080844100ce08541398423005217bc0a18f6a884749b410a812f0e9a0c94395839702861ff21cbc4cb084509ce3a780670a521024080844124da04bc09b801b0fb60c943ac8f6b072e10dc33d80c1133a09cc1cc8585091e3e8c86b444180ce2654112821500ce10243ed8529118e49b44fa80d50877153c27b44238a52139a080c40900ce14a4192872b0eae1d1c211862d042a089421d83a902022c543fe8cd8887718b44ce4423864a1d1c3ab840900ce1cac2118215084b08942128723132a231a212c74724be1042211c4090e8e0c9410a822502021086012841184ca136a080c3250e5604040168c40881716fc1e744098036019c1ad89b684e709cc3e443fb8b5a1cea147c11516a506163ac8437006239ec33686730d8a0a3a033c32500ce061408dc74b049a046c3ac85e52755061600d818500ce1f6c1fd835b14a62f8c397842487f71f6c1ad81b914b109c61d8914e838b31141cc41858e8e1d5c03387db064a006c39581c5042a089413888c70e4617540c281770c5a33ba138c0290bde3dac46a82710bae05da0e2c0670fb6071446a931104e323642ba89e2838b089403383250e560404097833c830b0d6c5f141778bea2184452840b0ea104063a38757086e1c8c9d58249118d019e192801b0e5649b4033824d2702046c0e88a630eb217940808cfb27e2033c3c885be80cf0c94204821524da04c4095801b0e56071479e8a2d0706019c0bb827080cf1d6c21b890706e61d4444f88a50c2e06140338acb13de108429791c4830b47d435d820f0309071600d84230812104404981c504e32b4c79083fb252615c41384093842a49b4098812b0cf63e9c04982cb1459))))) (q (q (q (ReplayFast.packedGroup 6 0x2443a383250eae004439582010d6625e41c380c50b5a15741158fd9090e11f431b819d07a6045a100cc1102d907ce0a78b25017506d60488747064a1d5c00c84d3036905b601d816d023a37820b6c011026a2a2c7df8102823b0e0c008816d0e5604743ab91510ca904760b6809108920e141c3803b002204747df92850526497411b802701b9047639592390e8e1d5c0088201005e3efc0f9868b17d213543ba8293034d02461c1811d01221cb4325411d97a20246936803b026a04740488de100220e1460383250eae1cac8a88f7d1f7e040c09882370816009c55641a5a50a508208ec64b012200ec3a383250eae0044395926d0256047406680cf180e1b3c1a484db0ee6145c2ff8722823b08741168747064a1d5c008872b1676245c287811d00460692048c3830e0a00ec04880110c9902461008747064a1d5c3958231045a08742ef837d01221c8c095811f070e5082100c747064a1d5c008872b24723bec33e86791f7e040c09882370c1a069c013834909b6141c2d441f380223efc09a810384ea1dd408141d595ee15dc57840ed81da23da0dad45f034d024633c8090830b18040334091807e061201dc1d50e560c940da809103e608ac93687470eae08045f98c3d0e3a00ec5524201864a1d5c30f8f6a83e706d404881d524da07cc0fec01117fd07ce3a383250eae1cac2ee8a9504622fca0edc67d02b507560ea881518220752048c0110f0e06d43a383250eae49b40ed8349187a3dac40a82070096004404841db80220754116864c83ab49b40da8747064a1d5c0258349187a3dac26585ff034d070613b8164836b49b43a383250eae004439581b50096070409d8bf3187a04541a4861f0415070602583850e8e0c94008812f09b6301c1008637102a08da0dac0110caa05b6395816c834f00443958882834b1c7419280110e56269c16a825282430e140c440c5818a0cd2069c0d3024106363ab81b482fb1794a0240ed85be361c16f80ec82db181491c41658a663e620b0c6c50d860372086c047063d040e0239460808b01149f040f796b615dc5ba40ed85c22f22059c35914f9028e2f287430eae1e44416828d258600ac26a409384560864620407f8a9a14ec5b540798ade28ea022c56f0af22d3a021ca390aea15fc5ad4041971615ec520401d957a2b22008c011003a1d6c79e83270e9609349c0926d021e33ec26d403b8e86290c2d08630803b00443208011064a1cac00e801b049a4e040a680ad27e2011401d87db193227142b889f080770c94008824d2702072c00e814d043e011400d803b0112022c06085bf11c224a44b5898913e2146c0f981db02fa3e34512403b80220c94395801b049a4e040a680ad19e100de09b896e803b0044192824d27020744533401180361cac00880431f6201e4a178c99003a1d6c1938313043e058200ec0110086273c3958011044e010c39f807924ce006c0208fb1285e3264192926d0126028c00e81a70c92087c16786cd0502011412a833704ca09b41a4814d0a223ddc1c481f901b60ae425e803b0522122401b807f204a0d7c3fa87f924fe1f940b6884f05e640fc36c9042814719240a183e48127004403c801b0082010c7d8942f1932087c14082cf064a0e54016873f0c92089c21c804504aa1cac19b8757243606741c283a11d463bfc132826d04de1dd41a4850d26e61b3c851847f0522122403f835f0fee1fd4219927f02da213c4c0901306ce40f203fc037071a0a4203cc01100863ec407640438022010c192926d025601fa021d26d00860dfc008404380221d040b240378d32040c6ba40118022089c10f8041008a1cac01b87db08f602cc165403780220854936821f064e0634022804103720b22008c04100361cac02180790022028c192926d044e1d34098821501261a0407b942f145a0c2c2b181a70382241c77f8373006e4c1c255814d0b6103de08680408127006c02280790126087c07b40938086028c10f807900821c1404940118082010c022801b0146087c9368227026204ac10a840900221a04936812b064a3c4c132870f09b5004628a80111dd6344460f8ed51dca1b4433a401180222f246bb8d8b1afa33546c186bb04ee3bf41d240118a2a00440d281d51dc63b6c368929483ab1aec42d886523da1f7c8af91e71845069628a8011034a3aa443a885d04ee3b6a0d2cbb9034a3ef4a3540a3843e028c020872d00f2011400d80f7844e03da008cd031da230340088ed281ef03dc42483290ae23a9467e8c031d560046171801081ef33cc0fe8d4881470fc40204079808233ac021c04309d60aa410f804500820b94113822500f21a041cb404389d60aa400d80f724da0b5c2df81370146098412582150e9a01043408325043e1cac14783a913ea244c255804308be1b540388ea2814708543a680410d020c9410f801b0e560d247bb85bf029a028c14783a9122602b4255839f08bd03de936822505ae0aa410f84eb00821a0400d82bf095e075407b8460857f087c022801b03ee09742b082bf0b5600f48b3816d20e50b5e154821f0082006c16b926c85cb0aa4022926d0592010410f801b05af04bc09b821508110aa6275872d008107f65f58e491cb61e7472b41c595aa15ec75c41a59a121aec68141618bd60582020c325008249b40d287db025601fc7d88de0834f) (q (ReplayFast.packedGroup 6 0x15840d483011f8a084c110808908160a5e0f281a48353468c024826f0e9e15843e88011073216ec02ec57716f1012601a8049179a0124008874f18da01742be8b7880bb00443a794570772153c0d4863f12f24a6402e8804835300443a794570772153c01a85f10c9622e43a5824d092e06a4402872f094e030c070868d0cfa05f20d4c0110e9e19ac1c3838308920e1427d40499bc20a44180874f0ac200d42f8829706e233fc024846d03522f6a14bc03505220dec1be874f0ac2468c00885f10c9609341b8804900460ff4a1983b1052e227c8fa85fa852f0d5495142918e9e0044636857907310896109826d10123f120bbcc490afa312a075c3bb077234b201ac0110e9e17c40bb837d006a1a24075874b0c7e0934137806f08aa157c13987d106f20dec21e8189132e172c0dd80dd0ec21674243870905c901be344824d04de1d2c12483710c7e182c18082550e520b2c3b0928300e223a417c922d0f9e1ed43d688090df603cc03787e905d206fc3ea42018e961d642f2850927561c8451040eb8d120df4008874f0c960dc47c7837906f62ca49bd868d1ec203ac09e84550abe4a4c4098f411e861d82075c68926f63e3c180838b04aa0a642dd81b9083a2f6c17c8ddf04ca3e9447692e5245a1f3c3ea87b50f5a06fc112403582ee0df4008826504de00d430580eb040106ee33e8d8512fe05f20dac011087903ae008822104260c041c58255053217c407582cb036a14a44ca88c705d906d60dd8c7519d103ae3a791a30ac22a242d59197239241cc15e80eb12420baa01ac26f04ca084c0bb837d0e9e17c432583710d063e3c67f837906f600d40da899705ae037414b84ad001506d63a784550022205c51f937b0d1a4a4c1aa8328806b33fc34182130602004412a8299006a0b2c4cb880905ad00d636b874f234615840da881715120fdc51f87af23b2465c8e4907323c2431415e8403006a2a9a0bbc0110e9e515c335854f02ee1d2c31f824d049222e41488689069e0c0c402844d113e229444e861723da0fe41b380e087f31a441fc43678e5e1d2c7d4817c86071a241c18449070e0e141b38809060627ec06e434f80220d3a0bbc0112532175c3a794570a9e05da226d1f725450d3e53e834f27f5111e4a1856f12790aae1e291c508561a9a040c081078a10ac155845e88870d5462f44418aee351a21ec355142910ee1aa8a5487330d6c1cc424980560cbc12484da850f17642b541119f4e00448948033085204440f382868223028446b8111035d10ce06a8f8511ae04b43eb428790f20c0c1438fc4884b118425081b286d719ec22e866d1a1a02641b5442387ae006494293208823084c11089d30fad079605081e5181d102e06a891e87cb2a2448042118cf6036c21483e5042110262b88c8287e3529ca3c43e58cf610a423f845887c309dca5b43d397863f12088c11117a907960f581e506023f1414380dd085242840198839238a4b021e7c68124b102c638780b0844b0af44fb4215844a08521e4c57516610f0652a83530085047e33d830f095e1bdc08f868d0a524a4a1d6c55f130d0e969bd865080f328f42bd807887470e8c2b78575159d0e8e748857b15850e7e1cf856f0aea292a1cfcbf90af62922005cf8f17ee33fc35781f1001502e605c8f9885770aec4fb439d891e23421cdc35b06ba2caa1ccc35518750e5e2a7945682c30e1c3a381610ee61694540437f86b62cf21accb4d06b228da1b9c5810f650d9e3a386bd049a05f21b0c5e5126d0d7e632835316a10cde1aa8caa866b1aec7024329a71e3202193c5d727910c7e1aa85f28627154462942ff8d7a290a179d1ed25d50bb62748a210b86139a173c01111150b3e0168bdc83a30744531425984b20b3a040c5eb0101035626680d4817f4a0c05f42e59296195216fc74b12ad0ad6096844e834f069c15a42d7861232b2167c4670a410ace15982cf035d0b5666f9326859f06cc088877485971ca40c342bf8d2a3eea15cc57d18d90aa63a6814b09a65252149c43d0bb64ccc30a839b0aca107a0a2c3df24de1404264814485231d3c3d9858118d90a3e147835927a90a3e499835311e5081610289c0851b50e41a9807e85031c7453084ec84c31c7438b8bee84970064099827484630dc4113c21506f608963ba8af3264d087e4498a46842b07bc7e7420b92020542100c355185907ce2e785d30aa231120e4c15700621c841f68526836b16cc95e848b0ded06c67ce86b1099615440c18b53027106961b88808830b3c849398af882db151c9914135860201c208fc6f70ba607240f88240823b11fc24585ca818b1d2417640918e9e00ec008835b06ba2cfa033c75909e500ee1c1811d007605b401d80c501221d1c3ab806724da028e09583250e56086406887fd07564282033c0c50e5a1d5c0088067036a2cec32a4067823a00ec062872d06fa02443a383250eae004439580a3025604d409883e70aba06340338603244a0eac11b850f0d0a098c22c94cd03e5028e1be803b023a00440518fbf070e0692051c03b023a03141be872d01221d1c19287570e562a2ca2f8685030a00b408f91f10362428c49780a31efe181c22c41858d0a2a2c192872b034a234c0c294cd07561162062c11d007603140b6c37d285d031601d809102da0314395832510320292062c16d023a) (ReplayFast.packedGroup 6 0x134c40740c582861d8204ec7d3013902ce1c38120813b0e2474980d910550246059807880ff0274125400f82b6006c00740678d5207bc1598f13055e3b740d7400f82b61d3c01d85bf0be21d3c007807f02b6019c32880ff04320c94395822b03b60244397926d0076044c062812b19160f9c1f6816d095e296a0b6c5f107a20e6c58181b528fe521478640c586160c943958c3d1b5a4e043e9862b0c3e1114062838882271a0c10c926d0e563d4c410855124ee0ea40e9939906c62f6a033c15b0e9e1cac07f868305ce019c3ed832b0ec1019e089815b0e9e49b40b6855f08aa019a0b6c11302b61d3c01d874b0b7e03fc03f8683043208ac9368325001e310493b812f09b618940b683c515de0abc1b4416d86fe16041cd41158e960c9439590ff187a04549c082510c4a18ac30f93bb0eb6001c7bb831c82b7003c3a783c700fe17c40be80ff02f633fc0f481f106f2037425686b517ed01fe0b6801b00fe1d340b68325043249b4025874f0e5603fc341800f0be20244397819b0226056c5d1856305ce06d403387d1073609cc05141b598ea15f4719419b8e9e00ec19285f10fb604bc1bf865105ce066c2df8036833707dc916819b0f5101fe3a780ff02da00ec0da807f0aba14ac93681130e96019c17387d1014637820ddc12b14b506d606580cd1e7a3e3c1c4407f82da0c94936804b043231043ed872b001e1d3c03f81130d5a158417387d080ff0d7403f416d81fe003c3a785f102f60f1c67f837d06f20dec0a881bb03924c8c0b6857d25261a345fb8b29036907261bd837906fa0c243a784cb0ca207245fb810508da1c5c5948b93000e4cea0e4c68d0c463c6498992928377054414683e4836b15dc1af417d8e9e19420bdcf8f051d044e2f8874f001e194207fc00f0e9e03ce2f8865480fb0d741aa8b1680cf0c94395874b187a43fc9c081150c3e098c3e88722806b009c00b8238801f17c40088035001e019c36b86830c7e0c1456b807d07160df44cb911d06e233fc0d8813d03d20de406e84ad0b3e4dec005868d129a099496287d7042609bc26888091f9a2d24294929310261e944928f351dde3cbc0bd8f3080fb1a0c00892990e62175c3a7945700fa2de42a183bb20d21d4203ec821015a49da033c00f006a00443a785f10c96182c126806706020df44cb86a906f20dec0798689044209bc07f813d04e603740c4859f07de172c962807d0a521a3494988130f4a1d8479a8eef1e5e3cfc12c8f3881ff1ca47ce876124824a02079c37b06f20c04354899706fa00442f8831307a204f49b180ff0116033c46780f30976039c39789ab23b6263207fc221049a03742cf83ef258a25443eb807d160625fc98040678be21d3c325800f006a004445c806700221d3c01a800f0cd6515c1268213044209b407f88050e5e476c5bc85511f3a102c413813902964e0207fc68914860e1c1c182ff0d8e20244fd406780221d3ca2b8c6d0772125c2f88213044217ec43091f5114a221c36d868d14862014790857d120a14a45bc80e118a619f447f81928093377c05081f4801f003c31f803500921d3c0338563059e0dec1bc8cff1f1e1a0c3a687d709a206d413580dd07d609e49a9913b26f5019e024800f006a132c3948f8f0d060dc436b83010e9a095414c82130442099413780ff02960d04033880908da1ed43d681350f6223a495f87e9247a0bba07fc72900bb4a043b0400f80920df401a80110e9e17c4325824d001e2e8c2b184430d123e1c110826f0fa201740a5814d0fae13441f693531e3201f202ec2130c9609341be874d270213d41bd870d02f9003e01a80490be21d3c325824d06fa0c041098221001e1a247c3805d1f8a102c0dd8511029601f44a8806d0dca0ad202ec6891f0e0884109837d002201740a587d702721192007c0490be21d3c325837d0022003c4ce8d8501e61cbc63a89b50b36268a079c35512b1003e25b80350092132c2f8874f0c960dc4126860b06fa0c043a6825504260884137837b0376052c4a887d707da0b940e481e70eb2003c3e787b50f5a4a1c3d082f90faa4d5c08980f30fd203fa0f3c729176d07261bd8f1883770dec10987290c9609341be874d270213d438d817d866205f202ec7290c9609343a6938109ea0dec38d833100ba24320bec64b04421f5c02ec1c907da3c6417240498022012402e839880930a44008874f28ae0e642a480490c7e4a64398817c83533a4c962417d80221d3c3358689006a1d34109822104ca31d407080810062044648692a4809300443a7829128ae0e642a48049100a3c840dc88a513b20382024c5f10e9e192c1c18757006a0a4400883990cd6132c394822104da01247e28111078a0b4449b41118d121044040822480931d3c2bd87b2806b00d40d48bcd0352012401a85f102fa26843a7817d0abe0044a2b854f0cd606a402480350be2192c45c81bb05b60bd40f38805089a301445280e10c2e12fc08841e7870e15520ddc24d0e9600445bc874f28ae028460791db03ce07b439781bb100a0e0c1e9417d80221d3ca2b854f00921a2499c88051e42227c0be863f269e4a620bec0110e9e515c2a78035035201243449339100a3c844528617113e19ac05085f10c9622e43a5824d07f203840be868d0d821afc36d8879091e109421941a9806a0124008874f0be2))) (q (ReplayFast.packedGroup 6 0xea46a382f11a750ea61a68c7d05e231c21d2c1c9069a0fc21d0cd4b069a32021cdc033001f19043248011001e0d3a177ccc5069a3622007c00f0fda15bc4288d1e801f0e6c00782ef1ab635bc6a783df0b2212e2177c34d190a0bc4653400f873615bc007834d1a9a0bbc6b1400f8fce003c64d439b873615bc655834d1ae50e6ea378d66869f0d3c2b783979abe0d3464b438f9a860d3463c43818ed234621bac37518910dfe62a834d1a450dd61a68d16869f35ac1a68ca2865b32ec1a68d7e85e71ce47fb865f271100ce0028011006606ce1bf832a80670d3c00880050be21ca40d9874d1f3a262c1c7838127ea0bcc31f803306ea1d6c19683770742112c17e8a1c806700443168805000a0d8434e898b076206c420d8ca51e2e31b413b8419095e00cc1a042f3800a00440d9834f071e4fd41c0862d100a262c1d888210d623e742a888a7072e0d848a78fcb10b615941794397800a004445386910bb2132c394827928ae04e42fb8c6d06be02b42d7438f8e52090c1a781b313160ec4008862d100a0014453838f06c20ca48a7438f800a00440d9834f0d62132c2a8872902b6035451441b383660014008872927ea15d42b987b305fa31b2136c6911c5a1d9a0d9c00500220d9c1a7838f0e8e0e1c12481b306c20e5c1cd83851de603749fa85750ae61ecc636826d0d710e6e1c083610eae0dd439488a727ea15cc63691f328ae23141a0439782c203240638387002200149fa85750ae6131c3d98c6d06be19ec0c4852924ea254ca2b83b10b0a453c868926e836700141c38449070a037400893f50aea15cc3d98c6d10f202640d981af04f21dd21c7c00500220d9c1a78805071e0d841cd83810d3a0e5c9fa85910ae64ec463688b1095e1a0432d4397800a00441b0880506ce0e5c453439b80220014394839b0486229a1cdc011100a00141cbd3f50b2212e41ef9456871f18fc0028011071e0e042ec874b049209341b388050e6e229c348839718da4fd42c88575098e1d943d988b106be2254294832109f90e5e00885f728ad0e3e3a58249049a1ca400887590bca4eac355872127ea15d42b987b318da25840ad811b078a10ac850437f8ae24fd21bac7c119a90d9e647834d1aad0d861b08d7c86cb15bc9fa4361869a32e21afc0d5123e0f3409984ee86a71ee46b8434f800a004498c8005069a35c42b78d6486832ec41a68bc88657201c6a442798662043c13c43299402216a181c30310c50c9e600946a86332c645dd885d13ad0bc6178832685eb0bd44f54313909a3342181c83f09b90bfe3ff840d08bd0bd6a34828485df126c2c58e7c85db1a0459482e91bbe0e92174c681165203742cc884280b7016c7658c6f1bb50b963c78204853f33f41f08eaa85231ca40e781a682fb3b3c2b78eb2801f126c73e4005801e00140be85f1002e009c11b417d82fa0014008874f0cd63e5c0f3c355118215d449e417d800a00441aa8446800b001400d829102fa079c0028529109610ea148c17d03ce0014007829102a210ea148c17d087605f400281e7001e1d3c354884b04d60dc417d837b01ba085412cc189148e167c2af417d801e17c405a81e7000a0a44294884b04b20d5429d817c8523003c14f800503ce05441aa835d146615d414841518d520df41bc837b02a2041c10f429f800a079c1be800f06aa0a7c17282e9295e01ca174c1b90be50b961aa93f6853f0df4354884b04d60dc416d82fb0aa20dec06e92a3042a4c9c254889f0372023452387d900e616144808855053e30ba0f3c0050036079c16bc35507e1079e002837d03ce0b461aa93fa83cf079c1aa854d289d079e0f38355052215bc159c35d161d0a461ae8b0c83cf003c0f38355295a2eba0f3c00506e2079a147cc971e92326a0f3c28d051e079c790889f047a001439482d109962584159856f18520a4416b8ca68523003c94d930500e60a4465142b389962584790889f047a00143948c270566326c16bc30f0486163c039893900e10ace007929b260a0aca168c3e5051d0ace0398c9705230b340ad41e79e42227c3a781e707c90a3e1aa9400851b0d54a1b4279849a4e02139c07906a64fea083c10701ba12b418c40f781ee15bc2b88b5c84e34e74640400586b60014008835d04e20f241bf4271800a00443ed835b06ba0dd4596426d896a1a0404c8f4a84b31d343588f9d02720cc40a58349049a06c211cc74f0f660f1c2c0857f18da2de42a886b11f3a06c406a8139121a4b22002c35b0e9e00143d98575105108969c0810f09b50016002818f96f20d6c0c74005800a076e2a79220800b1d3c0ed80050c5a2014397898b0762460a002c35b000a2de40c7c571105100163a7839709ae003c1ad89e9032a076c2db874f04720e0c12c8c6d06aa30dc61287331dea227c8fa818f047a001407091830bb209dc91083b50cc219742388225083d08e61ad844d113e08e43a78805071e240211cd1f50e9e0f1c11c86bb0e261c842679299049a136a12cc573105108e68fa846f279617ea112c56906c900161c1800f000a19ec0b09299096209c493a41e7a3ea11bc2fd81230762467478f41db8732074e1ad856f105107268d393c2836b4b5c421419b9a7615c46a6417d990615d452b417b92fe3c2a0b6d2db00e5056e3ac8360824303842a3929a81ff05fc42e83d881b3) (q (ReplayFast.packedGroup 6 0x93431a871d24b215b422b84ec802b00cc1be8021006601b432086490106005456689df07461a440b0876b06e20e7c0e08a6c802b00cc010806d010608343a0824924d619243208729068e005404686890189005626784df09c20052046c03300da0084041820d0e82092400885f112c208ea041c20d0b56192432086cd1c0e4fcc17284b715521764135837b0e6a1a7455d93cd1eda1064459848d10d64e2a036c021006600140368144802b005404f827480db4a2403683011f8a084c0d2406da51205f404184cb12c20dc4036830f0b1e09ac1bd837900e2484489d88e50dfa1ed43e387d5011a1e342b2829e80db4a240be80830be2192c26587290be201b40bb835f09ce16bc038913b0a3a3f320bbc24d06e2132c4b0874d0be205dc38d826b069248441bc80710dfa052c6098c1d0f6a4c04046887f053e1e320bbc4cb12c21d3439481a680db093426589610e52004418682fb242204442d7806d06bd044638b806124860442036c4cb12c21ca42d7806d094215b449b83ed075e0446980933a80db132c4b0874d08ca044403640838ac22ef412e85ab1fae0d7c124874b0b1e1b340414145800a382a010c03306fa00cc0028021028a05dc37689f9033d06ae2da8ab71575067e7d886490c82066c57e8c7b18321d542eb87350d2a17dc0cf8a92833709ac1184177a74e057c164416d9e821d820afc67b0d520dec92c82fb12be0624214836b148d051603487250c8219241078318804300cc01092b3000a06e40a2415586f60de40c485cf03e606d20a2c34501330b2c1b881b9019100860028033013209540a28021117627e410240218be20084106874104920044099c6ed0475008632489f9096e08343a087290eb200442f8813302be13b455493f3286e130438e80b30bae1cd4134837b00420dc40aa8ce3051621342b7857310b60cd20afc01908a61e120a2c0990e5217c4121864a813302643ac87290d360b2c1b88641068a03261358226813309343ac874b0bca4eac390864101920514394809902b6258494440998bca0fb42158098828b190470540c9849a1d643a585e527560cbc2b0820101aa382a057c551109606c204cc3c5075d00ce01983ef02be00cc057896d0be20674320921b0a5202641c187570c921c940088145019205b47c9817723e606ac4348285033506ae8fa823d1fee0ffa0b6c34d00e6271c8f9816d050a1024638416d90d221ac8fa88891fee1de45d4414587420f4c1d440c980220f241c740af8066057c90d855b0c920264320838719c217c40ce852907061d5c3a0801102da0e141fd80c928960d3c207840b0772100c1898c3b1926321405785bb07be15945d7831b05c646ea057c34d00e605141698c850b82215c05741458d1e1ce417a828507be10fc614894110d221bc42d8885047a211c7a880af05ba1a4ca2483bf093a09ec0a2416d8c92486c29486410be206742ad801107f20ed41d4856f07ee0ec42068c9a82bf02640198741073649942ab86490c821d0493285290e4a00440af816100be15c40ec839682c319247e9415f82be05840b68177035607b469d8d1b14f215f47fb8d2f10b647cc17e887117820ccc66641ed8bb207b42be857f05e60dd45398c3105fa04a42b58cc883db1cd4348819f070106ae1c7837f1aa230fc1dd81291fee130c18141779a8a35e46a98d2500e60eec09483e082db0fe41d083a91a4e0bcc6c041619a960cb41f58c4682bf0d34039815f02da05840bb8c71189a32241948ff682ef1cdc0d582f102ee47cc1938ba683570e3c62a83bb04d905861fc83a107520bcc62c415f99020bbc1ec832d19223fdc32f828481671d04392871d0e42269a04cc033002202641068fb1074902662f88271006600440af8161070e25b404c834d14aa0e0c37681ed138e19ec05982cd084649d204cc16112da3e4c162867b016602641c186ed03da49d4166842f07ae06ac00c877482bf0f34019827107fa175c90d855b0be2067429487590e82004420583b10772103c201867b062630ec6428c9327f61ce41ef84c7070616ec5d7821102be21bc44787030c3247a4190823f091e0e141a492751a25057e1ef8739243614a4411884709fe49bc0af8585082a2bd4247838724ea0372189c5d70626216c35d440f88160ec4008849b0ade1034a1b8c390b7607845d6889123d110362eb834d1a9a0e0c39c8ccf064618444bb856a8817175c008914f10b6218c420882308160c4c6428c930e720f7c263932d08250c4e1a68d4f1ab61ce426383830625102e1fb856f19060d346a644039a660d3463243fd80661904008834e879b09c40198641243614a432480110752175c1fe896d079a0e821fec011006619241da856f29a2358a1fccc8d069a35521fbc3df0e72453c42d88631082208c20784130b72057c2804271806609c41f7cfb1002208341d243d99a560d3462e43a19a8e0d3463e427180661d04324872500220e8493286410a520f241e9827107b215c4194914f0776313a1ecc57d069a0f641078d2e87b304a429484c30ae20f641dd87ec84e3135c13883eb869a04a46958d5907760f8626183d98606453a1e9c5d7079b35841a681291a4e35541dd84c3122a13721e4c571072d0ed6653834d1add0ea66bd834d196d0e8601987410c9200441cd92650c82155c1c0838f0742) (ReplayFast.packedGroup 6 0x1aa49938379286901160278045001e006c0e4835701ed013e007804501fe006c08e404581c6019400785f101b60df41b8812519fe18f4027943706a20112092c00f0dda0494552813502ca378436f94090d1202841ce93a4824b003c06d86ed06e249ac2a9812502ca07640a78351286d076654b8acd127e277a092cb6b161e2e245c68b87163e1cdc2ec8633064622542638b7481df076407740e38e8249942bc80650e4a003c071812502e61d5c8f9814506a20d5c60441258ade0df41508b8081c704942b780e303b30d441ab8c3881c7003c071414596560d3458340ef81de2cc2092c00f028a04941a883f0828b003c03281d50aa6003c1b88145029e0d44a1841458ec601142d58a2300fe05142dd41d58af615bc51d835127f502b60568a33069a28d20aec15d1611073e1ab8d2483830d5c6a541ab86ae351a0d3c3571a31063610c822b24da0c9439287572436156c1858907031a5064327418d8e821c940c6861f254905060a08b3682bb0d34596404f86f60de4184868316522fdc02780490065013e5948bf70d5e09043d78a0702ba0a2408c804f03bd067e1ab8c3482670d5c099417782ee2c2a0cec09b01b905f61ab8c3682ef0d34597417382e60d441ab8c4682e72c6c59f416586a2329a0b0c5ab0fa9053e1bd872501421a243b589630e0d051603a87d482830d34589413386a230fa075c3251f7e03463c384da80f30c9493681310256183426d4065802a003c032874124ca156c19287410e4a17c403c926d005e222c09880d12416183410383491c3a1d6c3ac8a5f0f6101e62f88a6a80cb0054075807906ae00543ed806514f901e631e800f0be201e45a38b850bae1aec42d8867026a18f45c283250e8208345b5873907be186411f8fbf09b501e60078079024b15bc2bb8b5a80f31f6c007807881d701940078125026603ac1ab8741178a35bc68f8d3f282601ac2a283bb0bf6218c43288230f9a1f7c209825f07b608fc42f868d0c2635ac31a85e51ada0a743488cd1070635ca075c3570e4a17c40a0921b033a0e0c294844109364b3c1708e6301d60eec6658701041e35120a0c4410e8205042bb8d188283152c24d806b259e0b8473186e10776221c44488851a9647d43e5881f23da09fc2fa825f082a350c2ea86f9047e0f6c7d4863482670494032800f026604d65ae857116e904ce9718b43173e07840ea8891284504960078065002a03fc08ec7db06ae29f207fc7db00f103c61ab83511749038e071856f01df0d3458640e38ade2cc206dc0db06ae0d4461d40db961e0d3459940ad86ae0d4452840aba5724b1c26d408d867612da032c01b002b003c2f880b4801f00142f88011002a003c4aa866b06e225ac0328f9711c2049407f830109220a1c5124065800a0054501800f8e82192400a80cf019a032c0608029004a005c01380110be202ac0078fb124ca190485692112122155c1eb808d0d9e30841c491ef033a17140778064811b17c400b80270265003e3208015004a004400b80cb018202ac0fc8f85027202b432480cf019a00a42f886cf011a02ac3248015004a005c06580c103f23e142f880cf011602140148027215a12f400783d70b29023690d9373200648648049211011a0672007c0ab002a033c065800f0b62496a056c015019602ac05687250f8a03c2046c3d7119e0232055c6490e4a005406780cd019603040148025002e00442f8864124d60fcc90880db1f2e3ec42ab813921220f5c46787a501561b3c08e80b9058e038a08ec5f101ff005c013823a8157030400b9211019a00940448fa70156038e04680e281b700543208649019e033406d86cf01e202e44d640f1802a005c01380110be208ea06dc37d002a192432080890116033c06686d30ce219ec4d640d3861e088431f86490eb209043b6846d17ee0f3c2f5843703c62e8c1eb8c6105460b3c1ea40c58afe299204ac1ef012a27e40cd40b9826a1daa04fc331254902360a080f080a30dec0fa8a0704421f5c48684d30296034a019c2b704060692010c5ab007a12dc02d825d0ac2478200ac033002200142f88021002a01441be808d0c8219241b8806107ea0e9c5348a5501fe21742b585d91c9a15fc56c40619f620dc43a086410e4a1aa4135837b0602099c123895f264e0854254809f148e120c24380610ec202cc22b80b909ea2fd41a440b98e4a053c92f8bb6811b001402893a705921aa4425837b05f609644af405180d21c9432086491bc22a94a04834706fa05cc0b0876b14be059200ac02100660054959838b04aa00142f8806d068a020c028829906020a0c4cb85bb06f6092455d807117b64a0c47481a5091612147d282f90f4221fc3e787d50f621ed44f681bf0575020e00880af1f3a1ac413c813880a317c4036834506fa0144041830f0d020c441bd82e901b606aa041c0510be2192a028c63f0e96092412685f100da0d141b8837d00a20de41bd8189011a020c03880b90e3a25ca05cc74b0e52004414882790306101a041c37b049a1d2c00882db0722257c15385cf0a52161424386350e3e020ca3d86911d0613f4755408d80224c7c9a48485023a210c3ae82df0e420cc404684a127ca116a046c465039e48ca041cc231dd22b9c66380b91a2901b688e86a906f60dc418082fb264e257c0648189148e1bec243864b0e96)))) (q (q (ReplayFast.packedGroup 6 0x3d2490083770236227c452849301c208f44368617052504de034813705ad04ee1aa8ca2826f04dc03480130ac20354146413780d2042c091c00528d901a6085801306a6042c00980051d7204dc034863b06e23b0468084cb18164a2470589611e4a085c091812d023622f476387f110ee0cca09bc10b0026001475c856100d20354705412f800a0162085c013021615bc5bf83551619042e085856f025e04c61ad8828825f004c1b24113859a2ed2085c37d0206126c009863b0ade042c97f8549193e1b5c147410b80260d542b78eb30ade18ec0858ea509361a5436d88870fde15e42b78069163a37fc79283cb0502048c1bb833919f9042e2b7849b0da200f4a0a8ea481ab03545e7921c820700149fe801306aa03de002936681e70d5476b40f184ee46aa053d4b919290106020804c813b036c2bb802d81ee0572009c013005a036c2b780ee805b191c0534019803200b40a584d30139039602689c90aee2f82053c0130127001404940a598ce0d3469a4093809a15bca5c93fc80cf001432486430f55017e2bd80ac808b03c4022404d99420d346b440418af629742bd834d14fd004e00986390c8202d2009c0130c92190c05a401386e2306c02080b5252217fc302860700260df41c9878717663d640c881cd06f2002406e80f908c210c44464013808202d430386050bfe14fc9488c1b06e21c941be8787009a3c540338e8506f23d5c00481030f124c6c7e987bf0f624b943d687a105f21f0c3d2805f02f2226c1de83b303fe042c0094067808202d41be804d0c0a306c02ec725006b00d43b0404d8f0e02d4302853f24d61c942a98f5f00b9010600283710c8e49ac1be804103021d042a98249047649e41254041800a191c4d2814304ca191c93587410aa60924059823b14323eba01ac13d0f4a3f4c409817f0d2202fa011c1cb004606b200ec005003900564f08b82801f32841a88b82800b17c4002800f006a00540208027002e244411b813b1b0a28940268357131101367cc91f5110e00ec51780851f1e28ac34886dd05b640d45ed8df1137101060208015006a00ec395800f0be204ec3a58093009a49b41f380a7014a13441f6934b088a019c1c4825105b218d2053d26d07ce04c4095832500761cac017920b046e18349c0814d003603943ad83891eee0c5416c8fd90dfa195457780a681cb05343a584071c3a146428b91b105b243ec66e404d812604ec0208015064a00d401d800f000a17c4072926d045603cc61e8dad27021f4c131801b009a044c3ad86550f7e3a4c43993790545044e115926d064a30f400d8dad0fa6220487f874b0e56075c0d4836f055a405a079c03b0036044c32a40e5812604ec0208015064a003c2f88a6b0e960c947ce85e909961ac407285511dce00bc30689cb150a2efc9b5409382761d2c0208015006a003c00285f101261f6c936813100f208649d381bb095e1952049c13b002a0c9401a803b001e0014079813724da04d41288263012630f46ce812f0eb61e9c43992d0825f001401a8165002a37c40974093802a04dc192813b24da04d412880f3006a0014020872b001e17c404986ad0caa0d141e286ef06d2109c591842d15dd04de00a8325001e17c4535813b002a0c9400785f124da04d409b860c825f15f4097416586ae352209dc035001e17c4328412f86ae34e2020c0f3006a0054007800500821f6c0ba83572419010601a800f000a01041ab93d8806f04bc01b41358e960892079c01b002b00d40078005002a244405ec35112a9005600a80bc818b031463f40bd800a00d498c80bd002b03cc0078035078e17c400a8cff06f607c41bc80dd095a2fdc35a8650817b003c01a800506a202f2079c00f006a03ca08ec351193903fe1a88cc281c70d4462d404386a232a201ac043019a032c0428025002e021c3a0800f0be200d41928f3d0036038c936813b01fe3ec493284db01d606bc31285c523dd03fe0718025002e49b409d801b285d038e3a09245041a009c00d8325019e033406580250e8216fc26d85ad25564dca01ac043001e17c401a406586a230b2022cae9069a2bb2021c0450e8249942ab8fb1001e17c402180650c7a03ac07180ff03de33fc05a40ff81de15c407b406580861d0402292650aae14a47d88725001e17c43278065064a006c07f926d00f2306c0c381230256136c1288625024a04d42b8816510c620fc08e84dd07760d5c68e411d86ae131207fc3570589019602180450e8249942ab800f00ca15c4077837101c60dec35480ff009d038e1a88a5480cb01143a09265001e010c2ab80f7023a013c0714043808a1d0493285571f62003c2f88043033e18f407581a700ca02d20cfc00f008a1d04932855700863ec439285f10c9e067c0d3832524da01e460d81870256136c1288625024a06ac2b8857d16fa2e045bd8b4f0d221f746f841ab96c62d6c5ac8b6128162d9a0d3c0ef0ae205720cfc065009d03ae19280eb24da086405541659f3217ec1dd81ce826b006c0d38135291104961c38383024904d62ec81ab03821a442fb8e450fba37c46964125889213ea08ec0450e8249942ab80f706e2038c086c37b0d5203fe99380a1021903de1a8819e81c7038c1a88c7281c70d449df40658e8249942ab872506e20dec354932705aa091c05083e307a21efa027c37106f6) (q (ReplayFast.packedGroup 6 0x401188b9031e000400280230f361a1400981db005a1d3c402872f078e03541e58281042e08a431d853d2532044c0968171056a2ed421580e0805b008c000874f0f6615d409840238002004c011802d109614a40a8402d80020c7c00280010046016401680130e9e0114257867f008e0eb42af81e901924dd2023c67f023a0552016c001063e004c0028001004601640168045816e0f02016c013000a000401180590e9e0f0402386528047004c011911d008a191401640458026008c187837b223a00043a780050c8a18fc079811f06f20bb2011c0130046066c0008023063d00b60028a988047004c01687270d0a405c02281ef0d5202641bd8761004602c438d877a808b004c000804500c3020c21d4045802600b4000863b08761a141e580950a824cc407d8a3102a900b600080130e9e0014079802d10961aa41bd852905f6062410f402d800a0d5452e8575192900060098045000201841e3896d005a023c2be8076811f01145e880b4808b00040308013008a3ec41e34045800202d40308013078e05cc022874124ca4acc32185290c7200b43db897b009e023c054859101dd01de0a2835700ed02a60bb835102f9023e34a92eb116622d442286172182520ca358b2e80ef05141a88c3280d715fc016404f82660502000c061002600040f786a906f60dc41bc81070b9e013c032c59f264e03e406e404f80c2004c00086a906f60de4083837d009e02d40f785cf0d520dec07a81910b6900061be8065016a18dc0098061016a01940628137027a013c093800110fa06445d985dd0e4e1a1480b806b252225947ac846108be12c40bd8f7e80d71a1439390af225500061c9801300c2031409b813d009e049c08581f100ee054c0548001011e03fc07182e100d63fc20a9c0b50e4e03140098061026e04f4027812703e201dc3d28788826f3e74358853f027103160098061009e031405a8065008e013c1a2404786e21a141e585410e960dec0aa804708c20bfc99881890d821c2a032c01300ca02bc027812700c202d443e80af027a1c9c342888b2255023e520808f16ad036619880d8818b36741a880c480cb018405a872700ca19fc3b080b10e36054a08ec1f10e4e12bc1e581a104864f9407d4065809e0184329404f802602d4030864306fa013c08e801325660184032813682bf0d446354137a56628da08ec013016a190c31c872700c21a1408e81370725054e29f80d0826f4acc1238034823b1a143218639256603f402e40b580c202d2064cc450369029e5af835118ed0186053863b0192004c053864700c20474316832b17a20ae208ec0a70c8a004c053864700c20324453836128ae201439a811d18da125ca0a8585025e15f4195412f8aa2262c26588971f9904760d980b78aa202da064c061014e191c06481b2822743249aa8f9f08b103260538645014e18ec0648013014e4acc0308bd11451032600992b300c20d9c40288a706820d849158695064e018400992b306c2029ca2b88a7100a0d9c91580c9022634e42b993f48227065495984d70b6e10e41e58281042e08a429e88c7025a2ed41ca82ab1b064e2409b88690b2e164411e841f1f8d03263d9857527e9029e03080c9000a04042b880a682032f846a040c9800a018400992b30f2d018600980610192191404c8fb10c7606c49d380990c7606c409e8fb1024e0df43938685020214543668f450ec104063938685202e2e5c08940c98026018403680998d5209ac1bd837105f6257c2cf82150312291a036cfb1000a2b54041817880c301b4322806080db004c03086470c7601b41be8099274e0df4323872702be054c3c4409986e2191c04c80c880db0184323806d059103c62af812708aa04f408e406d8c8e0d141b8837d0c76191c34283cb0a82025410b931b0a2a1b3414a806d151e2b8456e8a71157203c4527406d8aea39ac2ba85150d9a150498d8eab02023a946df80f119f90186009812f109601b4030855e825f004c097816482f315fc7244165800a202a097c005256605aa08ec5150d9a43ca064c0c90a2a3f4c67c40f187be03c204ac685042e0dc41be85df0239018604a806080db4acc04c806c82374a6c070410b82362bfa021c043171501a60858b8e8027004c034812f02070d745434013802604bc034835518a1004e081837d0025040e081864502c9004e034801328ad05d61bd82a882cb04bc0348165020618ec097806902ea316462a86950a9a3d242dc920082eb0d5409741718ea2229430b840082cb0d5462e412f80d2004c6e380690026263a08ec37902e101a608e812f00d205761aa82b280d301a4322812f000a51b408e4069825e04740348355194d04be08e81d306fa04740b2815d025e004c07a8273023905760ae864502cb0474034856f06aa326a0aec11d000a0d542b78c94827715ec4f940f381e632ca08ec11d002604ec1be83528277047400980691d96001475c80f5251104de39b93b1024728149c44047808e4e5a08ec11d00260df41b2411d800a004c03483c3163a03d49b3406980d20d740348013008601a42b780130239046e1a88bb082170d4465840698026042c0348b8b06aa2c3a034c10b00d20e641be806905ae01a4146810b00d204dc091863b066e04ec34a82d1032a1cbc26584d701aa0f2c79289610a52085c140812d030a) (ReplayFast.packedGroup 6 0xc1c0f581c300a2303c0968081106d014e303800e807b00841068013013a0084004820d0002053c6f0401f893612540af801e804300840078013078e18e40098021078e0004007809d0c0e086c3a086871642253c0554021801e014c0108013000237842958559045e01d43e88f028043003c004805300020df407a8013008609742b0803d0b56015425b802123c201f424d810280ab086c1af405380020df400786870012004c31c864324d60dc42ad927700fe1bb403a86cd00a61f740b780550fce1a3c34a83511739014e0b09276801f004c002800f0ade011200ec1a326e50026009800900be036a004c001003a086c0008009003a33fc343872700a6013412181a480a70dc41bd837919fe2ca45fb81f5140e046430381de8013000400e821b00a604f400e805d0bba18e4004874d00021c9c0098ba30ac608bc44580630fa213441f68bb70a4901760008013003a1a1c029837d045e01d402e865280c7243401889072506036202cc7270e3a1c5c2f08058809b0e440264053800200740098009045e132c1be806300a613a40ba813880c7060c6724061809a1b949dd405380c208bc03a85dd06ee132c27886870e4e056c49b928305f248b403184e50272086c084814b008220243e987a70c4a001c85287b106f6014c0de81490fba0c1c1c882af0f862e8495882c3011a164c97d406381b2086c0184061841a194a02cc74d121a2da4018405186f600cc1bc819c80930e4c1bd89268013004c004804880870574021404d98ae2d22024c273251100f6544803c801300041be801d0c720134024839306f2091c00486cd00a21f7475f80be809b00041be801d0c7201241c9837900121b3412386870b56013402887d50fba05bc55980be80a30004202801c809b1e6436685ab0faa1f740b7858700aa1a3c40e40098c721a1c2ef82a500110126000801d0d0e36ac40b837b11ea1ebc3768032808f2e441a88cb2808b32541a88b76805b0164034402396da0d44643401d802600140ea800e802700140098649003a008c88e8c690f3d008e00080130c920014111879f0046004c00e800104461924002837d06f6265c079890b1576153c0244023802600043248223000a05aa00ec0130c92008c63480130c9200143cf802d00261924002837d003a03cc1db89010b120d5464a40238002088c0028045005a008c9474045805a00040098649000a0df467f81c701e607d41db810513fa4a4a016c0130c9200b4634802d0026192400080050f2e1a0c1828649000a0df431f8cff06f607ac1bc80dd01a600cc05083e8805b000411180130c9200140e240138002088c000802d008a2f340098fb1008d01160168013008a08e40268045002600b47d88c6d1f620dca026c04d008a004c0168fb1016e1ecc2bf832a809b004c0168fb1008a011e002879e808b00b40008223008a01840094045802601b4016c001044600b400288a3000a01143a78046808b00143a7879f06fa03cc397804501c21a443a7801d12160edc24d8416808b0004002874f0f3e01140dc81e4808b00143a7813b003900b60008223000a00b43cf8013041a0014072402d800a00b40b18013000a49ac2a9818a80831d3404f402d8002004c01680051d724e8400283010af62b547e2821303720692016c68906020104050802c80830c041c9837b24d6154c320868906fa04f40fa809b056200cc8e28050802700041118045000a1e6c000801300820114324800506fa0dec079890b13aa265c1bc80dd0a6e012694984ad13f901060008223008a00143cd80130c9200140208047a61e0072020c01300020de467f81c70c7e01141be80050c922ca45fb868d008e14ac94993150081011e0e383050b1e06e40248bda808b000411180450026192400080050f3e0c1432480050d5205aa022c04504460002022c0130c9203da020c0051d724a3c1be8eba805b27e401940238af626ea009c0010446004c00280230f3e4acc080802d0afa0292016c00500461e7c320872500021a248f992390285008e0098001000a0c043548a99000a0004009837d00460c0435486890c9601bc137813d119a11542af87d102d9008e18086a9000a4acc32086ed0d9a02e458240138002088c009401d99420d5475c4013800a007412e879f06fa03cc00983e502c5004e002801d00021e7c180856100263f14101835f052d00760008005003a008c02685790149008e002837d0c821bb40168dc31d6e3aec0118eb4805b00b42bc8e131b2a383c17a8e10805b39e473b8daf1cea008e0318146803b0004009809301421a241808bdb0f31004e00082230026001402040138002088c009800525d1004e009800106020a641118d3d0a5604f42ae838b04aa0014466864b21c2182c12690db06f60af412289e50fca0bac84a80df225d004e00e80d50c8e1582000c00100461d3c0098c6d0ae604c2009c001004600143cd8bd10025008e1be801380021d3c00280230f3600b407a8001004622e401180010e9e0f1c002879b008a18ec94c804718da201434a872f0026515c24b80c324a2150c2c2812f16f1011e0008023002600143cd8045016e063a022c02d0002008c3a780050f3603d400080230e9e0114636880503b63c84452861711724884002879b0e9e0f1c15f863b253101160168001000a008c3cd874f01ea))) (q (ReplayFast.packedGroup 6 0x2c007c1e701e1002e0058713001b000c39384ed0c121d82005c4210001001e00b80c12422033406780cb21221584006400380020014003897d0006002c00d894680170d541a88a0f0c8223f2003c34d06ae251c00888fc8007006c0028001019e030404580850052009400b894706aa0d4450788fd0c92000c7d8820d097a26f409f83d708b604a407389b080070004060800506aa283c1a888fd133e19245068a09019e033406589cd21221ce413284f506fa3eac5088a0b0246457a000c007001618dc0008003002a1c643a683250e2e0cf4003875b0eae002c10e800f0026006c008811506960fb422284d9000200441928003002a1c6419e80070eb61d5c005821d001e004c00d811506960fb422282510711004e06b855106d9003e0008007002a0c9419e804b001618e4008801f001e2e8c953400f8002001c00a8325067a012c005801b0c7208b4008801f0fb618dc18b87b5012203b2005c003000a0004008800b002608340074015800e000c00080150bba082200ac00500020044005800700060c9401180370026003e7d88180800f001c0008011045a000c936800f064a1d343ad8759046a006c025801f002a190c10e8757003231a487f80d706da15440fb87a903ba1e1c1a487ad029a0d8c12b87b4802b0c5c00a401f92363f6200ac7590eae1b343d887b50fba00541c687a914621bf200ac7570eb21d6c5e58bc70d2a2dc2007c001000e000c0088bdf043a0164104400780061d34000832500220014003875b0eae0cf400580131f624994773878706921eb40a68c130a1a144493d8f7706c63c143d087d50f861f740fc87b50f6222b40df861304ae183c0744007800e000c3a6800100220014011801b0026499400788f100061d3400083250692141c02080110e5600bc203400f8002001c01188f103fa0002003c0010022193a001c00f000618dc001800f00020014008800b0c7a004a001c00f0002000c00386390075001e000800f00060c9401181350022002c11683170c4a001c0008325001e008c09a8625002a000c12780111dce0944116800b28be335c00f834b0c0a0eac0c9802127fe1a8c86780ba8043004477381d110e602ea00fc011022900560058001001e000c1928023026a093c31c8011045a0c5c395855f0fb627d43568625000d000e005800f0e9600041928011000a004c00f87db24da01e409a8251000604940c64003801e0004192801f24da04d4128874b002201e410c804b000a002c00980030dda00543ad802103f600440dd8eed1f890056007874b000a0004008800b003e01e493687db2936028c98440038002007c192800f24da04d4131812b0e96004403c87db000a002c39580150946156c3e8862b0006028c2ad84b7022e0d5c690401f8002003c3a583250e5600ac3ab8023026a007c356861f25b100ae00080110016003c0118115003f003c0008325026a093c00280110016004c39589f525661ab449a81f705ce1ea2007c0010022007c192926d025603443a087470016003c07a80010022007c192926d025603443a08652803f000401680110036007c1ac801f005a00ac43e401f8002007c011802b0022087419280ab0e1e2ce4329402d8002007c011821d0d0a0c9400880b1015500ae00f80010e820c94008926d043a02aa011d26d0001007e000800b001f0044002800f00271b245c783571aed003e008874101d5002e00d800080131c4413040018002003c00980091f620f1c002802d0e4e1a1c1be800b0c6e007c35481870ec20dec80b82f7048e044438c80650c560d0c791401f801600140098009001e3ec40168637078e00041be87270d0e17743a5801f027a008c303821b045e222c03184d107da2c0c222802b1f9a167ca42892700921d64030402b827a3ec4002802d0d0e1c9c29487610eb21e940bf81270236204a011c13d0d0e1c9c117820f0ec201d43d2817f024e204c0909322803f181c4c5400f801600240098001001e0f1c1b8810d0026002c00783c700020df4002802d0d0e007c22a855f000a00b44458b34803f0f1c002802d0e4e1a1c1b8874b0c160b2c3b0822f0e321c6c94180750f42007c01087b10c0e139c2768529030604e409a84350212043c31586250f8e1e9c3e18039000e01342b386591d1e1ea41058ae103321e8a010c71b11d6202401584da803f1c6c34383cb01f6150409a93310c4a0abc003400f8012004c31c8005256601142b880a68017000400786870012004c00f83c70ca60df407a8cff061207c40f48abb095a4abc00580330c0e1bbc9b1401f8002003c34387270012004c321801f0dda101491c86cd0042013c3db8afb02e500863938687202e043200fc0092566004c00f806b0159007e00492b3001e190c00086870e4e004c1be888b0069003e0048013000200143d5802d06fa49ac3928fb1008e193c011868319fe171407e87610cd20112004c001002600f41e3837d0042003c3438727001203d432985dd00a608bc4458051096e007c01887cf0ac62e8c5a5906d027e05a487840318002002400786870042004c01e83c706fa03d4029822f00a2222c10d86530bba1c9c1bb8b21025a00c41f68b0300aa055c3a6833f06f618d49428485012e25fc13e401f8086016c00f810280ab12dc3e78d0b0206016a028c0a1225242840468479018e) (q (ReplayFast.packedGroup 4 0x9400184db000e003400786450285001e00080cd004e191c31c8252800b00040038005001200ec2df4009801218e40014009864a00440008003007e033c06680cb0182009483585bf00761d1c90d850f0c860d24286801c800b001c00080030cd618e400380010cd6019c001803f019e033406580c1010a01ec0148025002e02240138087000a1b3c009906b1fb2013c18e87b700123ec406d81f9097a25ec856849b002a1a3c039835113b500568eb9195236641c48a691c72186459402b83dd0582096c0db829b16e5002600380010cd6019c00980c1002e3f6406780cb019a41ac001803f0d9e1c9c012909101660024526838924364dcc801813f013a17140b340138002000c323866a800f000400180070c72003c00d800c801f18ec00140078036001a006c00d06ba02f2003c001002e001c001802702b208ca006c8ef06aa2442003c0010006191c1be8007001602bc7cb843b0591002e0008003004a005c006800b027d00361be80030c8e0004322803f019e033436a800b1746158ca1380cb0182021404381f5119e065c46d90f2801726bc4d640078002000c012801700260004001803f0c8a191c0038f97001e002c390800c801700040018025002e0df40058013827e04e44d78f971359002e0008003007e191432380071f2e) (ReplayFast.packedGroup 2 0x2032c06680050eb61d5c1c4801b0002000c00480070019002600180090002032c06680050eae1d6c1c48759019e02140128017010e003c00586d5015e3e5c3228071007204fc48c8ed911b5001e0008005011603040428017000e3f645424009800200143ab871b0e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39959 : (runProg 6 (evenMask 217) (s39959,get4 s39959 0) p39959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h95 h100 h109 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39959 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z6749,(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4666,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1823,(R Z5289 u109 109),Z1823,Z1823⟩,⟨(R u82 Z2596 82),(R Z5731 u109 109),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z6890,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z4989,Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z5381,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2812 126),Z5811,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4171,Z7219,(R u71 Z367 71)⟩,⟨Z1219,Z5072,Z1219,Z1219⟩,⟨Z2214,Z5570,Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z6004,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,Z4454,Z7609,Z620⟩,⟨(R u95 (R u91 Z1591 91) 95),(R Z5171 u109 109),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5647,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3326,Z6340,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,Z6786,(R u65 Z26 65)⟩,⟨(R u82 Z902 82),Z4709,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1894,Z5311,Z1894,Z1894⟩,⟨(R u116 Z2644 116),Z5755,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z293,Z3860,Z6940,Z293⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5010,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2052,Z5397,Z2052,Z2052⟩,⟨Z2839,(R Z5828 u109 109),Z2839,Z2839⟩⟩,⟨⟨Z436,Z4236,Z7273,Z436⟩,⟨Z1235,Z5110,Z1235,Z1235⟩,⟨Z2236,(R Z5592 u100 100),Z2236,Z2236⟩,⟨(R u121 Z2963 121),Z6080,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4495 u100 100),Z7660,(R u46 Z667 46)⟩,⟨(R u65 Z1694 65),Z5191,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,(R Z5665 u100 100),Z2433,Z2433⟩,⟨Z3382,Z6472,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3716,Z6825,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z938 u27 27),Z4919,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u46 Z1929 46),Z5348,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 Z2701 116),Z5771,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4060,Z7024,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5032 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5414,Z2083,Z2083⟩,⟨Z2864,Z5845,Z2864,Z2864⟩⟩,⟨⟨(R Z492 u76 76),Z4287,Z7326,(R Z492 u76 76)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5127 u100 100),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u12 Z2255 12),Z5611,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6154,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4578,Z7718,(R u7 Z723 7)⟩,⟨Z1729,Z5238,Z1729,Z1729⟩,⟨(R Z2479 u64 64),(R (R Z5686 u100 100) u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z6865,Z141⟩,⟨(R u82 Z997 82),Z4948,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1976 u110 110),Z5364,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5789 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,Z7124,(R u7 Z335 7)⟩,⟨Z1195,Z5052,Z1195,Z1195⟩,⟨Z2166,(R Z5531 u100 100),Z2166,Z2166⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5867,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4403,Z7476,(R u12 Z555 12)⟩,⟨Z1447,Z5153,Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5628 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6252,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4631 u109 109),Z7843,(R u12 Z777 12)⟩,⟨Z1787,(R Z5269 u109 109),Z1787,Z1787⟩,⟨(R u121 Z2541 121),(R Z5709 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6716,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,Z6758,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5293,Z1831,Z1831⟩,⟨(R u82 Z2605 82),Z5735,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,Z6896,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R (R Z4994 u100 100) u109 109),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z5385,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),Z5816,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4175,Z7227,Z387⟩,⟨Z1223,Z5078,Z1223,Z1223⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨(R u121 Z2951 121),Z6016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,Z4464,Z7615,Z631⟩,⟨(R u95 Z1603 95),Z5175,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2404,Z5651,Z2404,Z2404⟩,⟨Z3335,Z6420,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z6806,(R u65 Z30 65)⟩,⟨(R u82 Z906 82),Z4722,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1900,Z5333,Z1900,Z1900⟩,⟨(R u116 Z2648 116),Z5759,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z297,Z3868,Z6974,Z297⟩,⟨Z1106,Z5015,Z1106,Z1106⟩,⟨Z2058,Z5401,Z2058,Z2058⟩,⟨Z2851,(R Z5832 u109 109),Z2851,Z2851⟩⟩,⟨⟨(R u12 Z456 12),Z4248,Z7279,(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R Z5115 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z5596 u100 100),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6104,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z689,(R Z4512 u100 100),Z7668,Z689⟩,⟨(R u65 Z1701 65),Z5198,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2444,(R Z5670 u100 100),Z2444,Z2444⟩,⟨Z3388,Z6492,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z6833,(R u65 Z68 65)⟩,⟨(R u91 Z945 91),(R Z4929 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1947 u54 54),(R Z5352 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u116 Z2710 116),Z5777,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4076 u100 100),Z7046,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5509 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2869,Z5849,Z2869,Z2869⟩⟩,⟨⟨(R Z519 u27 27),Z4294,Z7347,(R Z519 u27 27)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5132 u100 100),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2259,Z5615,Z2259,Z2259⟩,⟨(R u121 Z3058 121),Z6176,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u109 109),Z7727,(R u71 Z740 71)⟩,⟨Z1746,Z5245,Z1746,Z1746⟩,⟨Z2498,(R Z5692 u100 100),Z2498,Z2498⟩,⟨Z3506,Z6652,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3786,Z6871,Z160⟩,⟨(R u116 Z1006 116),Z4969,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1986 7),Z5369,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R Z5793 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),Z4123,Z7153,(R u7 Z339 7)⟩,⟨Z1202,Z5057,Z1202,Z1202⟩,⟨(R Z2185 u110 110),Z5538,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u116 Z2910 116),Z5871,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4414,Z7567,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u95 Z1484 95),(R Z5157 u109 109),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u46 Z2304 46),Z5632,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6272,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z794,(R Z4638 u109 109),Z794,Z794⟩,⟨Z1791,Z5273,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z5714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6726,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z6763,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4692,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1841 u52 52),Z5303,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2631,Z5739,Z2631,Z2631⟩⟩,⟨⟨Z268,Z3832,Z6909,Z268⟩,⟨Z1072,Z5002,Z1072,Z1072⟩,⟨Z2031,Z5389,Z2031,Z2031⟩,⟨Z2827,(R Z5820 u109 109),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),Z4184,Z7234,(R u65 Z418 65)⟩,⟨Z1227,Z5082,Z1227,Z1227⟩,⟨Z2224,Z5584,Z2224,Z2224⟩,⟨(R u121 Z2955 121),Z6032,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4476 u100 100),Z7623,(R Z650 u109 109)⟩,⟨(R u95 Z1640 95),Z5182,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2413,(R (R Z5655 u100 100) u109 109),Z2413,Z2413⟩,⟨Z3353,Z6432,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z6813,(R u65 Z34 65)⟩,⟨(R u82 Z910 82),Z4904,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1920,(R Z5340 u100 100),Z1920,Z1920⟩,⟨Z2656,(R Z5763 u109 109),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z3882,Z6991,(R u7 Z305 7)⟩,⟨(R u82 Z1115 82),Z5020,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2071,Z5406,Z2071,Z2071⟩,⟨Z2855,(R Z5836 u109 109),Z2855,Z2855⟩⟩,⟨⟨Z483,Z4262,Z7286,Z483⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5119 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u12 Z2246 12),(R Z5600 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3020 57),Z6122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4532,Z7675,(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,Z5206,Z1712,Z1712⟩,⟨(R Z2451 u109 109),(R Z5676 u100 100),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3430,Z6516,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,Z6856,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),Z4939,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1962,(R Z5356 u100 100),Z1962,Z1962⟩,⟨(R u116 (R Z2716 u100 100) 116),Z5781,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4096,Z7062,(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5040,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2123 121),Z5514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,Z5855,Z2875,Z2875⟩⟩,⟨⟨(R u12 Z547 12),Z4302,Z7428,(R u12 Z547 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5141,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2269,Z5620,Z2269,Z2269⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6212,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4610,Z7812,(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1759 u100 100),(R Z5252 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2505 u128 128),(R Z5699 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3519,Z6672,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3801,Z6877,(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 Z1015 116),Z4977,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1993 7),Z5373,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2769,Z5799,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z343 7),Z4138,Z7163,(R u7 Z343 7)⟩,⟨Z1206,Z5063,Z1206,Z1206⟩,⟨Z2189,Z5544,Z2189,Z2189⟩,⟨(R u116 Z2917 116),Z5960,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4430,Z7580,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5162,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5636,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u95 Z3257 95),Z6292,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z804,(R Z4644 u109 109),Z804,Z804⟩,⟨(R Z1813 u100 100),Z5278,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2560,Z5722,Z2560,Z2560⟩,⟨Z3568,Z6737,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z6775,(R u65 Z21 65)⟩,⟨(R u82 Z895 82),Z4699,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1871,Z5307,Z1871,Z1871⟩,⟨(R Z2637 u52 52),Z5750,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z288,Z3840,Z6920,Z288⟩,⟨Z1076,Z5006,Z1076,Z1076⟩,⟨Z2044,(R Z5393 u109 109),Z2044,Z2044⟩,⟨Z2833,(R Z5824 u109 109),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z427 65),(R Z4221 u109 109),Z7265,(R u65 Z427 65)⟩,⟨Z1231,Z5086,Z1231,Z1231⟩,⟨Z2230,(R Z5588 u100 100),Z2230,Z2230⟩,⟨(R u121 Z2959 121),Z6052,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z654,(R (R Z4484 u100 100) u109 109),Z7631,Z654⟩,⟨(R u1 Z1666 1),Z5187,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R Z5661 u100 100),Z2423,Z2423⟩,⟨Z3372,Z6452,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z6821,(R u1 Z40 1)⟩,⟨(R u82 Z914 82),Z4911,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1924,(R Z5344 u109 109),Z1924,Z1924⟩,⟨(R u116 Z2694 116),(R Z5767 u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,Z7019,(R u7 Z314 7)⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z5410,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2859,Z5841,Z2859,Z2859⟩⟩,⟨⟨(R Z487 u76 76),Z4276,Z7301,(R Z487 u76 76)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5123,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z5606,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u57 Z3032 57),Z6142,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,Z7707,(R u7 Z710 7)⟩,⟨Z1724,Z5233,Z1724,Z1724⟩,⟨(R u46 Z2456 46),(R (R Z5681 u100 100) u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3449,Z6608,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z6860,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z4944 u109 109),Z976,Z976⟩,⟨(R Z1971 u110 110),(R Z5360 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2735,Z5785,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4104,Z7101,(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5047,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u46 Z2137 46),(R Z5522 u100 100),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2888,Z5863,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z551 12),Z4312,Z7468,(R u12 Z551 12)⟩,⟨(R u28 Z1412 28),Z5148,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2289 u100 100),Z5624,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6232,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z762,(R Z4622 u109 109),Z7827,Z762⟩,⟨(R Z1764 u100 100),(R Z5260 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2512 57),(R Z5704 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z6700,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3809,Z6885,(R (R Z193 u76 76) u100 100)⟩,⟨Z1038,Z4982,Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5377,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2803 126),Z5806,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4160 u109 109),Z7195,(R u71 Z363 71)⟩,⟨Z1212,Z5068,Z1212,Z1212⟩,⟨Z2207,(R Z5561 u109 109),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z5980,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,Z4442,Z7605,Z602⟩,⟨(R u95 (R u91 Z1584 91) 95),(R Z5167 u109 109),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5643,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3320,Z6324,Z3320,Z3320⟩⟩,⟨⟨(R Z809 u76 76),Z4654,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1817,(R Z5285 u109 109),Z1817,Z1817⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z5727 u109 109),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3583,Z6743,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z6752,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4668,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1825,(R Z5290 u109 109),Z1825,Z1825⟩,⟨(R u116 Z2598 116),Z5732,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z6893,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z4990,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5382 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),Z5812,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4172,Z7221,(R u71 Z368 71)⟩,⟨Z1220,Z5075,Z1220,Z1220⟩,⟨Z2216,Z5575,Z2216,Z2216⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6006,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,Z4458,Z7612,Z621⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5172,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u46 Z2370 46),Z5648,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3328,Z6348,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3658,Z6787,(R u65 Z27 65)⟩,⟨(R u82 Z903 82),Z4714,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1895,Z5312,Z1895,Z1895⟩,⟨(R u116 Z2645 116),Z5756,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z294,Z3861,Z6942,Z294⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5011,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2053,Z5398,Z2053,Z2053⟩,⟨Z2848,(R Z5829 u109 109),Z2848,Z2848⟩⟩,⟨⟨Z440,Z4240,Z7274,Z440⟩,⟨(R u57 Z1242 57),Z5111,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R Z5593 u100 100),Z2238,Z2238⟩,⟨(R u121 Z2964 121),Z6084,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z679,(R Z4500 u100 100),Z7661,Z679⟩,⟨(R u65 Z1695 65),Z5192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,(R Z5666 u100 100),Z2434,Z2434⟩,⟨Z3384,Z6476,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,Z6828,(R u65 Z65 65)⟩,⟨Z940,Z4924,Z940,Z940⟩,⟨Z1931,Z5349,Z1931,Z1931⟩,⟨(R u116 Z2703 116),Z5772,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4068,Z7030,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5033 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5415,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,Z5846,Z2865,Z2865⟩⟩,⟨⟨Z493,Z4288,Z7327,Z493⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5128 u100 100),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2256,Z5612,Z2256,Z2256⟩,⟨(R u121 Z3055 121),Z6156,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4580,Z7719,(R u71 Z733 71)⟩,⟨Z1735,(R Z5239 u109 109),Z1735,Z1735⟩,⟨Z2485,(R Z5687 u100 100),Z2485,Z2485⟩,⟨Z3501,Z6636,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3782,Z6866,(R u12 Z156 12)⟩,⟨(R u82 Z999 82),Z4949,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1977,(R Z5365 u109 109),Z1977,Z1977⟩,⟨Z2746,(R Z5790 u109 109),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),Z4120,Z7145,(R u7 Z336 7)⟩,⟨Z1197,Z5053,Z1197,Z1197⟩,⟨Z2171,(R Z5534 u109 109),Z2171,Z2171⟩,⟨(R u116 Z2905 116),Z5868,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4405,Z7478,(R u28 (R u12 Z556 12) 28)⟩,⟨Z1464,Z5154,Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5629 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3211,Z6264,Z3211,Z3211⟩⟩,⟨⟨Z782,(R Z4632 u109 109),Z7850,Z782⟩,⟨Z1788,Z5270,Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z5710,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6723,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z6759,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4680,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5296,Z1833,Z1833⟩,⟨Z2613,Z5736,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z6897,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z4995 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z5386,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2821,(R Z5817 u109 109),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z392 1),Z4176,Z7230,(R u1 Z392 1)⟩,⟨Z1224,Z5079,Z1224,Z1224⟩,⟨Z2221,Z5580,Z2221,Z2221⟩,⟨(R u121 Z2952 121),Z6020,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z646,Z4466,Z7618,Z646⟩,⟨Z1606,Z5176,Z1606,Z1606⟩,⟨Z2407,Z5652,Z2407,Z2407⟩,⟨Z3337,Z6424,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z6810,(R u65 Z31 65)⟩,⟨(R u82 Z907 82),Z4724,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1903,Z5336,Z1903,Z1903⟩,⟨(R u116 Z2649 116),Z5760,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z298,Z3875,Z6976,Z298⟩,⟨(R u82 Z1108 82),Z5016,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2059,Z5402,Z2059,Z2059⟩,⟨Z2852,(R Z5833 u109 109),Z2852,Z2852⟩⟩,⟨⟨Z472,Z4249,Z7280,Z472⟩,⟨(R u121 Z1271 121),Z5116,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R Z5597 u100 100),Z2243,Z2243⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6108,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4516,Z7672,(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),Z5199,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u109 109),(R (R Z5672 u100 100) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3390,Z6508,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3738,Z6834,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z948 91),Z4930,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1951,(R Z5353 u100 100),Z1951,Z1951⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5778,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4077,Z7047,(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5037,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2112 121),Z5511,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2872,Z5850,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z535 91),Z4295,Z7384,(R u91 Z535 91)⟩,⟨(R u28 Z1405 28),(R Z5136 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2260 12),Z5616,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6188,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4594,Z7798,(R u71 Z742 71)⟩,⟨Z1755,Z5246,Z1755,Z1755⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5694 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3510,Z6656,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3787,Z6873,(R u12 Z161 12)⟩,⟨(R u82 Z1008 82),(R Z4971 u109 109),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u7 Z1987 7),Z5370,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,(R Z5794 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4124,Z7158,(R u7 Z340 7)⟩,⟨Z1203,Z5059,Z1203,Z1203⟩,⟨Z2186,Z5541,Z2186,Z2186⟩,⟨(R u116 Z2911 116),Z5872,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4416,Z7572,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u95 Z1485 95),Z5158,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2310,Z5633,Z2310,Z2310⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6276,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z798,(R Z4640 u109 109),Z798,Z798⟩,⟨Z1802,Z5275,Z1802,Z1802⟩,⟨(R u121 Z2550 121),Z5715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3551,Z6727,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z6767,(R u1 Z18 1)⟩,⟨(R u82 Z891 82),Z4693,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1842 u52 52),Z5304,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2632,Z5740,Z2632,Z2632⟩⟩,⟨⟨Z269,Z3833,Z6911,Z269⟩,⟨Z1073,Z5003,Z1073,Z1073⟩,⟨Z2036,(R Z5390 u109 109),Z2036,Z2036⟩,⟨Z2828,(R Z5821 u109 109),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z421 65),Z4186,Z7242,(R u65 Z421 65)⟩,⟨Z1228,Z5083,Z1228,Z1228⟩,⟨Z2225,Z5585,Z2225,Z2225⟩,⟨(R u121 Z2956 121),Z6036,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4478 u100 100),Z7624,(R Z651 u109 109)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5183,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2415,(R Z5656 u100 100),Z2415,Z2415⟩,⟨Z3355,Z6436,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z6814,Z35⟩,⟨(R u82 Z911 82),Z4905,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1921 u109 109),Z5341,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2658,(R Z5764 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7010,(R u7 Z306 7)⟩,⟨Z1118,(R Z5021 u109 109),Z1118,Z1118⟩,⟨Z2072,Z5407,Z2072,Z2072⟩,⟨Z2856,(R Z5837 u109 109),Z2856,Z2856⟩⟩,⟨⟨Z484,Z4264,Z7287,Z484⟩,⟨(R u121 Z1279 121),Z5120,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z5601,Z2248,Z2248⟩,⟨(R u57 Z3021 57),Z6124,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4535,Z7681,(R (R Z704 u94 94) u110 110)⟩,⟨Z1714,Z5207,Z1714,Z1714⟩,⟨Z2452,(R Z5678 u100 100),Z2452,Z2452⟩,⟨Z3437,Z6520,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z6857,(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4941,Z966,Z966⟩,⟨Z1963,(R Z5357 u100 100),Z1963,Z1963⟩,⟨(R u116 (R Z2717 u100 100) 116),Z5782,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4098,Z7064,(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5041,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5516,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2876,Z5858,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z548 12),Z4306,Z7438,(R u12 Z548 12)⟩,⟨(R u28 Z1409 28),Z5142,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z5621,Z2271,Z2271⟩,⟨(R u116 Z3105 116),Z6216,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z749 71),Z4612,Z7822,(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R Z5253 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5701 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3521,Z6680,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3803,Z6878,(R Z190 u100 100)⟩,⟨Z1023,(R Z4979 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5374 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2770,Z5800,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z344 7),Z4140,Z7169,(R u7 Z344 7)⟩,⟨Z1207,Z5064,Z1207,Z1207⟩,⟨Z2196,Z5549,Z2196,Z2196⟩,⟨Z2920,Z5964,Z2920,Z2920⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4434,Z7582,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u95 Z1581 95),Z5164,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5637,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z3258 u128 128),Z6300,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4646 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1814 u100 100),Z5280,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5723,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z6740,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z6781,(R u65 Z22 65)⟩,⟨(R u82 Z897 82),Z4702,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1879,Z5308,Z1879,Z1879⟩,⟨(R u116 Z2640 116),Z5752,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z289,Z3854,Z6925,Z289⟩,⟨Z1079,Z5007,Z1079,Z1079⟩,⟨Z2047,(R Z5394 u109 109),Z2047,Z2047⟩,⟨Z2834,(R Z5825 u109 109),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z428 65),(R Z4222 u109 109),Z7266,(R u65 Z428 65)⟩,⟨Z1232,Z5087,Z1232,Z1232⟩,⟨Z2233,(R Z5589 u100 100),Z2233,Z2233⟩,⟨(R u121 Z2960 121),Z6056,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4486 u100 100),Z7636,(R u46 Z656 46)⟩,⟨(R u1 Z1672 1),Z5188,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,(R Z5662 u100 100),Z2426,Z2426⟩,⟨Z3373,Z6464,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z6822,(R u1 Z42 1)⟩,⟨(R u82 Z915 82),(R Z4913 u109 109),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1925,Z5345,Z1925,Z1925⟩,⟨(R u116 Z2696 116),Z5768,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3927 u100 100),Z7021,(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5029 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z5411,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2860,Z5842,Z2860,Z2860⟩⟩,⟨⟨(R Z488 u76 76),Z4278,Z7303,(R Z488 u76 76)⟩,⟨(R u82 Z1322 82),Z5124,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u12 Z2252 12),Z5608,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3045 121),Z6146,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4562,Z7712,(R u7 Z714 7)⟩,⟨Z1726,Z5234,Z1726,Z1726⟩,⟨Z2459,(R (R Z5683 u100 100) u109 109),Z2459,Z2459⟩,⟨Z3469,Z6612,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z6862,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),Z4945,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1972 u110 110),(R Z5361 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5786,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4108,Z7103,(R u71 Z332 71)⟩,⟨Z1182,Z5048,Z1182,Z1182⟩,⟨Z2151,(R (R Z5524 u100 100) u109 109),Z2151,Z2151⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5864,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4370,Z7469,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5149 u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5625 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6236,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4624 u109 109),Z7831,(R u12 Z770 12)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z5705 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z6708,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z194,Z3818,Z6886,Z194⟩,⟨Z1041,(R Z4983 u109 109),Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z5378,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2806 126),Z5808,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4162,Z7196,(R u71 Z364 71)⟩,⟨Z1213,Z5069,Z1213,Z1213⟩,⟨Z2210,(R Z5562 u109 109),Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z5984,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z603,Z4446,Z7606,Z603⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5168 u109 109),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5644,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3322,Z6328,Z3322,Z3322⟩⟩,⟨⟨(R Z810 u76 76),Z4655,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1819,(R Z5286 u109 109),Z1819,Z1819⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z5728 u109 109),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3585,Z6744,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z6756,(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4670,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1827,(R Z5291 u109 109),Z1827,Z1827⟩,⟨(R u116 (R u82 Z2599 82) 116),Z5733,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,Z6894,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4991 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z5383,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),Z5814,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4173,Z7222,(R u71 Z369 71)⟩,⟨Z1221,(R Z5076 u100 100),Z1221,Z1221⟩,⟨Z2217,Z5577,Z2217,Z2217⟩,⟨(R u121 Z2949 121),Z6008,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,Z4460,Z7613,Z625⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5173,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2401,Z5649,Z2401,Z2401⟩,⟨Z3331,Z6404,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z6788,(R u65 Z28 65)⟩,⟨(R u82 Z904 82),Z4716,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1897,Z5327,Z1897,Z1897⟩,⟨(R u116 Z2646 116),Z5757,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z295,Z3862,Z6965,Z295⟩,⟨(R u82 Z1103 82),(R Z5013 u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2054,Z5399,Z2054,Z2054⟩,⟨Z2849,(R Z5830 u109 109),Z2849,Z2849⟩⟩,⟨⟨(R u12 Z452 12),Z4244,Z7275,(R u12 Z452 12)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5112,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2239,(R Z5594 u100 100),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6092,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,(R Z4506 u100 100),Z7662,Z680⟩,⟨(R u65 Z1698 65),Z5195,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,(R Z5668 u100 100),Z2435,Z2435⟩,⟨Z3385,Z6480,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z6831,(R u65 Z66 65)⟩,⟨(R Z942 u27 27),Z4926,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u46 Z1933 46),Z5350,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 Z2705 116),Z5773,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4070,Z7031,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5034 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5416,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2866,Z5847,Z2866,Z2866⟩⟩,⟨⟨(R u12 Z497 12),Z4290,Z7331,(R u12 Z497 12)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5130 u100 100) u109 109),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R u12 Z2257 12),Z5613,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 Z3056 121),Z6168,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4584,Z7720,(R u71 Z736 71)⟩,⟨Z1743,Z5240,Z1743,Z1743⟩,⟨Z2487,(R Z5689 u100 100),Z2487,Z2487⟩,⟨Z3503,Z6640,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3783,Z6869,(R u12 Z158 12)⟩,⟨(R u116 (R u82 Z1000 82) 116),Z4950,(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨(R u7 Z1981 7),Z5366,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,(R Z5791 u109 109),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4121,Z7146,(R u7 Z337 7)⟩,⟨Z1198,Z5054,Z1198,Z1198⟩,⟨Z2177,Z5535,Z2177,Z2177⟩,⟨Z2907,Z5869,Z2907,Z2907⟩⟩,⟨⟨(R u12 Z557 12),Z4407,Z7482,(R u12 Z557 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5155,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2297 46),(R Z5630 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6268,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z787,(R Z4633 u109 109),Z787,Z787⟩,⟨Z1789,Z5271,Z1789,Z1789⟩,⟨(R u121 Z2544 121),Z5711,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z6724,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z6760,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4684,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z5301,Z1836,Z1836⟩,⟨Z2625,Z5737,Z2625,Z2625⟩⟩,⟨⟨Z247,Z3830,Z6898,Z247⟩,⟨Z1062,(R Z4998 u100 100),Z1062,Z1062⟩,⟨Z2024,Z5387,Z2024,Z2024⟩,⟨Z2825,(R Z5818 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4178,Z7232,(R u1 Z398 1)⟩,⟨Z1225,(R Z5080 u109 109),Z1225,Z1225⟩,⟨Z2222,Z5581,Z2222,Z2222⟩,⟨(R u121 Z2953 121),Z6028,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4472 u100 100),Z7619,(R Z647 u109 109)⟩,⟨(R u28 Z1623 28),Z5177,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2408,(R Z5653 u100 100),Z2408,Z2408⟩,⟨Z3341,Z6426,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z6811,(R u65 Z32 65)⟩,⟨(R u82 Z908 82),Z4730,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1918 u109 109),Z5338,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2651,(R Z5761 u109 109),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),Z3880,Z6986,(R u7 Z302 7)⟩,⟨(R u82 Z1109 82),Z5018,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2064,Z5404,Z2064,Z2064⟩,⟨Z2853,(R Z5834 u109 109),Z2853,Z2853⟩⟩,⟨⟨Z473,Z4250,Z7283,Z473⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5117,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2244,Z5598,Z2244,Z2244⟩,⟨Z3018,Z6112,Z3018,Z3018⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4524 u109 109),Z7673,(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5200 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u109 109),(R Z5673 u100 100),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3425,Z6510,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,Z6835,(R u65 Z70 65)⟩,⟨(R u91 Z952 91),Z4932,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1954,(R Z5354 u100 100),Z1954,Z1954⟩,⟨(R u116 Z2714 116),Z5779,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4082,Z7048,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z5038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5512,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2873,Z5851,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z538 91),Z4298,Z7391,(R u91 Z538 91)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5138,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2261 12),(R Z5617 u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6192,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4600,Z7799,(R u95 (R u71 Z745 71) 95)⟩,⟨Z1756,(R Z5248 u100 100),Z1756,Z1756⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5696 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3515,Z6660,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z164,Z3789,Z6874,Z164⟩,⟨(R u116 (R u82 Z1009 82) 116),Z4972,(R u116 (R u82 Z1009 82) 116),(R u116 (R u82 Z1009 82) 116)⟩,⟨(R u7 Z1990 7),Z5371,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2766,(R Z5795 u109 109),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z341 7),Z4126,Z7159,(R u7 Z341 7)⟩,⟨Z1204,Z5060,Z1204,Z1204⟩,⟨(R Z2187 u110 110),Z5542,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2914,Z5956,Z2914,Z2914⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4422 u100 100),Z7575,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u95 Z1487 95),Z5159,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2321 u61 61),Z5634,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3254,Z6280,Z3254,Z3254⟩⟩,⟨⟨Z799,(R Z4641 u109 109),Z799,Z799⟩,⟨Z1805,Z5276,Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z5716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z6731,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z6772,(R u65 Z19 65)⟩,⟨(R u82 Z892 82),Z4694,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R Z1843 u52 52),Z5305,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2634 u52 52),Z5741,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z3835,Z6912,Z270⟩,⟨Z1074,(R Z5004 u109 109),Z1074,Z1074⟩,⟨Z2041,(R Z5391 u109 109),Z2041,Z2041⟩,⟨Z2830,(R Z5822 u109 109),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),Z4202,Z7244,(R u65 Z422 65)⟩,⟨Z1229,Z5084,Z1229,Z1229⟩,⟨Z2226,Z5586,Z2226,Z2226⟩,⟨(R u121 Z2957 121),Z6040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R Z4480 u100 100),Z7626,Z652⟩,⟨Z1659,Z5184,Z1659,Z1659⟩,⟨Z2417,(R Z5657 u100 100),Z2417,Z2417⟩,⟨Z3357,Z6440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z6817,(R u1 Z36 1)⟩,⟨(R u82 Z912 82),Z4908,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1922 u109 109),Z5342,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2665,(R Z5765 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),Z3884,Z7015,(R u7 Z308 7)⟩,⟨(R u82 Z1121 82),Z5022,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2076,Z5408,Z2076,Z2076⟩,⟨Z2857,Z5838,Z2857,Z2857⟩⟩,⟨⟨Z485,(R Z4266 u100 100),Z7289,Z485⟩,⟨(R u121 Z1280 121),Z5121,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z5602,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u57 Z3029 57),Z6126,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z705,Z4540,Z7682,Z705⟩,⟨Z1715,(R Z5227 u109 109),Z1715,Z1715⟩,⟨(R Z2453 u109 109),(R Z5679 u100 100),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3443,Z6524,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,Z6858,(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4942,Z970,Z970⟩,⟨Z1966,(R Z5358 u100 100),Z1966,Z1966⟩,⟨(R u116 (R Z2718 u100 100) 116),Z5783,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,Z7076,(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5045,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2131 u109 109),Z5519,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2877,Z5860,Z2877,Z2877⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4308,Z7461,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5145,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2274,Z5622,Z2274,Z2274⟩,⟨(R (R Z3120 u92 92) u128 128),Z6220,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4614,Z7823,(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1761 u100 100),(R Z5256 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2507,(R Z5702 u100 100),Z2507,Z2507⟩,⟨Z3524,Z6688,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3805,Z6880,(R (R Z191 u76 76) u100 100)⟩,⟨Z1025,Z4980,Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z5375,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2771,Z5802,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z361 71),(R Z4142 u100 100),Z7182,(R u71 Z361 71)⟩,⟨Z1209,(R Z5065 u109 109),Z1209,Z1209⟩,⟨Z2198,(R Z5551 u109 109),Z2198,Z2198⟩,⟨(R u116 Z2923 116),Z5968,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4438 u109 109),Z7584,(R u12 Z568 12)⟩,⟨(R u95 Z1582 95),(R Z5165 u109 109),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5640,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3318,Z6304,Z3318,Z3318⟩⟩,⟨⟨(R Z806 u76 76),(R Z4648 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1815 u100 100),Z5283,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z5725 u109 109),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3581,Z6741,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,Z6782,(R u65 Z23 65)⟩,⟨(R u82 Z899 82),Z4703,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1885,Z5309,Z1885,Z1885⟩,⟨(R u116 Z2642 116),(R Z5753 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z290,Z3858,Z6926,Z290⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5008,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2049,(R Z5395 u109 109),Z2049,Z2049⟩,⟨Z2836,(R Z5826 u109 109),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R Z4224 u109 109),Z7267,(R u65 Z430 65)⟩,⟨Z1233,(R Z5107 u109 109),Z1233,Z1233⟩,⟨Z2234,(R (R Z5590 u100 100) u109 109),Z2234,Z2234⟩,⟨(R u121 Z2961 121),Z6060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4488 u100 100),Z7637,Z657⟩,⟨(R u65 Z1689 65),Z5189,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,(R Z5663 u100 100),Z2427,Z2427⟩,⟨Z3375,Z6468,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,Z6823,(R u65 Z62 65)⟩,⟨(R u82 Z916 82),Z4914,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u46 Z1926 46),Z5346,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2697 116),Z5769,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,Z7022,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5030 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),Z5412,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2862,Z5843,Z2862,Z2862⟩⟩,⟨⟨(R Z489 u76 76),(R Z4284 u109 109),Z7320,(R Z489 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5125,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2253,(R Z5609 u109 109),Z2253,Z2253⟩,⟨(R u121 Z3046 121),Z6148,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4568,Z7713,(R u7 Z716 7)⟩,⟨Z1727,(R Z5235 u100 100),Z1727,Z1727⟩,⟨Z2463,(R (R Z5684 u100 100) u109 109),Z2463,Z2463⟩,⟨Z3472,Z6620,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z6863,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),Z4946,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1974 u110 110),(R Z5362 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5787,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4112,Z7112,(R u71 Z333 71)⟩,⟨Z1191,Z5049,Z1191,Z1191⟩,⟨(R Z2160 u58 58),(R Z5527 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5865,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4376 u100 100),Z7474,(R u12 Z553 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5150,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2291 u76 76),(R Z5626 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3197 126),Z6244,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4626 u109 109),Z7833,(R u12 Z771 12)⟩,⟨Z1771,Z5267,Z1771,Z1771⟩,⟨(R u121 Z2535 121),(R Z5706 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z6713,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z6888,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4984,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z5379,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2807 126),Z5809,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4168,Z7197,(R u71 Z365 71)⟩,⟨Z1215,Z5070,Z1215,Z1215⟩,⟨Z2212,(R Z5564 u109 109),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z5988,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4448,Z7607,Z609⟩,⟨(R u95 (R u91 Z1586 91) 95),(R Z5169 u109 109),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5645,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3324,Z6332,Z3324,Z3324⟩⟩,⟨⟨Z811,Z4662,Z811,Z811⟩,⟨Z1820,(R Z5287 u109 109),Z1820,Z1820⟩,⟨(R u116 Z2589 116),(R Z5729 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3589,Z6745,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,Z6757,(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4675,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1829,Z5292,Z1829,Z1829⟩,⟨(R u116 (R u82 Z2602 82) 116),Z5734,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z6895,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R Z4992 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z5384,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),Z5815,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4174,Z7223,(R u71 Z370 71)⟩,⟨Z1222,Z5077,Z1222,Z1222⟩,⟨Z2219,Z5578,Z2219,Z2219⟩,⟨(R u121 Z2950 121),Z6012,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z628,Z4462,Z7614,Z628⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5174,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2402,Z5650,Z2402,Z2402⟩,⟨Z3333,Z6408,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z6789,(R u65 Z29 65)⟩,⟨(R u82 Z905 82),Z4720,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1898,(R Z5332 u109 109),Z1898,Z1898⟩,⟨(R u116 Z2647 116),Z5758,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z296,Z3866,Z6970,Z296⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨Z2055,Z5400,Z2055,Z2055⟩,⟨Z2850,(R Z5831 u109 109),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z453 12),Z4246,Z7278,(R u12 Z453 12)⟩,⟨(R u121 Z1268 121),Z5114,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,(R Z5595 u100 100),Z2241,Z2241⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6100,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z683,(R Z4510 u100 100),Z7667,Z683⟩,⟨(R u65 Z1700 65),(R Z5196 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,(R Z5669 u100 100),Z2437,Z2437⟩,⟨Z3386,Z6484,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3722,Z6832,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z943 u27 27),Z4928,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1937,Z5351,Z1937,Z1937⟩,⟨(R u116 Z2707 116),Z5776,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4074 u100 100),Z7038,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5035 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5417,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2868,Z5848,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z500 12),Z4292,Z7337,(R u12 Z500 12)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5131 u100 100),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u12 Z2258 12),Z5614,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6172,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4586,Z7726,(R u95 (R u71 Z739 71) 95)⟩,⟨Z1744,Z5242,Z1744,Z1744⟩,⟨Z2489,(R Z5691 u100 100),Z2489,Z2489⟩,⟨Z3505,Z6644,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3784,Z6870,(R u12 Z159 12)⟩,⟨(R u116 Z1003 116),Z4951,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1984 7),Z5367,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,(R Z5792 u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z4122,Z7147,(R u7 Z338 7)⟩,⟨Z1200,Z5056,Z1200,Z1200⟩,⟨(R Z2183 u110 110),Z5537,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2908,Z5870,Z2908,Z2908⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4408,Z7483,(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5156,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R Z5631 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6270,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z788,(R Z4636 u109 109),Z788,Z788⟩,⟨Z1790,Z5272,Z1790,Z1790⟩,⟨(R u121 Z2547 121),Z5712,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,Z6725,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z6761,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4688,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u52 52),Z5302,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2626,Z5738,Z2626,Z2626⟩⟩,⟨⟨Z267,Z3831,Z6900,Z267⟩,⟨Z1070,(R Z5000 u100 100),Z1070,Z1070⟩,⟨Z2030,Z5388,Z2030,Z2030⟩,⟨Z2826,(R Z5819 u109 109),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),Z4182,Z7233,(R u65 Z415 65)⟩,⟨Z1226,Z5081,Z1226,Z1226⟩,⟨Z2223,Z5583,Z2223,Z2223⟩,⟨(R u121 Z2954 121),Z6030,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4474 u100 100),Z7620,(R Z649 u109 109)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5181,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2411,(R Z5654 u100 100),Z2411,Z2411⟩,⟨Z3351,Z6428,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z6812,(R u65 Z33 65)⟩,⟨(R u82 Z909 82),Z4732,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1919 u109 109),Z5339,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2655,(R Z5762 u109 109),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z6987,(R u7 Z304 7)⟩,⟨(R u82 Z1114 82),Z5019,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2070,Z5405,Z2070,Z2070⟩,⟨Z2854,(R Z5835 u109 109),Z2854,Z2854⟩⟩,⟨⟨Z476,Z4252,Z7284,Z476⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5118,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,Z5599,Z2245,Z2245⟩,⟨(R u57 Z3019 57),Z6118,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4528,Z7674,(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,Z5201,Z1706,Z1706⟩,⟨(R Z2450 u109 109),(R Z5674 u100 100),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3427,Z6512,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3752,Z6838,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z958 91),Z4935,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1956,(R (R Z5355 u100 100) u109 109),Z1956,Z1956⟩,⟨(R u116 (R Z2715 u100 100) 116),Z5780,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4084,Z7049,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5039,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5513 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2874,Z5852,Z2874,Z2874⟩⟩,⟨⟨(R Z541 u76 76),Z4300,Z7417,(R Z541 u76 76)⟩,⟨(R u28 Z1407 28),(R Z5140 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u12 Z2262 12),Z5618,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3071,Z6208,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z746 71),Z4603,Z7808,(R u71 Z746 71)⟩,⟨Z1757,(R (R Z5250 u100 100) u109 109),Z1757,Z1757⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5698 u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3517,Z6664,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3791,Z6875,(R Z188 u76 76)⟩,⟨(R u116 (R u82 Z1012 82) 116),Z4975,(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨(R u7 Z1992 7),Z5372,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2767,Z5797,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z342 7),Z4128,Z7160,(R u7 Z342 7)⟩,⟨Z1205,(R Z5061 u100 100),Z1205,Z1205⟩,⟨(R Z2188 u110 110),(R Z5543 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u116 Z2916 116),Z5958,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u12 Z564 12),Z4426,Z7577,(R u12 Z564 12)⟩,⟨(R Z1498 u94 94),Z5161,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5635,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u95 Z3255 95),Z6284,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z800,(R Z4642 u109 109),Z800,Z800⟩,⟨Z1808,(R Z5277 u109 109),Z1808,Z1808⟩,⟨Z2556,(R Z5717 u109 109),Z2556,Z2556⟩,⟨Z3564,Z6733,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z6773,(R u65 Z20 65)⟩,⟨(R u82 Z894 82),Z4695,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1844 u52 52),Z5306,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2635 u52 52),Z5745,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z287,Z3839,Z6913,Z287⟩,⟨Z1075,Z5005,Z1075,Z1075⟩,⟨Z2042,(R Z5392 u109 109),Z2042,Z2042⟩,⟨Z2832,(R Z5823 u109 109),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),(R Z4208 u100 100),Z7247,(R u65 Z424 65)⟩,⟨Z1230,Z5085,Z1230,Z1230⟩,⟨Z2228,(R Z5587 u100 100),Z2228,Z2228⟩,⟨(R u121 Z2958 121),Z6044,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z653,(R (R Z4482 u100 100) u109 109),Z7627,Z653⟩,⟨(R u1 Z1663 1),Z5186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,(R Z5659 u100 100),Z2418,Z2418⟩,⟨Z3359,Z6448,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z6818,(R u1 Z39 1)⟩,⟨(R u82 Z913 82),Z4910,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1923 u109 109),Z5343,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u116 Z2693 116),(R Z5766 u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3885,Z7016,(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),Z5026,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u100 100),Z5409,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2858,Z5840,Z2858,Z2858⟩⟩,⟨⟨Z486,Z4274,Z7295,Z486⟩,⟨Z1288,Z5122,Z1288,Z1288⟩,⟨Z2250,Z5604,Z2250,Z2250⟩,⟨(R u57 Z3030 57),Z6128,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4546,Z7705,(R u7 Z707 7)⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨Z2454,(R (R Z5680 u100 100) u109 109),Z2454,Z2454⟩,⟨Z3446,Z6532,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z6859,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z4943,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1969,(R Z5359 u100 100),Z1969,Z1969⟩,⟨Z2719,Z5784,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4103,Z7078,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5046,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨Z2878,Z5862,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z550 12),Z4310,Z7463,(R u12 Z550 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5146,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2280,Z5623,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6224,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z758,Z4618,Z7826,Z758⟩,⟨(R Z1762 u100 100),(R Z5257 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2509 57),(R Z5703 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3806,Z6884,(R (R Z192 u76 76) u100 100)⟩,⟨Z1032,Z4981,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5376,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z5804,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4144 u100 100),Z7194,(R u71 Z362 71)⟩,⟨Z1210,Z5066,Z1210,Z1210⟩,⟨Z2202,(R Z5559 u109 109),Z2202,Z2202⟩,⟨(R Z2928 u128 128),Z5972,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z599,(R Z4440 u109 109),Z7587,Z599⟩,⟨(R u95 Z1583 95),(R Z5166 u109 109),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5641,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3319,Z6308,Z3319,Z3319⟩⟩,⟨⟨(R Z807 u76 76),Z4650,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1816 u100 100),Z5284,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z5726 u109 109),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3582,Z6742,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,Z6785,(R u65 Z25 65)⟩,⟨(R u82 Z901 82),Z4707,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1893,Z5310,Z1893,Z1893⟩,⟨(R u116 Z2643 116),Z5754,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,Z3859,Z6928,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z5009,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2051,(R Z5396 u109 109),Z2051,Z2051⟩,⟨Z2837,(R Z5827 u109 109),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4235,Z7268,(R u65 Z431 65)⟩,⟨Z1234,Z5108,Z1234,Z1234⟩,⟨Z2235,(R Z5591 u100 100),Z2235,Z2235⟩,⟨(R u121 Z2962 121),Z6076,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4492 u100 100),Z7639,Z663⟩,⟨(R u65 Z1692 65),Z5190,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R (R Z5664 u100 100) u109 109),Z2432,Z2432⟩,⟨Z3378,Z6470,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z6824,(R u65 Z63 65)⟩,⟨Z917,Z4918,Z917,Z917⟩,⟨Z1928,Z5347,Z1928,Z1928⟩,⟨(R u116 Z2699 116),Z5770,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4058,Z7023,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5031 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),Z5413,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2863,Z5844,Z2863,Z2863⟩⟩,⟨⟨(R Z490 u76 76),Z4286,Z7324,(R Z490 u76 76)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5126,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2254,Z5610,Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z6150,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4571,Z7717,(R u7 Z720 7)⟩,⟨Z1728,Z5237,Z1728,Z1728⟩,⟨(R u46 Z2469 46),(R (R Z5685 u100 100) u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,Z6628,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,Z6864,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z993 u18 18) u52 52),Z4947,(R (R Z993 u18 18) u52 52),(R (R Z993 u18 18) u52 52)⟩,⟨(R Z1975 u110 110),Z5363,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5788,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4114,Z7122,Z334⟩,⟨Z1193,Z5051,Z1193,Z1193⟩,⟨Z2164,(R Z5528 u100 100),Z2164,Z2164⟩,⟨(R (R Z2902 u54 54) u64 64),Z5866,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4394,Z7475,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5151,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5627 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u126 Z3204 126),Z6248,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4628 u109 109),Z7834,(R u12 Z776 12)⟩,⟨Z1773,Z5268,Z1773,Z1773⟩,⟨(R u121 Z2538 121),(R Z5707 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z6714,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,Z6889,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5380,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2809 126),Z5810,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4170,Z7198,(R u71 Z366 71)⟩,⟨Z1217,Z5071,Z1217,Z1217⟩,⟨Z2213,(R Z5565 u109 109),Z2213,Z2213⟩,⟨(R u57 Z2946 57),Z6000,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4450,Z7608,Z615⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5170 u109 109),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5646,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3325,Z6336,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4664,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z5288 u109 109),Z1822,Z1822⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z5730 u109 109),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39959 ok39959)
