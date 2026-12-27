import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26005 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 8855446078252865290324) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079633) (lf 7674728314962298044424) (lf 16175079633) (lf 16175079633)) (lf 2023603)) (node (node (lf 81000833945388945089052676) (lf 1035940071326973976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 137999045009434) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272279) (lf 8191102050933888303130) (lf 15101272279) (lf 15101272279)) (lf 3293443)) (node (node (lf 117110136283269) (lf 10469851164) (lf 117110136283269) (lf 117110136283269)) (node (lf 6644359235) (lf 1130496975293464602) (lf 6644359235) (lf 6644359235)) (lf 57731139018789) (lf 3178833)) (node (node (lf 1564831) (lf 8486421108292781178934) (lf 1564831) (lf 1564831)) (node (lf 1663051) (lf 1130514570432561222) (lf 1663051) (lf 1663051)) (lf 7315742797) (lf 123154362794008))) (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 8412724221582542372950) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 7453178237092054122508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 81605370723245044590002182) (lf 131948912263192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974220161174) (lf 1130514566271811592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869901) (lf 7453250308979743342630) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 963870386419851398) (lf 8486421102795223040044) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15369543875) (lf 1130514568150859812) (lf 15369543875) (lf 15369543875)) (lf 61029942616103) (lf 3408225)) (node (node (lf 3422904355) (lf 136351656640566) (lf 3422904355) (lf 3422904355)) (node (lf 51132727140427) (lf 1071975466422616152) (lf 51132727140427) (lf 51132727140427)) (lf 62129856897103) (lf 94567328858156))) (node (node (node (lf 11074084997) (lf 1138794) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 15301640282) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 6125012669280108625942) (lf 52232641372183) (lf 52232641372183)) (lf 9445854497302812360920)) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115739) (lf 1130517865075179532) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 8191246172719034187814) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 1026915280154820652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504854511622) (lf 1130534359494672422) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9076843046387410583718) (lf 3309935)) (node (node (lf 125906229436549) (lf 12483117114) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 6124994647185017716744) (lf 6376005711) (lf 6376005711)) (lf 13577312605488510992464) (lf 12080734260))) (node (node (node (lf 1122313) (lf 94565113888792) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 8855473108646722584676) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7453340372176197894166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105581)) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 11732412989545260630046) (lf 1130488178931875862) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315920) (lf 7969903260431649685546) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162431)) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (node (lf 14564335813) (lf 1130517867491098672) (lf 14564335813) (lf 14564335813)) (lf 16712016103) (lf 3375485)) (node (node (lf 7046750245) (lf 9150611993433217990732) (lf 7046750245) (lf 7046750245)) (node (lf 16040714439) (lf 7453232278088559411208) (lf 16040714439) (lf 16040714439)) (lf 9445818463007429755056) (lf 1116992772475125814)))) (node (node (node (node (lf 548883) (lf 1026938371845161046) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 125358553464916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 7674755336560062316552) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 112710479126669) (lf 963886874261880856) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309031) (lf 138001460928574) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 7674755346455666966554) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 954862087519248516) (lf 98967589650476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 15235326147) (lf 1130512368456482842) (lf 15235326147) (lf 15235326147)) (lf 107598678076773038304034852) (lf 3375445)) (node (node (lf 12819095703) (lf 963870381855916086) (lf 12819095703) (lf 12819095703)) (node (lf 58829979607107) (lf 1130534361642156102) (lf 58829979607107) (lf 58829979607107)) (lf 7584194605) (lf 126452897726488))) (node (node (node (lf 1597587) (lf 1035953267681312868) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9150611998930776129622) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 8560036924712169029644) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647)) (node (node (lf 1695889) (lf 15033171992) (lf 1695889) (lf 1695889)) (node (lf 450613) (lf 1130531058946473992) (lf 450613) (lf 450613)) (node (lf 6510321693) (lf 7453277330577507614758) (lf 6510321693) (lf 6510321693)) (lf 3178773)) (node (node (lf 1677910025) (lf 7896161321232462676012) (lf 1677910025) (lf 1677910025)) (node (lf 14295867589) (lf 1130496976098770982) (lf 14295867589) (lf 14295867589)) (lf 61029808136231) (lf 3391845)) (node (node (lf 12013838499) (lf 963872580879171642) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 1130534363252768862) (lf 114912724082829) (lf 114912724082829)) (lf 13503516619794991923246) (lf 1080958477897957420))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 136347495776346) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748119) (lf 7453223278585886048278) (lf 119311441748119) (lf 119311441748119)) (lf 1153058410180968664)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078634) (lf 1130485979774369812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269340878) (lf 8560199068592405823526) (lf 123160269340878) (lf 123160269340878)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 126455380754476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14430101703) (lf 1130512369530224682) (lf 14430101703) (lf 14430101703)) (lf 62129454243941) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 8412670172889455689804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (lf 132507192107217) (lf 954863185621057590))) (node (node (node (lf 106507) (lf 98963160465432) (lf 106507) (lf 106507)) (node (lf 12550840499) (lf 1117018059967381604) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 7674728322658879438870) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 1130500273559961622) (lf 12819325111) (lf 12819325111)) (node (lf 15101321425) (lf 8560145030894435418160) (lf 15101321425) (lf 15101321425)) (lf 3309887)) (node (node (lf 14832345229) (lf 1116991671688314932) (lf 14832345229) (lf 14832345229)) (node (lf 14564237449) (lf 1130534360165761072) (lf 14564237449) (lf 14564237449)) (lf 16712081641) (lf 3473789)) (node (node (lf 860199) (lf 1080976068272013388) (lf 860199) (lf 860199)) (node (lf 62128917192781) (lf 8781397851398063046664) (lf 62128917192781) (lf 62128917192781)) (lf 974931) (lf 102263641817146)))) (node (node (node (node (lf 1138821) (lf 14362402902) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 14227947604) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (lf 991349)) (node (node (lf 7526974222789667537028) (lf 1117009263874179096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 1130485978969063432) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 7305658340891777351716) (lf 51133398212635) (lf 51133398212635)) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 8412553061706957799468) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 3490133)) (node (node (lf 1843359) (lf 12214550582) (lf 1843359) (lf 1843359)) (node (lf 99740291233317385788735498) (lf 1130531063375659082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175177957) (lf 131950724382744))) (node (node (node (lf 872488965) (lf 126453166194790) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 14362165334) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 6124994653782087483412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130743)) (node (node (lf 1695879) (lf 131948912394264) (lf 1695879) (lf 1695879)) (node (lf 434201) (lf 1130488178260787212) (lf 434201) (lf 434201)) (node (lf 15101305045) (lf 7305766428382346068006) (lf 15101305045) (lf 15101305045)) (lf 3227927)) (node (node (lf 48929945329673) (lf 9150548925446248644652) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543813) (lf 1103492970520854566) (lf 15369543813) (lf 15369543813)) (lf 131407277777095) (lf 3359079)) (node (node (lf 15235080355) (lf 1080966172667232314) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 7674476113383164837896) (lf 130306155323533) (lf 130306155323533)) (lf 131957436235982) (lf 819754097556504628))) (node (node (node (lf 73735) (lf 85769020735512) (lf 73735) (lf 73735)) (node (lf 62125695672337) (lf 16643981402) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 7453232285785140805654) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 14026940553) (lf 8412553052910864777244) (lf 14026940553) (lf 14026940553)) (node (lf 4094124085) (lf 1130496974890811412) (lf 4094124085) (lf 4094124085)) (node (lf 1008928926440472734) (lf 8781623047872106397734) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244331)) (node (node (lf 837755303000948874) (lf 9150666019036560490540) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14564253893) (lf 1130522265135022122) (lf 14564253893) (lf 14564253893)) (lf 8121032807) (lf 3375481)) (node (node (lf 127005875298467) (lf 963882476483821644) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (lf 132507191877809) (lf 1008906381149601846))) (node (node (node (lf 1155211) (lf 918834384642424856) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 15435907174) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 8191327228716233981974) (lf 66526426882073) (lf 66526426882073)) (lf 2105585)) (node (node (lf 46732801155093) (lf 8412724189696705167388) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105535) (lf 1130517865746268182) (lf 2105535) (lf 2105535)) (node (lf 7181492323) (lf 8781560015069509140550) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 2080595991) (lf 7527109351664846848054) (lf 2080595991) (lf 2080595991)) (node (lf 15638077577) (lf 1130517868430622782) (lf 15638077577) (lf 15638077577)) (lf 61030076801099) (lf 100064618266648)) (node (node (lf 303113) (lf 8265105231896812109908) (lf 303113) (lf 303113)) (node (lf 12396716473473078771728) (lf 8560054936911655288840) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 111830139851395718072385586) (lf 1116994971498381370)))) (node (node (node (node (lf 1138823) (lf 131950724382810) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1026938369496268886) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 8781695088973470040072) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 253969) (lf 1080981565829988376) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 1130496974085505032) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 7453277329477995986980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293453)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953868503918561476612) (lf 1130496975964553252) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9003074083391570215076) (lf 3211615)) (node (node (lf 123155906789520) (lf 8855473083357955145782) (lf 123155906789520) (lf 123155906789520)) (node (lf 112163810721930) (lf 1130531063778312272) (lf 112163810721930) (lf 112163810721930)) (lf 15906676909) (lf 10470121500))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1080987063388209242) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 7453223277486374420500) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 1140957193) (lf 16107044888) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 1130500272888872972) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832803997) (lf 8560145025396877279270) (lf 14832803997) (lf 14832803997)) (lf 3195163)) (node (node (lf 32437673631771) (lf 94565114265644) (lf 32437673631771) (lf 32437673631771)) (node (lf 56630687883331) (lf 1130525563401519142) (lf 56630687883331) (lf 56630687883331)) (lf 131407143297191) (lf 3359083)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898083468) (lf 6124985639985762959368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385) (lf 98965375500340))) (node (node (node (lf 1122439) (lf 954857684640038936) (lf 1122439) (lf 1122439)) (node (lf 16174686381) (lf 15033253984) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 7453250300183650320406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020074998952721350716)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 1130514567077117972) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 7453340383171314171946) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 10478164998020038606868) (lf 100067638165556) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15638077639) (lf 1130507971886301232) (lf 15638077639) (lf 15638077639)) (lf 132506789404901) (lf 3473785)) (node (node (lf 126456052375686) (lf 9150593979034708475980) (lf 126456052375686) (lf 126456052375686)) (node (lf 13893198023) (lf 6272640657369000624136) (lf 13893198023) (lf 13893198023)) (lf 9445818464107210014896) (lf 1035927979182309430))) (node (node (node (lf 1155085) (lf 102260621656088) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1117024657037197418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 6272640667264605274138) (lf 66526963769369) (lf 66526963769369)) (lf 3219847)) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 4765294659) (lf 1130534358420930582) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8781695125257353756746) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 6375596055) (lf 837769593363054646) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476048404616) (lf 1130534361105285182) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 109412288176133265261609002) (lf 116557561364504)) (node (node (lf 7046832137) (lf 116555346821204) (lf 7046832137) (lf 7046832137)) (node (lf 15101206733) (lf 8781442887394336833544) (lf 15101206733) (lf 15101206733)) (lf 2007251) (lf 1008918476045942860))))) (node (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 9150593983432754987092) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206673) (lf 7453376393276635529224) (lf 15101206673) (lf 15101206673)) (lf 2056419)) (node (node (lf 81000834017446539126980612) (lf 112157300195352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 137999850315814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 8560036932408750424090) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 9150666010240467468316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277955) (lf 1130500273828397082) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280644) (lf 3211601)) (node (node (lf 1826975) (lf 8855355989767643299894) (lf 1826975) (lf 1826975)) (node (lf 50032947060803) (lf 1130517868967493702) (lf 50032947060803) (lf 50032947060803)) (lf 7315742765) (lf 123154631229464))) (node (node (node (lf 1335435) (lf 123154631311456) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8855446079352376918102) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 7453223273088327909388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147495)) (node (node (lf 1187979) (lf 737304) (lf 1187979) (lf 1187979)) (node (lf 1107986125593821334) (lf 1130517864806744072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869853) (lf 7674611237864660615206) (lf 6241869853) (lf 6241869853)) (lf 3260687)) (node (node (lf 13745439023113) (lf 918828889097732140) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 1130517866685792292) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903) (lf 3490145)) (node (node (lf 6644129827) (lf 918836584605384762) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921869) (lf 1130534362850115672) (lf 44535388921869) (lf 44535388921869)) (lf 62129856897071) (lf 1008900883859898412))) (node (node (node (lf 13221568645) (lf 1117024658312331376) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 126450951569498) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907479) (lf 7674539171474529533974) (lf 65427317907479) (lf 65427317907479)) (lf 1153058410315284712)) (node (node (lf 5436219409) (lf 8486276978811053899804) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 1130525561656688652) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 7674755353052736733222) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440925)) (node (node (lf 85232590831888008332066826) (lf 9150611975841031946284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 1130500274902138922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266164902) (lf 3408241)) (node (node (lf 810742502000967812) (lf 9150666026733141884986) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449747535) (lf 6493929528659879837704) (lf 7449747535) (lf 7449747535)) (lf 13577312605488510992432) (lf 837769590141796359))) (node (node (node (lf 1677860873) (lf 1080958476085461016) (lf 1677860873) (lf 1677860873)) (node (lf 3691421747) (lf 9150621013826612281444) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 8191210135125922136086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105565)) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 1432179320012783646) (lf 1130493676490096662) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1585320401323098192) (lf 8191264189316566958122) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211583)) (node (node (lf 86322065875085) (lf 123157382692916) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077637) (lf 1130522265537675312) (lf 15638077637) (lf 15638077637)) (lf 136905372803301) (lf 3391869)) (node (node (lf 401447) (lf 125358016593996) (lf 401447) (lf 401447)) (node (lf 16040845519) (lf 7969741112153366380552) (lf 16040845519) (lf 16040845519)) (lf 958563) (lf 12214919222)))) (node (node (node (node (lf 548899) (lf 1035945571099918422) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 1035944469642133588) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 7969903241739952013320) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 112711552868493) (lf 1008922871206674456) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309015) (lf 138002266234954) (lf 4228309015) (lf 4228309015)) (node (lf 16711950553) (lf 7969903251635556663322) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 1237015) (lf 7527091331768779194412) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1130514567479771162) (lf 13624729795) (lf 13624729795)) (lf 128108474425509) (lf 3391829)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 1130517869235929162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315693645) (lf 9060565016))) (node (node (node (lf 1597603) (lf 125353654567012) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 125358687682646) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406084) (lf 7453250294686092181516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575)) (node (node (lf 1302667) (lf 1117018059967332376) (lf 1302667) (lf 1302667)) (node (lf 3691421721) (lf 1130534357481406472) (lf 3691421721) (lf 3691421721)) (node (lf 6241820749) (lf 7969786164642314584102) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 48929945346057) (lf 954857685043019820) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609413) (lf 1130500274633703462) (lf 15369609413) (lf 15369609413)) (lf 108203214782563847118798886) (lf 3424613)) (node (node (lf 15235063971) (lf 117660227125306) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1130534363923857512) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058063) (lf 1116987274916986924))) (node (node (node (lf 11074183301) (lf 774704900767711256) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 868442) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8560027923010472411158) (lf 122610110881991) (lf 122610110881991)) (lf 2056315)) (node (node (lf 14026940557) (lf 7527082315773431414812) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078618) (lf 1130488178797658132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926440472734) (lf 8781559997477323096102) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 1080958476085968940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15503843527) (lf 1103492970789290026) (lf 15503843527) (lf 15503843527)) (lf 7047274597) (lf 3359091)) (node (node (lf 1026919682631049348) (lf 8855392030659290234956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6375989319) (lf 7305604282303086018568) (lf 6375989319) (lf 6375989319)) (lf 132507192074449) (lf 954863185889493046))) (node (node (node (lf 221195) (lf 1080962874132037656) (lf 221195) (lf 221195)) (node (lf 12148170915) (lf 9150666049822886068324) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 8191246163922941165590) (lf 48934106603545) (lf 48934106603545)) (lf 17249018081)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 1130507970141470742) (lf 12819292319) (lf 12819292319)) (node (lf 9445746397716005191888) (lf 7969903271426765963326) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 121506572181645) (lf 12080463924) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637979273) (lf 1130511271360757822) (lf 15637979273) (lf 15637979273)) (lf 1117024664621465828) (lf 3506557)) (node (node (lf 7046750217) (lf 1117004865827848268) (lf 7046750217) (lf 7046750217)) (node (lf 12396644407632502292496) (lf 6494019600652427411464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007715) (lf 102263910252602)))) (node (node (node (node (lf 1204357) (lf 14362435670) (lf 1204357) (lf 1204357)) (node (lf 102266058326154) (lf 9150666041026793046100) (lf 102266058326154) (lf 102266058326154)) (node (lf 14430150867) (lf 8191327221019652587528) (lf 14430150867) (lf 14430150867)) (lf 958565)) (node (node (lf 7527046280383705464964) (lf 14227767320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 1130488177992351752) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 7453232293481722200100) (lf 52232909905947) (lf 52232909905947)) (lf 3178765)) (node (node (lf 84023517546408279781031942) (lf 8486340038001930223660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 1130531060154433562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041039229124) (lf 3359063)) (node (node (lf 1286289) (lf 123157516910646) (lf 1286289) (lf 1286289)) (node (lf 113263389532354) (lf 1130534361910591562) (lf 113263389532354) (lf 113263389532354)) (lf 16175177933) (lf 1105944))) (node (node (node (lf 1409359877) (lf 1080990363466727526) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 9150666042126304673878) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 7969669061156398088212) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 1695903) (lf 136347495776280) (lf 1695903) (lf 1695903)) (node (lf 991285) (lf 1130493675819008012) (lf 991285) (lf 991285)) (node (lf 15101305037) (lf 7453340380972290916390) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 5972893717) (lf 117659287601196) (lf 5972893717) (lf 5972893717)) (node (lf 125908377247941) (lf 1130514568285077542) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777063) (lf 3408231)) (node (node (lf 1351717) (lf 1116994970223067194) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 7969624018563054534664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16108085454) (lf 963869285364187188))) (node (node (node (lf 188423) (lf 10469212184) (lf 188423) (lf 188423)) (node (lf 7583703057) (lf 9150612004428334268512) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 7969741119849947774998) (lf 122609976631495) (lf 122609976631495)) (lf 2056379)) (node (node (lf 1450129) (lf 8486340029205837201436) (lf 1450129) (lf 1450129)) (node (lf 4094124077) (lf 1130500273425743892) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 8560289140584953397286) (lf 122609909481630) (lf 122609909481630)) (lf 3260715)) (node (node (lf 837756402512576650) (lf 131952938975276) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15637995717) (lf 1130525563669954602) (lf 15637995717) (lf 15637995717)) (lf 7584161893) (lf 3408249)) (node (node (lf 100066766635142) (lf 13690945612) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448519) (lf 7453223270889304653832) (lf 14027448519) (lf 14027448519)) (lf 132507057856689) (lf 1026920779659116598))) (node (node (node (lf 1269899) (lf 100061598367768) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 9150666050922397696102) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8560289131788860375062) (lf 66526963769429) (lf 66526963769429)) (lf 2105569)) (node (node (lf 46732801187861) (lf 8855446047466539712540) (lf 46732801187861) (lf 46732801187861)) (node (lf 2105521) (lf 1130522263792844822) (lf 2105521) (lf 2105521)) (node (lf 15504023779) (lf 8191291226307494019142) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 4228112411) (lf 7896044233139708969014) (lf 4228112411) (lf 4228112411)) (node (lf 15638143113) (lf 1130522266477199422) (lf 15638143113) (lf 15638143113)) (lf 61030076801067) (lf 102263909990424)) (node (node (lf 860197) (lf 8855401042256591503444) (lf 860197) (lf 860197)) (node (lf 14027448525) (lf 7453277314084833198088) (lf 14027448525) (lf 14027448525)) (lf 2023669) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 1106010) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 117654858448982) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 7231799293808627335180) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 385041) (lf 1117010363385823256) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 1130500272620437512) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 7453340379872779288612) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 819742003734659206) (lf 7822338316140471222316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940561512599404548) (lf 1130500274499485732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074085041038983332) (lf 3277151)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1130534362313244752) (lf 113263322349706) (lf 113263322349706)) (lf 15906480301) (lf 837764098019508268))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 1117015860944044122) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 7453232284685629177876) (lf 52232641470535) (lf 52232641470535)) (lf 8121032793)) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399003) (lf 1130507969470382092) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832738461) (lf 8781505954281794551846) (lf 14832738461) (lf 14832738461)) (lf 3244315)) (node (node (lf 50029725442067) (lf 1080958476085837868) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027664488512300269574) (lf 1103509463195516966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870068535266394310) (lf 3391851)) (node (node (lf 125906229436579) (lf 1035930175990972474) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (lf 62129856946257) (lf 1116991672695062580))) (node (node (node (lf 1237127) (lf 963864884028997656) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 9150666047623862812768) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 7674611229068567592982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105595)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 11658617006051033448476) (lf 1130517865612050452) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12986944728738600517712) (lf 7453367404769078444074) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309873)) (node (node (lf 10478164998020038557708) (lf 102266661453876) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14027382921) (lf 1130511270421233712) (lf 14027382921) (lf 14027382921)) (lf 15638257893) (lf 3506553)) (node (node (lf 1035927981061849222) (lf 123158993305676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (lf 8892402629997261095088) (lf 100064887128118))) (node (node (node (lf 24740152582149) (lf 1026922976333217816) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482805) (lf 16107044970) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 7305658335394219212826) (lf 123709622509781) (lf 123709622509781)) (lf 3252619)) (node (node (lf 117110136283283) (lf 125354795368476) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033730115) (lf 1130493676758532122) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8560289163674697580624) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (node (lf 1044953874094915720) (lf 1130512371275055172) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1941613) (lf 117656804573208)) (node (node (lf 860169) (lf 1117009263874228308) (lf 860169) (lf 860169)) (node (lf 16174948557) (lf 7453340364479616499720) (lf 16174948557) (lf 16174948557)) (lf 2056439) (lf 112159515033676))))) (node (node (node (node (node (lf 548875) (lf 117657073041494) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174948497) (lf 8191246156226359771144) (lf 16174948497) (lf 16174948497)) (lf 2056403)) (node (node (lf 81000834017453136398098442) (lf 1080976068271767576) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152566636692) (lf 138000118751274) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272277) (lf 7010528444612839030810) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 954862087519248530) (lf 131951865233436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13624713411) (lf 1130507970409906202) (lf 13624713411) (lf 13624713411)) (lf 107598678076773038304280612) (lf 3244369)) (node (node (lf 10671579287) (lf 112162400469046) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1130525565549002822) (lf 58829979623499) (lf 58829979623499)) (lf 7584194661) (lf 125353386082328))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 9150593984532266614870) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 7453232280287582666764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147479)) (node (node (lf 1187975) (lf 1026943867054456856) (lf 1187975) (lf 1187975)) (node (lf 1107989974220062870) (lf 1130522262853320712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 8560054953404329705510) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 1677910037) (lf 8855355984270085161004) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 1130525563267301412) (lf 125907840311491) (lf 125907840311491)) (lf 61029808365639) (lf 3514795)) (node (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1130531064717836382) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666798638) (lf 1035922481624170540))) (node (node (node (lf 10000375941) (lf 16107266160) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 15435874394) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 8191048005539336503318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058410315284696)) (node (node (lf 9731940489) (lf 8855211860285916020764) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 1130531059214909452) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913148743045081579550) (lf 7969903258232626429990) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490077)) (node (node (lf 85232590957989897477251082) (lf 125355869110316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14430036163) (lf 1130507971483648042) (lf 14430036163) (lf 14430036163)) (lf 9076870067985174806694) (lf 3441009)) (node (node (lf 1026919682631049378) (lf 131953878499386) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302214727) (lf 7453160220494521352200) (lf 5302214727) (lf 5302214727)) (lf 13577312604388730732592) (lf 837769595577647158))) (node (node (node (lf 9739988966106397196292) (lf 1116987273641295896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 8560145016600784257046) (lf 1777753) (lf 1777753)) (lf 1941725)) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 1130494776001740822) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025179345) (lf 8560199070791429079082) (lf 123710025179345) (lf 123710025179345)) (lf 3244351)) (node (node (lf 10537312397) (lf 125356405981236) (lf 10537312397) (lf 10537312397)) (node (lf 14027366537) (lf 1130525564072607792) (lf 14027366537) (lf 14027366537)) (lf 16175145189) (lf 3416479)) (node (node (lf 3288653833) (lf 1035940071595622476) (lf 3288653833) (lf 3288653833)) (node (lf 8781650092566125297862) (lf 8191102041038283653128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007735) (lf 12214951990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945568885194763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 126458065109076) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 8191264170624869285896) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 112711552966797) (lf 1026937269984591896) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691307031) (lf 1130480481410842632) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454570708) (lf 8560199061995336056858) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3383707)) (node (node (lf 47832447000599) (lf 8855256905078282829868) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 1130517866014703642) (lf 15235342531) (lf 15235342531)) (lf 130307766132901) (lf 3424597)) (node (node (lf 14966841503) (lf 1035927976699183158) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 1130522267282505802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315693613) (lf 9329000472))) (node (node (node (lf 7158066364012550996100) (lf 1080989264223535204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1035945569153761366) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 7969786150348663422988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791)) (node (node (lf 1695883) (lf 15301640216) (lf 1695883) (lf 1695883)) (node (lf 450585) (lf 1130484879725854732) (lf 450585) (lf 450585)) (node (lf 6241820701) (lf 8560081975002093977638) (lf 6241820701) (lf 6241820701)) (lf 3162391)) (node (node (lf 5972893719) (lf 8265096202707324796972) (lf 5972893719) (lf 5972893719)) (node (lf 15369674949) (lf 1130507971215212582) (lf 15369674949) (lf 15369674949)) (lf 108203214755541699262988326) (lf 3457381)) (node (node (lf 11476983971) (lf 1035930175722438714) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 7231754255613330292744) (lf 114912724033677) (lf 114912724033677)) (lf 131957436235982) (lf 11543863340))) (node (node (node (lf 13221666949) (lf 837755296490422296) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 1117024657037197402) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881943) (lf 6494001593950499291158) (lf 122610110881943) (lf 122610110881943)) (lf 1007723)) (node (node (lf 1187977) (lf 98966515908636) (lf 1187977) (lf 1187977)) (node (lf 1126004372998013082) (lf 1130493676355878932) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340830) (lf 8191291208715307974694) (lf 123160269340830) (lf 123160269340830)) (lf 3162411)) (node (node (lf 711654513434574986) (lf 1116987273641803820) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503909063) (lf 1130514568553513002) (lf 15503909063) (lf 15503909063)) (lf 66528037642343) (lf 3473779)) (node (node (lf 6912663591) (lf 9150539935839179931724) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 7453178234893030866952) (lf 7449731143) (lf 7449731143)) (lf 132507192074417) (lf 963870384875814966))) (node (node (node (lf 352267) (lf 12080021528) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7674755344256643710998) (lf 66526963769431) (lf 66526963769431)) (lf 2105593)) (node (node (lf 29139004497941) (lf 85769021243420) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015844192414) (lf 1130512368188047382) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 8781695121958818873412) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 990878240020267148) (lf 131953475846196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143185) (lf 1130512370872401982) (lf 15638143185) (lf 15638143185)) (lf 61030211084363) (lf 3383707)) (node (node (lf 401445) (lf 9150666036628746534988) (lf 401445) (lf 401445)) (node (lf 12396716465226540220432) (lf 7305676339897124077576) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1007699) (lf 1035930177937129530)))) (node (node (node (node (lf 1335429) (lf 123154631229530) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 8781623031379431981064) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 7527046286980976582794) (lf 1008923970718318616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 1130493675550572552) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 8560036937906308562980) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 100615985488019) (lf 8855274919476792344620) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 1130534358689366042) (lf 1613893) (lf 1613893)) (lf 9003074085041039229092) (lf 3359067)) (node (node (lf 1843357) (lf 125356540198966) (lf 1843357) (lf 1843357)) (node (lf 927853687049044106) (lf 1130522267685158992) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175177901) (lf 1138712))) (node (node (node (lf 2483101701) (lf 1117019160754192486) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 131955757547606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 7453178241490100633620) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943)) (node (node (lf 927828394321723526) (lf 868376) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 8120606745) (lf 1130494775330652172) (lf 8120606745) (lf 8120606745)) (node (lf 15101304989) (lf 7969849215037097885734) (lf 15101304989) (lf 15101304989)) (lf 3326231)) (node (node (lf 5972893705) (lf 1008900880974168108) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172895966150788) (lf 1130517866820010022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608413863) (lf 3424615)) (node (node (lf 6778363941) (lf 12482986042) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898132620) (lf 5534689829625983565832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 131957436235982) (lf 963869285632622644))) (node (node (node (lf 319495) (lf 837764092583575576) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 125359358771296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 8191102048734865047574) (lf 118211661586583) (lf 118211661586583)) (lf 1007709)) (node (node (lf 1712273) (lf 8855274910680699322396) (lf 1712273) (lf 1712273)) (node (lf 4094124061) (lf 1130507970007253012) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 8781650069469870669862) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 13356277897) (lf 1130531061228175402) (lf 13356277897) (lf 13356277897)) (lf 8121032805) (lf 3424633)) (node (node (lf 126455045701766) (lf 8412724216084984234060) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966989007) (lf 8191093033839028895752) (lf 14966989007) (lf 14966989007)) (lf 132506789224625) (lf 1026920779927552054))) (node (node (node (lf 1400971) (lf 12214255640) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 8781695096670051434518) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 9150593952646429409308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17181425840) (lf 1130525562327777302) (lf 17181425840) (lf 17181425840)) (node (lf 15369789635) (lf 8560289158177139441734) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 6375596059) (lf 837769592289312822) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766020804) (lf 1130525565012131902) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 61030076604459) (lf 112159514787864)) (node (node (lf 401417) (lf 9150548947436481200212) (lf 401417) (lf 401417)) (node (lf 15101206735) (lf 7969786148149640167432) (lf 15101206735) (lf 15101206735)) (lf 2056437) (lf 12483387450)))) (node (node (node (node (lf 1335431) (lf 1138778) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1117010363385856086) (lf 26941055082509) (lf 26941055082509)) (node (lf 963886882651390098) (lf 7453160222693544607756) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007253)) (node (node (lf 385035) (lf 14362001432) (lf 385035) (lf 385035)) (node (lf 855784546461073558) (lf 1130507969201946632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321755) (lf 7674755351953225105444) (lf 6510321755) (lf 6510321755)) (lf 3162383)) (node (node (lf 963857191810515078) (lf 8265060173910305767468) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13758931139) (lf 1130507971080994852) (lf 13758931139) (lf 13758931139)) (lf 1892455) (lf 3318163)) (node (node (lf 2885984291) (lf 12214681654) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1130525566756962392) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 918828891312324652))) (node (node (node (lf 9463472261) (lf 131950724382826) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 15033172058) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 8560036929110215540756) (lf 52232641470487) (lf 52232641470487)) (lf 13872496543863466164312)) (node (node (lf 5435957261) (lf 7822194192156302082076) (lf 5435957261) (lf 5435957261)) (node (lf 33539064422427) (lf 1130512367516958732) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 7674728331454972461094) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 50031738724379) (lf 1116987273641672748) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736546106338197510) (lf 1130531060959739942) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266394278) (lf 3244399)) (node (node (lf 99517413499013) (lf 126456320278586) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 7969660047360073564168) (lf 5436465227) (lf 5436465227)) (lf 62129856913489) (lf 1116991672963498036))) (node (node (node (lf 1368199) (lf 1008900880973791256) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 131956428636256) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 8191120063133374562326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056429)) (node (node (lf 1812127763) (lf 8855355975473992138780) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1130525562193559572) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 7453376411968333201450) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035)) (node (node (lf 10537361557) (lf 112162266251316) (lf 10537361557) (lf 10537361557)) (node (lf 14564253833) (lf 1130512369932877872) (lf 14564253833) (lf 14564253833)) (lf 136905372803303) (lf 3187075)) (node (node (lf 319525) (lf 1026932872340865100) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 7010510420318724866056) (lf 16040714443) (lf 16040714443)) (lf 9445818464107209818288) (lf 1080963975187660854))) (node (node (node (lf 42334217805837) (lf 102261695397912) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 16643981418) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 7453232287984164061210) (lf 14564384981) (lf 14564384981)) (lf 3260675)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033746499) (lf 1130494776270176282) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 8781695136252470034526) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 1302683) (lf 7896125297933001785398) (lf 1302683) (lf 1302683)) (node (lf 1044953874766020744) (lf 1130525565414785092) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7584194667) (lf 117657073008664)) (node (node (lf 1400875) (lf 14227816532) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 8560145008904202862600) (lf 14027432081) (lf 14027432081)) (lf 2023651) (lf 13691347020))))) (node (node (node (node (node (lf 286739) (lf 1008923973604081750) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9150611997831264501844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855446076609906966672) (lf 8781541966586139164680) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056371)) (node (node (lf 95118293082253) (lf 13690830872) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 138000521404464) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 7453250302382673575962) (lf 136904298930389) (lf 136904298930389)) (lf 3449251)) (node (node (lf 954862087049461892) (lf 136349911810076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14161584323) (lf 1130511268944838682) (lf 14161584323) (lf 14161584323)) (lf 107598678076771388835266596) (lf 3342673)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 1130531063107223622) (lf 58829979639883) (lf 58829979639883)) (lf 7584194637) (lf 125353654517784))) (node (node (node (lf 1335443) (lf 15033524320) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 123159664394326) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330785941) (lf 7969741114352389636108) (lf 121510330785941) (lf 121510330785941)) (lf 7986798679)) (node (node (lf 1302673) (lf 1117015860944044056) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 1130525561388253192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8781415882289246978086) (lf 6510321741) (lf 6510321741)) (lf 3326223)) (node (node (lf 48929945346069) (lf 9150503889449974857772) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182403) (lf 1130534359360454692) (lf 125908377182403) (lf 125908377182403)) (lf 65428391780423) (lf 3375461)) (node (node (lf 11476967587) (lf 9150539925943575281722) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1071978764957499486) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143398363182) (lf 94567328989228))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 131948912394330) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 6125057705276382412822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531563521933528)) (node (node (lf 1187981) (lf 9150359765465805717532) (lf 1187981) (lf 1187981)) (node (lf 94905178115550791936065562) (lf 1130534357749841932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025162959) (lf 8191264187117543702566) (lf 123710025162959) (lf 123710025162959)) (lf 3227943)) (node (node (lf 85232590957988797898440714) (lf 1035922479409578028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15503777987) (lf 1130511270018580522) (lf 15503777987) (lf 15503777987)) (lf 1908841) (lf 3457393)) (node (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7969669054559328321544) (lf 6375989323) (lf 6375989323)) (lf 132507192107241) (lf 918834388870463542))) (node (node (node (lf 79174032212100) (lf 11543085080) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282405043) (lf 1080989262411546724) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 7453367393773962166294) (lf 53332287348821) (lf 53332287348821)) (lf 1153058959936815324)) (node (node (lf 10403111059) (lf 9150539909450900865052) (lf 10403111059) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 1130496975025029142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321433) (lf 8781559999676346351658) (lf 15101321433) (lf 15101321433)) (lf 3277119)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (node (lf 15638143173) (lf 1130531061630828592) (lf 15638143173) (lf 15638143173)) (lf 16712016101) (lf 3441021)) (node (node (lf 319497) (lf 126457528238156) (lf 319497) (lf 319497)) (node (lf 1712209) (lf 8560036922513145774088) (lf 1712209) (lf 1712209)) (lf 974947) (lf 918836587893719098)))) (node (node (node (node (lf 1106053) (lf 117657073172566) (lf 1106053) (lf 1106053)) (node (lf 102266125508746) (lf 1117009263874359380) (lf 102266125508746) (lf 102266125508746)) (node (lf 5704933395) (lf 8560199052099731406856) (lf 5704933395) (lf 5704933395)) (lf 9224480056518695862450)) (node (node (lf 6346382602072256233604) (lf 1080980466318344216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307680295) (lf 1130484879457419272) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 6494001601647080685604) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 84022336846697872777953286) (lf 100067101294636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 1130522264061280282) (lf 14161633475) (lf 14161633475)) (lf 128108474179749) (lf 3473749)) (node (node (lf 1302685) (lf 100062672404534) (lf 1302685) (lf 1302685)) (node (lf 99740291233317385855918090) (lf 1130525565817438282) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7315497005) (lf 131950455947288))) (node (node (node (lf 1089541) (lf 1117018061242564708) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 126458199326806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 7453340366678639755276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130775)) (node (node (lf 1302663) (lf 15435874328) (lf 1302663) (lf 1302663)) (node (lf 991287) (lf 1130485979237498892) (lf 991287) (lf 991287)) (node (lf 6241755165) (lf 8781442903887011250214) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1677893641) (lf 9150539918246993887276) (lf 1677893641) (lf 1677893641)) (node (lf 14295801989) (lf 1130512369261789222) (lf 14295801989) (lf 14295801989)) (lf 128108608643239) (lf 3506533)) (node (node (lf 12013854883) (lf 102261695660090) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 7453115184498247565320) (lf 121510062301325) (lf 121510062301325)) (lf 16108085478) (lf 819754097288069172))) (node (node (node (lf 13221798021) (lf 1035913683047514136) (lf 13221798021) (lf 13221798021)) (node (lf 7583703085) (lf 16107044954) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 7010510428015306260502) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 1126002723126591642) (lf 1130494775867523092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160269275294) (lf 8191327237512327004198) (lf 123160269275294) (lf 123160269275294)) (lf 3195179)) (node (node (lf 837756402579759242) (lf 11543593004) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8486466157489704943750) (lf 1130517867088445482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584161895) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 116561923440716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 6125057697579801018376) (lf 7449862223) (lf 7449862223)) (lf 141303419363505) (lf 100064886997046))) (node (node (node (lf 614411) (lf 837769590141796376) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 136354743648356) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 8191291199919214952470) (lf 53332287348761) (lf 53332287348761)) (lf 17248952545)) (node (node (lf 46731190542357) (lf 1116978477548650524) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564849) (lf 1130514567211335702) (lf 1564849) (lf 1564849)) (node (lf 7181475939) (lf 8560199086184591867974) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (node (lf 14564335753) (lf 1130514569895690302) (lf 14564335753) (lf 14564335753)) (lf 61030211084331) (lf 98965106622488)) (node (node (lf 3288637449) (lf 136353133035596) (lf 3288637449) (lf 3288637449)) (node (lf 101553901350691461298487312) (lf 7453250292487068925960) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 811091) (lf 102263910383674)))) (node (node (node (node (lf 1597573) (lf 9329000538) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 136353669906516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 8560289124092278980616) (lf 14295916691) (lf 14295916691)) (lf 958517)) (node (node (lf 7527046286980775231620) (lf 1026938369496236056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 1130494775062216712) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 7453250307880231714852) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 118209782145171) (lf 9150422824656682041388) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 1130494776941264932) (lf 55531042086981) (lf 55531042086981)) (lf 9003056068993060733092) (lf 3391835)) (node (node (lf 1843345) (lf 1035927976967716918) (lf 1843345) (lf 1843345)) (node (lf 113263389532298) (lf 1130525566220091472) (lf 113263389532298) (lf 113263389532298)) (lf 15906676941) (lf 963856091493089308))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 6493992585651732906004) (lf 52232775720983) (lf 52232775720983)) (lf 16577650871)) (node (node (lf 1187857) (lf 1117024657037197336) (lf 1187857) (lf 1187857)) (node (lf 991257) (lf 1130496974353940492) (lf 991257) (lf 991257)) (node (lf 14832804045) (lf 8191210143922015158310) (lf 14832804045) (lf 14832804045)) (lf 3162395)) (node (node (lf 1269787) (lf 1035922479141044268) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1130522264866586662) (lf 1630279) (lf 1630279)) (lf 127008828350631) (lf 3457383)) (node (node (lf 6778429477) (lf 9150611983537613340730) (lf 6778429477) (lf 6778429477)) (node (lf 8707854107422429315212) (lf 6051198663690790535176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040902862) (lf 1008905281637974068))) (node (node (node (lf 581639) (lf 918828887084204056) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 126458870415456) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 8560036930209727168534) (lf 122609976533143) (lf 122609976533143)) (lf 893021)) (node (node (lf 14027202705) (lf 9150422815860589019164) (lf 14027202705) (lf 14027202705)) (node (lf 4094074909) (lf 1130512368053829652) (lf 4094074909) (lf 4094074909)) (node (lf 53332690051153) (lf 8781695105466144456742) (lf 53332690051153) (lf 53332690051153)) (lf 3375405)) (node (node (lf 15944730714125) (lf 6863008549512073887796) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335815) (lf 1130534359763107882) (lf 14564335815) (lf 14564335815)) (lf 8121098345) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 8855446073854818779212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 8560027915313891016712) (lf 16040730831) (lf 16040730831)) (lf 9445818464107210014928) (lf 1035927978913873974))) (node (node (node (lf 1663115) (lf 918836583665713176) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 7453223280784909303834) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 1130531059885998102) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 8781650087062056714310) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 4228112407) (lf 8486340043499488362550) (lf 4228112407) (lf 4228112407)) (node (lf 972891882010476680) (lf 1130531062570352702) (lf 972891882010476680) (lf 972891882010476680)) (lf 109412288176133265261609034) (lf 116557292929048)) (node (node (lf 860209) (lf 117661971955796) (lf 860209) (lf 860209)) (node (lf 16174948559) (lf 8560081958509419560968) (lf 16174948559) (lf 16174948559)) (lf 2007267) (lf 112159514902604)))) (node (node (node (node (lf 1597575) (lf 1026943869403299936) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 14362034262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 7674521151578461880332) (lf 48933972254741) (lf 48933972254741)) (lf 2007221)) (node (node (lf 647199) (lf 7114276888) (lf 647199) (lf 647199)) (node (lf 1107989974220161190) (lf 1130512367248523272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869909) (lf 6494019617145101828134) (lf 6241869909) (lf 6241869909)) (lf 3211535)) (node (node (lf 963870385950048390) (lf 8412634126500250615852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295802051) (lf 1130512369127571492) (lf 14295802051) (lf 14295802051)) (lf 61029942616135) (lf 3375457)) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1130531064315183192) (lf 44535388921925) (lf 44535388921925)) (lf 62129856929895) (lf 963864887586111532))) (node (node (node (lf 10000343173) (lf 136348770959466) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1117018059967332442) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 7453340371076686266388) (lf 65427317907527) (lf 65427317907527)) (lf 136905775456473)) (node (node (lf 3288473609) (lf 8264916049926136627228) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115755) (lf 1130514566540247052) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 7453376409769309945894) (lf 53332690034775) (lf 53332690034775)) (lf 3293467)) (node (node (lf 50031738740763) (lf 9150593961442522431532) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736550504384708614) (lf 1071947978631921702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8781695141208057757862) (lf 3285391)) (node (node (lf 125906229502117) (lf 1116994970223198266) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 6051207670890045292552) (lf 5436465223) (lf 5436465223)) (lf 62129856716849) (lf 12080701492))) (node (node (node (lf 1630343) (lf 1026915279751708696) (lf 1630343) (lf 1630343)) (node (lf 131953275011216) (lf 136354475212896) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076770979996205891734) (lf 8560081966206000955414) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056413)) (node (node (lf 10134659219) (lf 9150503880653881835548) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148527) (lf 1130534358286712852) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348688) (lf 7674755355251759988778) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309885)) (node (node (lf 10537361549) (lf 116560312827956) (lf 10537361549) (lf 10537361549)) (node (lf 15637995657) (lf 1130514568956166192) (lf 15637995657) (lf 15637995657)) (lf 16175145191) (lf 3219847)) (node (node (lf 2617548809) (lf 8855464088253328293964) (lf 2617548809) (lf 2617548809)) (node (lf 14966972615) (lf 7305658325498614562824) (lf 14966972615) (lf 14966972615)) (lf 9445818464106941382832) (lf 1080963975456096310))) (node (node (node (lf 80999653353768227677749252) (lf 12482723864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134152566751396) (lf 136355548954736) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 7674593216869081333786) (lf 136903762043093) (lf 136903762043093)) (lf 3285391)) (node (node (lf 117110136348821) (lf 1116978477548781596) (lf 117110136348821) (lf 117110136348821)) (node (lf 5570617411) (lf 765696606900404250) (lf 5570617411) (lf 5570617411)) (lf 1876069) (lf 3260747)) (node (node (lf 1302679) (lf 918834385582129206) (lf 1302679) (lf 1302679)) (node (lf 1044953874766004360) (lf 1130534361507938372) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7315742821) (lf 9060433944)) (node (node (lf 58827026571307) (lf 8412724220483030745172) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178579089) (lf 7453367386077380771848) (lf 132505178579089) (lf 132505178579089)) (lf 2023635) (lf 963886877818667092))))))
set_option maxRecDepth 524288 in
private def p26005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57c6bd82151afe075428e8d871b1235f45a18ae90486014c06e8d8b0a6a019c5ae8a9b0252043c35886b30cf619fc35086f5014203045b0833d07a20bf45af4d8b8c0617ec6c54d7d8c0617ec6be8d8b869614ea6bec05d0a6a019c6c281f51a33014c1dd86050bf62a7c54c86db07a20f5468c8aa108c62a9c2ba844114351b6e11e8d7d15461a0e05085bf04ab1a9412a86830db5362658181f500ce2a4a6c3cd7900ce36140b881f5152536160fa8a909b073604588817915c136060b8817515e935fe035806d160135f606180bf154535ee0d280470c0e17d43aa8281038535e6581817115d135ce580817115cd1d5603881650ea935c66b9803d1ae135de0f68b028f4b1e943474d758882044a6b9c05d018e019c6b8c351163634360fa8a9486a307b40f88a9a845f194c6b841478cba194c0a38d0d00e20d446b682ef045e35c60d682129adf14741a14d6d86a22c9c0ee8b4086a334340a3822916d207d41a88aaa9ad305c4087415f82be359a1a8cd0d008e01641a880669ac301640334d0d828e251e17788a18cba194c118823504a301d41284351828e197432980a304ae031c118823504a3069c10941479a422d5c1a882ef16d2086456380c71a422d5c1778b6906a208645638071042e2c9c023868d011e059456f815f162a09440aa814684a3011c09780671555051e1a88d2116ae0bbc5b48219158e01c410b8b27008e023c0b28adf012608dc0c0806d01b609440a38af900a605c46b6810f0d5e1ac433c867b0d721a840a180a1113e1d445c9867597520ef449e414784a20d446908b5705de2da410c8ac700e2085c5938047011e024c1ce823703021a340368147113e2e4c24a8ba91a122e6c45084330cea115c5c44675877a0bf402b833b0dde19d4380824f07d922860ca84c8913f0e7469983ab07522e245bf8b9b00ae0efc17c838f17520f6c26784d309aa10cc68646ff8eba1bba1c7c3bf00ae05d4050869d0d4219d433d87010de60fac25f833a828f2da410c8ac702ca2b7c06d8237042e2c9c023806d028e2e4c69983ab07522e245cd8057077e0e3c5d481750286028435c83ad8ebe1a7a1c7cd3307b6133c2738d60828f2da410c8ac702ca2b7c06d839d00da0eb45cd83bd071e1bfc33f86bd028e080444f438f80da194c1c7820110f10eb61ce8d09075a2ea45bf875102ea35a2128c2ef16d20d444a38b9301862e6c6848ba9092a197432d8b6904a2030c05f8b9b15560dc42ec88a0928f01dc0c0868d05de02d45b483d1128d35b60c086531ad70a1c1764d6985f6050c1c586bd0e7e1bfa6b3c653029f01cc0a7468d8c0e17ec02d805d05461a326b2c1871ab5358e06f811a86a30d444a286070bea358c13f82810096071c0d28b4103c6079c5558d3716d1358e0e28909036e2c9a6aac76d0e953486329894f80ea083a4a4c3a9072d251e0618b9a927b34245cd493780ee3482490c6830d951cee3b2873a8397194c49041c5838a00540e5492181ce054a3d2c75d0d391d56022808e8ea30f2c1e38747971234cc5c9468d8ca602bc176468980ba1a1e0d281d286a30d4432d85fb0bea190c2b3835086c301740d281d486a30d441b089548c77170c2a6c6890e8d0d861b0863a8a33197430185f50082010c28c4361929e151c23283730aca156c5558953129215f431184f10c7a1d443aa868d0d0e1cc43a2852b03ca170a1a8c63b0cba196c30185f50a2624f41a8892106c2175a1a8cbab0bea197430185130bf615343d283510a7524863d4894b12760cac1908d5512491e963d28947126e0cac1908d55124124f630185f50cba24f4289463b8c76358c2b389549ac7197432d86030bf617d42898641127b0cac190894d127a1eac4938d5587320e145c9463b974635545a0863b175615940f181e716d22aac067825e9ac30fe41bb8d5f819a019a6aec2b710cd356e329807302a535661a98baa9aaf0f7c2694d55974618ec5d5805d0cba180c2fa855b03aa069428c8b2706d607c455546458c3a0ca425b842a88ff187423f8644836306bc0d8860e9aa71224322468b8d161d6a044c0890771056609e81589aa3187c13382809a9b196426f8d4d0ec535263188d489a9f06a40164d4d8eca1c826a5c62f090635263368d478c321912361c6c30e1b1d5c386455d8c32157431686429a8b18642b486409a871c24389c76d0e25350612e80b49a7f009c01484fc9a7b18ac237810d088d34ee30d85130cca10aa69cc075034e083269bc0591a6b033c0334d3380ee0f64185839a9a63187c13f42cf8ca60b3a370c75d0dc134be05480b3033134b639f86b29a5709a413f4d29815a02c40164d278c261424692c6590e561d5c3b341a9835206ac3074d2380ee2a9c690c3db0735347e072841c8c9319b432446478c5a191a68ec3bd07dd346e066817f0331346668484cc9a2f037c0814d1589660ee2689c48b0c91344630c86489a1f194c4e04d0d86760fac685c6ef08c31d74380445b88c217fc22d44cd9542125455344c9899a02cc2644d09830613a4683c3d5099d34160e081bb005917e630285f90e2b12ec33344998932196438a8d038eda1d82680c7530e531d943944cff8b3612cc333440387ea100c05a4a2399fe28042348a2299ff11b423989f2882f105420b802c8823127432784bf0822126231ec6110c79) (q (ReplayFast.packedGroup 6 0x37e637586f8844701c43298223041d37de2e685b28dd30b840a086e90e3a1afa6facd9b014137ce34f80a09be302841f884610d3937be5a182c316b137b603a822e8423194c03a8221042137a602581a5038536e602880b900fe01946dc86969ae303740874d659bb21cf46b281cb0c0e17ec0be815f128e0a82565c5ab0c0617ec32d865d159535966b281f10e7a072c6ec86070bf60a8417781f51635359639e80731bb217d430386531bd235946b881c29acb072c30385fb004e06946b282a69bd704c40958ac89bd301cc329801302fa054a565c53b07a6175a3c5c73f0da51cf63c58acb0e7a2a4c6f3c059007e357a39ec73d1bcb07d4581473d8f162b2c39e8059007e34d239eca9305de376430385fb054222d46ec86070bf60a7c3c58acb01be016c582805103e207ec09a817f15f62c4c587811d034a10cc226844f03aa2c44584851d0a660f2c1a08b150de609243a7873d0b511a6e375869a8d331b5438e86989b3f01c406482291b3d25a61778b0290d3016432f816d1b26370a3c5cdd901d637942fa85fb0cb621a415882b304fa1e2c4598afb1a92190c1b98a9303ce2bf40d2856103a921a62fa85fb0cb621a40978133056e2a4c587896906e6190a6f2c5f50c0e0a02340c6d5001a1c743404de38cb21d4c3b287629bc302843d2c7a500c9363605380af1b19377e17e833a9bbb17442d94ddb869a118a345c68b0e2137666ea899c9baf060417785f50c0e372c6b2815f0502009c00988a103851c5e3b287169bab0ab445a4dd39b161b426e8cb0503962baa385c7650e15373e1098b449b932dbc1e48b789b2f01cc329820e9ae30a040be80e102a52c5e32d82f4839706140e5416380e6194c0b14acd80e6194c018803315762b540b1c0e102c605423aac0c70ea9254e1eb85cb0b651a3658085751615095612582550186051c32d865d03c607dc0fa8b3d152e0dc42ee8b350b7e254a12ac2550496078c0f681f5162e2a5c0208dc8899b133454942558ca60604176868d1a420a646cb85af0b6e07542dc83bb07ae0f8c01381a51aca35fc6c1865305da0a641258acd1ae2014c0f68b1915662c8c11b80bd04a9365e12585fb0c0a14e42998dcd08c62b346cb8933088207dc5c34dcd8cb6197468483e30bc216ca6cbc1f7174935d611b823916511abe0298b5316921abc0bc8d7483df07bc58b40c5818a365a6e5c0e11ac9372602c865b0cba019c05480d11b8f16dc2d98dc58abe1782366c5af0b6e16e41dd8254875b02841d686ce843b1d743664217843a085c55b4dc3818a019a6e0cb4d1a662d226dfc19f0a52073a6decae715a22a646ddc123021d087610e8219163136e63a786909b6f15d45994db587920f345998d33165d36ce02980a11b0e044a6d8c4330882134c59c46dd8eda1b726d7c28d132d0ea603b8d33072e2af41d48b829b5b10dc50d4dab82aa050a10bc217156536a632986070bf6060415182ec9b4f2ccc2948b809b4b2bf458585291a662c22681c5f10cb2340c3a54da39706115c5cb4da18a0a35562f88d550e4d367e023808e9b3b1d7c367445787be115a6cdc69d0eba1a4a6ccc0490125365e038803d011d365632989bc9b27197c01e803f02d925261e889489b230f241e68b808d0b1be405086850d4d363e35080a09b13028419e86a11aef1d3c3794d738d961c7437b4d1980aa015c5974d0d85fa0cf24a4c07112912d8e094810e958b0bf422083428db7009c109445788ae134a33fc3c9079a19ee5af8d3316b919e62ba82fd092a0e420e5c07303950d466998b84818719fc4508d2100ba051c32980c316862adc11e806901760604176828705322b9c35786db0cf20d446b9467980a607d40508a990d42033433d8679155b1ac408746db87860f3c5a78d0916a51abe06c80dd1aca2c0233cc12500ce00fc56840c38cf2051c33f88a11a420174329818105da0a1c14c86af155e030c10b8ab30d0607d45464683819a1b6a061c053048601b455680c3158207d454681f706e22b12061c0c307861a0a12ac25501412ab632e865b02e205e45588ac31ace05746848aad0bba2b0409285bf10c51abe3578acd80ba36140f680cd15c61b6e02080668d5f0864036805d00a61abc0b881f503da2b3406a80cd0db60f0c5514acd81760864121806d159a02d400880770f4e15d40338aa0959b03740b8805307760284350867b0d62043c0928acd1a320f4c36d4acd80ce00fc0208acc8d5f01741a881f51aee2a4c57d80cd008236221a8c6070bea356c6b3815d0026009c0c9828100ce070c1a88d0c8cf3051c33f88a100ba194c55c818105da0a1c14c867915d2014c121806d1a122d8405e83c30d5e2c0c6bc80dd01421a8433d86b10226043c219812d0992139c5b146af8c0e17d4357467995d2090c03686070bea2d941e7867916061abe6ad8d6702ba004c01381930502019c0e18a9b03e22c6a33cc17900a6037435786b10cf219ec0ab86a115a6028405b80b91536363601f80668d5f05e40298113021e110421b812916ba2d8c1ae8a9a8cf31abc35886790cf61ae435081430142125405b80bd16be2d8403b83d1016919fe0c0867e9afb35f40504d8b8e9e1ac26c3c6b10e9e1a826bec6a31a5a043a6bdc1f503ee2aa233fc0c71ae206940238071045e01740a3865305da02d414382990776) (ReplayFast.packedGroup 6 0x2de2732cded168a2d247068e089cc737041e48b568cf3382433c4e4580a2399a707c0b31c8a38045c28e0f1c7539162d98e0d0ba22e141e08b8288872db45ba8d33092a2dba16fcdc1092a2d4a085c17d1c3a37b46bf816f00a20b7c221810b162a2c04731824301411c162ba8b6e8d0f0374573410b82161a1c16f83371c3a37b42fd86050302060c3a88b4516f21c14575846308822dbc2ba8495143519e65a2824316f1042e343844305be05f470e8ded1afe05bc028810b031239145a28b790486028434f875f0df61c1433c8b6e8e0b05f470e8ded1afe110c0b780510d0e0b7c5bc8b450486028405980af01561c12705cae716a62b262208a1e8d0f110c16f817d1c3a37b46bf816f015e014416e8e0901421a7c35086a30ebe1d3c39f86b90d9e1bcc38d8e6302fe060c7368e691c160504732800701b603741028ac9042a1a1c3aa8ae304362aba705c18302fe38746f680b3015601441618e0b15ce2d4c5a6844107360bdc19d4e6d8ca626d41618ae716a611042624e6982fa38746f68d7f088605bc02882df1c120284731813d1cd139ae05980a70156197c32e808f012a005c024839b076539a60be8e1d1bda35fc221816f00a20b7c7048e6781421a8c39f86e705c5399630285fb066e118c3298ae70a722d4a343c6070bf60a843434e6388860b7c70e80b3015e02ac72787058e0a0e6a730c39d072d397e09180649cbb0e741f54e5b8246044272cc43f1a05395e19e8e558a3a076414382e09ca700540ea4e518c0a12f42fd833708c6194c4da89ab092a11045774e4f9c3a37b40be8e4d9aca392e3468b149c9315d41c84e0b82de05fc0c18ae716a6110424a84c49c13090470547058d421d3c37982f700560144702833c88870b7c1e683cb03062ea216fc337079e387405980ab00c216cc70185d105be0f141df8b8b07360c141bc42df9c120f3c05985b30ba216e42db851d02fa38746f68d7f02de02ac028870508860b7c1a0833d08820bdc17e839b02fe2bba16fcd7f02de02cc05586530de61bd43a7873f0d421acc050824116022d3c0bf83ed15ce0e7406e8441072e044c5a682df092a26d2221c051015602cc0b78e1d1bda05f46bf85b70a3a382438283cf0b6617442dc818316a62e5c12083f1014213543538df900a20d0419e843305fa132422147058e0a1c1c3a786eb0de61a9c19e80a105ee0bf41208e2d87362d32704c17d1c1206045824e09816616dc28e816f00a21d440c0817f15d6037422083410dea1cfc359812902211d460c1818116e90f3e1e7875103022d623a8ce1d079e02cc055865b0cba1d4433f8b690b66380c70685e116ba0f147048b5e9c2715d44e04e0785b2340a6b7c2410586002400581490712082a3a8c17d1c3a37b46bf83cf168609040b7805101421a8c39f86e702fa0f3c5818e1d02de37b45a182411c5114e622089aa879f05f470e8ded1afe05bc05980ab00a20f3c2db85b31c06147429c8751047605fc0c18d6f01421a843a786f3170e07e45d28af7158a11045c8834305ee0e6a5c3c1f9170d35be32d865d0bc202cc0558d6f170a0f1c7094d6f8cb619742f080b301560f2c1e28e09171d1d460c183cf1c3a02cc2db85390a3a05f46f68d7f02de01440bf818115d639045b68b7508820f2c3428340879f05f470e8ded1afe01440618e41079e060c5828b79168a2dd40bf8aeb01ba38b46b743cf9c3a37b40618e410ea2381c1e483ce9c0f05f470e8ded1afe030c720816f00a20284351873f0dce05fc1718e0715ce0b0c5704e0782fa38746f68d7f018639040b7805101421a8c39f86e705160b923a8c17d1c3a37b46bf816f00a237ec0bf818315f22ea43a880a10d461cfc3738e0705c1110e05980ab00a22e3c699839b170a0bdc19e43cf879e392221ec0dd092a15c42b681490286130c26282c10952110c21e8d029c930f340c183509c7734cc5c74d6f82de38ec05086a10e9e1bcc5b78d6f1a660a1c5b68e47888236ca556c74f155936466c88b89078a2e4a722cb7503162baa721c94916dd3906708823b168938760bf8e1c9c7f2d9c2988b5c9c7b2c0c6fb8b129c770f1c1e58b6f1c7334cc5b64e379c6e091c1248b2c9c6f2d041228b7886a30d445c74e35892a2d7a719cb4d092a2912718c575135d38be05f80c115d217445784e1d9c3a079c5724e2d892a38ae2ba8a4a9bef02cc6fb4e2985860b8a372c6e51c35389e0c78d9e9c3b079c70e4e258aea2d12711c1291ae138860cf82c3042a081270fc183162138760c18b39021636a459686070bf60a9c0be8afd0ca6181470e8b29058625ec4da849510fe2ccc0868d3308c626aa70ec1831672042c6d48b2d0c0e17ec153817d15fa02cc0558653042600ac1cd8b33092a0a2c4c84e1b85860b826e7c0ab0ca6066c0cf8dce9c3310cc26a84c89c2f2d5c1088b269c2b01440324e139c122e02708c241046e2d62707c0b3078a0f245c28ba91c1b14e42db4163806200cc55a8163159d382e1248b569c130fec1cb4d6f816602bc0558b6f1a660e6c5b6802b05ee11046b781da9c0f0a2c5bc4e058a3a0752701c0b30a6616da700c3cf0ea137fe39f86e69bfb2d641488ae88dab1c7436a4b1b8b9a16ba128c653163609445a14dfb9bf62c52108c1a70421113602d818b089a04726fdc2c316ad1ba60b9806b0dd1))) (q (ReplayFast.packedGroup 6 0x39460f28b609c9f2d7c6e2c1e516650e3e24a810b1c9e042c32f865b0cba39442d985b7071e01dc1cb839b003e0c1405a8dc507710e3e72885b70b660e3c24a8b6f1d160bbc32d865d0bc214cc6d44e519c5a0e3c24a83e107ba2e047458e50871f1254085838f1c9f0f5c2d983ff1c5f0f5c2d985d10b963a3a3cdc65300ea084c00e8e88871f042c32f865d071e01dc1ee83970736007c717438f8f3609041c7849502ea38b403580511cde2e2c06e80c10782028434e869f0d421d743af874f0e021ae436786f30d8e050472785b30b6e16e428e8ea3170238345998291033e073a727cb8b078202b405880a907c22e047028e7d04091e6e24a8e031c9e01dc1ee801f07350e3e24a8e2d02161974329805b071e0f5c2d985d11d123a1c5a68b5f01aa02d40388abf046208643cd4e8780ee3a1c1cb4e898cba194c03a820f042602d40d38e88871f016c716810b0cbe196c32e8e4f04823a4403b8d3307ba0e5c1cd80b50b6616dc1ce802b002e0bdc18283b9011603242f085330ab2071c1c78ea5965e3a860f28b5c871f0e3c59181df16693a4624a817500d601445c580c10782028434e86a10eba1d3c38086f31d4216cc2db85b90a3a3a8c5c08e0d0a623a42751c3c1018201441f884bf06813a860358495171603040ba805107820284350874f0de61a7c3af86cf0d72016c08580ad01520f845c08e05040a39f40a080d900123a7e19d8e9588660472702c0510336002c0cf833d1c0a2cca73ec1550cbe197410a8e7d011e025402483b29cfb197c32e8653076a2afc03e89a49c5b38b474a8b7505de07d45b24e2d9cfa0f5c08585b31c5a0ffe03b839707360ffc74ec01f01693a3e5af81f9172139f632e8e2d00ee0f741cb865f07360c141dc801f1d1d38b6716849516de0bbc0fa8b5e9c5b125432982c31cfa007400c801f0162084c7164e9b85da3a6614c81e716713a5e1778b649d2b194c1618b531d2701d4592c22f04262ce40d381df16493a465c881eb16653a3e085865b0b6602d42db8dc581923712745c10b0ca62dbc17682991d053a1e1ff80b49d07079c5994e7d892a194c1618e7d05be01d41178213034e3a1c7414e89819608d2743c65300ea084c01583dd07353a0e1ab8b329cfb0b0c24a810b066e393c06a83d70d0e2d3403b80b49c9f1254085865f0cba380c03b83dd072e0e6c717c3050772387606380b49c07194c5a68dad80ea0f3e11783ce8d0f0f5c30185fb00ea08bc2d985b70b9615021c7c06b01820e3a1e7c2131666069c1abc1df1641042e059817d021602fc05c80c106ae2c0c5588b0d1292377472743578216030405c80bf1c3a02cc329818103060f3c1d486870e0a380c1ab8b75171e2ea41618e3086af1a1c32989b51c0602cc70e810b017e03041e787050d0e02e41d48183030205fc2fd860505862bac5bc8b6f0aea0d5c22e8dad16e50d5e0c0810b01820f3c70182c316e20d5c5b64e039c3a042c06083cf0d0e060c0bf8ded16922b9c5a98b4f1c06287c21b8e7c9c07387408580c1079e37b40c1817f169e2d242fd860506ae1172382c5b31c1a2d742e88b828d0f042c05c80c101660f3c1d48183030205fc70e8ded0bf6194c302844305be38bc1618687171e1c1422e8b8d086e26aa382c3cf0166042c05c80c107521a1c5c5835717011a1e1e781830166387408580bf017203043438e691bda0b7c0c08443058605fc7178653092a15d45c28705173a04ac43e4705821603040c18357172d1a1e2d98e0d1c062e0a1e7c183030205fc08580c1017238746f686530d0e0f3c7058e790e09389e5d4844115f11c1630285fb066e118c5ba8aeb16f22dc455d844112921c1450d4e0b8c0a17ec19b84631c150f3e30281830bf605fc19b84630302042c06080b9017e38746f68e0f1c5e38d41618e831c4e12541e78b649d0714e473acac312922e5a29cc6530a71390e56389491735389e7288b8e879f38746f6810b017203040c18e0f030238d4161817f1c5e0374343809b02fa35fc17e849517522b0c2ba83cf1c4e2c9271acb7516e22aec24a8e429c5f39bc557894915e1383e5a98ab7169e12544a48b4c8d0f18140c185fb02fe0cdc23181810216030405f8e1d1bda02cc32985b31c5e1a043438e350ba237bc7078b649c6b194c5b88b970586383e22089a88d0f042c05f80b30b66060c05c86871c07174455c8b65129238d2343c10b016638747018183066e030405c80ab00c22e5c560849517160e5c1d583788d032d0c2e88b4e879f014401a819d0d02082a085ce1d02fa02cc08583cf161234cc7068e4e879f042c1e7817d1c3a37b46bf816f0166014473a817f0302060c7328e0f01421a7c351875f0e7e1ae436786fb0e363a247068e8702863a0c3434e879d1234cc7458e871d0203740a482c31d1b38ac5b74e8795f23a1c5bc4e8b8c962a145a28dc115ce2d4c5ab80dd0292292c16a843c9d132bb45a48b6d1d0f0374742c2c302913a0e0a1814501ba0b0c5754e8195d62bbc73fcd6f1c9139f61ab8b509cf7194c73cc2c3136939de35380a09ceb042c1e7817d1c3a37b46bf816f016601440c081830886399416f8e0f01421a8c39f86e71c5139ce1618e718ca6384a737caf5092a2bba734cba9092a1d1a733caf907922bba731cded169238347314e659cca09041218b6d1c1a) (q (ReplayFast.packedGroup 6 0xc0405c80c11c4638d2180c5cb071e0f3c17385a916f2090c03b8e0102ea01ac02880a10d3a1a84352875d0e9e1c7434987010de61d0424780c316b2110c2d28b71060238d22d2c5bf0b4e1692247c38f1c0201ac0ba85cb079e16a45bc824300a20284350874f0de61a743ae8701021638a42478b7d1a66194c4e083ff0b4f01dc02884930b3e2a22249c07700a226f2247c10b1c5201ac0ba8243091e124c16282bd0b4e2df61778b708b4f34cc1ff805101421a743ae87010d421d3c37980770b4e149c29285bb15130fc41f684bf073a0cec17b83988b7717d42fd864b0cb6167c2dd8d030c22185453e8d531421169e02880a10d421d3c37986a50e3a1d0432585a705de2a222d4c17500d60b0c2d4865300c621fa543c3fd016926f6716834105ee12fc72e83988b5338041208e44860308641e88e61164d0b9e1e782e7060202fc05c80c11c6a0bbc5be43018b960e3c1738b79048617ec1e78d330c06151403b8e0102ea01ac085805101421a843a786c71ad63a941808e0f07a20e6c00f85d486033804035817516f2090c02880a10d4a1c743a086a10e9e1bcc34e875d0e02123c249864b0ca63a5c2948ea3137a16a40f2857d058a0af454383009d2f07d45954d6b871e38042e582e716f217ec1e78d330c0615143298d6b137a0ffc748c5291cb135ae035817504860144050848f09260b1415e8e591ad60ffa72cc2ef165935ae352871d0e821a843a786c70de6090c08580510c96194c0cf85290b4e073c6b58a889c5301dc7144e0f8486042c0288653166a2dc40cf852905da0a1c0e743ff85de2db2173c38f0bf60f3c69986030a8a172c0ba806b0216194c161824105ce26f44e0859f138a0ffc72c80c11c1d39667008e4487ff0f441ff4e43860a03241dc42e785ce02e40608e4285cf2d041208e0100a20284351873f0dce0b9a714c3d101ae227e74e839a8b970e3c2e5889f1bda388c5a24a71965a23f60f28b58913f36b41c785cb16f20f3c44f88fd1c6e08f412382ef165523f603b8653042600ac1cc839d07360f440d3820f042a17ec69986030a8a38040ba806b00a2028434e875d0d262c9c53883ab044623f2707cb350a522e0a5bcc14716f136b60f38b2896fb3a3c4a48b6091fb197c32d865d0ca60ee42ee808d11fa04f44e089bd0b3e2712482cb410fe707945b445cb879e0e3c44f85cb1bda0b7c247849305cb37b4700806b02ea014470480a10d461cfc37382e505c737b470482e285cb37b4700806b02ea014470480a10d4a1c743a086a30e7e1b9c350874f0de62d5c542864b05820aec2d3851d00ba07660ec828705c9169e2d487f30b4d227e03b810b0ca602dc05f80b90182383c109801d016a0f445b082231581172e1c782dd1c6e17ec1e78d330c06151403b8e0102ea01ac028865b0cba194c050869d0eba1a4c2e5889f041e084c10a802b034e0e6c1cc83d1073a241409e89c1137a167c4e285dd044629c4593c031010524161ce821500a2028434e875d0d2617ec30185450cb619740428a71044602342ee88fd920a24042cf88fc94e32ad40ef8ab2913f0e3c700806b02ea0b7471b805101421a9438e87410d421d3c37985fb079e34cc3018545091e124c325865305be2a14594852914e226f42d382c105761fce2be830180a238b41a083011cb1172e03b806b0216194c5ab820f0426085401581a707322c9c1ce889f006a020c56342e785120b9a1e7c3cf071e12540858b7d0b9636b45a6865305861fd43f985d581aa02d22e5c38f092a2e4c5be8b4d04860f3c700817500d6014405485cb014202fc05c8b5f157e0bbc5b782c30baa097c11481f1164117561e98b810ca617545658b910a3e26f22e5c38f092a2df45a685cb1b5b2dbc0f38e231665172e351873f0dce172a5bec49516f90f3e24a838f02160f3c5be8b4d1d0601746d68b6f1c470bbc0614dad97162e4c32d865d0ca60b0c3fa80b501a617745af85bf13892df63298dac879f12545c580c1071e2e4c700817500d6042c028865307ca0cdc1e78b4d0486028435086a30e9e1cfc35886e716fa110c176828703ce2ccc14c8e231cdd2df624a85cb9726090c0ba8e28879f02b424a8653079d0e3e085838f0b9601dc69983dd072e0e6c5c2839d05ee2df45cb8e8780ee0f741cd801f1b333a1c2d94b7d877e03042d985b70b7214741f68d0b1c59172e5be83d7071e16cc2e885cb16ca07e45d24b7d871e2e5c085865316fa36645a98e9102e6360474d8b749d272d940f28b389d2316dc28e838f171e3a4c5ba8e971d2234361de80511a193a4e2db851d077a030403580510482028434f86a10ebe1d3c35c86cf0de635bc7168e91970a38342988b3903d62e92716c051067936661c786531d252df61c78b8f172e042c32980ad01520f845c28d9916ea0bb45928b5316fa3a646c04b7d871e2e3c17e83bd018238b403580511d2e0cf428e85af0b723a441de80a10d3a1a7c3ae875f0e021b3c5be4e97971e0ef4060806b00a21bcc3a786a101423a4611b8e969b330e3c1f08b8505fa02a405683bd018238b4035805102e62c945a9824101421a7434f86a10eba1d7c3a787010d9e1bcc19e851d0b5e16e45bec3ed073a0e141cf83a304122df456182151b312c963298b249d1f02fc05c8ab89d172d0c0f28b289d131c041f64e7d966a) (ReplayFast.packedGroup 6 0x12642d68e4505fe0e3c5c0845715dd16b608584cf09aa38342db85ad16ba14cc5c344998216068c269843300a22e2424c844b01ba04440958ba28b5b092c38285b30b720fc217fc2e70216068c26784d509a610cc2e5824100d605cc02880a10d421d3c358869f0ebe1b3c34e875d0e020b0c25e8e45033e082c1c2838f09320bfc54485ad0b7234742008a8b9b462bc2544c1e503d638fa24ccb8908ae2be21c7c17300d60e3a17fc1a300a2028434e875d0e020b7408586070bf6194c17f838d1712017c22b8b21054e2be414887c4871b16cc2e885cd03d62e6217fc10b0346133c26a83ea83470f7c1f18b888343172c120806b02e6014405086a10e9e1bcc34f875f05860b9c25e810b0c96385c7398a8b0342134c219833b0d9e1ae4035800900160bfc0a0820b040a128c16c856f093106862e5824100d605cc02880a10d3e1d7c3678e171ce6068402e859d0d421d3c37982c305ce0f545c58e05040a08540d189c516bd068e02e806b02e6014405086a30e7e1b9c350874f0de61a7c3af86b90d3a1d743808a89015201ac004814102aa097c2dc8e9d1a5d068670b85cb048201ac0b9805101421a7c3af86fb0d9e1ae4741859d0bf60cdc3018545058609040b9806b0c96194c24b84911ade15d41c6820b137608242c78007033e068c0d0852702822a0c7034e1785ce196c32e8e9b1cba385c5c983e30b6638bc753c5b70a66178272ece9b1cba393a74dc5cb048201ac0b9805101421a743ae870105ce042c74d8e1717260f8c2d98e2f099e16e45c58e9d89aa0fc270bc05d0b960904035817300a20284350874f0de61a7c3af86cf0d721a743ae870105860b9c08586531ade385c6868e0f067614741ce8385074610cc72987ef0412134c10a80a907c6024c5634e9b866e0b9c30185fb1cba2e4c1f18e998b6616dc73ac5cd0a8139762e5824100d605cc02880a10d421d3c379869f0ebe1b3c35c869d0eba1c0416182e71ade385c08580511c1e0cec1c284330416134c0cf83e31681385e08580511c2e38661ea83e31735383e028833b1c320faa2e5c17305ce01ac32985cb00ee0f6c1cd802b1c1e084c03b83db0216133c1cb83811b820efc1fc8b4e9c1f0f6c03b839b0056194c1098e0e9cab014419d4e0f82160f6c26784d500ee0e6c17b8397073a0e040288dc11c6a1bbc379875d0e9e1c0435083eb01422d3c7438e088b970b9c2e58e0f07860f24728cd091715383e2e5824902e60b9c035810b00a2028435086a30e9e1cfc37986b10dce383c6f68b4d03b22d2422b83df15ce134c06e8433089604440958b5083b30bf40ec8e358216014470b41d99bda017412483d5169e343428e81d89c1f172c124817305ce1fcc09d8e0f05ce05cc124806b00a20284350874f0d6238d4722c10b00a22cbc22b83df15ca134c06e8433089604440958b369c6b01d4085865d0ca6083c109801d034e08d475083df1c39383e12481730603393c03583011c1e2caa70bc4d308660cea707c0750ca6084c0d381ee86030bf402880a10d421d3c379810b0a5234341a1843309a60f54728413b80ea01ac02880a105ce042c32982110446083c1098215003a066c09d8b2106022e02590c3df1567034c05a43018d3e1d7c33b869d0eba1a4c0358051163e2af401a8300827701ac02880a10d3e1d7c33b869d0eba1a4c559803503be2ccc55a82fd02752ace34f875f0cee1a743ae869300d601445908ab305fa00c409dc13b00fd1fce124806b02e6014405086a10e9e1bcc0858b4d16521fcc5a4845707be383c57347f38216014417e8529068634342198b4f07aa134a2e5c2e70b962d5c03a822f1682354c3f94e0f89a6037414884331b65354e5ab8075045e2d040ef8e168b9705cc035810b00a20f8c26784d51aa637b470685b31692377c2dc85cb0dde1bcc3ae874f0e021a841f880a104761a026a9c10b07c6123c6b58d531bbe1e6c7454ddf9bbe2e045a483bd0d0e2e0a6efc337078a0efc5a68687171535ae11d82451655354e085848f02e601ac02880a10d421d3c37985cb1d4a0f8c269843302e601ac22b879b16520e3c573479b8cb619742d985b70a621e6c2f045cb82160f8c269843300a2377c701448f87c6134c219817300d6180c2fd824b0b6616dc2e6854100be115c06980b500ea2d34594868115ce09141de838f81ba0e0e1488db285cf0e3c1738383091e1fb45ba83cf879e172a3f6cd5300d605cc16187ec9aa702e40608e74938b196c32e865307ce16fc2ee89c48fdb34cc5d48b85079a090c02880a10d421d3c37986c70fda1a8c39f86e705c52a2672a8e2c8fdb2ea41218b85079a042c02886030bf6194c59c8545033e14a40e787ed06820a1c148843302422bd2247c2e707062d4c03b8b2487070e3c1738ba9171e0e0c05f80b916ca2b0c1778b750446123a4dec5450b5314a44dd4383871e0b9c5c7838316ea16a42e5ce23167116a617383cf85de0f3a1c1c38f05ce2ea41c18ded091f39cc5a94383871e0b9c5d483c900d605cc028824901421a7c3af86cf16720e0c5a985750586067c105438385ce2ce41c78ba9079201ac0b98051049202841c183cf83ca2d921c1c0750d3e1d7c33b869d0eba1a4c173806b00a2194c111820f04262b0c10a819b00620c06593807f070604ee09d800c85cf0e3c2e582e70b52)))) (q (q (ReplayFast.packedGroup 6 0x343e08585fb0ca618147068b6d05da0a64685c48108bd269606482e7021604ec26784d509a610cc00f89a516f20f0c68582ef03423a9422b8d0f1a3a05c40f28ae49a3b16fc1e1806b00a237c2687c06b026e2cac6bc8ae901ba0a346d94d0b9c6e2df606482e7021604ec2698433003e01ac0288a7b96da115c2258aeb16e603740b8812b138b02846c38110934b0b9c09d839307ce0324353c65b0cba16cc2db85318bc2151c29883ff1c7d0e4e08584d310fa0d342db40c985ce04ec00f80c907261a9c4d280c309c9269617387078b6e14cc6e646a78726032409d801f05ce01ac02886a716f20f3416281a10de61d3c35080a1027e34242fd83370c06151459a85291b291c0e1fc83968dd70bdc17e85bb17151a9e19b813b092d13966848b70892f180c2fd85b30b6e0ea62af854087270324173810b0276133c26a84d30866007c0358051077e0e4c6f6852716f2030c5a28b59048616fc1f887070dd61a9c050813f13890e4e1df80c905ce042c09d84cf09aa134c219801f00d601442728b7903420ea409f80a1092e0e4a1d4c5fb066e180c2a283a889cb014429340c985ce007c06485ca89230a6417642479bda133c26985fb0ca618145a78b4509ca0bb414c845e8193042c173813b099e0bfc00f8491003e014409d82e70216134c21984cf09aa091c2938b79077e01ac32982fd06761bbc379875d0e9e1c0435083eb07460e1406480a1027e1fbc34ac0d31c2d03266f68243156e21040648e168a4f0efc2d985b70b7214742934247803e0b9c12385cb9a122df2162c3cd066e042c269843300a20b1417b82fd0b76369c1a045bb80ee0e6a162c3cd1c69091e00f8337027621f45bc8e9100a204ec173810b09a610cc26784d5003e0cdc43e8b79058a0e4c1e685fb0c06151403582471b29149e1a08d0b07e10e4e1e683370d3a1a843ae874f0e021bcc1f5833b06820e7417b83931b4d0b1600f8337027621f45bc83cd05ce042c26784d509a610cc035805105fa0cec37786f30eba1d3c38086a107d60e146878247827e02841238e588277007c17383df07c604ec5b682c516ba030c1ffc1e5165d0b1600f82e707be0ffc09dc01f05ce0f8c1ea813b16e20b145b080c30a4b079459a42c5803e0b9c1ea8b7d0277007c17383e316f20f6c1ea865b0cba04ec16285dd0a4a030c5b78b590aea16fc53d452585ce0f8c162801f16f204ec12183db077601ac02886531c9e15d424b80a1027e270224bc6a10e9e1bcc34e875d0e02014417e8d0d067614a42198b2b099216fc74e42c5803e0b9c1ed8491058a007c17383e316f239c409d42c585ce0f6c00f82c509230bbc5b742c5877601ac00f82e707c62de409d824300a204fc05086a10e9e1bcc34e875d0e020af4162849709220bf4686833b0a4a149c21984c909aa16ec1f8413b85ce0f8c00f813b0b9637b40618b448b970b9c1f1813b003e2de41ed83df0776180c2fd85451d160c0409f83a99b2a14a44e28b2a86030c040d0c23d048e2caa09dc01f027637b41d4413b803e0b9c1f18b7907b60f7c1ea86030bf6151409d86950342172c00f82ef1575068632f865d00f20e8c1da81a08d2b369c6ca41a18ca6269209dc01f05ce0eec035813f027a0684040813b0b97088c1d4c2ef168904ee00f82e707c62de41ed83bb156e04ec55a41a1803e0b9c1f18b7907b60eec5a68b330277091c09d408180620bf41d180810d2e1a543a7875f0de61c0c707401f85ce042c00f80b7017e02e40608e051a3a0b0c703807103420eac70b83a91a12172a6d1c2910aea25e22e5c3ab05ba12f430385fb0ca62e0c5c58da315162cd402f82a7052216b44bc857517350eae1ea83df17050686173801f017203047038071017e381468e82c3016e042c03083370b96133c70b81a112920e5c1d584e706ed385e02e80b48b970b9c1ed85ca9c0f342456041a1866e21f46848b8b173615d40d04e059a122d8268ecd0915132b041118b4e937b2d5c1118ac690fb180c2fd8e988b97007c06080b9017e0b9c1ea8e1917162d8456082231ce62d3a0d0c3370c0617ec32989bd1669007e173810b03420e0469983db099e172c43e801f05fe2a245c6c65b0cba0f9c1e18b950e8d007e03b82e707b60e6c699810b003e2cbc5c685ad1d412e3669983810e8e0f0c544487d8b960b9c08581a107b6133c32d865d079a0efc43e8b8d05fe3a1c5cacea70b652e3603b83db0736007c08584cf072e16b41fc8e7c90fb01dc17383db0216133c1cb83f91735172e173810b03420f6c26784d509a610cc03b839b060a0bdc1cb839d1a66172c120817300d60144050869d0d421d743a786930e021bcc72a8b7b006e0bfc5ae83eb0752086404142ff80ee0e6c182801f072e197471480b5019234520d0c5cb05860b9c08581a107760bfc43e8b8108ae2e347068b93078639425c6caef05ba181c2fd865316660a9c5c3c29112f521f617385cb03420bfc16183bd070e042c1dd84d3097a042c3298a890896342443e8a8b02562e52544cd09170516b630185fb0b6616dc5908e7485ff0f141df8e508343172c120817305ce01ac085805101421a843a786b103420bfc7398b8108ae0f7c57784d301ba10cc225811102562e3217fc1a10b960904035817300a20284350874f0d621a743ae870105ce042c0d184d30866) (q (ReplayFast.packedGroup 6 0x2e6c1d5c0770e050ce61dd83391c022ea41e683c91c76343a19cc3bb10fa16cc69985d1172e0f1c5c542c582e6050c00f806b0216014419c83ab091e38dc05086a10e9e1bcc3588499058a391419c8143075605cc03580510216007c2478e3701421a843a786f30d62126416284d3086612f41c78d091515126608584d3086601444d284988757007c30185fb07aa0f7c1f18e1907562bdc59a438d84b2083a19cc143003e042c19c838d166a035c40d8393903a02d21c6c14306720e341c9805f113f007c0858d1c8727007c08586030bf6151444f8d0e871b16cc2e8838d16690ce60a1801f0ca60e4c71b8a7b06720f4c59a89b505862d3c10881df164529ee0b9806b00a20284351873f0e36007c30185fb066e151453d8b39166a2d042628a45086a147c59b836d167929ee00f889f95c6007c3298e791aa50e4e0b9814300d601441ee83d707c22e2c59a8b8305fa091405086a10e9e1bcc19e83578a3a148c2d785cd1731050e0a1835707760efc1e183bd07261d1a1abc357165a050c00f806b0216014444f84d3072610cc71b8b7914f626b630185fb066e2bda44fc01f00d60f7c1f183db16da2de45b7852905fa343459286f10fe71d7c37d43578286007c085835707760efc1e183bd091e1d1a1abc1730286007c035810b00a20d5c2698433091e38dc050869f0d421d7c3a786b90d9e1bec37986b1135a227c24c8e4500be34cc22b838f1d021fcc06980750169227e08584d30866007c247806b02e6014405086a10e9e1bcc4d6869f0ebe1bec36786b90d3a1d7438084cf09aa2cbc5c483eb073a227c5c08abd80ee0e5a44fc01f00d6227c1d18e49157a088c5a449ad80a22692247c65310fa017c6998b21091e0b0c3f5435782e6050c00f806b00a20f7c1f183db1c6e028434e869f0d421d743af874f0e021bec3798357165e2ccc5a082fd164e383a1abc06b02e60144050869f0ebe1bec36786b90bf60f8c30183df0a8a0f6c058801f06ae2e0458f889f07150d5e035817300a20284350874f0de61a7c3af86b9003e042c3298357058605244d680d900120374294833b1d2a2be21abc06b02e6014405086a10e9e1bcc6a987f30a52084468683568287050c0f38b2c95070f041de835082872a0c0a1801f02162e94687805f1a3b20745594d0f8c0617ec3298b890a8a29144da8a4b1036167c1618a4f04b62d225d2c01f0216194c43e85b300be096c0f38e791651096e3298075041e096c05a4b7d81a60662541c143003e01ac02880ad07762a0c5ba8b6d02ea34cc1f08b6f1c6e2de4050869d0d3e1d743af86930df62c940008b7d1c562d125bec6530446083c55d82150746020a592ce4907162d141d1822315752a0e1dd8143003e01ac085805102e62c9471b80a10d3e1a8c3af873f0d721c6c19c8d3303ce2a0a5bdc69f0ebe1b3c35c817300d61d1c6a98d6f16f52a0e0b983bb00d6192c3298a8316722ccc5a084c5136a292c21982bb087a1be45724b7b8d3e1d7c37d86b902e60eec05480ad003e01ac3a38d5307160b0c1ce839f074605145bf8ac702aa01240484339803e194c59789b505860ce2592c173077602b4035865307ba0f845c08b2f048a028434e869f0eba1d7c34986b90d9e1bec58f838b000235bc5a48223041e2af410a8082963f091405480ad00d60e741cf83a316f62af4111804916923884049489f82e601ac6b783399692077c1088b1e8287007c30185fb066e050c43e854506722cb45718b7886730cdc0a1887d1c6e0efc035810b00a205cc05086a10e9e1bcc4d280d3067201dc44f43398d421d3c379869f0ebe1bec2fd83370c0615141df801f00d60ce47168b251b4e14a41c58b279c920e8c594822315692c96350874f0de60efc00f85fb066e180c2a283391c5a1a7c3af86fb00d62ea45c98b41086a0e2c2918ba3073e2eac1b38b7e86730ce452249a5866e0cec1a082f705fa16ec6d38b9282870cdc00f86030bf6050c5ba8b2d02ea26945bc8af78a8a2b8e2948a44934b0efc00f806b00a20f745b782fd134a343428e85230b5e17345bb49a58de21bcc3af874f0df61a841c580a1074608fc173cabb04462d120a1c3bf066e0f9c035810b00a205cc1738e3707ca02840a184330df201ac0b9805101421a8c39f871b015a007c7368b250422110457181df15c9050e350874f0de61a7c3af86b90d3a1d743808173015202b41df801f00d6042c028833b05ee00241cc8143073a05541f584d503310b9e0b980b1015a0efc035810b00a2194c1738433134a0284120824516722ca4220821315ca009c08e49a585ce10cc1ee83bf02161a7c350875f0e9e1ae437980c91c5a14742d785cd02761be6058869b8c0e17ec14f812085cf0f740b980ad077e01ac0288653047a028412082451c062ca417e8223041e0cec55a82150df20e8c34d8b26847b014434f86a10ebe1d3c35c86f301920cea09dc13b0a462ce42208ae482772e942208af6819305cc00f806b00120bf40a482c31c05007e173801f019202fc06084e505de3812064c2e7027603244d2823d0e0e030a064c0c905ce26946848e7c934b0324173801f0b9508f6173801f09ca032606482e7021604ec26784d3003e26946878b79078634740618b59047a2df268ec2ef003e04ec173810b09a6133c06489a51a1e2de41e18e6516f9) (ReplayFast.packedGroup 6 0x8e61ee83e3028637b41f38001003e01ac028865b0cba2d145a98b43169a08ec17e80a10d3e032411e875f0a3a10d437d85af16a20e2c2f0839f06ce2d1a0a1c33707ce000400f86030bf6196c32e82390bba15140a1817302ea2de452785bf16562d9416e852907b6290c2ba8e4e8287000411c81a100d6042c028865301420c04350874f0d8e050c1768d6d050e36fc74b4143800208e40d081430601068671b81a11ad90c0600080ad0ca60f9c11c8e8b042600ac19b806b00a2028434e875d0e020b741c883e506020e4e0f28b4087230e641ce83ed0b7e241211cc00107c608e40ba8e928473000411c81fd072235d411f8b2a872308e41ee800105ca3a0c035805101421a843a786f30d3e1d7c37d801f05fa34341c8851d05ff1b3410082c485cb079c59542398ca602b4000806b1d16084c0d382e505fe08e40f742ff80020b72172c0ad0ca63a2c107821507ba014405086a10e9e1bcc16e86cd0a3a07946868b3285bb2cac128c1df04a1050e000870314e1000600f810b0496050c02e8ded00020eec0ec82ff1cc61c14700839316f20f2417282dc8727380400f810b0ca6227c16183ab0fd62c8217fc1d907760cdc1e283cb05ba38a46ee8d9085bb2e5c5c582ff099d07661dd83bf07860ef45418747099e383417f8b80800300040ec817305de172c19c41d985de076400081431bda0174125801f02160b7438283cf1cf60e4a1e7cb7116f2035c714849887272d3c172c0d707250b7615d8e7b05832dc41e98b6c848f091c5cd83d317110aee5a783d31691091e1eb83e1170507660008143003e01ac0858653066e076416e82ed050e0a6415d82c1028e0b9406e8681079e134c1238433048636ca160c5b31bba17340fd8b98857707640a1810b0ca60bb414c8287000237b400f806b00a20aec0a382e50d020f3c1ea83db169e2e2c12182c08d030cdc2fd8605097a15b62318ac885cb07640a1810b0ca60bb414c80011bda007c035805115e22b9c714824315de0b0605086910fe61a7a15dc33700d617ec30283e307ae15c42318b4f15e20b1406e84411436080c6d941d98002050c6f6801f00d6042c02882c105ca19e4050869f0ebe1bec2b681d900d601440a18ded00020b04172867905750b9612580510b6616dc6ee86810a3a2dc437582411b110b0600081431bda01ac02882c10ae219e405082e516e20f545ba42e58d3e1d7c37d80010ae2050c6f6801f00d60b943f683d507b638643488b8a8ae30f8c1eb8b96858300040a18ded003e01ac0858051127a19e4050869f0ebe1bec160856d968a2dc45bc8e290d222dba160c06b00a20aee050801f0ca639e4351873f0e361a7c3af86fb0002050c6f6801f00d6042c32586531aa62d3c54284c51c5226d452584c3087e10ec5a682c1057615c42b682fd0716129c681493d8ca60f5c5b88e79169d23b62698d0b099d227e3298b8516a62ea469982c31c622e3a0ecc6a10e9e1bcc34f875f0df61ae40a18ded003e01ac08580510fda134c267843305fe0cec0ec80091d091fb600f806b17522d4c3f68691171d149e085805109a6133c21984d50a4d1bf61d187f68003050c000805d113d000617780008d230bf4724448f8676002417e811315dd0b1632989b4827309640494001800204e40b9833907be2db209cc001028637b4162801f02722d145b68b791a663a3209cc1431bda0b1433c806b00a20284351873f0e361a7c3af86b9000202a400f810b0ca62dec09c8e79087b2d4c1ef8b48827337b402e806b0c96194c26289b51496130c21982c3057613546e08a85087a2b9c08e819901b236aa000c2c5028637b400f806b00a2194c000817306722d145bc83db16de0bf42ba8b25135e1bf409c874f010223b43488abb02ca2b54019812f00c900060a18ded058a19e400f806b00a20284000869f0ebe1bec2478b7516f20f6c5b782fd1649123e0a18ded058a19e4035805101421a8c39f86e70d421d3c379869f0ebe1ae4000805d003e0b9416181490012395a172cded16a60f6c0ecc6a30e7e1b9c350874f0de637b46a981d91699000616280ad0286017400f806b05ca123c000851d03aa06940f88b1c8003014405086a10e9e1bcc34e875d0d1e017471681f105ee000417c8b1d00ca2dac0d2804f025e00b406f8ad4891f12f419b85fb0c0a118c5648aea85cb01ac02880a1003e194c73c86a30e7e1c6c0a1801f098a130c21d84d705c90b160a18ded003e194c1f183e106720b145b68e7916910ce60b9817516e90b160358051091e02840a182c504820ce42d785cd12790ce6120853312790b160a18ded067237b429982c4891f050c6f683dd019214742d785cd091e1c0c49ec1fb16ed1c0e00f8e7a891f0f74064851d067316bc2e682c583f62d52064c6a10e9e1bcc34f875f0d72343471680c916dd050e177801f02860b145b88339077637746e4848f1c710ce60a182c5067213962728b748673050c1628b7101ae007c0858175067237745bc848f16da017c699849996de02d403a8e25102d123e5bc89ad16590ce60a182c516e22cb4035805107a20f4c1eb8b6f16da38dc5bc82fd0a523622162c143003e042c30385fb058a0eec19c848f09320eac6998457054e399c49e8db50ba30a444c843ab8776042c2678d9107562e0a24cc3bb0216133c19b83cd1b22))) (q (q (ReplayFast.packedGroup 6 0x41f1814307760bec1a98afd048a018c28e85230b5e1734589417b85f60d4c000810b0ca605ec582807302a6006c55980011ba22c1432980730216054c0708ad502462b346b2805107760f741f183e116de2dd41808b6c82f70bec1a980010216194c16e817b07572c340ecc07302a6006c559417b85f60d4c16e8001021605ec0ec8e0d161201cc34a41d985f60d4c16e80011aca197c32e887d1a660764039807116160ed41c287fc83b30bec1a982dd10fa34cc02f817b0b660764120806d0002042c02885ad02862a0c050869d0eba1c0474185b905f60d4c0008d65070a0fb20bdc2fb06a60b742d985b90b6e14740ec824100da000402883bf0a4e050c050817b0d3a1a843ae874f0e021bcc75183ed16222e3c1ce8073072d0d4e000810b01720304560815f16190b7600083e302860f841ee83bb016202b40ec824100da0bec08580510ca60284350874f0d620b741c88353161a15c40e5815315e2036407083938882396c56d43918002042c02886531612072c0a98aed004e03640708ad70246043c1abc28703a50d4e000810b00a2194c0bd8b0b171e072c0a98aef01b203842208e5b15b10b760ec806d048200041f1814307760144050869f0ebe19dc1f083dd015a0bec1a982e5166a0b745c5435380da00046b2810b00a2194c5848b2f1702054c0cf838901b20384006803315ad0b9600083e302860f741dd80ad0216194c0bd8b0b171e2ccc11ec1cb02a62bbc06c82911c8d076617d800102160b9411e8ded169e2c040ec80730d2a000458081cb15ce194c039810b02a6038456881230066359402883dd07c60f841178b5304a20c061c480658882019419d86ff0d1d0bee1eb8ddc834300040858653160a2d1403981a0847b042c11e887d0b66017c12d8dac847b0b9400080ad07ba0f8c1f0823d04a208bc0a1824505b90b9605c80c115110b7603783bb0002014405086a10e9e1bcc0bd8b0d0ae20d5c0e58ac515e10946000810b0ca62c240d08b48847b0004085865315fa0684594422f8002042c3298b0b169a068636d815282f700046b283850191050e0bb817b15ea072c58840c980de014403180a10a3a1a742d7875d0b723a22031c05100de1a14686401f965a2de430185fb0a8a2db42948a428003007c0008063114500060008143034203240a380c3045e07946da40c98286000408580610192254c7438d091af62d7c1e38b6481930004064814307762d840a48524845f19fc5b4414383ea050a101cdb7168106860008b16828700040a181a101860b920d0c0c900022d844a981fb16cd050e064800116c2007c035805116b205cc0d08b690492028434f875f0d721b3c37d814316ba19ec1018ded1cfe2d0a101cb69003e196c32e820306b21762101ca4b0c0617ec527859f06b214f4522414380022d640b981a1003e0fc46f68142834303240008b6107ae007c08586530342080c5ae41a180022d640b980c916c20cdc343814382862d0a064c00107ce03241dd83bf07860ef43a38b8d0d4d04de161829112e903260fa80c9000208f411780c31ada3a940d0806b026e042c0288b2b04a202840ba8d7908ae2d92128c69f0ebe1bec1288d3316be007c0358e4905f607ac5ad835316cd08be1f380010cb6197411e85dd003e08bc0a2823d05ba37b433c806b00a2007c06483e70002196c32e85dd045e0e440b980a10d3e1d7c36786b9026e0c021c8cb7916da2d142df8d33079d0c065ab8dfb07210b76117801f047a0f9c000865b0cba17741c9422f8002007c180800100ea08bc59581fd04a108f606483e7000207d45ae83e11c1a1a9a101c79b05b903261f38001003e180c2fd865b0cba0cdc11e85dd0192030c6b68545028a2b8c59540c987ce000432d865d047a177400f848f1bda0c0406481730755032611e848f1bda19e400f800107ce196c32e85dd06020324035805101421a7434f875d0ebe1c0437d820316f22d142df869110320fb47308b6e840708f42478ded0cf201ac02880a10d3e1d7c36786b9003e00041f3865b0cba1774180820305860e42247c001047a007c1f3865b0cba17741f88393828a0e4a1f8c3370bf6180c2a28b2b15c62da211ec0c907ce000432d865d1b8d052632d865d1729050e03580510002384405086a10e9e1bcc34f875f0d7207f400f810b0ca637bc3f4814901b2002406e833b1d2a2ba2064c3e70002007c32d865d028637b406480c30bba0c0411e817306722de45a283db0b7e0f3e5b78575148d08f600f8001028637b406480c307ce196c32e85dd060219e4035805101421a7c3af86b90d9e08f41c882c3075705145bc4391803e01ac32981491362001c12782048603194c16ecdef136908f61f3865b0cba17745a1820396ae05162df8a4e8193050c085865307c6032419c84911b0103261ee83e3028637b419b8001003e042c02885fb0ca6181406482ed050e0a642318145047a08dc11c8a1b040626a211ec00100d6014405086a10e9e1bcc358848f03ea08e65b2844115d1051619b8b53169a2b9c17e86af08821ad46fc833a81930f741f18143015202c405683e70002007c03580510cb6197411c8e1101421a7434f80c90eba1d7c28e87010d7216bc72985b90bc20fc41f6839d047a2e3c5ba83a305862b0c0a28155012108f626c870316e62dbc1cf836716d5) (ReplayFast.packedGroup 6 0x112c21f8ba30d5a1d7435480f7083e07ac6ac8b7e8527194c039810b02a6038406c81cb00023594028806f079215d45948ad115ce048c148810f0d661cfc35180a101720a3e0af8ab6840700040a1865300e6042c0a980e101b2072c0288b57175210fc0368e010d661cfc35183e5014100de0328e37006a000408580510ca6080c269843305760e0403b839707360e74015802905ee0c146ad8b07162a2bf46d28037079a0d0c37786f10dee1d743af871d0dda19dc365831b0632084c0008d650afe13bc54080510c9635fc580819f1b7e00340f581df05260a3c2078da0857700d4085820309a6133c19b80650bf6181409d81cb1a15080e2fd80650c060cdc2a28e37006a000408580510286080c1c08077073600a417b8d5b162a36941e6833d10721bcc3a786a1014202e41a989491561080e03280350216080c0ec82ba87cb02e41c142bb8bf6180c19b85450002042c5868b1515fa05ec06b852900ea20dc05a420380ca00040a18e37006a042c0ec80c1066e36440008b1515fa2c2c294806283b3194c0ec417b8002393201ac03502f602c40328ded048e072c32980ad0216054c01386070bf6080a123c0011aca042c5868b151c521a320bdc001006a09440a180ad00ca359408586531c6e05ec12382b90396054c01380d901c2084c15d857507ca34cc7148b8287cb123c1a983d317010ae658683d31611094605680011aca042c32983d51c320f6c5868b8b02a615d40138213169d05ee2fd80650c060cdc2a280350002042c302817b1c522e6c5868b35172e14a40e58af108c61104517417b8002050c0328e37015a359408586070bf6194c09d81cb02a60a9c01380d901c2084c24780b902f60e0c2ba815f157d05ee2fd8603066e151415f82b8827700046b28b1515fa05ec3464035877602c405680650002042c0288653018204ec1288143092237b470480350396054c01380d901c2076c1f283811a6637045768ad700da048c050849383a61a841438aac87cb0f9c1a583e48923000409d82510286019471b849084a302c405680011aca042c0d18b2107b609442ba8b80892303041dd80ad0216014432980350396054c01380d901c2084c24783811a6637045978aed15ae01b414881231af9123e1dd80011aca014421d806d01421a843a786b1087e15d45998aef07222b6221fc05115f22b7c1c88b4088770eec056805100c208bc5948ae700de0a440508d871b7900d606083bb015a00046b280510ca62c2458a8d330d1a2c2c1088223041e01bc57d8ab1042a028401a83a31b36020a1f8c0c1077602b40288063045e0fae5778ad9079f01b401981231bc104ee30385fb00ca04ec0e580850162194c056810b0787054c01382038542074a042c653015a042c0a980270426038406c81cb0002359430385fb054e02141ed8203075705dc57c8aef05c715d457342039c1203041dd80011aca014417182bf00da0284350874f0d62080c028852915f22b7c1c8c2911b750b8e19b85fb0c06151406083bb00c62ccc09cc24915dd02160e586070bf60a9c19b86030a8a194c056810b02a6009c1098e0901b200a46b3815501820f9c1dd80011aca01440a183e507320e7417181391c1601b4050869d0eba1a4c38083ed058a08040428a450b3e0e0e0af8ac685c70cdc2fd86030a8a2ea459c8af50a52092209cce09018200046b2805102720afc03680a10d3a1a843ae874f0e021bcc1f585a7097e2be41c18b40857f2d5c2948b2882730cdc2fd86030a8a38240608051057201b409c42b996522b9c124c291133504ee06083bb00023594028864b15022c54124813b1bda35fc580868d0ae615bc1ed81431622028434e86a10d461d743a7873f0e021bcc373871b0b4e0b8c26184c505720afc26b843f0876340a09dc001162a0cdc6b286030bf6151457e852907221a341ed813b14890e46000817b8422077c57d413b80022c5457e8529066e17ec3018545049203041f383bb00a2050c1f28b11107204e6050869d0d421d743a787010de6124a032c0010216194c17d835302722c14039815300362acc0008dd1160a194c039810b02a6038456a8123159a01441dd83dd07c60f845b78b7516da0bf4032413985f60004085865302720eac09c817b05f6000416e8391027616ca1c8c1390b66042c43e805f1a810b7632f865d00e601c403b8ab1076a1bf4585413b80ba042c6a0413982f60bec00085fb0c0a0f8c1f0813b02722c342b881cb0ada2bc209dc00107c6050c1f083bb016202b417d8353021601443298251161201b412081cb02a6028457680d901c21a8456b874f02461ac4087839105222cba09cc00107c60f841ee817b0bf6181409c8b0b171e072c2b68aee827304ec6f6800107c6050c1dd80b1015a0bec1a9810b00a2194c09c81cb02a6009c06c80e103b6147468680630dea090439f8b5315ce2b44359823d8882396a0edc6070bf60a840ed4139827637b400083e302860eec05480ad05f60d4c58082410192018c1ce839f074614745838ab10b5e012409c413b80020f8c0a183dd077602b417d83530216194c09d8b33045e2c2c5c7824500da08f209dc00107c6050c1dd80ad0216194c16e81cb02a6009c109813b04820c061228b2882770bf403782fb06a6014403180a10a3a1a842d7874f0b9a1bcc09d833a85bb)) (q (ReplayFast.packedGroup 6 0x3840318b6f1a660e6c1cc8b6d07760f741e883db073a0684109867916f22dd4036817902c60282031c001006e3744582865300e6042c0a980e115aa048c06c801b004e00d411d8d6500de018c5968ded168a07642ba8b79013202140bc8b75013f0f8c383408580a20214050409987760f147068b6c810b01442494063806a23f401bc0350002042c028803700ee34cc031805d1bda076404080850132027c0a183db09a6133c2dd8397048e10cc17b839d03962c0c5848b1509d20cec58686ef08c20522042cd3300ee0e04000810b00a217ec32d865d0ca6181404287470cf62c246e080bf0396054c036802907360e641dd83d107b60e740508b830bba0d44231869d0b7e05143ae8a350e0212fc1f740859a6601dc08580510bf6194c30280c9010a359c0a9823b00520364070839b07320eec1e883db073a118c07b810f02c602840368069051d058e028869d0d421d743a787010d6205245788393172d05262df83ec821f01445ab8af9079e2b7a07bc155000235945b28ae904722b4c5a185390066048c03682011b7224cc0468ab8810b0004085805116062b846bf8b15017e0f34050869d0d421a943ae874f0e3a1c043798741010a16ec17b833b086611042698b1081930004085805103962c0c6bf8b15017e0f34050869d0d421a943ae874f0e3a1c043798741010a16ec01482f71d3d02160008b15079a2c0c05f865b0cba0f441ed8b0d0bba2c442d28144810301741ee8d990291018e01a80371a660e0403183ff0cf5018e01a803700c634cc03b810b0c0e17ec32986050276072c0a982a700520e6c04283d107b62bc459a8b9708c60a44032c4411315018e000810b07ba16ec0148d5b021d00de0008d65006e018c6f6817b03960eac01b80631bda05ec32980730216054c07080350476072c704808100a201945778ad9169a00cc091806d019202841dd8b8d1c022e2c6848b8e819301443d24065806e018c6f6817b0ca601cc085815301c200d411d81cb1c120144037806502c60282032c0011aca37b415d80510d3a1d7434780c90aea019456840c98d3a1d74347805100ca2b7a031c081006e00d4000810b0cbe196c32e8653027601cc0e5815301c2018c0bb814315d22be45768aef07be134c684815f0896177457883b5155e2bcc2df83a31bd62212031c0350102018c6e2867a80c700dc71b8035010204ec03981cb0476194c0858153004e03640708063019203dc0b1c3c7079219d207bcd97042a01bc32980730216054c07080d91ace055411d81cb00a2028434e86a10eba1d3c34986b101ee07940b1807f156a08940f740f780a22ba456983911655032632980730216054c07080d91ace05540e5829301ee080a040c037006a00046b281db1bda05ec0e5823b075605ec32980730216054c07081cb1c120cdc6c8805103f202041f58b4c8103042c0e583370bf618144768e0900a201bc050869d0eba1a3c0008d650396194c039810b02a603846b3815507aa094406480810aea0e0a0fcc17b0ca601cc085815301c203640e583371b2200046b2805103f201bc05086a10e9e1ac415d823d0aea389c72d8ade847b0144568823d16a50aee1718af883f301445a68aef15b22e3c0368123088227120edc337006e00d4000813b0396076c0a18247010a09420edc035006e38dc09d865300e6042c0a980e101b2009c2fd81cb04760cdc302806311da00dc71b8035027601cc0e5823b0ca6042c0a9802701b2038403183371b22014415d80a10d421d3c35881f9006e00d471b813b0396194c039810b02a6036411d83371b2207940ed42bb8c0a17ec19b84630c0615140378b9315de2e3c6d384411019076e5af8dfd15d208e40378db280c7194c109848e806f00d4000810b006e018c0ed805d0292383458480730ba9076e0318037006a042c329813b00e6054c00d810b0cb619742db85b3016a03542984063806e00d4085865303b601cc0a9801b00c617540a44063806e018a123c001021617ec30288ed028508ee085815f1d1d07e65728acf1b62396a0edc037006a000458181db0b6e14cc0fc8b1283b700d409dc001021f2c0c0f28afc80c70cdc24b4037806a000408580510ca602b405883bb07ae0f8c1f08353028600dc0e58153004e0364070821303b2018c5ae8b8115da2b5c037812301421a843a786b103ca043c1ab8b2e80c700d432980ad021600dc0a980270426076407081cb00020f8c0a183d70162018c0ed851d0a6604ea0ecce111c822d0a09dc3f1173207e45b040c986a601445688ae700cb00cc72f4063806a0f5c73e8e4f05fa0eec01a8d6b00020f8c0a183d706a6014432980ad021600dc0a980270426072c06c80e1087601b405086a10e9e1bcc6b283f105ca0cec28e82ff047100de00083e302860f5c1a983e1077602a4056805116062c2c5868b09047601bc0648063073a0e7c1d1851d160e2ac40248093042a1b3201ac0011aca042c028865300ca00d45828dd116f201cc0a98acd0052038456a8123006e01b4121857516de0e6c1dd83d107b60d4c5ba81791bc100de0d0803580ca042c32f865d006a00dc6f681d9048e05ec1f38077072e0e6c7218e16806f00d4000810b0ca600dc09d80771a660e6c584802902a504ee03280350216076409d40f78216134c57c8adf16822e240bb80330246) (ReplayFast.packedGroup 6 0x854111821103fa34646ef808110fa02a4329807504260074042c01500cd020e32e865f076a39bc5788aaf0746274a040c001006e2a82032c027003a181c2fd829f023500de0008a9715462a54546824500760e8c05e802f9bea020a00fc6030bf6194c0178035019205cc0b8833916de2cb45a28b7915d6115c2ba854516da007c294813f137500d601b8b0502ee050c01a8ae0806f05cc0b8833915d600d622b8084805f00d46bf86070bf600dc15380650192020406c802f16de2cb45bc8aeb0aea0a3406e819f00aa000454e8337131e110c1ef84d30866044c359873f0d92073c290835f16ed00be30385fb054e194c161802f16662e1c577402f8c0e17ec1538035066e0b0c05f80cf005e0a2408540f79cf601ee24a8e6f05222ce2017c2c30ca61f0c3e2897512f20e1c24a82bb0aea0e2406e8b411752068c0cf84d308660e3c08986b30d621cfc3a7867d0da61aec0068205028200bc03d821502aa023c56340d98102019430385fb006e0a9c301854501b22dbc5968b6d16f22bac29485751b5d03662fd80650c06151404080c90c0e00dc1538653058603645998aef1726369c148897681b3020403280c90c0e17ec01b82a7013203dc1ea80d881ef17ec30288ec81b30b0c05f865301ee03644ba40f78bf6180c2a280f702170a2c57240f78ca60a445768af9057616a206cc5fb0c06151432f865d0ca625e44bb8575070a2d045c489710a460ecc1b58baa817f00043298a971522368c555408180ca032430385fb006e0a9c01a800115322d145a68b2915ce2d5c14883c901020cdc04e83df09a610cc1c7835b00022a6432f865d169e02f455b80bf06aa0eca05fc03d00e2033c048816510d1027616f89908103180c2fd8b490a8a0afc4cd40658c0e17ec01b82a70002197c32e82fb01021cf45828b0b15262bf45708b0d00b2033c148806507c202d4038809d05b9019657e8ae1052217ec30280851612118c0328b10810300dc04080d900be0cdc1f085b7017e0d3426940bf85f6181c2fd82a70cbe197405f80cf016a01c41da80f716de110c5b886fd157503de32982c30f8a1fac3f787e71cde0e141488b3281b3181c2fd82a70c0a021423180bf01b22dbc5968b6d16ea2bac2208495051a262206cc6050bf6021423182fb0ca60b0c1628e6f01b22ccc5c08b8f052211044b940d98c0a17ec231865f0cba194c737849516722e14148897912e60e1421c8971173a0da41d940bf8c0e17ec15380010ca62a5c5488a9d099a04da040c2fb0c0e17ec15380010cbe197454c8b45169a2ca45738059019e0a4404083e1016a01c43ed87cf013b0ed41c287c681032b9c2fd8605010a2d242318b53088212544c44037806e020406480bf00b6181c2fd809c81330b0c3298e1301322ea2064ce4b0e7902fe00086030bf6194c54b8a9d15422aac1618575135e133422b85450b522a7a040c08110fa16dc1a680be8103016c00086070bf6020404e8a9281030f8c01b805b006a17d430385fb0ca603240408b7516720b0c14f811b0512036406f886f0dd22b7414080ed12ad032602d80010c0e17ec550809d853e046c0098d5e81030eec01b805b1afe125404e875f0e32020405f84330982135468d8d931abd02fe02d869a813b12541f083bb05f6016c37d808101322dc45b682fd07160e8c0318aba8133125473d4081892a00043298e79153900de02d80351afe000454c8b4d16022ca402a803716ae0f2404c809d014202040008a991602016c32f865b16a6027c6af8d9306b60d742758d1a813b2d345ab83c91652015435086a30e9e1cfc379871b017e02745a940bf80022a645a68b5707922c0424a809f09861314451846f06ba2d4204cc00115322d345ab83c91652015402d80350132028405f80819a1202045a740c38b7a266205fcb53013e0d2437c409f8c0617ec5a48545057e38ca04ccb5707922ca402a86a10d461d3c39f86f30e3602641e48495098a10cc37c409d88ae134c5a4843305fa0afc1a14099887a0bf415f833c806f000454c80cf00b600dc43e85b7016a00841a6811c806f2d3417d8b4f077a2ca402a8001153200d46bf83e307c200dc0508081817a2adc031c03d1b8500de5a68b4905fa2c045a98495077a000454c8d7f0d3e1d7c37d838b073e0e8c5a38ab70086370a01ac035048208fc596403586022d12000c03505de0004031803502160202000c03500c6042c6f68099006e057c450800104aa375c10b400180c600d401b80c302160264039805d1ace194c1768193016a0f8c14c800115d205e45b24099806a018c085865305da0a646f680011b0605ec177809e810b0f8c43e4001806a042c0008063006e020604080c2800300d4000808505de08ea000c03500c6042c32982ed053237b404c80bf1ace372c0aa803702be22840648001049a0952000c09d000235945698b43157200cc09181ff1b710326574823715cd02fe01a8001160208dc4b4409980c6042c329805d00a202640398d6702a6036401b8193016a0eec05f80a100da01bc11740bf806a042c32982ed050e0144350874f0d622d8c01a810b0ca60bb414c80611b0a2ba204cc001006e3792042c0bf006a00044b4406380c6072c6d4803480c704ec01bc2ef006b000408580510ca600d401b8b0516b2374403981cb02a608ec013802901b2))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0648198803f0914035819f0586082c367875f0dc605cc00f409d80da05cc161809d028103263398cfe818705cc02a82911ae100f601e80591b8502860c184e70331027e02f834e813b082c3c586bc813307d45f0408183c60202041c66305e902060f38bf280f70a241458c5080df0bbc006406780022a441468a9680cb010469b40438eba1ada006c65b05ea010c02e800d039601cc30385fb0ca605f41e14043801a01cc329817d02a6009c02186530425010e329800d00e605f40a980130036034c0e586070bf60a9c000804300ce2a72021c65300e605f40a980130036359c0ae80d302be37640e580670002197c32e8a9715422a445478a99052215d40928aab10e60bec1c283b510e1003658b8043001a37b406480011526020c589808103e62bea021c043001a2c5c0008a9d01020174066865d1bda019404e823280872c5c006805d00de37b40218099010219740328233007a34d2032c0d300ba181c2fd825f00ca005400881d303aa0a840bf807a813300045508e731555010e069800d1bda01740008a99013a00346f68ab700022a645a6865f0bea181c32e8081163209fc032803f1b26010c5688b47076e055c13e83a5119501ee2af8acb1c2d01be069800d00ba00040378099154101be00680d300ba01bc03d80998132027601e80668133020c0698ded00ba181c2fd865d010208cc12f8065002a00440e981d505422b2c042c17f0169020602e868280f70b0c03d82c300e2020c00080d30bea17ec32d86530102190c70b83e3099a26cc15b8878810714cc58d407b80020bec55180d30cbe19743298a8d076a0e8c3f389a3099a060c1f18e1680df0bec0068ded00ba000432f865d15322d3c0378015007e010401e8d930a32010c0ea8ad116320ed455b8b470a660e8c0ab8b550a02236a037c0011bda2a64032c0d300ba019a01bc1a5038d00d61a6845e805f0eb4105400d801a2c5a00fc2891c35003600086070bf6194c302801f015605bc0068b0516162a4c57e806f00aa091401a80c9162a0844111820f07922bec5588215007600dc01780bd161a387c25e817f06de0a9c5708b0f08ba0a4421b898a806f000454983a507462c1c1b28b0c806b092c71e81e915f90036000800d006a2a745968037168a084458e835f03c22dda01bc035006e2de400f8b2d16de000454e800d0c0e180c2fd857502fe0a9c575835f0a7a2ddc2908dae806f00d400f8df716ee07a45964035801a007c05580010c0e180c2fd8035006e2a845998b9300ca0a9c577829100f60d7c29e8b9106b6148404180c3171501ee32982c312f500de00f81830c0e17ec03282a7006a003419b801f02de02ac329808503fa0844111820f042a00dc1ad8001152e2a4426685d0806f0cdc03586030bf600dc1af853d00f5021604c82c301ee021204ccb2915ce0a4404e40858ca625e44ba85751cd100d600f816f016602ac2db85b30a3a00d45998055048a05fc57782910106067c0e786c70e9e1b92041c653071a2d3201ac01f016616cc0558653071a007c0c186070bf6019415382fb001a0cdc00f8035010302cc2d982fb031e096473540358cbe197404183b501020b0c145803481032d3c5948ab705be0e8c148897e806b194c4bc8975070a25c2006c06b003e02cc68c887d1b2200d45b78b2d16f22db46e782fd0a5205fc57580dd010215d45a282e704222c7401d800d0cee1d7c3788ac50ea102060bf8aeb0c0e17ec1538b2d016621f45bc8b6d0a52180c2a28dae806b17ec00f80b310fa180c2a28607013e007c0c1801f016621f405380af0156194c04c8081006a0214109409f96662e4c6d3817f054e04e2032c17f003d00d604f8b52803f000432f865d0ca6007c03a82230426007401a80a116162a4c57e8b151562033c05a8065066e035c1af834b05720ed458983a30a42279a032c0a1006a2c5457e8b050c0e180c2fd8545161214a403282a704922b82050c0350ca6007c03a8213003a000432d865d01b22a745bc80cf016a028419b8b2101ae0d7c22182c10bae2ddc2de8a4e8143007c0fe80d905ce084458e803b165a015401a8dc916f22dbc0358e370ca601d4109819b16da0bf4294806515d603740b8800d0cee1d7c34f86f101422b1405e84e481b301ac01a8653003e01d4109801d041e0854111821103fa181c2fd865b0cba05cc06c83371642035c08780cf00ca02d4153834b06be175c03d8b9116662e4c5c585bd0a4229d203dc65b0cba175c32f83b50106048c085807b0522293c59a85bd1679042e085899d0b3e267a091cb4105222e6c4de8e69074625fa087c001006e2a8206bc0d707a602d201bc00115560f2454b8055006d042e4c68997070a260206cc653003e01d4109801d0422088c1078215006a01ac0b980d9019e021206ccd911a32000455080370102035c05fc3d501690196329801f00ea019410940818bf6180c2a28001152e2aac54f84cd15c500d6329801f00ea084c111865f0c0e17ec32e860505f60ed404083e307c200d45888b09160a2c2c57e8b0d156201941d182a715c2118c148844112f900d600f808107c20f8c32e865f04460bec1da865300ea084c0fe85fb0c0a00d45b78b7105ce2dd45b6806507461254575846308822742040c65300ea084c00e825b0b6500d6035803505f6007c03a8653041e) (q (ReplayFast.packedGroup 6 0x10c5fd402f8132002c0cf8055000e007c0288bcd177604cc605802f02aa0bbc020402f81a6028460682ef02ea0f040178bfa80a30264005806500f20264005803f80ca00f4177823f006200ec6178297193500ee0cf81dd0281007e604806503ba3272005c01f17c22ccc59880070132002c06080b9198630940978c3b0eaa0114116807a8017001c00f8be1026a33140948c51013204bc61d80df089a331c0bf811d089e32fc1e58c7d02ea10cc028820900da09040178e77001637e418d402f80da0904161802e803f0264067803f013201946498c3b18fa067401e8c25069e0822003c099000e00ec05b801f00fe2fbc06080b919be30ac5a68b4b03be325c6cf804702d2018c085407f803e00ec003803d185602f466f81e906e2339203dc0cb0215007e0cd803b000e007c5e6803d184202f464481e906e2323200fc09905de007a031c22d046d007e00f8007033e00ec04d8de7006700cc5fd401f800e067c04c803b0136007c02080650062036c04e81dd193501065fd82a5177500c60ee8c38803f05540cf801f00f600c45d78c2f049a077402081408063367c031803080f7067c0b9807f033e367c0628215040e1b446c5807b018603da03fcc2f00fe30720b9c19f17f62f1403fc2c30186374c105403b83360264177803a80d7099c698403b813200ec5f78c8700d6001c02a8cd9048a05cc0f48ce506d60dc466d8cdf06be0dcc66e8ce105f20efc6c78d77063601fc21a851d0a52338c67383e30b9a16c201dc03b0337079c003414198460d3c61c410b85e6199a01dc09905de00ea07bc1dd189100ee04c80d3000e026401d80f5979a019403cc1dd18ed00ee003809901ea08fc0cf801f00762fec161834f0216082a01dc23f007601e414d8c9a80f3067c1a780651bce30e200fc079047e067c0ab801f17f603dc021c2c30416010c369401f803e379c61f410b8da62eec021cdff008503d6003823f033e01b402a80f517f62ebc161817300e2082c3688d9d1b1637cc06183bb178a021602d808481eb001c11f819f00da015402c803d185e0b0c0b9820b0da236746c58df301860eec60e817f016a072c3b9407b84363182019c2c302e60a24170403183ba2f4a003c09905de042c5f08033184a02e40188ca118fa32cc03d80070d1e385203dcc7d1942042c5f08033184a02e40188e1502ae30ec659868f0dc2010e12d828701b201ea019c0430132042c5f08ca118fa05040b28c3b0066082406d8007013a1aa40cd819d01ea324c13d82da808702640858be102aa010a0a0c10b17c20264021cd9f03e2324a003c2c30482010c10e8141000e082a16dc0470452070a0a0c2c302e60502085cc7d013200f46128ca11bce30ec085820985de32ca085c1570072036c12082c302e60d3c0a0819b033a1aec35f8c9305b61b5402080f5021608221abc47d0826191204cc0991952020404c8ca903ba326414dc04104990a5e0ab803a84a30a6c14b860e80d301a407a82db0d2d02660f1809884370a34128403b843600ea0b5c4b7041d026663e80991941032e065816b075e02421a9c6dd05250d460d481c686070c0c04f433987a6027a11bc3b1012503361fd85e08177349419c403b807606740348699040d026611b8351184a086405d8099019a379c61d8157007201a4349821d040e06741a48c92860f0c24183860e86a300f404c42f185e2199a01fc03f1ac10d3e0ab82a4869301046b040c9808a059406442e185c2082a152c0db01390a7614e860105490b863698dff05c10276120809c80af015c6df43438ce215721a0c00109990cfe30c8d12867b19342bc433b8c9a15da19cc6130a0d05060358140840f01b4103433780ae0cfa03fc057067901a6034807e8637015c19d431980ae0d020e7c055039d044e02981128223014c08843018c2a109217fc6150845082e036820a858f194416342fd8c2a1082104c06d04110bee309850885cf184c28142e58c261412171c7570e690b7e3ab872a854f1d9415342dd8eca1b0216dc74f0d550b36392872285971c9438842c98e4a1b12162c7490e6d0b063a4872c85031db414042bf8eda1ce215dc76d0e6109fe38e827e85731dac32c42a78ec61962149c7610cb10a3e3b48658850b1d9c32c42838e9a17c2140c74b0be109fe36f82da84b70b0c0b9824105c1094606e80531ad1093602c8d5e849318bc23f42478cd2351211ec6190c8d08ee30c8648812f01c404b409380e2024a11cc61b0a2908be30f828283a701740e9422580ee0e52111c0770731075e02e81d683ab01740ea421380ea084a106c0750419085e32982ca84231864320420f8c3a10b208dc05b0235048602d8120812301c4048408f80e2023a04ac0710129047e02d811e823b016c08e42058c36144a101c61b0a3507fe30d851683fb187421841f98c3a10aa0f7c61d085d078630f828083b7187c14241d98c32190a0e5c6530599068e32982c8829b01cc0a6414b80e6052a0a8c07302a106861c0806e82f7187c695417780022aaa0b7c001154d058e0008aa482bf0004551415380022a820a4c001153d05160008a9a8287000454c413f80022a5a09dc001152104e60008a8c826f0004549412380022a72087c0011551018e02d80628217085413d81c281ef2eec0ab8bae81b305fc06bc05b1ac5032606380710122) (ReplayFast.packedGroup 6 0x1c7a06ec17101ba044a11fc3110c1d073e11f81ce86d7013419a842906f90d3e2ed86610bbd0a0e24084eb0506100a19dc05b023a008405a415b80fa0b640ad433988260be631b860e85e70dec19c837e85871224322428f8b5e051a005c4f3001509e631b84588467167c278833a84130c84198802c82b7056c36183008093012404b403d800e0bcc17c834f0cda00f43ec82090faa09e4276858500e201d414b82e7036606dc11987b10b3634c43e38601062e351c24487ca84f3001c17982f9069e00f410487d50b0a1f641c8866d0e521d0c05582ed05ea092c2e14209800e1f641c8866d0c321fd4328836f00e201d42cc82ab0fb608c433387b10afa092c24d861705a20a3a01ec83b0fea099400382f305f20d3c30c802303a619441b2836f015a01c401080750c5207341618599055616c4104823304f20b1c285860f08120dac2cf84f1167e00f21b5c2a90f710b0e0e6800705e60be41a7802303a608241b584ed09e220aa104c00706ca02b42d887f505e60be41a7802303a60b74055802500ea18bc04f82ed070e18fc16188410412167c65342c3989e32ec6588cb50b3e10e4407420980e60b0c1048813188210e463d438780ea01cc6528c83058632e21b5c1cd0cda0b1c6a3836706da122c24483870b360dac15687750f061de41f4831719790e1e0e6862900e201d411981b306d60a5c39382bb0a56167c156878c86d70ab43c3434f86ca211217cc00706ca0dac2b582ab069e0be21b5c38706d50e5616f87448723167c3ed436b85e6008c0e987f5015601d403988350fc207346528c8305860bb465c435f8a9e20d2179c00706ca2114179854f10750bce003836506be18b41b5855705e50d7e2a3800706ca0b1c1af836b90860abc3ef435f8aae151c163800705e71f842a9882f05560bca1aec62d058f19b40ec42ab80e201d42cc81bf046509262ba8cae800f1fd43f280070f5a06543cc83930156207409e82ed06be01d40398c7905123212122c4ad01de0d4a005c55b0409001e00383871091001e336838f0fca19b41ca80070016092430c865106de1e7c40387ff05a60aac12284750ef90aae2bd871506d50916252861504890926336807100e612e4124816d01fe1df415587b480170e54336800b071e1e5a005c007072a19b41c987e505ba0e3c05680ab00e620142658396800f0e441c987e505ba02b405180750732126c25d839d080e0d74003800b0f42205440c87f704020fa462d828d1945002e05680a3080e01dc16387a30f521e741f483850016330a163c26500ee01d410082c718b20a3465042c784020b4c24a82c6800f02b4051840700ee01d40398823102e001c41e87fb092a0fa4621828d18fd0e763368395073a15a40ec43998cda0e541ce81d90c320dbc33383990156174c17682f4873b18bc40943998cda02ac05182ed04be0bd21cac39907290e6e1cd8c1f073e306a1cdc3a3074a31a21cac7e508660e4c16e80ad01560bb4268807500e60e541cd82c30f2a043462e439b98c60a3465b4399903a12fc4134397827a0e56622828d19010e4e01181d2872302ac0518198848b091426e438f890605021c6c48b1a8d0e2e16582fc871312ec1da436b8b1e0daa1c3c2af0fc90e0e3058d3086cb01c403a825906c900d63198034817b12c423d80bc86e313bc172436f815601dc176800c86d7160c3fd4369881a0bfa1a9c40b08d60bfa163c65100ea01cc1638aff06a50d962ca8230851f18ec147435f84022102036c06d06790d761ae883d0b121e9a1aec57d0b061ea21adc35b0b0a15fc41e435b905615f4416434f855e0acc3d842f98fc20bce15487bc850b1a2c17f407b80f60a12170c6110c7a1d4c39482a70bd60b9216ec0ab0042046a16dc1ad03a90b160c080b4857300a4116841702050a961528bf703ce32b2152c1f703c607d45f342978b0a081a149c34500590a0e02d805f08b5091616682b88483014c4e24237809e00b2116c4f9043b18d4307421b815216ca045c2570b36022c118420b85d209bc0d142098516314a103c4ed05c9077e205846705fd067625881f8833718c42b181098cd20762082c109002604120bec2dd0e4105d60fc8609040905ce3368666829716442f041418c5e351a07bc49d09b903d613482ce819f1c2c39482e70bde0bf2065c5650409031613481e0818718dc23140c18c6e0a8205fc32d03f902f6209820e816f12140fc409d8ce6026e30f866681331c8426d407f865a34ea03dc70d05fd01e627b84f5005901b615f829280c717cc3334055890a13aa028cde30c79010e13481a2808303fc0ed403f80e2387201ec52b058a0a0a01dc18301aa02fa019c59b076d00c602781c7038a00ac07f8334805f03840be815d0295007e0e281c704d60782005c28d18d9001e04c80071942002c0f38bee801701940ee8c96800f002c0f38007003e379c5e6401f807e001e005809901ea002c0038099003e0bbc017803300ca00f401d8043006100be177836f0065007e04c82ef005e0264005801f017a00cc032804103ba308a020c00b007a00ca01fc00b01320bbc6f38032805f00bc0f3800a805f002c11f819f000e02640178041007e2f341778032807f00fc61a836f0266322a021c13319d500be04c800b047e067c01780419bce01045e64033847e067c019404185de))) (q (q (ReplayFast.packedGroup 6 0x15841ae423d8ac208f223fc70d0e89118e53c858912991186252849d13f1115e22b89e90b1e252a22dc3050445115e2c385891245114e31a84fb0c1d113e2278a3b094623d2227c49d095223ba028c61100a111362c884f30ab20812225c44b11be129c47a444b895e12a44ec4447888e129c25488da888f275425788f0888b11144ed84af11ed111625384a911c1110e2b48108888324ac24e892c82a716540a9438b87161cba21fc40d08162872044c4bb0111031e24f84a51479023e063808e887b03bc436412b84de082c174863102560a7a21dc631053d10e631a82a2886f18cc1a684588863011c04b423f861e08fa217c559084200741b48688885315fc214442d84de0ba410b442b885616342c58922885725042c789dc8853160c2c0891e8123011c048442591ce12bc4e64423862213f2210c4f30ab208e220fc6330a75106e329826f0459103e206840b14310ffe32684ef0afe0b9669282e487e318cc2a243d18b760f441dc40998e2e02621f7c2b710d90fb620c802c87d7077429543e585961cba1f0c32b00150f7615083d5830a039c0a643cf87ba16ca1e5c0f301e2214a1e4c41b0c1d0f1e06f82a28187106c08b80c2877f19c41df41738c3205ca1e2c59f1419054e12c8152878715f453543c18ea618f21dfc25905e90ef62368888867329e42c28a6882b712b40ad415985aa0562121c61d067103362c980cc80af090c02b40b7896202da00dc4bb00350ed60bf811c846715f411942978a920a5a0efc4a503bd0ec60008d22867f19ac19f41878ca60544014814f016616ec0c3800c824f14bc0934095818e02521d7c26f053d0eb623e81f88757152c0da858d040d06960d281d6874b182c2a041cf8c1a0a8a0c6c3e3031a133a0cfc19f039d0e7647582d513550e5e1cb839d0b0e16144ee439d872e299c2c589e8872f15f42c0857f13bd0e46258820e86df189c3128a76826704cc5da43698c6a13cc29d42e788a6355a106c58505f60e542e141ad834e071a0acc4a302b1068627d802c82a719c42ee4131859e0bb2095c1ad0419049e2fe85f70c061824089c1b103a904465de812918650436235846f08e2280a058c58b05cd02be102860903dd02960d0815280bf30241d28bb080bb127c1b440038dea35dc6968d8f0006044202dc4f30471016630485fd08bd00762a185fd0a7d006e2cd808d0771003e00d848900b619b4007839903b218b41df8771073a007402e81e703f6334a00ec05d00b2044c5f2400f801e016c3bb8781003612942a384650ad2159c2b0878f0f0a1e240f882970e5e0b3426e400f803602c4057805d00b2120c2b38561001e13445f2400f80b602c40578059001e00741cb81dd048e1344095405b80b6091c15887be80b7006c244805b00be159c00d854708ca120c2b4856107820f0c098840b024e161415687d70c4e078c0ee82970e4e1ca43898743088a14a42e1405f8036120c1de80b1015e132a02dc66d003602941f3805f00b20e64241848906f20c5400d846500b60764310862d077e0dbc1de8113021a148c0948c72821b1f5c400882110161294205810d0721044e02d80591792305c146811286df017c02d8059180a04a463542638c5e0b1a00dc3ad0036017402c81eb9826079c667401b80be017400d82470cda351c0a083ab075a18b43bd8397075e07ac21c8cc0848f18c41b7412b83922f5200dcd49014a0f9c02f8059003618bc316837d078e0eac1cb401b9a9219b4108801b076215841da812b078104c63ee81cd106504ae31783c4824f1f4c0e688288037151c02f805b0036003c1e3845f078a10240838127048e15842b38262824f017402d8059024e2f040988c30824f017402c812b024e2ee2131c7710ede1e3c3c287890efe185c1318585036e13b410386290c9e35521e3c05f00ba016c007801d0ace07241e383c90ede1e140db8c47087232421e4c00f003a072402e805b08de1f443db881f021a06dc62343c7801e00740e4805d00b601643bd87b3101206dc5e7812b188d0f1602f805b0826117a1d8c561072e0ec423a83c3900207343e443c18f9a073440543bf816202bc31784d083d7017402d8c55076a07ac2b08c72876b0e5c23783b18fa207344104397872e1dc21d7c05f00b601646098bc908723012052c0a500be017402d8059075a116c1d78c1317922f94602828d087235243e643af814a0eb402d805f08b601740f38ccf1982315421c8810875b02c405784ce87570eac05880af00b604a409a8c710cda050426843ab816202bc02d80590cda05042688c13025a2f22089c5230fad02961da86690f26122405780b1090613441de83ad08ca186402f8399075607643008113075e0ec42e4805902de02bc05281990cce059c0f08386876b1e4c05780b1090613441d6848908ca0ed41cc83ab02271f5c41088011016102c08943bd80ba016c02c8be5025231521dac0b100be017428e85b50762334c660851f19a90ec61d88cf50a4233da1d8c5230a5233f21d7c05f00ba33ec679852319990eb602d805906da31bc0948c10875702c402f805d0c5a07642a186690b650e7602f805d00b631ac1468cc0873318c4163411389c2044c69e4397839a1e221c8c4471a860bf21c3c387055a0aa43b743878ee20ac43d7436f80ba016c13382a282e313cc2a041138e26) (ReplayFast.packedGroup 6 0x1d603a87f9093a1fda03ac4a1094e205200cc2b3003101c600880230391001e003806b004601d400881c7000e35440848075014601dc0388011015a35843388591013600341778138821302ac05180210022059c0cc84b1020502b600c8557056e1e4203ac0750031001e07a8019000e01d61b282ab00ea155c41640758aaa0062039c315075900664248019015a00942a384e904c6027a00ec1b1040206dc36b401983f6007400c854700e62124318810880e7151c1cc835e803b00640ec854706d200740ec80190a8e0da40a5824b0522186c0088075004601cc2c8844d0842173c18a81b306ca070c1cc842d04ce20fc3d587f103c2160c10081b101d6050c36c8667043a1c3424d842708120c04401414b852200742108365002201d401181c3033603d441f87f10f5608040fb8bea826319c40a5401d815a16ca00cc54703a60064011813104ed006605680ab0032028c0038365072616cc00e41d3852201d40398547007a074c167435f86be210a16ec0f5000d074e16e86010a3d04c60e980ab00ea01cc1d2813085bb02b42db802303ae148429182dc874b18041d241d983b20a4605180111ac107660ec83d90a8e0a441cc8834852307642a3854b073220ba0ecc3d903b2151c14882dd0a46147e163883485bb02b42db802303ae01dc5f080750bae2fa428f883085231804055807500e604c442082dd0046075c05680750b6e0a442eb85231075175e5ec857517d10a4601181d700ee2fec5e28be10bae0a443ec43d989d2212207ac07500e603d20ecc3d9109201cc5e5807517da01dc60180ad0156151c31681d887b320ec1ec854b105d0f660398bcb00ea2fb403b8c03015a02ac2a385f303b3076433586690b66133c60383d90aea205a2f9c0ad004618c42db81d70a43301c2908bde898f165c102442b91ce129447a43c1898e0a0a14ac4050bc10866314842a835f1a240e981af1a6106c61698218819f033c1e040978c1e15140d8829503a5011602280968be309ac69845eb8b3206fc02d4383870600b22efc0bd096211ec02681f88bbb0f8c2d945db81b2345c0de806a83df12e40f745298bae3324677852919f1175e2eb8cbf0a3e332a2ebc5230a4233c224ac4950aa215542ab8a60892b1254535854f14c512562a5855314e50e4e1c980b487b3301424a8c02830f061c09b418b890a0e420c2c18b1a0d046e06f8d8d0235039e073818486170f64185809e8bab071401b830584ce012c0f04225860a08922e8c0df023d04860c481208b9b18cc1a6854481ef12fc07b45cb89621004337805485c3184c17085e70bca0b922e4c0ff1aa114ae295885d08e621622dec92f127e11d4432452b88f211dc49645278a56149a10fc61f043d16ee3008d308b6b12dc1dc455d85aa0a9a261c937098505a60b48666801f003c15987be801f1e4c2da855d001d16d615887ba8b630a1431e45ad8b2a19c412c85d88a7f0cb400543b5811a14fa15cc0df0769014e01582b88007014c001426d84da0782206c4a3081a03bc17f86c302b102ce05985b2876f01c403b83b68b53045c02c4573822e0a8a1c1c5630705136631a854086df18dc26c425786de095a116c1c10ae5087e133822c8433080410f4139828a086409c4099893a02622d3c64f0ca226d21e4c6330791095603b85a6830b061408e42199a42095410c8142822304440978125178d169e182802c87df0acc1f745a58c1a07822c0c2a3053e062408e44e18c360be430d838309c1107620e80e503c115de2bb895485f3099c17c45739a0a15bc2b942bf8c6a158c30741b7857e0cf2063c1b7018d15e615180e90c1d15de53e8201138d15ce07c81e0870718dc1e44239870608e22b8c0f9005915be135826d0059158e138856288a311442b6c4490c1d158e139802c869f16dc1a7455d904a206c25f88108ab302341c442a5854a07ec0fb81e917b5150e318854281c7038c072860e8a8709cc14f453f897600ca12bc623145d021e043825704610f7e1ef837c8a7311c44474531942622dc2358a328a5714ac234847710b514ae494847110b1149e497893108d62192292cde706ed146e3008d468a330d34240837a871b19ac1c645179aaa0a5a28ac4b9041d144e45284711441142e2368479112d14263128a2a8a0f18cc30781a189f20682282c70905fd114e229802c8a0711c445443718afe0dc2280c41904590dc631e8d0106e113f623b84691129031e0638a0489a3134452e41b7894a12744fe41b5836a06dc48444e98a8e0d721a9c1e101d60d4a273c4a50881139627886290b3e10ae0e6852a87e70fcc5434429885210aa1ffc61307fd138620c8d0489bb0adc45a43db87b62af226dc24f0b85136620c860e89af070411744d38956275a268c59f14ad08961ed8224899b13cc20f40cb8b22032a265c4f303fd107e1a6841e898b18d426244218b221082262c34d0a81087630d84f30439130e69984588983281423c889284eb129424f8a3a834709d40d14499893a27ea24bc11d0539124e278859f067909de0398075039509d613a8277005905b6039807102d91046327864d14910f461e883b6875b104c1d642b5856a219a04cc4bf0132104222bc4570b02160c2be8924892312445238583127512462be85891271118e23185830afa25421d7c2e9075d0f862cb83e0891f)) (q (ReplayFast.packedGroup 6 0x14f2203c4f30c6a001c2a3834d02e207441e98209090e030a1e9c56f03fd03562a383a707a613dc1f080d487a70f4c1eb836881ab0354203444d8802113227bc3ef074e13dc2a882b7115d13de6a88591060a01ac0dd84f701be0a5431a842f0b620bac03444f7800e151c10480790409045e08b8112825b13dc0ea812c8b9f001c2a385ad8b5a113416283be8b8b34fc07145c185360dea2dec8a508e622322d5c02b002e071a073c0e7053915c625789c88aab12ac4ff43a7874e15542a88a64898b099c03585d5053d0e9e2b882eb074e0fbc1df84c48ae30e9c2d583a70a8e11341f784c58c6a001c2a3806b060a124c2ea81c7034213142b845b1800e02d22d5c00707ed01f647d894500fa278a19dc0a70152133a08ac6350542045419d45a5814a04e22c5c61d082e0afa2b7c29b06f10fde1fb840501690dae1b58378804b005c012450384ce047406f81e089cb04042b744798cca198c2ec446989ca11a4238889288db11b45138479113911b623685028ae3009c138858086830f3c6ad83408a0b09bc174850508590546070815087bb09bc17483dd08590e9e2aa83a68adf03ec01640ef881603ba26ac1d109b112ce25384a5139110661a585b2874f155c536439f89aa16021cdc2eb016907e633281f887171064283432381c2040a123c4170645065e259838a80bf104c283404f873604a4123805f073e0e9c5d7401f809e007a02cc1970169003e0078058861f003c187443d801e10f2291c00f0a450b1600782c48183003c06043ed801e0fb20d0c00f0341141e00785068943003c25041f3801e07ca229c00f08a508de0078236857f003c15f4079801e01e20d1c00f034509560078254845b003c1164499801e12622b1c00f0add1566007856287e7003c1f94209801e0822012c00f004900fe007803e8077003c01d4517801e341205ac00f0169100e0078402805b003c0164417801e105a282c0e705410e2e2cd809a819f13b43138516816312ac18b80cf0bce17a41c580b0874703ac2824323864613821c3c00f01fa15c2123c3a31759003e2ac8247001e0e1a123c559048e1f8c1568792870f35241c345798bca17b42d84239837e166411c456d8b2e1576259809c8ab31e4c15b88468797164c1e54391872208ba29dc2ef054913ae2458d48872318341c840cf8b16033a0f7c0ff0b4a07ba007c4830916003a26bc1e317a11276145828918ad01562588054884b109465c43bd8afa167c2e04211894612720bac2d305aa231a057cca503ce2fc203fc597066612dc05740098ace0cb424482110cc2198c0ba40058bfa17fc244807e80070024002800280b318dc22f80590c0a18341874383890a12c40fe430f86de0e0a086c10d077901a613382a0807300e4034421f861e087a1cdc39b09ae30741d38c6c8307060c27545258802149229cc651138d14d623485388a3f147c46e84a913ad14ae2ad8368884b0a3463242b5884a12b425588de82af0ad448440db942e11d452f406981b6055c03445238c1e078407282368a4314844f0858f128514862c6858b124d103623a840c83ef0fa42e240ed838607dc47480ed12bd147e25384af11e5139e52d847514250b1606a82c4841f12c4107443b820210ea09cc8a10271095e31c825680a7104c2ef4025804a014a26ac2730af10be630f82f889371354273443d8096353a0e7c5ff039d10be2c885ab069610ba1f2c66d0935033e253831708e6033a0a5c4a702950f8e27683e30a920f9421e42958ce209742c8856505290c0e1bf830306f911762c3845c890f13cc2ee853a80f7185403d420f890e083a077c61501dd11661a686330826116228dc4ed04310b161eb82c489fb29dc53f859f14f9035e0c4829901ad13a619580ca89cb27dc23b889c89c312dc0fc417d8a9e1392089c113054503de0ac817d01ed126e28d8d308933099c2704467895222f21f1c46705f90a4e24d849884f30f8c2db41f383e609e408b829289c70b6416a8916874730041d18bfe89af0e6c63344b9802a009c08144a181fa03e40d0449d8ca215721ecc20107b10fb607283ec88a7099c10f8452893707a40e444998392079c0ee8bd68927009c00981c688bb0fa42e0444d8ce2165412c85e0887b0c5c058443b8c1a135a182c30500d503061338d31018206f408b802c88570d340b840ef895a03bc03d410d821a10ac23b847913e110ae086842b14490fe61fc8d148857043423a89f4884f12fc51a43bd877a229c448846711350ef61de84fd11150ef623983bc88430acc43541278c3218c41cc8d4908760a84093856d01cd051e2ee814687b315f424943cb8ce2026a17ec40b062e12ac17e43a5837a04041174275885612b42548a02826b09d424c8a028267166c2ac412d8c1617f414f401d8b12167c278801c8223044409681350265000e001831a872714d40ea435f8442097a042c0d3010908de1838236860334c46a882ab8096040a148c47708f227fa120c52b0b7907de0e1889283e718dc22e41d989760eca0e9c04f06690026120800300120c6a0e4c1c9192a07ec5e741c983e207cc5f341c3879610f4466416d81fe05b20dbc32b098d06c62d98368833716cc29e416d897205b20a5c3e909c50426205846905fd02fe2cb84b706660eda056c32d075900662588485017d001e00380190f81) (ReplayFast.packedGroup 6 0x184c06741218a060482108ca4b120208444e04441849e07da138c27103a91086174821287ab082c21682db07aa0a72190c3210b12161c485440d88e61082155c40d05562362206c2d305aa2322200c2ad11750fce6978abd0625087e07c82670c3e06e41c38237043e0ed2024c0490afa1002058c7830ef21dd40588786840308043a1437d87e60df21efc61f06a10f0e2a98902870b278451f838514d10e9625384a512350cf62a98a78854f154c52642018e760a9c30a85e3141e080419e43a391f2294c51f8a07081a22aa190c90d0b1e260a135c9c30aa626da0ebc55b0bd506960eb81a50be105b6242816d088200ac1358320850306cc14083a303b50c861d28d31037203a217ec1bb00f301e4190410185fa249c2c38950803b093c00e405f8202017a19cc3390afe0f0a181c3df060502ee30980ba85fb163c2c489ec83cb30b45d981e5184d091e080824709c9085e31e87530e161ca41b88207145a279417e8a0a81cf039c10b418b83160eca1fdc59307f60ca42da4461910e224c05888a888b30c7c2724331866214c21c5c38b12a216144a14453890200d2220c10107a50dd61e284a509a20dd2100ca0f0402269a21fc32506f10f1650a83c51421026650289f7013227f221dc6130c2a22321e9c41707a50b9630982e4885710fc03d4427830a0dda159c63d00a21d4c394839f052e0aca02dc41700b5108623b88a8883b294c4558475140d0c1e1a383070b81036e06d88ba8833139c45b43c98ca226e21c5c5890b1a29aa16cca5f14a212fc51b424985b20b4c426422f845e06e40de8202810719c4041417582ea138c46b408181020922173c2670c3e016c19382e686d3147c1b48050834318cc0d0854484bf02a412f421d87920e2c01640df89e6037a027c8b3009e27aa07ac4f3043a1974102403d81ea00f205fc4e1017e105a074c56301d110562dd82c687b70d942d6408183c6079c040424987b607d41244407880e078c0f38bf4880f2f8c0fa8caa880322c42c48860802f00a400b810287430b5442a4221844234e2057c0af074207a41ed40af83f6079c0578cd70aea33221fac1f503e2079c647408181022fe42ba8bea8493327c1248ca887b7175c5f043bd82720bd21d0cc0f17e215d460c4383870629721c8c60b09f213ec0744201840224ba1c1c427149d0c9e69881e10096345a173c537054507f6256865105aa01ea0c1c4b103fa067433784010b9614940c182e684ab28ac23888ac83df12ac48e418b86160dda0b6c383031606e41c840ff87b6003200fc01f03de05b4193822c8083006c12a8132803f010407f801f03dd08ce11983a1077902c623980b08603156c266412d8ab604b2002c567000902b627a80ac80db193403642778c3e114a136c2670601068e13b81a2845b08b4117411f8ba209b408f43d7910612bc428404d860e013419a43d3831602da1d3c61f082602f402980fb0a0d0dd62308a58865f28242528a5483170cbc18f84e5082e062a068c37b06ea03446b0439f873e234416c8910873f0b4c16a88c086ff217c169887a86d30da446a82d311890da616a82d912290d562858512869711f422c43318a6a27cc23b8898865b0cb447284a914010cb625284ad11e50c961eb85b2857f01740848a1e83f307e415f40f181e221d2190c20901950b16259855513a90afe2b888e285670acc46182d512250ace16c82d311a50a4614885bc85570b6448c422f9a62076c07e85628407158c1c381e083ff07fc47484ab11c107fe25684af139d07e625684ab11b506c615782b710e9066e69881e109260aaa041c47901060b142f041718c9a2672096c63308550476257888080bf187402f40e989ca078206ac49b0882127c49a40ad864a131a02dc0e302050126458858310c5006600c8a01094e272a00cc4a509a5001e1d3854701aa012402d8007065a121405b811d082a0a6c1794007874e13dc02484f3000e151c056865d0032099c10e8415087604b42c54019874e13dc02480d5015a16642a38019065a132c6f48170815b14fc1d3405b896202b41d3404989ee066c074826701aa13dc1d385470c6a012432e821d03f2016c28881b1068e10720d8c4f306d206c41e9405b8c36151c265822f060e347a024c3a701d2151c02d84f3040a0c8414d83e1000e17ac1168049044607fc2d2800c83ff06ec279863504ce186c29140e989ee03a20fcc547069a101c1b481b187ea16ca096c1d102e104760ff82030c1207e2089c2b9053901fe26380df00fd029e053825e81bf17f430586030c12186c08980df023a062409640d581aa13dc0cdc5570aa229d2088c0d304bd03a62ab82b7084103561d3854709e603a419681ff05360e9c27b80d501d2151c279832d0c6a0de41a5819b074e151c27980e9065a07fc00380d506f20d1c29f865d03a2162c0e083ee81d313dc1d3854706fe0cc40748d6106aa02a40d840e98c720e9c27b80d5080e123420c800706fe0cc4190855909e618d430d8163073e18d41d384f30c360dfc19880070642074427b80d5080e18e4246841902c600b40718d51074e13dc06a84070c72123431a84f30c360dfc19880070642074420c8163057e00b407480e30566044443644198aae288a0b8c63502e213cc20c437f874e13dc06a840709e618e42a381ff091a0a6c1bf44198832)))) (q (q (ReplayFast.packedGroup 6 0x4600a8023003619b41c78015002213fc03880a31ac202ac011848f03aa038c1778156802b18c41c68014803700746a84015802a06140634015802a006c6a8806b0372007613386310cda0e641c785610039006e0c280150162258c318844301623524232866d071e03b4247839912be259c4b0896d12b6102c1f1858512ba006c0e181fd119902c66a484650732151c336838f01da123c31884430562224c44e88b910fe22bc20585850ca20b4427680b081db194c07f4033806624b425688be814f0d842c0408584ce01ac6a880fd01f200dc2c04027897200760ea83c70b010056336863109fe0054133806b092617541c78580802b0e642b48d49090635241cc8373010a064c0c2818f025613fc0e280a702ee15840ab829903aa00540138107036a04cc00e812f024a2efa00ec867115e22e443f801d1169029e0c7815e810b03b43188d2f16fa0bbc04280a705420a741a18270830b12246a440ed9a920e641b98489020a13fc0e281b501da04ca08cc2eb02320a720bbc66d05ea038c12f8e1682bf097c0af82ef01c5057e0c98e1682af055c1fa84d7179d055e0f681dd03e22f6a0a2c44904a104ce61b81f5176d049e139857281ff09bc1748127085903a61188235034e1082071c543092d029630180a51a660f3c1f840b185ca09f403d407593de0c5c50b4021874a07bc496401f804213fc00f80750af616340ab82671aa206540cd875508520ca41fc4075803e008427f83ef04ce35440358305053606cc24981ad0baa082c0588465032a066c3aa85a701c60aac15b807481c701ac18281c7035616ac13386370826090c26280c98986169203ac465032a001c2c085ff033a0c5403a8d268163008427f83ef04ce007c05884ff0042007c1f7806b060a071c0d585d505363544133848502c6090c15c829d05de101a058c195033501d642984a31145007e010801f0b1a357200fc3ef00d613fc0108305038e06ac0d6820b0366007c03a408d84920e8442540738486197c1d6401f84ce001c1f5846d003e0d5c12182ab088a169c32f80731a4d01d61f7806b09fe008418281ad041606cc010800700ea172415b88a910ce21fc44982d3094a0b8203ac2ab056e22a442984a905c100ce25284668043025c01983ef00d6008400380750b3602c42ae4075811a00cc1f7806b1aa2099c30f8021000e13fc14d810f019218dc02681950a3201d2064c00700d60a6c0878d510096099c30f84ff019218d40268195064e0b9c150837905d6100a064c3db08d2001c03581b309fe095c10b408d80660fbc020c06b0372354402583d28067025c1f7806b0372354402582670c3e0084003863901d2038c06480f9040612ec020808d063a0ff40198d61062234cc087837b06de1232064c3ef01d2038c03581b91aa2012c1918017085a0324060821305d6022c0cc40c981c60fbc1338327004203a403581b31aa2012c31c8007021a12345cf80c90c6a0b9c150829b05d60df2074c007028a038e1f7802100d606e40d98d510096099c30f80070b9203a400780c901620092064c25708da0dc426e40b18536043a010c63909fe00841f7806b037a06e406481950162065403581b9037a15ac1b283d300e903261f7806b004206e40de863909fe00d40ca80b180ee0f4c04bc2b70f2901de31a8d5104ce187c193826d08720a84299852f1c46038a01ac67300d606e40de8d510c3e15ac1b0859504b20d941df803507a606442ed82e9042636a40648230806b099c25a80f900c61602010c0210b2a0fbc30f82671aa234c40dc803504b20d941df855f001e01d40b3816511420bc203ac63704ce34c419383610545003e23e841304ce34c4025861f01d211640f983450676003c6b08426806b0fbc1338d311aa218e40108035021a123412c8de70abe0d84203403587de17240a98021800e18e427f856b00ea0fbc0358d51037a06e40728035004201dc1368097076a0d8c0994097856e02c201ac4ff0c7215ac03a83ef1aa201ac0de81b901ca187c1a683ed01fe00d400d80f90082003c0c281f2806b166c03581b9037a35441f682670c3e0d3431a826d002e0c9c06180c1006a10e425e85dd06ce0dcc1b6852f012e0ec432f83b281ff01ac0dc81bd1aa203940af40d787da003c0f980d701fd03961a6863508fa104c1a580fb08be0cec08c81851ac2133c1bb831f1a5101d603a806b07dd01d627f86390ad618d41f781bd0372354403a810d091a039407c829b02c6057c25d8041043e166c1b183b682bf001c0a2c2b708c10396133861f0c6a0c9c136843901ca14bc14d81630c1d01d61f78d510372099c31c861f09fe15ac31a85c901f6160429983930a5e0a6c26480750b3612dc19483b709ca091c012836d02ee05bc0af83b9070616fc6cf814480eb06cc0de81b91aa2172431a846d000e13fc282839700ea0d6c108439789ca116420b83f284230b84309839d0c4a0dc431e82110ea5085e1cb821687d71034260408987fa022200dc36706da006a031c5fb00c50b8e33981970335054e1df82df06ca060469783f70b6e054a0c1c485030500a6014814c85bf157c1ed420789da0b7c17183eb040d11ae42584af10ad047608e884e8667152c28d40bf866602fa090c1890241002632a8578800b0014004407f866601fa08ac273022903be23580ee819f) (q (ReplayFast.packedGroup 6 0x72039c1bf00d5015600f801d009e18c40028267004d013e6a8801c806b298c1c28528803f00746a880eb060a01ac1338011003e13ac1b081130536048417582e90546100c2fd862100aa066c25c801705c600d40fc833507b60bcc1bc85af04261254232830b013e02a4048804f010218f42078284809f02bc0274055803a01ac00f867306c2099c6a8811302420a8c2fd82eb0806073c14d84eb060a004425883d3090a015404e81b9034e191404a82ef060601cc03e825503c901ce2b5807314d1020615b888c803f00746a8806b010206e4008801b002a03ac00f408f86aa18f200fca6f04aa007a040c06b03660c1413380110336124c0d68185014e082c2ff85fb0c420e7c1e48081088e10a4537800706aa0142040c3c9096e19141e58465092a251452a88fb14da29bc2548589056501de03b820880eb186c304860309ea020200ec075003a159c1cc40818c6e156408b802c80ef0754038401d87de007203ac01112ca0ac445640718c6e049a036c46b023a0f5c1ec823310ed01a6051805f94fa15dc53b84f100d9011e023808e80a706340614031942a0f144e7845d1409007e47d89b914aa290407b8a2a802300c4008801f109100c6018819500d2017c018807104ce014c6a8806b037a06e41f68041064e114a029c06900be00c4038826709fe066c31a8267017a0e9c209805308f6379c03585ab006e130c14f87550b4901a6018819500be18d4018807104ce004400f84ff00d60c146a886731bce021c0e880850baa0f4c00a8077064e01a4175840300ea043c0c383c3054e04f41354075802e18d40cb82e703a60de202dc61f04ce183c182805b1aa1017e018807100be016631b826700d619cc1b081190546065419384b107820162039c5d30b8e172c0c182250101017e01880710022007c02f819500e2099c03583611aa2044c0908de70022007c27f819b006a113424a88bb0b5e13f460c812918e9017e133867300d60d846a8811302420a8c2fd81cf05d6100c17480eb0366379c182861f0b9212c424283d300aa02dc3338645034e09e41818315044a0bbc2bd854705f61cbc164808111fe26fc0ac8a48807f03ec02f402580d6099c14d861f09ca132416c816f004900c6038826709fe01ac1828d5100ea19c4042803f0c6e011408c802b05460a7c14d85470b9e071c1fb81ab02ca16ac04d803104461694039409b85de033201fc4ff00e201ac03a80851aa2099c008801f007e038c043c2b9087102162ea82df06c1011631b8d5104ce187c14f802b008a16540b28167128e0bc2022c11904ce18dc14f83f7054601ac14d8d51060a071c2d581ab008a00c4111807302ca1692039c2670c3e0be4228845506ed01161fb86710976164c2fc809b021e059425d838907a20d9c261402b84ce18dc151829f00d60a6c6a88305064e11f42098357001e054c1ef80450056032201fc07500e23544182806b04ce004400f84ff007e157c16f807b006e021c039403f80ea01c4035829b0022007c1b0803f0b92123408684c905b207aa01fc06b1aa2099c27f80850af6021c12c803f077d021e0cd875507f61482042c06b06c201cc12c83bf0b2a00fe0dc80151a5e060401f8213046101ce03581b31aa20c1413384ff038e06b4249819b0eaa06ac10583fb0a7205d4225807280eb01c46a8830500d6099c008861f003e13fc05880f9015601d42a38495094201ec20f834d09b20a9c0e8829b061e1774059834080f718d42e4806b04ce187c246810d010a0a6c1178163060d01d60388d51016203e400f8011082217240aa830500d6099c30f827b01fa10cc05d807b00ea1474250834d01b608540dc822f07da0c3c20d865d0426021c0c7829b028602d46ad8149026e0eec18c82bd04fe1bda06dc0fd00e2099c30f80b11aa2004400f85c9082213fc05d807b00ea12841a6863700d606cc1828037098a0a8c2e684d90b3a16cc1e783250436097c6b0809306ee101c18a84190482093c1064093828a036c049813881b705141b3865d03b101d631b80711aa203e42e4806b04ce004430f801f09fe15ac06d81b9045e16bc27e8bab046e08fc67683b500e9036e038806b060a004400f84ff006e0ebc076407b9aa203ac03581b305ca17bc06d807a81fb01c46a880b10b920044035801f091a043426482d90536304c45d8129057231c2076c9c705a6255205dc5c9026902c6008807100d606cc6a88305003e13fc058854707861254076827504da0c8c208842d05360cf419c826b09de0b5405d831501fa0d34061803b06f103f6035829b0c6a3544182848d021a0dec0b182e681db13fc24a86350786151c6a8830504ce03ec1ee8151054e09ac09e80ed0b02132416c81d11622105c13b40ed87223544007834d09a902c60388011003e03b405880711aa20c140768323085a03f207fc0ff138d02c613a80b080f701ec50b40ed802201c46a8806b003e03b40dc800f002a03f422780b081fb004400f80fd01ff0b5448340fd8022007c4e340b180d606cc05840ed80e2354407d801100d606cc1828267003e13fc0e38037035a0e2c0d5820b0a7205d4227807385ca349c276831500e6160431a8a7681c7152c53b40b187fe29f2055c58514fd028e17483d50c6a0f72038c01f002200764b782b111750056137850504160ba431a82db01cd) (ReplayFast.packedGroup 6 0x1600380210056001c11c82dd003e0d74163800504c6105430085fd038206ec0f080eb036e00b403c80cb01f20c540038985002e243c4c388cf0816056a016c0eb000e0c844c28017133e243c4cd89870a9e077c23f84408057007c013c00705622562012c98507d2267a00fc00710e9007600f801d067e22ea011c0070043268400fc0070361007600381b1067e0ab400389a08037267c4cd859f133900660828103009605ea00bc007055a262a00ac49d084900462c484da801f1094006c1e903f62f72005c2ad130900262a584ed0a59001e00e80070046006c04b8848800f007430f8267000e002400781e100d6012c00881bb0cba0f841a6812d0602002c22d80d7041200342408052802300741338007001e01ac30281e10096093432980090a3a10cc1a68149002a06e41098143002e006419384530021006614380f9031e0e1c6ad82f7026e0cdc37a86f71a5a37fc49080dd04b604ec0918299033e04fa008c01d000e0024007826703c201ac025848f002a06e400b86530021005e02080e4802b0d34133863700d6181430181e10096093432f865b0c3e124c01b84c50342046421c85410b3a254c2af8147014a16cc1e7821b086e0a0c0498d2e801f0024003801d001e13cc24c806a801f00240038637003a01ac182834d002a0f7c2ea800f0c120ea200ac01d0012001c1338d51007e0d34182806b0c3e140431b81b9045e030410e8421005a0fb41938ddb00e216a4297829b002d00460088015074626da00bc0a10076022c1b5400f803a002400382671aa200fc1a6848f060a01ac30f863700220f7c2ea819b0c1210e41f8819508a216cc10d825f1ac2101c148841c801300740038009001e01ac0dd82670c6e01cc329894f0c063544219828706c2379c03b8071053e04fc0a180cb0a2e0a3c17b834502920f3418d8d7300ad003e00e8009000e01ac18281bb00ea1262004c007003a0024035826703c2352c02c83611bce04fc00781e90089003e2b58495021d002600b8007003a013c31b82670c3e01ac182808500b200240228119054600ac2a385cf001e0f7a00bc0070c6e0074133861f002201ac1828d511a9615ac02c8361023201c4151800904da003c17c81a906a210f41848423061a16bc1da80150069003e22a8449001e0134068400f832635841be40098c6e187c20981a9001d001e00e8d51060a01ac0038267010e002404282fd052a10bc1cd81148013001c00e82671aa2021c0e8806b0536002407c8387068e005c2ad8209087e14aa00bc0070c6a00741338d510c3e0024250848f0b92009c035829b01d600440ca848d00f60cbc0b185470c1e1024537808105fe0b2c3ad8509011d0026003801d04ce354404381d100d60a6c31a800903ae037c2ad83e100b610c4302865b01ea0ef422d806e801300440048015856e22b2004c01d0022001c00a83c9091e23e44558a29136e0b540048a07067203ba004c2671aa2021c0e8848f060a0f4c01240078032007c003801d002e01ac1338d5101f2029c31886210bf603ac02585c90c3e004433882fd06c2044c1748021001209642ca816901d100260408027085206541628008804312ec1e54019803a005c03582671aa203e4053801f000e18c431085fd0bf617fc075804b0b92009c31e87590a9a00cc11680730376011c22b81950062008400c837509b500c631e87590a9a1d4c385803102120adc44e404781f2082431e87590a9a1d4c38580eb097602b42cb856d011212346b0818b07ce0d6418983810132017424882bf094a03541ba84db147100ce00f801d002e01ac1338d5101f2029c31080070b9218c4013863d0ea61c2c07580110102065419782be8013002402882b706fd007e00b801d0b9201ac1338d5101f2029c31880270096004400f82fd14dd009e0ca810c803f007400b85c91aa201ac13380f9014e18c42d784fd06c2379c0ca848d19a2079c60a4017809e007403e801f0382099c00b85910ce2159417e836101f6044c013806305de020a00bc047003a005c019807d003e095c00381bb00e6017c2d381ff08d20122023c017000e00cc00e807d003e07040dd807307a6017c12b85a708da115c31e836900921d4c3ac873b0a9a0adc0364017809e01f400f804700fe01a423280550a1a14446f3801705e5015603f80690066007400f8055008e013c03e8091082213f40398101056a06ec06f805f0a4e0cc410281750a8e080426d409180fe013c00e807d003e01cc28783611bce023608882a480ff013c03e801f0aca0d8408982eb07ee0bbc098406980660154023801d003e01f402781bb00e601fc034817480ff01cc08082b501d610442158a1680d30ba40ea8112808f007400f807300aa01f40dd805f02ea011a02fc26705d207540734047803a007c03e81bb009e015401981c107a6112c07d82fd00e6040426482d90b5e01a2019c04f003a01f400f8055008e017c2cb81c100e6099c01380df064617ec2748257000e1574216810d0c7a169c3ac80490a9a195c196837509b600ca02fc047003e013c00e807d00aa017a034c4fd174e01a202fc1c104ce009c06f83230bf613a42cb80730aba10b4246810d04ea03fc2d7846309fa2e8402f4047803e0cac2cb801d00fa07040dd8073017e01fc25b836d008e0ee2024c2b700920234028407d80d6))) (q (q (ReplayFast.packedGroup 5 0x312005c005000207a414681e305de317a000c009000a0ab400b8007001e018400081fb03920a9459d801f002a034c0bf80d906be30f40108215045608a40858c29017200e4641816100150086007800900c2023200fc00f00c214ea007c00f000a0abc15688bb003a0a6c20a400f800a001c29d800d05162f0400f82c70c5e047c00e4009803e00741a18569001e001c0d2841500120d2429d400f803a007c2b48415068600241a480071a96047c0d28005002a003c0f481fb05162f0200fc005055e100200dc01f05e900160118007003600142b4899e803716e4003848f0036001c001848b1a96123c24480050ace00744cd898b0c4e26542c2898710ea031c2a382070e8a170c0f681710041007e0bd82210085007600b8011802221b200bc2a90562007a009c2270359002e0a7814d0026002a008c2ad004d002e0d1802903950026054840504ba0d3a001c66d1a2215a4012866d047a34440a08d49006600c401e83e50ace06cc0088003032a05b401a82970e5e0b2c004898b119e21d41228986801306cc01b400380620f940d9866d1a22159c6a48033004a000c52a8993052e1c9c15d817d14b1000e3368d110ace352401a803107ca06cc3368d470c02078411e8d49034a00cc01280171a22151c31085ff028213b414b87270e5e1ca415d82cb059a1d0c00581cd055a05f410c80090b4616840018887058628440ef8a3080070fa4253801d0496094c6f382b90296137c017843502f2000a005c2cd0596262c0ef89870c8a21d4005846f029500463368d110ace00cc012823d1a9200ec4ca890f0036004201dc0310cda0f946888567036635240198025006f00d414b8727057605f46ea4035932a0ab44564031806200d46a48958806b0094018866d006634442b389650a8e351c31080350b3e25aa01ac5850666081c39987450e52170c0f68296806735244cf82ad117100c61548d4904f6009c43a4025847a35244cd82ad115d005e00b82a90049005e012866d1a8e180407581e1002d00963368d110ad219b46a3860101d607846a489590c2e05044c585ff133e00cc46780f305ae261c107816b088a264c4c2802502e200c42c38d4c806719b46a3860101d607846a489590bfe14540788986806312fc4c8402f805e078c0f38bc2805f2f040fa8c4c805b13b42058281019d00ae070802f02ba0062010c40b052e033c397826105960d4a008c54907560e54008401d8b0e07da006c00d17fa079c65c4017855a21b2002c01d000e264c0158005003e001c011899506ba0b1c11d84151a96266c30084890366005c0f0898701d6077c38782c1052e0eac4cf83db121d) (ReplayFast.packedGroup 3 0x17140b981670031002600282af055a22ec00184890916031c23280010ace003c0068008802b001415782ad1176000c244848b018e00042b3837308ca003c006801502ae00240628269009600ac0d682ce802b0bbc005400f800a0abc1568d4b1175003600282af055a123c45d400b800a0abc15688bb1a96005c0008011000611943368005055a123c2b384890916006c063800990fe001413286510012001415688b9000a0ab421d889d115e22b4449862b005900060028001051a07740f482ad002e001c00582931896046c0ed886c80170014000828903c607a400e800b001a0194674400b8016062400382ed01b2)) (q (ReplayFast.packedGroup 1 0x1c0d74001802e004400582ef002a0014003800f023e000415782ad1176000c1b98067091218fc2b3800d0c3e055c0de8009018a09a401582cf0026) (ReplayFast.packedGroup 0 0x1d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26005 : (runProg 6 (evenMask 217) (s26005,get4 s26005 0) p26005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h87 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26005 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5771,Z1032,Z1032⟩,⟨(R u100 Z2073 100),Z6858,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z269,(R Z4854 u76 76),Z269,Z269⟩,⟨(R (R Z1337 u92 92) u94 94),Z5890,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2273 100),Z7329,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3325⟩,⟨⟨Z486,(R (R (R Z5053 u63 63) u117 117) u127 127),Z486,Z486⟩,⟨(R u1 Z1675 1),Z6248,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2576,Z3689⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5459,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,(R u62 Z2780 62),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5796,Z1103,Z1103⟩,⟨Z2157,Z6926,Z2157,Z2157⟩,Z3018⟩,⟨⟨(R u7 Z317 7),(R (R Z4880 u76 76) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1390 u92 92),Z6008,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2356 62),Z7572,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3385⟩,⟨⟨(R Z544 u76 76),Z5263,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u100 Z1741 100),Z6380,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2620,Z3759⟩,⟨⟨(R u1 Z828 1),(R (R Z5508 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1926,Z6697,Z1926,Z1926⟩,Z2831,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z7175,Z2207,Z2207⟩,Z3118⟩,⟨⟨(R u7 Z341 7),Z4931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1459,Z6084,Z1459,Z1459⟩,⟨Z2423,Z7615,Z2423,Z2423⟩,Z3452⟩,⟨⟨Z620,(R Z5299 u117 117),Z620,Z620⟩,⟨(R Z1790 u36 36),Z6448,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2663,Z3824⟩,⟨⟨Z910,(R (R (R Z5583 u63 63) u117 117) u127 127),Z910,Z910⟩,⟨(R u7 Z1986 7),Z6751,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2899 u64 64),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4780 u76 76) u117 117),Z141,Z141⟩,⟨Z1235,Z5854,Z1235,Z1235⟩,⟨Z2240,Z7259,Z2240,Z2240⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5011 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u32 32),Z6172,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7674,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3606⟩,⟨⟨(R u80 Z682 80),(R (R Z5389 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1855 100),Z6516,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u100 Z2700 100),Z3873⟩,⟨⟨(R u20 Z974 20),Z5741,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2022 71),Z6812,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2930,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R (R Z5778 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨Z288,(R Z4859 u76 76),Z288,Z288⟩,⟨(R u28 Z1346 28),Z5918,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2282 100),Z7383,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3335⟩,⟨⟨(R Z492 u76 76),(R (R Z5207 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1695 65),Z6268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2586,Z3707⟩,⟨⟨(R u71 Z748 71),(R Z5473 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1888,Z6652,Z1888,Z1888⟩,(R u62 Z2787 62),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5805,Z1114,Z1114⟩,⟨Z2177,Z6969,Z2177,Z2177⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6024,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u62 Z2364 62),Z7582,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3412⟩,⟨⟨(R u28 Z554 28),Z5268,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1749 100),Z6404,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2632,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5551 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z6708,Z1954,Z1954⟩,(R Z2851 u63 63),Z4244⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4732 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2219,Z7209,Z2219,Z2219⟩,(R Z3123 u92 92)⟩,⟨⟨(R u71 Z363 71),(R (R Z4936 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1495 u94 94),Z6104,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7621,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3503⟩,⟨⟨Z625,(R (R Z5306 u63 63) u127 127),Z625,Z625⟩,⟨(R u100 Z1796 100),Z6468,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2667,Z3830⟩,⟨⟨(R Z914 u84 84),Z5711,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2907,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4795 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5858 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z7267,Z2245,Z2245⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5020 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1580 96),Z6192,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u80 Z2489 80),Z7703,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3611⟩,⟨⟨(R u80 Z693 80),(R Z5413 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1859 100),Z6532,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u100 Z2709 100),Z3877⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5747 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2044,Z6817,Z2044,Z2044⟩,(R u57 Z2940 57),(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4618 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z295,(R Z4866 u76 76),Z295,Z295⟩,⟨Z1358,Z5964,Z1358,Z1358⟩,⟨Z2304,Z7494,Z2304,Z2304⟩,Z3353⟩,⟨⟨Z515,Z5229,Z515,Z515⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z3713⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1897,Z6668,Z1897,Z1897⟩,(R u126 Z2809 126),(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4696 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z7040,Z2188,Z2188⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4898 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6040,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u126 Z2386 126),Z7598,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3425⟩,⟨⟨Z561,Z5283,Z561,Z561⟩,⟨(R u100 Z1754 100),Z6426,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2645,Z3784⟩,⟨⟨(R u65 Z853 65),(R Z5563 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z6726,Z1966,Z1966⟩,(R (R Z2874 u87 87) u117 117),Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1198,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1198,Z1198⟩,⟨Z2225,Z7221,Z2225,Z2225⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z367 71),Z4973,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1507 62),Z6124,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2452 u127 127),Z7629,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3521⟩,⟨⟨(R Z650 u109 109),Z5310,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1846 100),Z6480,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u20 Z2675 20),Z3858⟩,⟨⟨Z958,(R Z5717 u109 109),Z958,Z958⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2914,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4802 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,Z7287,Z2252,Z2252⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z456,Z5036,Z456,Z456⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6216,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u57 Z2518 57),Z7822,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),Z5420,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1863 100),Z6584,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2731,(R Z3990 u76 76)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z5754,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z2055 u36 36),Z6827,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2948 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4640 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5790 u109 109),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6883,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z304 7),(R Z4873 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,Z5984,Z1384,Z1384⟩,⟨Z2316,Z7516,Z2316,Z2316⟩,Z3378⟩,⟨⟨Z538,(R (R Z5234 u63 63) u127 127),Z538,Z538⟩,⟨(R Z1734 u36 36),Z6356,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2611,Z3752⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5500,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6684,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 Z2816 126),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4707 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5820 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7089,Z2198,Z2198⟩,Z3071⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1449,Z6060,Z1449,Z1449⟩,⟨(R u126 Z2393 126),Z7603,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3443⟩,⟨⟨Z602,(R (R Z5288 u109 109) u117 117),Z602,Z602⟩,⟨Z1779,Z6440,Z1779,Z1779⟩,Z2658,Z3801⟩,⟨⟨Z895,(R (R Z5576 u63 63) u127 127),Z895,Z895⟩,⟨Z1976,Z6735,Z1976,Z1976⟩,Z2878,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z1223 96),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2236,Z7232,Z2236,Z2236⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z387,(R (R Z4978 u63 63) u127 127),Z387,Z387⟩,⟨(R u62 Z1520 62),Z6148,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z7654,Z2459,Z2459⟩,Z3530⟩,⟨⟨(R Z675 u16 16),(R (R Z5326 u63 63) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1850 100),Z6500,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2693,Z3862⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5736,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z6806,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2926,Z4352⟩⟩,⟨⟨⟨Z247,(R (R Z4818 u76 76) u109 109),Z247,Z247⟩,⟨Z1282,(R Z5869 u117 117),Z1282,Z1282⟩,⟨Z2261,Z7320,Z2261,Z2261⟩,Z3320⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨(R u1 Z1663 1),Z6232,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7842,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5427 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1867 100),Z6600,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2741,(R Z4012 u76 76)⟩,⟨⟨(R u20 Z989 20),(R (R Z5764 u109 109) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z2067 100),Z6838,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2952 121),Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z5772,Z1038,Z1038⟩,⟨(R u100 Z2074 100),Z6863,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2958 121)⟩,⟨⟨Z270,(R (R Z4855 u76 76) u117 117),Z270,Z270⟩,⟨(R Z1339 u94 94),Z5902,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2276 100),Z7330,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3326⟩,⟨⟨(R Z488 u76 76),Z5054,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1689 65),Z6252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2581,Z3690⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5461,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1876,Z6636,Z1876,Z1876⟩,(R u62 Z2781 62),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4660 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5799,Z1105,Z1105⟩,⟨Z2159,Z6953,Z2159,Z2159⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1391 u92 92),Z6012,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2358 62),Z7573,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3386⟩,⟨⟨Z548,(R Z5264 u117 117),Z548,Z548⟩,⟨Z1743,Z6384,Z1743,Z1743⟩,Z2623,Z3762⟩,⟨⟨(R u1 Z830 1),(R Z5534 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1928,Z6700,Z1928,Z1928⟩,Z2832,Z4228⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2208,Z7183,Z2208,Z2208⟩,(R Z3119 u92 92)⟩,⟨⟨(R u7 Z344 7),Z4932,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z6092,Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z7618,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3454⟩,⟨⟨Z621,Z5301,Z621,Z621⟩,⟨Z1791,Z6452,Z1791,Z1791⟩,Z2664,Z3827⟩,⟨⟨(R Z911 u84 84),Z5584,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1987 7),Z6753,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2900 u64 64),Z4313⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4781 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u57 Z1239 57),Z5855,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z7262,Z2241,Z2241⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6180,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7675,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3608⟩,⟨⟨Z683,(R (R Z5402 u63 63) u127 127),Z683,Z683⟩,⟨(R u100 Z1856 100),Z6520,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2703,Z3874⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R (R Z5742 u63 63) u127 127),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u71 Z2023 71),Z6814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2935 57),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z5779 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z6870,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z289,(R Z4861 u76 76),Z289,Z289⟩,⟨(R u28 Z1347 28),Z5930,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2285 100),Z7384,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337⟩,⟨⟨Z493,Z5211,Z493,Z493⟩,⟨(R u65 Z1698 65),Z6272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2590,Z3708⟩,⟨⟨(R u71 Z749 71),(R (R Z5480 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,Z6656,Z1893,Z1893⟩,(R u62 Z2789 62),(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4680 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R (R Z5806 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2183,Z6976,Z2183,Z2183⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z324 71),(R Z4892 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1397 28),Z6028,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2365 62),Z7584,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3415⟩,⟨⟨Z555,(R Z5269 u109 109),Z555,Z555⟩,⟨(R u100 Z1750 100),Z6408,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2635,Z3778⟩,⟨⟨(R u65 Z847 65),(R (R Z5558 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,Z6712,Z1957,Z1957⟩,Z2857,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4734 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1182,Z1182⟩,⟨Z2220,Z7213,Z2220,Z2220⟩,Z3124⟩,⟨⟨(R u71 Z364 71),Z4941,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1496 u94 94),Z6108,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2449 u109 109),Z7622,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3505⟩,⟨⟨Z646,(R Z5307 u117 117),Z646,Z646⟩,⟨(R u100 Z1797 100),Z6470,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u20 Z2670 20),Z3833⟩,⟨⟨(R Z916 u84 84),Z5714,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1995 7),Z6772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2910,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4796 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1270 121),Z5860,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,Z7275,Z2246,Z2246⟩,(R u126 Z3302 126)⟩,⟨⟨Z440,(R (R Z5028 u63 63) u127 127),Z440,Z440⟩,⟨(R u96 Z1585 96),Z6200,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2501,Z7783,Z2501,Z2501⟩,Z3613⟩,⟨⟨Z696,(R (R (R Z5414 u63 63) u117 117) u127 127),Z696,Z696⟩,⟨(R u100 Z1860 100),Z6572,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2714 u84 84),Z3878⟩,⟨⟨(R u20 Z980 20),(R Z5748 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2052 u36 36),Z6818,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2942 57),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4620 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5786,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2112 121),Z6878,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z296,(R (R (R Z4867 u63 63) u76 76) u127 127),Z296,Z296⟩,⟨Z1359,Z5968,Z1359,Z1359⟩,⟨Z2308,Z7495,Z2308,Z2308⟩,Z3372⟩,⟨⟨Z519,Z5230,Z519,Z519⟩,⟨Z1706,Z6288,Z1706,Z1706⟩,Z2607,Z3716⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z5493 u63 63) u127 127),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6672,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R u126 Z2812 126),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4698,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),Z5814,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z7049,Z2189,Z2189⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4899 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6048,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u126 Z2388 126),Z7599,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3427⟩,⟨⟨(R u28 Z562 28),(R (R Z5284 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1755,Z6428,Z1755,Z1755⟩,Z2646,Z3786⟩,⟨⟨Z864,(R Z5564 u109 109),Z864,Z864⟩,⟨Z1971,Z6727,Z1971,Z1971⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1201 20),Z5841,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2226,Z7223,Z2226,Z2226⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4974,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 Z1509 62),Z6128,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7630,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3522⟩,⟨⟨(R Z651 u109 109),(R (R Z5311 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u100 Z1847 100),Z6484,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u20 Z2679 20),Z3859⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2010 71),Z6800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2917,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4805 u76 76) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z5866,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z7290,Z2254,Z2254⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z459,Z5039,Z459,Z459⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6220,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u121 Z2535 121),Z7824,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),Z5422,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1864 100),Z6588,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2732,(R Z3996 u76 76)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z5758,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u100 Z2057 100),Z6833,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2949 121),(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5792 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6909,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z305 7),(R Z4874 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,Z5988,Z1386,Z1386⟩,⟨Z2348,Z7533,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R Z540 u76 76),Z5258,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1735 u36 36),Z6360,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2612,Z3754⟩,⟨⟨Z811,(R (R Z5502 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),Z6688,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z2818 126),Z4200⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4708 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R Z5821 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z7101,Z2200,Z2200⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1450,Z6068,Z1450,Z1450⟩,⟨(R u126 Z2394 126),Z7604,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3445⟩,⟨⟨Z606,(R Z5289 u109 109),Z606,Z606⟩,⟨(R Z1787 u36 36),Z6442,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2660,Z3803⟩,⟨⟨Z899,(R Z5577 u117 117),Z899,Z899⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,Z2881,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4775 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,Z5850,Z1224,Z1224⟩,⟨Z2237,Z7233,Z2237,Z2237⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1521 u32 32),Z6152,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2475 u64 64),Z7661,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3550⟩,⟨⟨(R Z678 u16 16),(R (R Z5339 u63 63) u127 127),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u100 Z1851 100),Z6504,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u100 Z2695 100),Z3863⟩,⟨⟨(R Z969 u87 87),(R (R Z5737 u63 63) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2927,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z259,(R Z4820 u76 76),Z259,Z259⟩,⟨Z1288,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1288,Z1288⟩,⟨Z2269,Z7325,Z2269,Z2269⟩,Z3322⟩,⟨⟨Z476,(R (R Z5046 u63 63) u127 127),Z476,Z476⟩,⟨(R u1 Z1666 1),Z6240,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7846,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R (R Z5430 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1868 100),Z6604,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2772,(R Z4014 u76 76)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5766 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u100 Z2068 100),Z6850,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2954 121),(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4592 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R Z5773 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u100 Z2075 100),Z6866,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2959 121)⟩,⟨⟨Z271,(R Z4856 u76 76),Z271,Z271⟩,⟨(R (R Z1340 u92 92) u94 94),Z5906,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2279 100),Z7334,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3328⟩,⟨⟨(R Z489 u76 76),(R (R Z5055 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1692 65),Z6260,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2582,Z3691⟩,⟨⟨(R u71 Z742 71),(R (R Z5463 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z6644,Z1879,Z1879⟩,(R u62 Z2783 62),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4670 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5800,Z1108,Z1108⟩,⟨Z2161,Z6965,Z2161,Z2161⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z319 71),(R Z4883 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1392 u92 92),Z6016,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2360 62),Z7576,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3388⟩,⟨⟨(R u28 Z549 28),Z5265,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1744,Z6392,Z1744,Z1744⟩,Z2625,Z3763⟩,⟨⟨(R u65 Z840 65),(R (R Z5541 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6704,Z1931,Z1931⟩,(R Z2849 u63 63),Z4236⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4728 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z7185,Z2210,Z2210⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z361 71),Z4934,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,Z6096,Z1464,Z1464⟩,⟨(R Z2427 u63 63),Z7619,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3456⟩,⟨⟨Z623,(R (R Z5302 u63 63) u127 127),Z623,Z623⟩,⟨(R u100 Z1793 100),Z6460,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2665,Z3828⟩,⟨⟨(R Z912 u84 84),(R (R Z5585 u63 63) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1990 7),Z6758,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2904 u64 64),Z4316⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4782 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1248 57),(R (R Z5856 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7263,Z2242,Z2242⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),Z5018,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6184,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2485,Z7676,Z2485,Z2485⟩,Z3609⟩,⟨⟨(R u80 Z689 80),(R (R Z5407 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1857 100),Z6524,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u100 Z2704 100),Z3875⟩,⟨⟨(R u20 Z976 20),(R Z5743 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2024,Z6815,Z2024,Z2024⟩,(R u57 Z2938 57),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5782 u63 63) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z6871,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R Z4862 u76 76),Z293,Z293⟩,⟨(R u28 Z1349 28),Z5956,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2291 u76 76),Z7386,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3341⟩,⟨⟨Z503,Z5219,Z503,Z503⟩,⟨(R u65 Z1701 65),Z6276,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2599,Z3710⟩,⟨⟨(R u71 Z751 71),(R Z5483 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,Z6660,Z1894,Z1894⟩,(R u62 Z2790 62),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z5807 u117 117),Z1118,Z1118⟩,⟨Z2185,Z6988,Z2185,Z2185⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6032,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u62 Z2367 62),Z7586,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3422⟩,⟨⟨(R u28 Z556 28),Z5270,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1752 100),Z6416,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2637,Z3780⟩,⟨⟨(R u65 Z849 65),(R Z5561 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6723,Z1963,Z1963⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4737 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1183 20),(R Z5835 u109 109),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2222,Z7216,Z2222,Z2222⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4951 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1497 u94 94),Z6116,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7624,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3517⟩,⟨⟨(R Z647 u109 109),(R Z5308 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1799 100),Z6472,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2671,Z3839⟩,⟨⟨(R u20 Z926 20),Z5715,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),Z6773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2911,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5861 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z7278,Z2248,Z2248⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z452,(R (R Z5032 u109 109) u117 117),Z452,Z452⟩,⟨(R (R Z1605 u87 87) u127 127),Z6208,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),Z7817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R Z703 u94 94),(R (R Z5416 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1861 100),Z6576,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2722,Z3881⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z5750,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z2053 u36 36),Z6822,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2943 57),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4624 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5787 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6880,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z297,(R Z4869 u76 76),Z297,Z297⟩,⟨Z1378,Z5976,Z1378,Z1378⟩,⟨Z2310,Z7499,Z2310,Z2310⟩,Z3373⟩,⟨⟨Z531,Z5232,Z531,Z531⟩,⟨Z1712,Z6292,Z1712,Z1712⟩,Z2608,Z3733⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z5498 u63 63) u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1920 u117 117),Z6676,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z2813 126),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),(R (R Z5815 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z7062,Z2194,Z2194⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1410 28),Z6052,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2390 126),Z7601,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3430⟩,⟨⟨(R u28 Z566 28),(R Z5285 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1763,Z6432,Z1763,Z1763⟩,Z2649,Z3787⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1974,Z6731,Z1974,Z1974⟩,(R (R Z2876 u87 87) u127 127),Z4280⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4770 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u32 32),(R (R Z5842 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2230,Z7224,Z2230,Z2230⟩,(R u62 Z3182 62)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4976,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u62 Z1510 62),Z6136,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,Z7631,Z2454,Z2454⟩,Z3524⟩,⟨⟨Z652,(R (R Z5312 u63 63) u127 127),Z652,Z652⟩,⟨(R u100 Z1848 100),Z6488,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u20 Z2681 20),Z3860⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5732,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2012 71),Z6803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2923,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5867 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z7292,Z2255,Z2255⟩,Z3318⟩,⟨⟨Z461,Z5040,Z461,Z461⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6224,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z7830,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z5423 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1865 100),Z6592,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2735,(R Z4008 u76 76)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z5759,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u100 Z2061 100),Z6835,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2950 121),(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5794 u109 109),Z1088,Z1088⟩,⟨(R Z2131 u109 109),Z6911,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1388 u92 92),Z5996,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2351 62),Z7552,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3382⟩,⟨⟨(R Z541 u76 76),Z5261,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1739 100),Z6368,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2613,Z3756⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6692,Z1924,Z1924⟩,Z2825,Z4212⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4712 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,Z7105,Z2202,Z2202⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z338 7),Z4927,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1455,Z6076,Z1455,Z1455⟩,⟨Z2401,Z7607,Z2401,Z2401⟩,Z3446⟩,⟨⟨Z609,(R Z5290 u109 109),Z609,Z609⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2661,Z3821⟩,⟨⟨Z907,(R (R Z5580 u63 63) u127 127),Z907,Z907⟩,⟨(R u7 Z1981 7),Z6744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2884,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1228 96),(R (R Z5851 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2238,Z7235,Z2238,Z2238⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z398 1),Z5009,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6160,Z1553,Z1553⟩,⟨(R (R Z2477 u16 16) u64 64),Z7667,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3589⟩,⟨⟨(R u80 Z679 80),(R (R Z5372 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1853 100),Z6508,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2697,Z3866⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R Z5739 u117 117),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2019 71),Z6809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2928,Z4358⟩⟩,⟨⟨⟨Z267,(R (R Z4822 u76 76) u117 117),Z267,Z267⟩,⟨(R u28 Z1302 28),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2270 100),Z7326,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3323⟩,⟨⟨Z483,(R (R Z5050 u63 63) u127 127),Z483,Z483⟩,⟨(R u1 Z1672 1),Z6244,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),Z7852,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5455,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1869 100),Z6620,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 Z2774 62),(R Z4016 u76 76)⟩,⟨⟨Z1023,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1023,Z1023⟩,⟨(R u100 Z2069 100),Z6854,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2955 121),(R (R Z4552 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5777,Z1046,Z1046⟩,⟨Z2080,Z6868,Z2080,Z2080⟩,(R u121 Z2960 121)⟩,⟨⟨Z287,(R (R (R Z4858 u63 63) u76 76) u127 127),Z287,Z287⟩,⟨Z1341,Z5910,Z1341,Z1341⟩,⟨Z2280,Z7337,Z2280,Z2280⟩,Z3333⟩,⟨⟨(R Z490 u76 76),(R (R Z5056 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1694 65),Z6264,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2585,Z3696⟩,⟨⟨(R u71 Z745 71),(R (R Z5472 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,Z6648,Z1885,Z1885⟩,(R u62 Z2786 62),(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4672 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R (R Z5801 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2169,Z6967,Z2169,Z2169⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z320 71),(R Z4887 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z6020,Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z7577,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3390⟩,⟨⟨Z550,Z5266,Z550,Z550⟩,⟨Z1746,Z6400,Z1746,Z1746⟩,Z2630,Z3775⟩,⟨⟨(R u65 Z843 65),Z5549,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6705,Z1937,Z1937⟩,(R Z2850 u63 63),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4730 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z7202,Z2212,Z2212⟩,(R Z3121 u92 92)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4935,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1472,Z6100,Z1472,Z1472⟩,⟨Z2432,Z7620,Z2432,Z2432⟩,Z3501⟩,⟨⟨Z624,(R Z5303 u117 117),Z624,Z624⟩,⟨(R u100 Z1794 100),Z6464,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2666,Z3829⟩,⟨⟨(R Z913 u84 84),(R (R Z5586 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z6760,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2905,Z4328⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1265 121),(R Z5857 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z7266,Z2243,Z2243⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z424 65),Z5019,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u63 63),Z6188,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u80 Z2487 80),Z7677,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3610⟩,⟨⟨(R u80 Z691 80),(R (R Z5411 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1858 100),Z6528,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u100 Z2706 100),Z3876⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R (R Z5746 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2030,Z6816,Z2030,Z2030⟩,(R u57 Z2939 57),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4608 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5784 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2093 57),Z6872,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2964 121)⟩,⟨⟨Z294,(R Z4865 u76 76),Z294,Z294⟩,⟨Z1352,Z5960,Z1352,Z1352⟩,⟨Z2299,Z7490,Z2299,Z2299⟩,Z3351⟩,⟨⟨Z514,(R (R Z5221 u63 63) u127 127),Z514,Z514⟩,⟨(R u65 Z1703 65),Z6280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2602,Z3712⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R (R Z5484 u109 109) u117 117),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1895,Z6664,Z1895,Z1895⟩,(R u62 Z2792 62),(R Z4038 u76 76)⟩⟩,⟨⟨⟨Z35,Z4688,Z35,Z35⟩,⟨(R Z1124 u94 94),(R (R Z5810 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,Z7003,Z2187,Z2187⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6036,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u62 Z2368 62),Z7587,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3424⟩,⟨⟨(R u28 Z560 28),Z5275,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1753 100),Z6424,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2643,Z3782⟩,⟨⟨(R u65 Z851 65),(R (R Z5562 u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,Z6725,Z1965,Z1965⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4254⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4746 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1195 20),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2224,Z7218,Z2224,Z2224⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z4965 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1498 u94 94),Z6120,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7627,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3519⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1817,Z6476,Z1817,Z1817⟩,(R u20 Z2673 20),Z3854⟩,⟨⟨Z943,(R (R Z5716 u63 63) u127 127),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6793,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2913,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z7284,Z2249,Z2249⟩,(R u126 Z3304 126)⟩,⟨⟨Z453,(R Z5034 u109 109),Z453,Z453⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6212,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u57 Z2512 57),Z7821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨Z705,(R (R Z5417 u63 63) u127 127),Z705,Z705⟩,⟨(R u100 Z1862 100),Z6580,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2723,(R Z3986 u76 76)⟩,⟨⟨(R u20 Z982 20),(R (R Z5752 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2054,Z6823,Z2054,Z2054⟩,(R u57 Z2945 57),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4636 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R (R Z5788 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6881,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z298,(R Z4870 u76 76),Z298,Z298⟩,⟨Z1379,Z5980,Z1379,Z1379⟩,⟨Z2313,Z7506,Z2313,Z2313⟩,Z3375⟩,⟨⟨Z535,Z5233,Z535,Z535⟩,⟨Z1729,Z6352,Z1729,Z1729⟩,Z2610,Z3735⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z5499 u117 117),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6680,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z2815 126),Z4088⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4706 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z7084,Z2196,Z2196⟩,(R u121 Z3060 121)⟩,⟨⟨Z334,(R Z4901 u76 76),Z334,Z334⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6056,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u126 Z2391 126),Z7602,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3441⟩,⟨⟨Z599,(R Z5287 u109 109),Z599,Z599⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,Z2655,Z3789⟩,⟨⟨(R u20 Z879 20),Z5575,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1975,Z6734,Z1975,Z1975⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1222 96),(R (R Z5846 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,Z7225,Z2233,Z2233⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z370 71),Z4977,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1519 62),Z6144,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2456,Z7632,Z2456,Z2456⟩,Z3527⟩,⟨⟨Z657,Z5313,Z657,Z657⟩,⟨(R u100 Z1849 100),Z6492,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u20 Z2684 20),Z3861⟩,⟨⟨(R Z967 u84 84),Z5735,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),Z6804,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2925,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4815 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z7314,Z2258,Z2258⟩,Z3319⟩,⟨⟨Z462,(R (R Z5041 u63 63) u127 127),Z462,Z462⟩,⟨Z1659,Z6228,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨(R u7 Z722 7),Z5426,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1866 100),Z6596,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2740,(R Z4010 u76 76)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R (R Z5760 u63 63) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u100 Z2062 100),Z6837,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2951 121),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4650,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1098,Z1098⟩,⟨Z2151,Z6912,Z2151,Z2151⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1389 u92 92),Z6004,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2354 62),Z7567,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3384⟩,⟨⟨(R Z543 u76 76),Z5262,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u100 Z1740 100),Z6376,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2619,Z3758⟩,⟨⟨(R u1 Z823 1),(R (R Z5507 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6696,Z1925,Z1925⟩,Z2826,Z4220⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4716 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5826 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,Z7139,Z2206,Z2206⟩,Z3105⟩,⟨⟨(R u7 Z340 7),Z4930,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1458,Z6080,Z1458,Z1458⟩,⟨Z2402,Z7612,Z2402,Z2402⟩,Z3447⟩,⟨⟨Z615,Z5296,Z615,Z615⟩,⟨(R Z1789 u36 36),Z6445,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2662,Z3823⟩,⟨⟨Z908,(R Z5582 u117 117),Z908,Z908⟩,⟨(R u7 Z1984 7),Z6750,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5852 u63 63) u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2239,Z7246,Z2239,Z2239⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z415 65),Z5010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1564,Z6168,Z1564,Z1564⟩,⟨(R (R Z2478 u16 16) u64 64),Z7673,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3603⟩,⟨⟨(R u80 Z680 80),(R (R Z5381 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1854 100),Z6512,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u100 Z2698 100),Z3868⟩,⟨⟨(R u20 Z973 20),Z5740,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2021 71),Z6811,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2929,Z4360⟩⟩,⟨⟨⟨Z268,(R (R (R Z4825 u63 63) u76 76) u127 127),Z268,Z268⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z7327,Z2271,Z2271⟩,Z3324⟩,⟨⟨Z485,(R Z5052 u117 117),Z485,Z485⟩,⟨(R u1 Z1674 1),Z6245,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2560,Z3666⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5456 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1870 100),Z6628,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u62 Z2777 62),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z1027,Z5768,Z1027,Z1027⟩,⟨Z2072,Z6857,Z2072,Z2072⟩,(R u121 Z2956 121),Z4556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26005 ok26005)
