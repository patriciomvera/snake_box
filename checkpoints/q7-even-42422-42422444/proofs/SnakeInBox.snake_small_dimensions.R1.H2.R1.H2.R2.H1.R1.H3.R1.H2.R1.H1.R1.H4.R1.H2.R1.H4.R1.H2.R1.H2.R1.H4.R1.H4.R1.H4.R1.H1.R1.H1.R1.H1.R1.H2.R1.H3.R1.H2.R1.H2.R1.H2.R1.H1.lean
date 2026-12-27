import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s24090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 1130525562193559572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102762974726248130400518164) (lf 747678905225494548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 1695903) (lf 112163608428616) (lf 1695903) (lf 1695903)) (node (lf 105016045559987) (lf 134702523793446) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853205) (lf 101166076330020) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 101715631349911) (lf 9150620990736868098106) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 1130514570432561222) (lf 1613893) (lf 1613893)) (lf 13208400242012121219110) (lf 3506553)) (node (node (lf 1335331) (lf 9372063007504822370404) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 765686709349597192) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 125355869110316))) (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1130525562327777302) (lf 1433647) (lf 1433647)) (node (lf 122059885166742) (lf 828753600967917590) (lf 122059885166742) (lf 122059885166742)) (lf 3293455)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 138000118186026) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 101166210547750) (lf 17114603743) (lf 17114603743)) (lf 3342667)) (node (node (lf 102815008776339) (lf 9371999937318829768768) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377247941) (lf 5460866824533992112136) (lf 125908377247941) (lf 125908377247941)) (lf 61030211084363) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 1130491476527284232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738501) (lf 74774173384712) (lf 14832738501) (lf 14832738501)) (lf 16712130791) (lf 2080894))) (node (node (node (lf 13221666949) (lf 8633977040986658373676) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 1130493677161185312) (lf 4362477613) (lf 4362477613)) (node (lf 12691900403601361141784) (lf 891797394520850458) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293467)) (node (node (lf 10182981044251920580612) (lf 126459138850916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864796144299262110) (lf 138001863180336) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321437) (lf 855777393594843178) (lf 15101321437) (lf 15101321437)) (lf 3342687)) (node (node (lf 4228112407) (lf 9150620998433449492552) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 6124994647185017716744) (lf 13893165251) (lf 13893165251)) (lf 7315693645) (lf 8264916047727113371672)) (node (node (lf 127005338427555) (lf 1130512367248523272) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972615) (lf 6272568601973985820684) (lf 14966972615) (lf 14966972615)) (lf 2089211) (lf 112163608428616))) (node (node (node (lf 95117487743109) (lf 9371999926323713490988) (lf 95117487743109) (lf 95117487743109)) (node (lf 1396149972701069334) (lf 1130496975964553252) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 122610245066907) (lf 909815091565248544) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 86871620378770) (lf 8633941019886220738618) (lf 86871620378770) (lf 86871620378770)) (node (lf 106115624272032) (lf 138003608961118) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442819) (lf 107764488273988) (lf 15772442819) (lf 15772442819)) (lf 3391851)) (node (node (lf 10625612834976808763408) (lf 9150593983432754987092) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512009) (lf 828752500516749320) (lf 13490512009) (lf 13490512009)) (lf 679987) (lf 9150503878454858579992)) (node (node (lf 10994520702001000833058) (lf 137998104920076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5704933395) (lf 855760900920426508) (lf 5704933395) (lf 5704933395)) (lf 14093884496544902529118) (lf 119860995244116)))) (node (node (node (node (lf 548883) (lf 136354743648356) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1103472078725873686) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 747678907909849108) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227913)) (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 1130507971215212582) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 891802892078989348) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 101715094446217) (lf 7822320312737077985344) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530236715013) (lf 1130525565549002822) (lf 55530236715013) (lf 55530236715013)) (lf 15503777959) (lf 3375485)) (node (node (lf 3422904355) (lf 138002266234954) (lf 3422904355) (lf 3422904355)) (node (lf 1053962173398221003) (lf 74772696662024) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 958549) (lf 139649520484396))) (node (node (node (lf 4630618117) (lf 128654404042796) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1130494776270176282) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568218308758) (lf 82469278056470) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227925)) (node (node (lf 5570224147) (lf 136353669906516) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956091) (lf 1130511270018580522) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 7305793449980110340134) (lf 17114587355) (lf 17114587355)) (lf 3490133)) (node (node (lf 119857371898002) (lf 9150503904843137646664) (lf 119857371898002) (lf 119857371898002)) (node (lf 7822338331541218279556) (lf 630578720528236552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076801067) (lf 102264782405656)) (node (node (lf 6778363941) (lf 1130494775062216712) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (lf 2023655) (lf 119859250413626))) (node (node (node (lf 4899086345) (lf 8412634126500250615852) (lf 4899086345) (lf 4899086345)) (node (lf 1466419) (lf 134702523744288) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 747685502295261216) (lf 51133398212635) (lf 51133398212635)) (lf 3277089)) (node (node (lf 117108257235077) (lf 136354877866086) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019871287591070) (lf 16442392624) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709958095008) (lf 108863999754288) (lf 123709958095008) (lf 123709958095008)) (lf 3490145)) (node (node (lf 10805829783) (lf 8265096220299510841420) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 675614716802023432) (lf 48933166964805) (lf 48933166964805)) (lf 61030076833839) (lf 116558433779736)) (node (node (lf 15436464295) (lf 137997836812296) (lf 15436464295) (lf 15436464295)) (node (lf 15101173961) (lf 720652912099065868) (lf 15101173961) (lf 15101173961)) (lf 1007725) (lf 126457259802696))) (node (node (node (lf 112159850864772) (lf 112162668904506) (lf 112159850864772) (lf 112159850864772)) (node (lf 1396180759831953430) (lf 138001058660388) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 9224371956933029675162) (lf 7453232293481722200100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522871)) (node (node (lf 48929945346069) (lf 8265042167208377647162) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 1130512370872401982) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 111063023157322) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3285391)) (node (node (lf 106113677910169) (lf 9150639019429028773972) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646729) (lf 7453223270889304653832) (lf 1646729) (lf 1646729)) (lf 2007267) (lf 9150566928849641881624)) (node (node (lf 102816082665643) (lf 1130514566540247052) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 6124994653782087483412) (lf 14295916691) (lf 14295916691)) (lf 140204511772894) (lf 128657088397396)))) (node (node (node (node (lf 1335429) (lf 139653412798566) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 137998776008726) (lf 103915460059301) (lf 103915460059301)) (node (lf 14967005383) (lf 101165002588180) (lf 14967005383) (lf 14967005383)) (lf 3195149)) (node (node (lf 3288473609) (lf 119860458373196) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 1103492970520854566) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 828755801064947750) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 828746454143238280) (lf 9371864829330008408128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115941660810297348) (lf 1130525565817438282) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2040039) (lf 3473789)) (node (node (lf 11476967587) (lf 1130480481410842632) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 101164197281800) (lf 42336231399437) (lf 42336231399437)) (lf 2023543) (lf 1671244))) (node (node (node (lf 9463472261) (lf 8043618180232095678508) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1130511268944838682) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 720660608680460314) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (node (lf 96114251527134608856825886) (lf 138000118513706) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587295) (lf 909818390100131878) (lf 17114587295) (lf 17114587295)) (lf 3359067)) (node (node (lf 1302559) (lf 9371900862525073948744) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 6124985639985762959368) (lf 1630279) (lf 1630279)) (lf 109412288176132714901618730) (lf 123155503644696)) (node (node (lf 94569074278532) (lf 137997836484616) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 828743704692031500) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583256) (lf 139650460008506))) (node (node (node (lf 900803498022609028) (lf 8486484153190006341676) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550824099) (lf 1130512368859136032) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 765699903489130528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457321)) (node (node (lf 954846693886673028) (lf 139654620758136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 16845226032) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 111056580591664) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 12819095707) (lf 9150566957436944203852) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188665412) (lf 6051252706886319079432) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 13503516619794991923246) (lf 126454038577176)) (node (node (lf 3288653833) (lf 1103463281961631756) (lf 3288653833) (lf 3288653833)) (node (lf 1679505) (lf 828753600296828940) (lf 1679505) (lf 1679505)) (lf 2056381) (lf 116561923440716))) (node (node (node (lf 253969) (lf 125356808634426) (lf 253969) (lf 253969)) (node (lf 16644513944) (lf 134701180977188) (lf 16644513944) (lf 16644513944)) (node (lf 1810525) (lf 765702102512386084) (lf 1810525) (lf 1810525)) (lf 3277119)) (node (node (lf 18143619751945) (lf 8265096210403906191418) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 1130525565012131902) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 909831584239665214) (lf 15369789637) (lf 15369789637)) (lf 3359091)) (node (node (lf 123708011454617) (lf 8634112174264247173210) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979639883) (lf 7010510420318724866056) (lf 58829979639883) (lf 58829979639883)) (lf 2023651) (lf 1409068)) (node (node (lf 129205167038635) (lf 1103473178103300116) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 675621313871790100) (lf 14698569923) (lf 14698569923)) (lf 3187075) (lf 125358956118106)))) (node (node (node (node (lf 1597603) (lf 102266124582956) (lf 1597603) (lf 1597603)) (node (lf 103365704237220) (lf 1130512368188047382) (lf 103365704237220) (lf 103365704237220)) (node (lf 14966907031) (lf 720658409657204758) (lf 14966907031) (lf 14966907031)) (lf 3162383)) (node (node (lf 1187981) (lf 128656551526476) (lf 1187981) (lf 1187981)) (node (lf 9224218816401005428890) (lf 1130525563401519142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357382577569822) (lf 855785095410728998) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162443)) (node (node (lf 1270046982769172498) (lf 9371927879724791709760) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 125908377182403) (lf 138003608223832) (lf 125908377182403) (lf 125908377182403)) (lf 1876169) (lf 3383707)) (node (node (lf 12013854883) (lf 1130485978969063432) (lf 12013854883) (lf 12013854883)) (node (lf 14832738507) (lf 882780301137838088) (lf 14832738507) (lf 14832738507)) (lf 8523800679) (lf 1867876))) (node (node (node (lf 10000375941) (lf 9371810775139363586092) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 137999044771866) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 84668301312026) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 16845832240) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 101166478655530) (lf 53332690018337) (lf 53332690018337)) (lf 3211615)) (node (node (lf 6375612447) (lf 8412724213885960978504) (lf 6375612447) (lf 6375612447)) (node (lf 1468229558448218178) (lf 666607517547266056) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1126029114627145898) (lf 136349643374616)) (node (node (lf 125355869642884) (lf 1130507969201946632) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695943) (lf 666609716570521612) (lf 1695943) (lf 1695943)) (lf 1040507) (lf 125357211287616))) (node (node (node (lf 1155085) (lf 8634103141776224976940) (lf 1155085) (lf 1155085)) (node (lf 4228276247) (lf 1130525562998865952) (lf 4228276247) (lf 4228276247)) (node (lf 122610379350219) (lf 101165807894560) (lf 122610379350219) (lf 122610379350219)) (lf 3309867)) (node (node (lf 1252017190694215698) (lf 8043645209526441345082) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 106115691389089) (lf 138001998348358) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 909831590682116158) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 14966841503) (lf 8634103159368411021388) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 720650713075810312) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 7822320290746845429784)) (node (node (lf 162730942447624) (lf 1103472078054785036) (lf 162730942447624) (lf 162730942447624)) (node (lf 1008919579920498832) (lf 765688908372852748) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 137455329837244) (lf 126457528238156))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (node (lf 34638576115739) (lf 1130496976098770982) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 90165859450916) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 88520954929301) (lf 8634058113476532584506) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 134703328460868) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 999906876798517316) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 1008911880453079192) (lf 9150612004428334268512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12175328519692063703115) (lf 747672312316477448) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 2056403) (lf 112161729380396)) (node (node (lf 837765199746654370) (lf 138001058529300) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 51133264076821) (lf 6125057704176870785044) (lf 51133264076821) (lf 51133264076821)) (lf 3252619) (lf 139652607492186))))) (node (node (node (node (node (lf 286725) (lf 139653010145376) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 137998642298900) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 828753600833699860) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (node (lf 105016045559963) (lf 101166210834470) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 101166076510244) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 101715094462601) (lf 9150639005135377612858) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 134703462678598) (lf 46734412161093) (lf 46734412161093)) (lf 13208400238163494748198) (lf 3539321)) (node (node (lf 2885984291) (lf 9372063010803357253738) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 101164196954120) (lf 129207314768067) (lf 129207314768067)) (lf 9224480056518695862450) (lf 126455380754476))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 137998776516630) (lf 3288719403) (lf 3288719403)) (node (lf 135254830104726) (lf 747680007421476886) (lf 135254830104726) (lf 135254830104726)) (lf 3326223)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (node (lf 105565801365676) (lf 134702523826218) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321375) (lf 999900283486847014) (lf 15101321375) (lf 15101321375)) (lf 3490125)) (node (node (lf 120409073901723) (lf 9372062987713613070400) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289221) (lf 6051162634893771505672) (lf 117111747289221) (lf 117111747289221)) (lf 61030211084331) (lf 3539327)) (node (node (lf 1351717) (lf 1103472077786349576) (lf 1351717) (lf 1351717)) (node (lf 13758931085) (lf 5534689831825006821388) (lf 13758931085) (lf 13758931085)) (lf 2040055) (lf 105565599039546))) (node (node (node (lf 13221798021) (lf 9150485875051465343020) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 1130494776672829472) (lf 3288702993) (lf 3288702993)) (node (lf 12691900407449987383320) (lf 6125057710773940551712) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178785)) (node (node (lf 1243039678253408274) (lf 128658162139236) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1144019871287689390) (lf 138001997414448) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025212065) (lf 909820589123387434) (lf 123710025212065) (lf 123710025212065)) (lf 3375457)) (node (node (lf 6375596055) (lf 9371981927318366765128) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 675614714117668872) (lf 15503777987) (lf 15503777987)) (lf 7315693613) (lf 9150359763266782461976)) (node (node (lf 11678310562) (lf 1103492968507588616) (lf 11678310562) (lf 11678310562)) (node (lf 1695949) (lf 675616913140924428) (lf 1695949) (lf 1695949)) (lf 2056427) (lf 116561655005256))) (node (node (node (lf 112711552868493) (lf 9372062976718496792620) (lf 112711552868493) (lf 112711552868493)) (node (lf 1396180759832051750) (lf 134701180649508) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 122610245001371) (lf 828753601907441700) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 1253401) (lf 9150449853951027707962) (lf 1253401) (lf 1253401)) (node (lf 106115490054304) (lf 16443179118) (lf 106115490054304) (lf 106115490054304)) (node (lf 15772442787) (lf 107764488454212) (lf 15772442787) (lf 15772442787)) (lf 3441003)) (node (node (lf 10625756950164884619280) (lf 9371954912317672259668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646789) (lf 7010501413119470108680) (lf 1646789) (lf 1646789)) (lf 111830139851395718072385586) (lf 8265096191712208519192)) (node (node (lf 10994736874783114616866) (lf 1130507969470382092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1745107) (lf 999876089399148556) (lf 1745107) (lf 1745107)) (lf 14093884496544902529086) (lf 123159530176596)))) (node (node (node (node (lf 548899) (lf 139653278580836) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1130493676490096662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098995421161226388) (lf 765693303735009300) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260681)) (node (node (lf 2214731789) (lf 136352864600136) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 1103489671985922086) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008927827197329612) (lf 909817290588504100) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3162439)) (node (node (lf 101715631349897) (lf 8265042170506912530496) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042086981) (lf 138001997742150) (lf 55531042086981) (lf 55531042086981)) (lf 1108012517094375590) (lf 3391869)) (node (node (lf 6644129827) (lf 138003608412254) (lf 6644129827) (lf 6644129827)) (node (lf 1053962173263995074) (lf 855785093397463048) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2040053) (lf 1523770))) (node (node (node (lf 2483200005) (lf 136350985551916) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 1130496975293464602) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 101165136805910) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (node (lf 8523358271) (lf 1130512369530224682) (lf 8523358271) (lf 8523358271)) (node (lf 14967070879) (lf 882796792335859750) (lf 14967070879) (lf 14967070879)) (lf 3178841)) (node (node (lf 119859250970779) (lf 8265096218100487585864) (lf 119859250970779) (lf 119859250970779)) (node (lf 8412634141899923931268) (lf 5534689829625983565832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 109961363914776)) (node (node (lf 6778298373) (lf 1103475376321282056) (lf 6778298373) (lf 6778298373)) (node (lf 5302214727) (lf 6124985642184786214924) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 123157785346106))) (node (node (node (lf 4899151881) (lf 8633995055385167888428) (lf 4899151881) (lf 4899151881)) (node (lf 483379) (lf 138001058627616) (lf 483379) (lf 483379)) (node (lf 52232909905947) (lf 828753601639006240) (lf 52232909905947) (lf 52232909905947)) (lf 3359011)) (node (node (lf 83572884127876) (lf 139653412798566) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019321196232862) (lf 16845045808) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859683) (lf 12348751920) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 12819112095) (lf 8486457149184428113996) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 5903651732698609958920) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324303) (lf 119856968712216)) (node (node (lf 126455515504802) (lf 1130525561388253192) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679561) (lf 6125057699778824273932) (lf 1679561) (lf 1679561)) (lf 893021) (lf 128656283091016))) (node (node (node (lf 918828891648401540) (lf 116560715481146) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136902151184537) (lf 1130507971080994852) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 747687704002871332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 18143619768329) (lf 9371846811632964010042) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 1130514569895690302) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 122058139484248) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309935)) (node (node (lf 123705863954585) (lf 9372062998708729348180) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 738665111585325064) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 9150593950447406153752)) (node (node (lf 129204361732267) (lf 1130525561656688652) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794259) (lf 675621311187435540) (lf 1794259) (lf 1794259)) (lf 140204511772862) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 136355146301546) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 134702523662358) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005335) (lf 855765298966937620) (lf 14967005335) (lf 14967005335)) (lf 3244301)) (node (node (lf 3288604689) (lf 123158993305676) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029098) (lf 1130514568285077542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 101166210220070) (lf 69825498701903) (lf 69825498701903)) (lf 3342663)) (node (node (lf 828750302635278472) (lf 8265096213702441074752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115943859833552900) (lf 111058527043658) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1892553) (lf 3506557)) (node (node (lf 12013838499) (lf 1103463281693196296) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 101164197462024) (lf 59928551661581) (lf 59928551661581)) (lf 8523817079) (lf 1736788))) (node (node (node (lf 10000343173) (lf 8633913990591875072044) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1130512368456482842) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 738675007189975066) (lf 48933972287513) (lf 48933972287513)) (lf 3277079)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405487) (lf 1130525563669954602) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 999890383050309670) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391835)) (node (node (lf 2214846491) (lf 8634058121173113978952) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 666607514862911496) (lf 56629748359235) (lf 56629748359235)) (lf 137454725906634) (lf 125354526933016)) (node (node (lf 125355869642914) (lf 134702523547656) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 7010429357724455305228) (lf 7449731143) (lf 7449731143)) (lf 206716307144792) (lf 112163071557696))) (node (node (node (lf 109960827576452) (lf 8634058105779951190060) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824083) (lf 1130514567882424352) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 87966836195360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411)) (node (node (lf 116558232961156) (lf 7379562422871689527354) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028256) (lf 138001461477438) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 122052099637296) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 14966579355) (lf 8412724216084984234060) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061188665352) (lf 6125039683181291503624) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 1007735) (lf 136349643374616)) (node (node (lf 3288637449) (lf 1130484879725854732) (lf 3288637449) (lf 3288637449)) (node (lf 1843401) (lf 7305658327697637818380) (lf 1843401) (lf 1843401)) (lf 2007261) (lf 119860458373196))) (node (node (node (lf 385041) (lf 126456320278586) (lf 385041) (lf 385041)) (node (lf 136352328261784) (lf 1130525563267301412) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 101166076002340) (lf 6510321755) (lf 6510321755)) (lf 3309887)) (node (node (lf 48930482233365) (lf 8634031091878768312378) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235326147) (lf 138001460871230) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 999903577189843006) (lf 15369789605) (lf 15369789605)) (lf 3391859)) (node (node (lf 123708011454609) (lf 9371981937213971415130) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 7231871349203642138632) (lf 58829979607107) (lf 58829979607107)) (lf 2023635) (lf 102266124582956)) (node (node (lf 102816082649251) (lf 134700106907668) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569875) (lf 6125039689778361270292) (lf 14698569875) (lf 14698569875)) (lf 3195139) (lf 126458467762266)))) (node (node (node (node (lf 106663500726404) (lf 105564659515436) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119165653132) (lf 1130514567211335702) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577716375) (lf 6272631657866327261206) (lf 16577716375) (lf 16577716375)) (lf 3211535)) (node (node (lf 10805715081) (lf 136353133035596) (lf 10805715081) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 134701315375142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 882806693175001126) (lf 15101321435) (lf 15101321435)) (lf 3195211)) (node (node (lf 1270064574955216914) (lf 9150593972437638709312) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 117111747322053) (lf 16442572888) (lf 117111747322053) (lf 117111747322053)) (lf 2040009) (lf 3408255)) (node (node (lf 15235080355) (lf 1103466580228128776) (lf 15235080355) (lf 15235080355)) (node (lf 13758980237) (lf 891787500392595464) (lf 13758980237) (lf 13758980237)) (lf 1040503) (lf 1884262))) (node (node (node (lf 11074117765) (lf 7527172396562072010796) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1130525562596212762) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 101165405241370) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 134702925594672) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 93464394334250) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244383)) (node (node (lf 2080595991) (lf 9150593976835685220424) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558850879559) (lf 5682272789415183171592) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7315742821) (lf 139648178307096)) (node (node (lf 319523) (lf 1103489669972656136) (lf 319523) (lf 319523)) (node (lf 1827023) (lf 8191020978444014092300) (lf 1827023) (lf 1827023)) (lf 1007723) (lf 128655746220096))) (node (node (node (lf 1206988890464952324) (lf 9150611975841031946284) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 4228177943) (lf 137999447605280) (lf 4228177943) (lf 4228177943)) (node (lf 121510733439179) (lf 855771896036704288) (lf 121510733439179) (lf 121510733439179)) (lf 3326251)) (node (node (lf 10268893331) (lf 8265006138411358617658) (lf 10268893331) (lf 10268893331)) (node (lf 106115557171361) (lf 134703731900490) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 104465953390654) (lf 15772475619) (lf 15772475619)) (lf 3457383)) (node (node (lf 1318945) (lf 9150611993433217990732) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 6125057697579801018376) (lf 110514274869385) (lf 110514274869385)) (lf 1007715) (lf 8265042148516679974936)) (node (node (lf 162730942431240) (lf 1130493675819008012) (lf 162730942431240) (lf 162730942431240)) (node (lf 1728595) (lf 76971719917580) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 128656551526476))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 134701314867238) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 855785095276511268) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 84122774184073) (lf 9371927876426256826426) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 1103503967650562116) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 108859033845830) (lf 65428391780423) (lf 65428391780423)) (lf 3424633)) (node (node (lf 1008911880453079184) (lf 9150639026026098540640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12175328519692063694914) (lf 765686706665242632) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2056371) (lf 116559775957036)) (node (node (lf 1053937981860438178) (lf 1103489670777962516) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933972254741) (lf 6272631656766815633428) (lf 48933972254741) (lf 48933972254741)) (lf 3260675) (lf 125359358771296))))) (node (node (node (node (node (lf 548869) (lf 126459138850916) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1130488178931875862) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 7231871355800711905300) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 113261375897744) (lf 119860189937736) (lf 113261375897744) (lf 113261375897744)) (node (lf 103916399648939) (lf 138001058676774) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 7305793448880598712356) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 88520954912905) (lf 9371999934020294885434) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 138001997561926) (lf 55530505183301) (lf 55530505183301)) (lf 15504007367) (lf 3187075)) (node (node (lf 3422855203) (lf 138000118751274) (lf 3422855203) (lf 3422855203)) (node (lf 981897982156300482) (lf 855758700152225800) (lf 981897982156300482) (lf 981897982156300482)) (lf 991349) (lf 128654404042796))) (node (node (node (lf 1409392645) (lf 125355869110316) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1130491477735243802) (lf 3288719399) (lf 3288719399)) (node (lf 135254024700054) (lf 765694403246637078) (lf 135254024700054) (lf 135254024700054)) (lf 3178773)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 138001058709546) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 101166210727974) (lf 140202833862815) (lf 140202833862815)) (lf 3375445)) (node (node (lf 120409073868947) (lf 7822338331533634011208) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 6272523563778688778248) (lf 125908377182341) (lf 125908377182341)) (lf 59930565173291) (lf 94568200896536)) (node (node (lf 3020202019) (lf 1130493675550572552) (lf 3020202019) (lf 3020202019)) (node (lf 14832738445) (lf 5682263784414951669772) (lf 14832738445) (lf 14832738445)) (lf 17114783975) (lf 112162668904506))) (node (node (node (lf 1122313) (lf 9371846803936382615596) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 1130496975696117792) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 738678303040503840) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 10182981044251920580612) (lf 136354743648356) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019871287689374) (lf 134703730999344) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101321377) (lf 999892582073565226) (lf 15101321377) (lf 15101321377)) (lf 3408225)) (node (node (lf 6375858207) (lf 9150639012831959007304) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278210) (lf 828744803935240200) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7315497005) (lf 102264782405656)) (node (node (lf 126455515504802) (lf 1130514566271811592) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695945) (lf 675616915825278988) (lf 1695945) (lf 1695945)) (lf 2056411) (lf 119860189937736))) (node (node (node (lf 112711552835717) (lf 105565599039546) (lf 112711552835717) (lf 112711552835717)) (node (lf 1396180759832051734) (lf 137999715532836) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 120410684874907) (lf 7231871364596804927524) (lf 120410684874907) (lf 120410684874907)) (lf 3424567)) (node (node (lf 18143619768341) (lf 9371810782835944980538) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 16845832302) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 108863999901766) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457387)) (node (node (lf 10625756967207516225552) (lf 9150611997831264501844) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495625) (lf 7231862342004387381256) (lf 13490495625) (lf 13490495625)) (lf 2023669) (lf 9150539907251877609496)) (node (node (lf 10994736881380318609451) (lf 1130511268005314572) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14698586323) (lf 76973196640268) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902398014) (lf 125358553464916)))) (node (node (node (node (lf 1161964990027153412) (lf 128658296356966) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 59926672416781) (lf 1130494776001740822) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 765693306419363860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 3288473613) (lf 139651399532616) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1130511269750145062) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 999889283538681892) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 720660063086346376) (lf 9150485886046581620800) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926090784102505085681668) (lf 134703731114058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892581) (lf 3416479)) (node (node (lf 87650737709102135901454371) (lf 16845283438) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1053962173398212802) (lf 882806691161735176) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2007269) (lf 1572928))) (node (node (node (lf 4630683653) (lf 139649520484396) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 137999044444186) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 855766398478565398) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (node (lf 8523341883) (lf 1130514568553513002) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612367) (lf 882796793812254758) (lf 140202699612367) (lf 140202699612367)) (lf 3277145)) (node (node (lf 119859250946194) (lf 8412670170690432434248) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288176133265261609034) (lf 116558433779736)) (node (node (lf 125905692565667) (lf 1130496974085505032) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 6272559594774731063308) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583256) (lf 128655343566906))) (node (node (node (lf 9740205143287027277828) (lf 8265096202707324796972) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 417827) (lf 1130507970812559392) (lf 417827) (lf 417827)) (node (lf 52232909840411) (lf 747685504979615776) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 954846693886673028) (lf 136355146301546) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 138003608223792) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 12348932144) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 14966595743) (lf 9150539935839179931724) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 828747002958528520) (lf 48933166964745) (lf 48933166964745)) (lf 69826438291535) (lf 123155503644696)) (node (node (lf 3288653861) (lf 134699302109192) (lf 3288653861) (lf 3288653861)) (node (lf 13758963857) (lf 7231862344203410636812) (lf 13758963857) (lf 13758963857)) (lf 1711434936395595868) (lf 136352864600136))) (node (node (node (lf 112161729937549) (lf 119859250413626) (lf 112161729937549) (lf 112161729937549)) (node (lf 12886417560) (lf 1103489671851704356) (lf 12886417560) (lf 12886417560)) (node (lf 9224362949183415074970) (lf 828755800930730020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803)) (node (node (lf 48930482233367) (lf 8633995063081749282874) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277955) (lf 134702925807678) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 882809986475393086) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342703)) (node (node (lf 123708011454623) (lf 8634085152666482901082) (lf 123708011454623) (lf 123708011454623)) (node (lf 50033081294923) (lf 738665113061720072) (lf 50033081294923) (lf 50033081294923)) (lf 2007219) (lf 9150638986443679940632)) (node (node (lf 102815948431523) (lf 137998105427980) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 828744804740546580) (lf 1728707) (lf 1728707)) (lf 1148555360443547838) (lf 139652204838996)))) (node (node (node (node (lf 1335443) (lf 139653681234026) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 1130507970141470742) (lf 103915460059277) (lf 103915460059277)) (node (lf 14161600663) (lf 693636811892932630) (lf 14161600663) (lf 14161600663)) (lf 3260685)) (node (node (lf 9731940489) (lf 125358016593996) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 134701315194918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756454942) (lf 891803990382477350) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457353)) (node (node (lf 828750302635262088) (lf 9150539929242110165056) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111478853827) (lf 138002266177610) (lf 117111478853827) (lf 117111478853827)) (lf 16711999689) (lf 3539325)) (node (node (lf 15235063971) (lf 1130484879457419272) (lf 15235063971) (lf 15235063971)) (node (lf 12249124504285601153092) (lf 855758701897170952) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8121147495) (lf 1785946))) (node (node (node (lf 11074084997) (lf 9371783753541599313964) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1130514567479771162) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 828753601236353050) (lf 66526426865689) (lf 66526426865689)) (lf 3293463)) (node (node (lf 10403111059) (lf 139652607492186) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405471) (lf 138000118693930) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 91266847801382) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 2214846487) (lf 9150566955237920948296) (lf 2214846487) (lf 2214846487)) (node (lf 1468216364308684866) (lf 828743704423596040) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 137454725906602) (lf 126454038577176)) (node (node (lf 125355399856260) (lf 138001058430984) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 7231790286609372577804) (lf 7449862223) (lf 7449862223)) (lf 136905708437688) (lf 116561118134336))) (node (node (node (lf 109961364447364) (lf 8634085127377715462188) (lf 109961364447364) (lf 109961364447364)) (node (lf 102266595197074) (lf 134700912541728) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825607806998102042) (lf 855785095008075808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195179)) (node (node (lf 116558434312324) (lf 7527136375461634375738) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115691421881) (lf 134703329247300) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772459235) (lf 7382695984) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 12819095703) (lf 8634085144969901506636) (lf 12819095703) (lf 12819095703)) (node (lf 1477229061188648968) (lf 720650710391455752) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 974947) (lf 139648178307096)) (node (node (lf 162730942447652) (lf 1130485979237498892) (lf 162730942447652) (lf 162730942447652)) (node (lf 1646737) (lf 747674509863337996) (lf 1646737) (lf 1646737)) (lf 2007229) (lf 123158993305676))) (node (node (node (lf 647185) (lf 128655343566906) (lf 647185) (lf 647185)) (node (lf 136352328261784) (lf 137999716040740) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869909) (lf 882795691481890852) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 48929945329673) (lf 9371900854828492554298) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624729795) (lf 1103490773510832196) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 891820485741428804) (lf 15369543845) (lf 15369543845)) (lf 3252619)) (node (node (lf 864779649745617040) (lf 9150639022727563657306) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12175256455500821782594) (lf 7305658325498614562824) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2023603) (lf 105564659515436)) (node (node (lf 129205167055019) (lf 137998641790996) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 828750302298767380) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 128657491050586)))) (node (node (node (node (lf 1089541) (lf 109962706092076) (lf 1089541) (lf 1089541)) (node (lf 103365704237196) (lf 134700241453078) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577519767) (lf 738672805482364950) (lf 16577519767) (lf 16577519767)) (lf 3244303)) (node (node (lf 1187977) (lf 139651667968076) (lf 1187977) (lf 1187977)) (node (lf 12953559227) (lf 137999850258470) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 891813892429758502) (lf 140202833862875) (lf 140202833862875)) (lf 3244363)) (node (node (lf 1270064576834289691) (lf 9371972915721065496640) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 125908377215173) (lf 16845226072) (lf 125908377215173) (lf 125908377215173)) (lf 136354878750920) (lf 3441023)) (node (node (lf 12013887651) (lf 1130488177992351752) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 909801897425715208) (lf 121509793849541) (lf 121509793849541)) (lf 974951) (lf 1917034))) (node (node (node (lf 13221601413) (lf 7822320301741961707564) (lf 13221601413) (lf 13221601413)) (node (lf 104465350082726) (lf 137999044952090) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526426767385) (lf 855768597501820954) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866543) (lf 138001460478000) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 909828291207708714) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277151)) (node (node (lf 4228112411) (lf 9371954905720602493000) (lf 4228112411) (lf 4228112411)) (node (lf 1468229558850871362) (lf 5903633718300100444168) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 7315742797) (lf 7379472332187444281368)) (node (node (lf 385063) (lf 1130511267736879112) (lf 385063) (lf 385063)) (node (lf 13893198023) (lf 666609718046916620) (lf 13893198023) (lf 13893198023)) (lf 1007707) (lf 136352327729216))) (node (node (node (lf 1207006482650996740) (lf 9150620983040286703660) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7986470951) (lf 1103473179177041956) (lf 7986470951) (lf 7986470951)) (node (lf 121510733373595) (lf 882793493800976416) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 10671562903) (lf 8412580091001303466042) (lf 10671562903) (lf 10671562903)) (node (lf 106115624304824) (lf 138002266783818) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007363) (lf 999903583229689918) (lf 15504007363) (lf 15504007363)) (lf 3506535)) (node (node (lf 53330676293663) (lf 9150566961834990714964) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646791) (lf 6272631650169745866760) (lf 1646791) (lf 1646791)) (lf 1007699) (lf 9150485864056349065240)) (node (node (lf 1400875) (lf 1130494775330652172) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 101164465717260) (lf 6107603027) (lf 6107603027)) (lf 69826975227967) (lf 136353133035596))) (node (node (node (lf 1695889) (lf 126456722931776) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909034) (lf 137999849750566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 891813892295540772) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 101715094462613) (lf 9371972912422530613306) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235375299) (lf 1130525565414785092) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 999910174259609674) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 8265006124671624741008) (lf 9372063005305799114848) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 120410416455883) (lf 828755799051681800) (lf 120410416455883) (lf 120410416455883)) (lf 1859795) (lf 119858310889516)) (node (node (lf 1053944579064430763) (lf 1103490770289606676) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102762974726248130400632900) (lf 738671705970737172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163) (lf 126458870415456))))) (node (node (node (node (node (lf 286739) (lf 128658162139236) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1130491477466808342) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653364932) (lf 7305658332095684329492) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211529)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 1103486373450989606) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 882795692824231972) (lf 15101305037) (lf 15101305037)) (lf 3260741)) (node (node (lf 101715631349909) (lf 9372062984415078187066) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042054213) (lf 1103503967784779846) (lf 55531042054213) (lf 55531042054213)) (lf 16577781959) (lf 3219847)) (node (node (lf 2886000675) (lf 16845283376) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576194228418) (lf 891787497708060680) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 958565) (lf 136350985551916))) (node (node (node (lf 2483134469) (lf 126455380754476) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 1130493676758532122) (lf 4228259887) (lf 4228259887)) (node (lf 135254830006422) (lf 765694405930991638) (lf 135254830006422) (lf 135254830006422)) (lf 3195157)) (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 1130507971483648042) (lf 4362592315) (lf 4362592315)) (node (lf 14967070927) (lf 855775194571587622) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 102265185853586) (lf 8633995070778330677320) (lf 102265185853586) (lf 102265185853586)) (node (lf 8412670172896167502018) (lf 630578717843881992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076801099) (lf 1245208)) (node (node (lf 6778298403) (lf 1103473177297993736) (lf 6778298403) (lf 6778298403)) (node (lf 990904631520952460) (lf 5903624713299868942348) (lf 990904631520952460) (lf 990904631520952460)) (lf 2089207) (lf 116560715481146))) (node (node (node (lf 4899020805) (lf 8265060173910305767468) (lf 4899020805) (lf 4899020805)) (node (lf 11215908654132681342992) (lf 137999447097376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189211) (lf 738678305724858400) (lf 52233044189211) (lf 52233044189211)) (lf 3244321)) (node (node (lf 117108257235091) (lf 139653278580836) (lf 117108257235091) (lf 117108257235091)) (node (lf 9371810785588751483038) (lf 138002265882672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101304993) (lf 104465953177648) (lf 15101304993) (lf 15101304993)) (lf 3440993)) (node (node (lf 10805829787) (lf 9372062992111659581512) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 7010438362724686807048) (lf 1646665) (lf 1646665)) (lf 69826438324327) (lf 109961363914776)) (node (node (lf 15436406946) (lf 134699301928968) (lf 15436406946) (lf 15436406946)) (node (lf 1843407) (lf 693631314334793740) (lf 1843407) (lf 1843407)) (lf 2056379) (lf 123158724870216))) (node (node (node (lf 94567664820356) (lf 109963645616186) (lf 94567664820356) (lf 94567664820356)) (node (lf 1396180759026647062) (lf 134702523777060) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 9224371956933029675210) (lf 7305658340891777351716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473719)) (node (node (lf 13745439023113) (lf 7822320309438543102010) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 1130511271360757822) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 108864000081990) (lf 1876069) (lf 1876069)) (lf 3506539)) (node (node (lf 87046201075363972919787536) (lf 9150621005030519259220) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495625) (lf 7305649318299359805448) (lf 13490495625) (lf 13490495625)) (lf 2056437) (lf 9371900836136794882072)) (node (node (lf 10994736881380318601250) (lf 1130512367516958732) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14295916739) (lf 5903633724897170210836) (lf 14295916739) (lf 14295916739)) (lf 140204310257855) (lf 126458065109076)))) (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 1130496975025029142) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653250196) (lf 81369766428692) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 2214731785) (lf 116561923440716) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 1130512369261789222) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 90167336173604) (lf 53332690034767) (lf 53332690034767)) (lf 3227975)) (node (node (lf 828750302635278484) (lf 9371846814931498893376) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681079912863791333380) (lf 138002265997386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16711999717) (lf 3441021)) (node (node (lf 11208532131) (lf 1103458883646619656) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 891813890416492552) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 1638472))) (node (node (node (lf 4630814725) (lf 7084387488397454164012) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 1130507970409906202) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 909809594007109654) (lf 53332287332377) (lf 53332287332377)) (lf 3211543)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 134701583630378) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587343) (lf 891803991590617126) (lf 17114587343) (lf 17114587343)) (lf 3342681)) (node (node (lf 981886983952621714) (lf 9150539933640156676168) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412670172896167501956) (lf 6051198663690790535176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 109412288167125515646877738) (lf 119856968712216)) (node (node (lf 125905692565637) (lf 134699301601288) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 666609713886167052) (lf 7449731147) (lf 7449731147)) (lf 206716307161204) (lf 136351925076026))) (node (node (node (lf 83572548509828) (lf 9150539918246993887276) (lf 83572548509828) (lf 83572548509828)) (node (lf 417811) (lf 1130511269347491872) (lf 417811) (lf 417811)) (node (lf 50033349713947) (lf 747685506456010784) (lf 50033349713947) (lf 50033349713947)) (lf 3424553)) (node (node (lf 116558434312338) (lf 139653681234026) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356162593) (lf 16442572848) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 104459510726704) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 10671579287) (lf 9371900864724097204300) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 693629115311538184) (lf 48933166948361) (lf 48933166948361)) (lf 69826438291503) (lf 125354526933016)) (node (node (lf 2617548809) (lf 137997836992520) (lf 2617548809) (lf 2617548809)) (node (lf 1843405) (lf 738667310608580620) (lf 1843405) (lf 1843405)) (lf 2056413) (lf 139651399532616))) (node (node (node (lf 112161729912964) (lf 123157785346106) (lf 112161729912964) (lf 112161729912964)) (node (lf 16644571321) (lf 1130514568150859812) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956382669815962) (lf 7231889378995314442276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522875)) (node (node (lf 48929945346057) (lf 8043735281518988918842) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 138001460691006) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 891817185730150462) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3482023)) (node (node (lf 106113677861009) (lf 9150593986731289870426) (lf 106113677861009) (lf 106113677861009)) (node (lf 58829979623499) (lf 828753600028393480) (lf 58829979623499) (lf 58829979623499)) (lf 2056439) (lf 9372062965723380514840)) (node (node (lf 129204227498147) (lf 1103472078591655956) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728659) (lf 7010438369321756573716) (lf 1728659) (lf 1728659)) (lf 140204511576254) (lf 123159932829786)))) (node (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1130511268676403222) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716423) (lf 828750302432985110) (lf 16577716423) (lf 16577716423)) (lf 3293453)) (node (node (lf 10805715085) (lf 126457528238156) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 137999850078246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932668928030) (lf 91265371078694) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3490121)) (node (node (lf 1269787) (lf 9371900858127027437632) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 134705073340504) (lf 117111747289283) (lf 117111747289283)) (lf 2040037) (lf 3359103)) (node (node (lf 11476983971) (lf 1103464381204840456) (lf 11476983971) (lf 11476983971)) (node (lf 13758980293) (lf 882780299661443080) (lf 13758980293) (lf 13758980293)) (lf 991351) (lf 1835104))) (node (node (node (lf 13221568645) (lf 8633941012189639344172) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 134700509888538) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 747682206444732442) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 16443179056) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690051105) (lf 999890384124100646) (lf 53332690051105) (lf 53332690051105)) (lf 3473755)) (node (node (lf 4228128799) (lf 9371927884122838220872) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347394) (lf 7010429355525432049672) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 137454725709994) (lf 128653061865496)) (node (node (lf 1026915284114751620) (lf 1103486371437723656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695947) (lf 7305577262904345001996) (lf 1695947) (lf 1695947)) (lf 2056315) (lf 119859653066816))) (node (node (node (lf 109961364504713) (lf 9150593961442522431532) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228276263) (lf 137999447425056) (lf 4228276263) (lf 4228276263)) (node (lf 122610379350227) (lf 909828290536620064) (lf 122610379350227) (lf 122610379350227)) (lf 3244331)) (node (node (lf 1237015) (lf 7822284280641524072506) (lf 1237015) (lf 1237015)) (node (lf 106115691421857) (lf 134703463465030) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 882809992917844030) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 14966579351) (lf 9150593979034708475980) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 828750301493461000) (lf 13490512069) (lf 13490512069)) (lf 974931) (lf 9150449835259330035736)) (node (node (lf 162730271342600) (lf 1130491476795719692) (lf 162730271342600) (lf 162730271342600)) (node (lf 1843345) (lf 828755799320117260) (lf 1843345) (lf 1843345)) (lf 1810621) (lf 125358016593996))) (node (node (node (lf 1216014783430770704) (lf 136351925076026) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1531963) (lf 1103475378334548006) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 891802890870849572) (lf 6241869901) (lf 6241869901)) (lf 3375425)) (node (node (lf 48930482233353) (lf 8486484160886587736122) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161600707) (lf 1130512371275055172) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 107759522218052) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375481)) (node (node (lf 1008894837821472912) (lf 9371999951612480929882) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12175328513094859710530) (lf 747672310840082440) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 2056419) (lf 109962706092076)) (node (node (lf 129205167022243) (lf 134702523645972) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933972369429) (lf 720657310145576980) (lf 48933972369429) (lf 48933972369429)) (lf 3227907) (lf 136354072559706)))) (node (node (node (node (lf 872488965) (lf 112161729380396) (lf 872488965) (lf 872488965)) (node (lf 103365704188044) (lf 137998776336406) (lf 103365704188044) (lf 103365704188044)) (node (lf 135254830104774) (lf 738672808166719510) (lf 135254830104774) (lf 135254830104774)) (lf 3260687)) (node (node (lf 1319057) (lf 119860995244116) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 134701583302698) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 909828290939273254) (lf 15101321423) (lf 15101321423)) (lf 3293515)) (node (node (lf 10404369013426501148690) (lf 9150639008433912496192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 117111478853765) (lf 138003608354910) (lf 117111478853765) (lf 117111478853765)) (lf 1925227) (lf 3473791)) (node (node (lf 15235113123) (lf 1103469878763061256) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 999873890375893000) (lf 112713566560397) (lf 112713566560397)) (lf 17114800375) (lf 2031736))) (node (node (node (lf 11074183301) (lf 8265042159511796252716) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 1103472079396962336) (lf 4362477615) (lf 4362477615)) (node (lf 12691792317210304249880) (lf 882790195266093082) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277083)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 134703328297008) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348640) (lf 101166478983210) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3318163)) (node (node (lf 6375596059) (lf 9150611991234194735176) (lf 6375596059) (lf 6375596059)) (node (lf 15503794375) (lf 6051207670890045292552) (lf 15503794375) (lf 15503794375)) (lf 7315742765) (lf 7822194189957278826520)) (node (node (lf 843815) (lf 1103490769484300296) (lf 843815) (lf 843815)) (node (lf 14966972619) (lf 6051207673089068548108) (lf 14966972619) (lf 14966972619)) (lf 1007675) (lf 139650862661696))) (node (node (node (lf 9887797121270329483268) (lf 9150638997438796218412) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7986470935) (lf 1130494776941264932) (lf 7986470935) (lf 7986470935)) (node (lf 122610245066955) (lf 891800693055733792) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 10671546515) (lf 8486367067296275890234) (lf 10671546515) (lf 10671546515)) (node (lf 106115624304800) (lf 16443179096) (lf 106115624304800) (lf 106115624304800)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3539303)) (node (node (lf 53330676293657) (lf 8412724220483030745172) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512009) (lf 738665108900970504) (lf 13490512009) (lf 13490512009)) (lf 811091) (lf 9371846792941266337816)) (node (node (lf 58827831877675) (lf 1130496974353940492) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 101164465897484) (lf 5704933443) (lf 5704933443)) (lf 69826438225983) (lf 139651667968076))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 101166210785318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 909828290805055524) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 88520954929289) (lf 8634112156672061128762) (lf 88520954929289) (lf 88520954929289)) (node (lf 8338874188302428700867) (lf 138001863524420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 111058057101386) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)) (node (node (lf 1008911880453030032) (lf 9150639028225121796196) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 120410282221763) (lf 7231889363602151653384) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 123156845821996)) (node (node (lf 1053944578930204834) (lf 1130514567077117972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974726248130400632852) (lf 738671708655091732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251) (lf 128657893703776))))))
set_option maxRecDepth 524288 in
private def p24090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17142e18d5907120e6c4f34dff812602444d04dfd879205f26fdc135027628924edc20513b535360198d4c9a272a4c27e8b008c231c1c30846f18ac6173468986f08c0716143018d7a9bf31c1c32a4df7826601dc02e8df58c321c143074dad876e36b26f9c3af07662c026f8c61d00ed37be37a868e9bdb2b0c6f5c4fd1bd536b62e285c31b5937ae175833c9bbf17142e183af0766371e5638d59158536c66ac8b089b0717142e083b51a462aca163c2c51b060b1c6e34d918b8e17040a582ca93ff00d469f48538066013a2fac3b701090b1e6ec8daf0476171c2e285c30b820b1c6c482cb03860204098815902a2004400c8181031e0e346d885f5145a27845328aa1159a2b1c22682090ef917d66c888530bea081410389da90a708a45378a53146a2c4404983b510a6371407289fe9b2317144ef8a6114562ab4559820b1b2136c60aa8daf1b62283a6c1c23b10c6360a6e3c5d10b8e17046ef814b1b8d197e37a86308bfb01dc31082470bfa197a6f3c18f007606c26f1c7050c59378601880669b2f01dc6cb86049b07360c6dac23b0385360e2e8823b1b0608640088ddf00f2019a31fc6e90c7d214e0e982050bea2b746da89c48beb08bc2e285c3075e14ac42981e30caa17d430d8077012628942268a589bbf08ec6f04db1802a36ec00c85c50b8602040ac8155071a28445058a0514362884102852b089a214a6c1c5c70b86377a162c5d10b8e170c1628d831b6208ec10c8ddf832e08026ebc3570655370627c833c9b63360c53a8ddf1bae15e42b78a9d039e273c5728031009e014c1b08d9b820610926c1cddf1bae0b14109803b156a2b441118d83026205640aa815102962c7c5118a3d14b6363404980771b0a2a740e889cf009e038c6e04d839b06296c2e385c11b620b0a6c1cde7139e378c0718ad10126366c0ad85c70b820b0c6e482cd0206058451186431b0637a62f8862d01b1379e6f0823b1bcb2a740e88ad09bc7377c01d8dd7009d37862e385c10595377e6ec82c49bbb1c1c31d4ddb889a046a6ecc5d10b8e170c10e821f0472374a6ebc2c50ba2171c2e1807b013208746eac21f1ba70644100468b8e0a1a2a6e8c7070c35373e32181629b83029c6e044ff8ba2171c2e084fe9b9b05846e5c0771b2e190a6e4c5d10b8e17046e3c2e305850b161628ad0858f171c2e0814b05b20b1a162cdaf156a0b141028a75040e27b401d8d8900cd37160538dc380ee370630e8dbf8bf218c406c4dbd807602540334dbb82a226326dcc03b00cd36de05680e09b6b04240274dab8c8a364e3838626858b364c2e385c105960b1411d8a9d15a207340d98a749b2717142e185790ade05640aa8151163e364c6d54db380a20d7c20f4db185b22b926d7c5c70b8606e26d6c39b0711360e05080a71b0536ae58a8da99ab210a26d3c10b1b4b00c40274da38e361b8638686e09b33171c2e28d98837308e40fe41b3836600440dc4da18b8e17046cfc2d9058536762e385c50255366e09885c70b8a04cc09a8a3d1446366605a812e9b2f1c1430c4d95896a05926c9ca3d0b8a3646226877c9b1f00e40334d8d8b8a170c1d883ad1616356458a4d8b90c629d26c4c5c70b82361e03c807b0595361611d8863831e070a42ec18f038913fe03d82e3058d0b1616285c30a2e13fc42f45ff802600640d844ff858a146458e85c11086218c286885d0b3213446c2871d0bfe1b6427f834d0692273c57f8d27806e349a6c2c5c110c616dc15285e29b07263451e4d81812a014a301c7170c061c2638485cc931b171c2e2812e858b0a944c685b7058a342e2e08788858b164c68542c3858a01fc16146698b1e0c6c24484068c0318043344d7f8b1e16d20ccc1990336160a6bec5950b5935ee2c98d729adf35bc3354d79813e05ea362c5cd097e1b143854d778326006a2f2c59b0bc935d616982650cef19dc330c7190cc11b1638686c49ae716e42f24d71890617625bec5c10b3e17aa5a6cb8b16fa09ec5a646b18d6235be38c86f69adb17fc33282649ad708e40fc4d698976359e37d86fd0d8d35962cd82ab04c5358e00780170651358611c81fa9abf064410881f89abb0adc14a4d5b8bae12140bc817702960b7269bc2f51a6d35661de82f50719355e065801503690a662e3829f053135562e382989aa717046a8c2a10bb1353e2d483449a9b026c08280509a971a446a4c6e90c65141e1a285050a0e160a0cac5cd0da21bf43874193832606542c144218b5210841de83449a8f0efc1c64d458136052407f81749a8715c42be84229a83026c0a480ff02ed05fe04d810b009d05e60bf807902f134fe1b480529a7b162c2cf85b49a7701fc0bd4d398b82170c2e389049a6f0ef41c24427884e15cc2104d35898e1762699c4c10bb134c64e2844d1395130e0a6817709861762697c423084216a46964d1985de3462696c3b91a570d5c694c2ed0689349e04e8d2586ca014a691c14d098a34861dd84b29a3f0ee41af83449a3b027468dc36500a134661cb8d17876e0e1233cc5cd05a21c2c38686789a2b17343588d138e321c22688c5850b5e13ac687c6f90d9f1c343674d0d890e1762685c5af0bc6342637b8d078e321c5a682c0bb025116ce2c284370b6516c62c285970b610fa61f383e90035340e2df824b054e09f2680c197046e072a2d6c5850b59) (q (ReplayFast.packedGroup 6 0x80c53e8091044e17f2319c5c50b82171c48c82ad11b117e603f81bb14863644544822d029a2a646858a7d026201e404885fd0406081c10289dd1b72297a0dec44d1b522a4a0ddcde91c1606ec0ad8a7d0bf237220ddc159011e369c09880810b8a170c31986470c921bd437485f70c62187c51c81d1037a06ec5168acd014e01dc00683ad05ca392a51cc0eb0262000406c4633947218cc374861f011e04c40e881bd1cb128e6098808f01d6059c0ac8da71cda28ec25c8a389cdb04c4732c0a701b137a66f48a891b4e28a4075813100fe170c2e38e6704f629e410081911cc939ae0e98a5e9ccf029c7344e0b8b82171c16682c31cce37a612d8e0b1b4e28bc05380eb011e04c4735804d1bd21812735c079003a007c01189e31cd62b9a705c3471c162b9c1a78aee9c17369c51780a701d6023c098808100f2036431687050c1e190c0b184b507b20e3c1d18e0b13c539ae1d180689ccf0b342e385c105862a2415382ab1ccd39a608c8dbf0c79399e2e085c70f61399652f81d314f9396603b8ddf9bbe2b4271bcda9155937fe0228dfe9c3708b41118abc9b4f369c0a98e59153238cc55981171c06020403f85c50b86070c00c838d163e14ac5884da79cb201fc2e285c30b8e386c6d38e3714f1369e72c8d0b02a22a246d381171c0604c411680770c3a1bd43478e65152614ac54e4e659cb2342c04085c50b8635641c68a8f05ca0bbc19a834b1519342e2e285c31a15398e11a8ab49b8338cc6c58a608397020403f85c50b862bac6ac838d15d200641728dc10395386e0a98d9900fe15bc2bc8e1b0391362e03f8862943301fc6c54a17810201fc2e285c31ab20e3450c801905ca0bbc0e58a1709f239861a583369cbf07445084dff811e37fc5234e5d876a363272dca531ab2294272cc1511b32395e0e88e549c6f38dc1004e55957a096c5084e538cbe18f2728c92111c1374600680771ba217ca310c62103c2196635f86589c9f170c2e38a651ba62a82726ca3d04f62ad2725c38d158d1a1637a86849c93064410e4e47815a1972349c6750d2537d66fa80769c8b00ec1098e43832206c2720c61b00ed369e0478da7148538fe550827b1579272650f89c89c7b022402d804d1c7718243094e3984f6078271bc0150259295e52b80769c3f161470f4e358ba2087a719c5c30b8e38b2718c64502c119b6386866c8c2f196435f86169c5f1bec33d4e2d832e08dc1004e2b83a228b2518c34b146138a62d78e218b9a1be4386870a8ca31bbc3284e1b8a1210a2701ce031c420ab470d4e278ade15e420f4e259b96059252bc6e90c3d287e50f8a0701ee266250fc0ef01da26824e4ca1f14ae03ac4e44e2383a6289a701ce031c43170c2e387ac9c3f164c2d74e1d8bf229f2359c70d0d65380e70d8e030b6e38743314e038496166c2db826501ae380c2f2871b1c3b1c343368da09c37170c2e088ce9c3315bc703c5790845380e2b78579091a108a37dc6fd0df534e631080768d4f1c343534921859a24841558d3890c3170c2e38e02906f17042e185c71066218415488369c072384490c5c10b860a9c15689209bf72bac1d78af29b7b05441654da7828e36726ccc14f1b31368612582ad04fd29a604b8d8e8e2f1c6438b8d7a8c4f189c383860689ff28ac2958a34848f0b1c1238a85039a074453489b513fe01e404d84fe9a6334c44ce4247848e17e2685c3b1075a380a4c6c0951bc119760aa80e0848f091c0988d0b1b4e2634007817f048e342c6d38131131a005c2e28d991b420b146d785c30cba14ac6de8dcd876e0e326deca53026a286a6d3c1311b4e003c6de8a05020603826dec10b1b99369e0bf8a05020636240274da18b8620a2685c247026236846858a05131a005400781b1134928166fd8a050266281a685c2471b4204c46cc8d0b0266369a685c1d1133919760988a45026604d45158d99141d091e68582c50b8e170416182d9059a36246d781cd03a206ec6de8247135a27fc530465383c601dc6e88654848f08942fe82470a9619740f187050ca536f60468dff0126275c6de8a4093b7381c4ed89de9c2f02540274e15813a384e1b480569c230ecc1d783a913ce37cc4f4835f1b0300c46c04e0f8b8a170c5568d59155538362e285c30712279c1c78e0b803e0172704c091011a26424d2c1cd03a22692703c20b040e29826e6c2d9013605d26ddc1cd148117c62e385c102aa36841618d89059a17c4049808d1bfe275c0188103009d367e32386098dea18222f8cdcd01c2003c056804f1b3e17c43218da71b7607444ca4dbb9b7603c407989c89b9b038c0818d9f0be2190c6ddc1611b4f07444d04d9f8452186403b83af076607446cac5c50b8627146ac89c08bf30b1411482c70b8e17047028d9f0bf205546cc8da114520b0c1658a43059a020c11c813314f2365407080e31b9936566cc8a29148604cc70285c50b86170400b838d152614ac3fa8077089a186454c85f10966190c6ca45f9858e367c2e285c1141a17e409a81431486348c54c4d9f810e024c6d38a428bf30b1c50682c51c0a08a42e385c100ee18742fc86311b76367c5214dbb9b7603b454b4dbb9b760362702c5c50b860ebc1d98e03952635645474da7812202344d48da713b936ee05080a71b7519ae38c866a9c0302440468dad132136ee6dd8a2893cf) (ReplayFast.packedGroup 6 0x2464080817d096a125a6c1c44d158e38cc0e88a9284af113458a84470896397409f80471b1a2ab41178dc11b062bac6dc80770c361c1c32a82c704ad360e6c180849b830ee47134d8d889a36326dcc091158d369e5498d9183a22b1a12bc0470b82171c12b82cb15d5095e5498187045e26242db827b03c2079c29f852904ad36362e185c71c6608045498191039e29ba6c5c091011227826c1cac7155a0a942e885c7013e026452982df13d327a410e8aff840e37a2539c5d10b86171c0fe8201010a064451a4a4f80120cd2520c3d1010928d604c821e808f011c0a681491c3128666d689ea808f37fc0234a0b942a286c4c3c25f0395188e3118076923328842268a1a906f288c1d78a1a8ac7383c1d78ab48933177c24c44ff871e0e221b9c0eb01b1097605680d283cb380c27f8a3c839714ac1bd418b8b8a17042ef844d0ff106261168e62808f011c0e58189058e2af20c4c1cb1bbe011c71981cb154208b46d38a2d04f6261c09885c50b6e17042e185c700ee186c383863b0caa1a6c12e8ac31ab22b1c12f8ad10a56241447c81e703ca0ddc2ee8449089e062c0c485450de1097e116827b0012002c08f837303cd09766d381cb145a011c7198aa104f604c4040807f15a20974523825f159a055c50880eb1ccd097e7198aa104f617142e085c30b8e177c47d844d158e0e3400c81c284bb0cc42b785790292053421441cb906e369c0238e3302620b1c52f81cb04ba011c71982c714be20dc6d381310ba217042e185c704be158c03b8a0b0c3a289452282df0dea09ec47288e10d1e14ac48c4563875e158a505c14d008e097c50585df1b16074c5394a0b808e38cc1638a5f026201dc30f86e90ce209741588a0b03a63702505cda7008e09ec6c58e2284bf011c0e98a1884bb011c71982c714be20dc6d38131010217142e1825d04be28f452d8e4d029205345118b1f014e363403b861b0c3a1c1c37a863b0d1e047c2268b151ab20e3458582e505de0cd41a58afe84bf369c0238837058e38cc52f825d026202042e285c31242282c295856300ee187437a868f1232097c51a8d59071a28cc518c2e505de28c419a49198ac602042e285c30bbe151c48c814d14a635641c68a5105ca0bbc19b834b149d246604085c50b862c446ac838d16120b9417789188ac717142e185f9076a158a12fc27b106e011c09880770c36187438386f50c761a3c520814904be29860538118948338cc2e885c10b8e362c5208219142f081441a425f808e285c50d425984be09643784a0b826217142b785c30af229145158d830292053403b8ab30c3e1ba435e89dd1c6d158e1d9814d1b61097609881cb8ac629345178af10292097450a8077014e186c383863b1bb604c412e80770c3a1bd434781ca906f056c0238e3300fe17446c882c705be297c41b8863043127566f98b0b07562c5241bcda7008e38cc0988a0b01d603dc5308ab1106e36e410289d49b73081c41b4a6195e2055c50a4a0b83a6282a41bc5c10b8e0b3c6f488370bfa20e42a58a3c9417011c7198da7026237dc0ab8db9141629ac5138a6104f6399a6dcc04700fe36e26fbc07f1b7229ca6f3c61900ed275602389d502ae362c53949d581d627546f38a0a9bd30b3c13d882e9b2339746d380471c6604c403f82c714be01dc30f86e90ce2074c6c882cf0bfa080c6dc8a75144e29842ef827b056136e60c781c50a1a06ca6c8cd8b14d5297e70d8227154d09762e285c3075a0ec45758d5915d1011e52f8155008e06ee0dd8233046a2a220ddca9d04622bca023cd9114be05240aa81bb00fe170c2e38047153a296c5798b1f04ba2ad41008191039e29d212ecda7147a04c46c680770c361c1c31d80810b8a170c13d8119023a00042268b1507120e3c6fb8dad13d9011e6c88a5f02aa06ec6d385c50b86011c54c8af114760974559827b1b720ebc1d98db19b622c426dcc25d1566061c09880810b8a170c03b861b0c3a1c1c37a86550d1e079c2958b111ab20e3458482e505de13f448cce6115f9097603f85c30b8e08040c881cf14e5011e6c88a5f0292055409885d10b8a17041da82df008e36e403b861d0dea1a3c12e8de914862a245498a7d0bbe24626f4c07f03a2073c7274919859e113448c4db99b4e2792023cda7008e27967158a2893bb177c22684988de717142e08aa7155a177c226897284bb020403f85c50b86171c1b5838d00320b941778201155229e43798e0e808f0ed46c8813100ee187437a868f0c361c1c34d863b0c321c143078a5f0292055404085c50b8609746ac8389071a0e3c17282ef1b5a36e44ee80471c19277654689dd00460172023c4fd066e011c1a58df713c936e65218a51149e1bce27e8e6084bb0ed4098825d15d6113429586f284bb17142db85c10b86171c2ef827b11f62414226844b088e14a42918a931312095e12e82570de136a629588f89b23297c0a48dfe94bf06ec70c46f386f6002408d41bb8376055c72f8a0c8bf317142e183af0766396a2b1c14d02b229320dec70d0de6158a0ddc1bd037617e452f8d0b83a22b3252fc14d03a2291a2fcc48d01ae38620dec1bb01ae369c03f85c50ade170c2bc8a29148636440a68a89153217e40de8a398b8a17042e382a7055623ea2fcc1bb1486053454c8d0b00fe364454481310b86171c2fc8a7903fa))) (q (ReplayFast.packedGroup 6 0x23e447d811f0012001c05281e10406081c10286710a8e0cf2338ca0313da29d401f8a148c6318b40c4833b1c66297c03b861f0dd21af430e86f50c622a9c3388ab5000a2ac424c89888ce30cec7198aa7156a18b40c48a5f00ee187c37486bd0c361c1c34d80050ba217142e08a390c660b7c691849912090cee0c488b1067618b40dd80770c3e1ba435e861d0dea18c40028671153a28344c3433b83120cc419d88f704f622c247bc56f0aee142c00285c50b82170c2e388f911f623dc2a38de4942b026403348b183a22a2219dc62d037601dc30e86f50d1e06243388a9d14f222c419d498789322a62458c0831b0519c60e881888c5b04f409986710c59062600280470b8a170c0c48ad110a22b0c50c83b912e22a8429588b092e308e45394851858e29f456885d10b8a15dc2b785c30b8e0cc427e850b12e223dc0e7898703ba14ac0ef8ac710a236b410e4987954208e47274189800a2af409e8ad1046a01dc30d861f0e0e1ba431d86550d361af40c48ac31432285471989871541285655e8ad1027a001453e8a1509322b320c4cabd027a2b4411a80770c3a1bd43478005143e38cc5508189069a2b2a50fcad112e60eec19d4a198b8a170c6e3452983a214a250ac4191ca925ce198856f0aee142c2e285c1157a29f45688acd0bbe13f44b941899c3601dc30e86f50d1e186c383863b03ba001471f818893ab2af45028ad093930eec4e489d5142a28144c44a1587722ba2502c5c50b82171c13d85df11f527561dc8b0a93930ee455549898b8a170c2e38b0915662c7c6ac827b1b522c42482c005163e2acc50c8b11106f0bac0e5462d827a04fc57843a98b8a0ea42e08047096600142e189d5071234641e48af7160a0d3c3e245f181ee058a1b9c68d04af1c1c34d4189949e047a002c257120a00141638a14800b00142e282570b82011c54684b3096a045c02285c30b8e287c0c489891a4617c46ac8419140a37244e48e1d151e17e441b80a706e618b41618705059a190c0b34a8f80ee187437a863103a2097c50880a706e517c62b78579151e29445618425026617c456c4189800a06242e285c315d22a5c6ac8dfa943f06242234a1584ae062454685c50b82011c2598005096a01145748aef0ce210646918a1f026628540538373161f18b43828dce952f06ec002825703122ba420c8a1515de029c09d80ef1b85001612b8189152e111c16383b3157a2bbc3388229069a04cc07b80770c32187438286f50c0a1a3c026800506692a5e546818904ae17142e0844707660cec4c4868f0dea187403b813304be348c0e88a428ce317142e08d2314990cee1d98331152e0b941758af31a2619c419d4af38b8a170c1c64a9787660cd419e834d09fa2a5a546c3bb04ad2626114823314f9062612b8189120b023c048825f8b8a17046918a46831306242e28257077e170402384b30b8617141df81e7879e0e220c4c18904f604f412b81e704be2414580841914362c3c05380ef1cd1241612b818903ce17142e08047075212cc13d85c30b8e0db41b883cf11d9158e16788e084bf0cc44ea41e7831208b409e825700ee186c30e87070dea18ec32a863104be158c0f38b010832286c05380d901de2c3a2b1c25f031208b409e80770c3a1bd431882570ac6029c06c80ef1639158e58584191445097e0c4822d027a01dc30e86f50d1e186c38386550c7609ec12f81e70ce2158c19a4671869a2c3a2b1c63b0ac5079e13d822d027a14ac0f345638012046212fcb15031208b409e80770c3a1bd4347861b0e0e195431d825f1209062609e82570b8a170c2b18d59031219c4719898907663792338c36b1c1e0ecc55a41898b8a0efc2e1838d05de0b946ac82a5031238cc0dd80770c3a1bd43478de50ce226265798a8e8ce30cd419e834b09fa2a320c4c5c5077e170c1c682e506d6383c6c6868f0dea18740c480768ac7262433883b3075e158c7198d911c0919c64c48235027a095c03b861d0dea1a3c31886711c662ab46d38ab19556106450780a701b203bc5584da79c660bac6c6c335069a2ac2338c9890ce2095c09e823500ee187437a86311b1a28365478419141a029c06c80ef152d36361528af30832395a579c1d1158519c611a813d1b4e01dc30e86f50d1e0bac3388af30669360e2e185c7040206447354af3869a2a5a338c2eb00ee187437a868f0ce1262612b8ab5162a38cc54e898915e627524c4cab51c662a7415281bb027a01dc30e86f50d1e2624685cb0b15e7106412d8a2293130bac482c335069a2c72118c227046229f212bc2571312241450c8af11a16360a50cca19027a2bca50cc08914312bce58f822f0b8617146ac8b09076601dc30c87050c1e2b346d683b709fe27aa482c257156638cc482498984ae26240488acc91ff13f447f498984ae2c444c48af115e6360e1638a9895e7095c685498984ae2c7c1d7813d046a01dc30d87070c7619544c48e33156614ac13d81e783ce001c08c498984ae24166858a988ce313f419e44ff840e13fc12c45299c3a2a1212bc2570b8617146ac8e26888f0b145794259803e017a12bc44d04ae0964575823b1b4d09662268d83155a095c110807b162a2624223844b1cba04fc02385b70b82170c2e3827b0bbe24142918529158e024403b861f0dd219c435e82b1059a0b3c5298add04b2) (q (ReplayFast.packedGroup 6 0x12cc2fc86490dd2187c70880768a972b1c52980930b8a17042e1869b01061efc3dd84b30a9612d47124567962a17042ef87be87532b1c52982cf000a27142e882df047a2ab41b6827b012a18cc2b341658ba20b7c00283a91066062c0b28619134200c404a8a4b0de600144d080310ade15e449b84248c3308c409e80050b8a170416780930c322a744d48e05077612cc6e585f88c33024c167813d0b8a17043db83af00ee186438286430c3a0eec2fc84b28c3b04f404983af00ee187437a868f000a096c4cc84191bd627023dbc093059e04f400285c50b82273c1dd84b30bf21924374861f00ee0eac68545f9896a0254018816701c601a41e4805082cb08c409e85c50b821a6c04184b3096a05945218a5b0bf2275c046807704b6187450386f508321a3c6f58a5082cb04f416780930b8a170c0b2418b8ba20b7c3db8a5b031629623dbc5c50b6e17042e185c7059e23544b8898b0a4f1edc3d187bf0a4e1eea46ac5c512662c7a419c5d105be08c400289b114fa291c6ef8ad112e22b344198031012a1bcc2b78579084a00144d88031126e2ae2419c13d13c2022c03b861d0dea1a3c12d8a11083237b234dc5d10b86171c6ea81fc8753174416f823d0c760ea42b1869b012a18ca34dc3a90ba20b7c11885c50b820eec25984b5130d158e00285c30b8e273c4d689a10a5609ec2b1463b8b86171c34d8e3f1ca118ae315833b00d518ae53c825b141d188628980528acf17142e388d90b8223942e78b110922132446d436d955a2b1c2e885c713d1011e018806b04f6027c2e285c11a4608c409e844d008e1c1c30d836d00ee159c122827b013e17142e08d230b86171c470836f0c56235407f8dfd00a1159e04f85c50b82348c2e8856f0af20b740858db286db17142e08d231632173c2b385c30b8e15e41d5837106da2c24476835f0746353457e840d14020fec47940478c76195447d8046867709ec118813d0ba217142e185c7043a0cec48c8207011a20c4419844d06e22a6403b81870c410cee00285c50b8e34c419d899080d709ec04f85c50b82348c00285d10b8e15e44d88acd089a23fc085890504322994418820913c200c40358a6900a2347433489f515822b2c1fd88ee82ff00c40bf4987930e09ec2e085c70bba1ec24c3c13d0b8a170c55089df148a0234167816582ca1eec3db864906e2295a47bc61f00ed0ea62e882df075223dc0188987089a18ac49b8ae0930f174416f818892e72b344b8c44d031124de0818e1691ef17442e3821d126e09ec47b8971089a296457f89ea92e317142e388d910620b3c10389d691ef17142e388f7159924de2e28aa1148a2acc1678933889a1eda1d4c0050b8a171c4d689b1134234c413d83a89233174410e85c50b8e27844f5844d1062276c47f8905806a05fa47fc5d105ba062247dc2031bc123de22687a89163052421148518a56394241bc0051352096c4cc425f84be2aca379c36100a518ce1dd80848c6337d402f462b889a246412d8a988bbb0aac3d1452784f2113c22485dd0a4e148437844ff800a17142bb856f0b86171c4d489b9138a273c13d852b11f234c420c850b11fe270208fcaad156a0ebc30e861f0dea1ba434786bd023e13fc559411f955a2ad41d7811f1455097e55a85770ade2aac285825f0de514a607d804e89ff106455582eb04be0cf208fc9dd154d011e0f08007030e047c549844d1531001641b82c700090026374862a800b00140048529145d002600280470b8a17042e184ff1ab220dc719863110a204dc00483bf096618cc6cc84c5144921462e185c51ab20014023856f0b8e15e442888b1146521462e185c51ab2011c2b785c70af223ec428800511ed23ee0028d9911ef28b451e8091076601dc30e86f50d1e0edc5188af291633664428c12f002e0e341df842889ff13fc41bc529000a279227fce330a5213fa1bcc37914451a6e5638aa10a562b42319c56f0af21092318ce1b14be2a82294c0471b3913fe00281e486f314ac507425f956a13f453c400b8d161812004c141028a28846cc8a3a800b011c2e285c3000a0024048800b1b1636b46dc82c510a22b0c1dc8971154214ac1bc400b8012024404780050016097c4ea8acc86f301241ae8932801700140048091011e097c55e8ad115422b3471985df12e62b0c00480050b8a1704024835d126d0026004800b058a0b1c6ef81d11c09002e00480050ba217142e085c30b8e002c72e8ddf06f209ec47c88fb0a962c7c69182df14b60ea616788d886f3002472e85c50b8637ec2238af11ab20ecc1d4433b840e20c20c4ca390c65002e00480050ba217142e085c31cba377c00583b3075e062469183a905be17e46ac8aeb059e18ca0c4c5c50b8636c2005cab51c66074454e40098312002416385288013062400285c50b8618b419d8e3314be01dc30d87070c76195434d8631001213fc2238ae91ab22bac29581cb06f2002c1c781e30406081c4f18671813201b227fc9c914be18b42e285c30b8e09ec47c811f000e029405381e10406081c10289e70ce2282c502852b1312106458040098c6218b40c4833b1c66297c03b861b0e0e1a6c30c87050c1e00142e285c30012111c41b8aeb1b5a0edc27f89e2801318c43168189067638cc52f80770c3a1bd4347861b0e0e195431d80050b8a17042e185c704f6) (ReplayFast.packedGroup 6 0xbb41ac832c8dfb0bb419645cd80b6185c0f142f38b9a19f416942f185e60bc42c146f58b4e12842f446f1820a214a377c09f07b11bb605686eb81fa032a210c421084512661da84988c0716e430146e9807e355a372c5bf1b4117962dc85e48db3171c6ae45318b7614c2297c5bb0a5d14b62dd852c88ab16f422a44518b7a1142276c58709d910062c4840087ff16241ff45af8b0a16ba2f0c5b90bc109f62df827c88a716f4229427f8b7e09fa1fec58907f9178e2dc85e289df161c27744e98b0e13a2275c58709d51b4637e86d88ccb1bf4332464f8dfa193a365c6fd0da119ce38686728bef1bd42fb46298dea18a234cc7051bcd19fe38286988cfb19fc33e466f8cfe19ba364c6cb0d911aa636586a88d471b2c35146978d961a5a36dc6ef0dc91b5e37786da8d2b1bbc34a46d38dde1b4a0c6c71903191b0638c86d68ceb19d437646bf8cea1b02357c6750d5d1a2633a86888d7b1afc37546ad8dd21af2350c6e90d59192637486488be71c1c2f946838e0e1a0a2e6c7150b991a3e38985cc8ce71c2c2e6464b8e2217322fdc70f0b990636325818c801b17ec00645f78bee00322f9c5f30019113e099844e8cab02546d2463b8b4635fa31cc0431a4914d62e185348bdf17042f745eb8b8217aa14ac5c7052917a62e085e88bdb17042f644098b1e1022234c5c508d111ae2e2846a88db171423644678b8a119a27bc58d09ed103e2c7840e8817163c20544078b1e101a206c58f081914de2e185368a73170c29c45338b8614ca2dac58b0b690a6e2e3829a852f171c14b42938b8e0a4a237c5c508dd00160028d948c5703f47234621813a27fa30fc005139d187600289ca8c3700144e24619800a26f22fec005136117e600289ac8b6f00144d44567800a26822b1c0051329152e00289908a5300144ce452782920404070451589ae0bfa27fc14901f236da227c0a502311126270801a888f0a8410c43a98072032a1b6c6bf0ce50cee33a86a083cb00cc294418b8e0a18e20c4c08d0416009c02d404f9b3215bc2bc804e808f011c0c481530ade366470341899b3a011a08fc0051369013e6ce81530845011e0238e3303ca047c569811f008e062c55e80051372026c7198aa715d617442e7810b120a013c5358219006200dc10289e306762b9a08fc36d031606241d48447023e2b92223c09b0216384a1d4c18b0312026c02385d105ba042c02b804f002209c428a81c68313062c0238e33000a17142e089cf1a4606221b6c18b008e38cc5528005135a026c5568aa10ba2173c0858905009e0864018803713be276c554833b874e0e443bc411f823e2b7212fc1490109062e0238e33000a17442e1818b13722bac55e8aa7088e14ac04e825f00a600d4018821913b61e1212fc00506d226e20c5c5d105be011c71980050b82170c2e3818b138a2b1c5298aad06da0b3c13d8031012a23944708b150a8e188446f418b808e174416f833b031609ec12f8379813a34fa19dc5d105be38cc5508ab5148a0b3c4c285c50b6e17042e185c70a4d097e2e785c50b86171c0188037074e1ea43d6836f0f49062e71980050ac626c20bfc33f084901de03b861f0dd21af424a4047808e28a45168005133a02740e689ff144d011e023817f1512062c5694231806e34720c5cabd000a26e448281cd14d505fe0238aeb149a04cc6fd8abd149a024c544822500ee186c3838655088e00144dc809d02fe062c553417f844a00144dc81870a56078c101820702fd062e04e85d10b86171c1b489ff00a60044018821f03fd05fe6f089e282cb00d402940478b8a17040b28d23008d047e2e185c704f62142035c44f08921bc2023c165000a011c4e28b151622177c035811f15b901ae00289c500d6241456e4047808e0594002817f12e2272c570811f8136170c2e3810b120a047c027417f808e05fc0c58ab304f614ac49083a88317011c4b84189800a26b46988a05139505fe4b88b1e808f059400285d105ba011c4e28a93158e24140e68a6e80d729bc56385d10b82171c556821904f6285a023c5d105ba05940028047031201ac4d4817f031501ae0c4806b031605fc72289a483170ebc0358231027a17442e185c70d3601ec0c5810b120a087c0ff8011009d062e0028d311396382403b861f0dd21af424c418980d600144e789050bf101ae00285c30b8e26c404d810b120a01ac08fc011006238d40ff406b800a013c4d840478ba20b7402385d105ba059403c81490c5620dc48282191bc1011e0b2806b03120ebc08f804702fe20da023c165075e047c04b823d0b8a170c2e38085031613fc13d852b008e23e20c5c3b904bd047e0b2806b046204f4315833b13be023408f8076831300142e885c50b8e273c55a8e4d163e2414226821914ea0814418406b80d62a820b2c5d105be05940c48a93158e294c16785671622055c12d8a1a8313059403f85d105be170c2e3818b02ae0de40fe869b042606245218dbb148d06261018189046204f42a582cf012621841b885fc8bf32a740e68a748a97395453e43798ba20b7c31d83791486096c5034379859e21841bc854b0a56096c53c454b84b62a720c5c5d105be062c4b943a98b8a170c2e388d911c211342958b1e82cb174416f8231027a00142e285c102ca27145638b1514a60b3c04983a90ace2c442a580590776)))) (q (q (ReplayFast.packedGroup 6 0x169c1f584a9083d382e2548a0c9c1300fc06949cb88ea11f43e940078176001a04ac0951395033601980ad01f60332703c04b0edd38161f2846881ab054c06a4e038b060bc426fc4df003537fe16582c9053a35526d2c5a7083d325664a81d11b4937f61df8463096537ee3b881a90f3137de00980ca9beb05541644df383e2086268dc0371a3537b62a084e8962b16542668b150b5d37ae26685af0df21b3c0de85c909d137a6244840c9bcf11d41ee83fc9bcb118c0944de1873217626eac1351ba9377e0d884f69bb732cc0e88cd29bab024c6e14dcf826a372e05180d89b93050c06c4dc7872e346451d83289b8b0e942ec4dc1811e058a6dec025011601726ddc025018136e6314863c91c3009404588e09b6715f42064db18a7e27b2112c22504562dea6d4c20b00bd337e24a86bf0c6d2e3e0ef8d02971b2e345c7834f19bd2e361a683491719369e2ec82db099136960e78c769b431c5c70f4b87839a2e1a6cec3e3148d2af623a8abc9b3312244ca4d959bde37c26c8c4cf0a7613aa6c6c57d0ae210926c5c4891451360e2c685d89aff03ac5f84d75851a09526b6c2a91af5357617583749aaf04ec6e248e180ba23840604acd8a862b3269fc6050d160cd264bcc97039e34e60e88c78992b319c0e98c949a6307340e78b889a4b2ddc64bcc6b03a6325a68ec1d101ea2ff25a1cb4301d22cca5a2cb9101da2d12689c0e516892fb668980eb01e22fb2689cbf501ce305a687c2ab0bca0b44685c67d0e4533fe15b8cfd853a0b7a673c04b16ad31ce0e881cf18e5338e011834b1c791af609d813d1ae9190614f82948c2b0b9c1a483348aa300c404a805088c30fa4205427b814a046a0f0c229011a37c2003c461025d000e1bb85510d7a1a7a000c27b040e000c08c8001000e0782001c6410c7e196430a8e390006016a0f0c22303c12f5e04b8066963f0fb417e85829583118c69b44a789060df425346758276029c0728718848714ac0c3824303c6196c33a85508487090c5608550963b0c9401f84f69633281c2d846b78db61ada58ac6f90d9e13a2588c5c7053a1762585c5a50bd12bfe2a08afe961300cc02a4b05860e2c0626784e895ff0c142744afd8296299257bc30714712bc61c083a695df1354575c1eb0a692ba6239849108a12b9e15582d295cb00f40374ae199c62e4c1a58ce695bb2dbc64d834b19392b666488c9f0a563292569c5a50bd52b461058bd6959b06a42774acb85d63742563c6a907f905fe2d4817e958712145144ac18d7a34e255ec3dd07fd2ae632586d309d12ad61328aa90b5d2ace2df86729557165c5554ab18cda198a556cd6d0e392aae13285ad155318043814aa789421322552c3eb08d92a862cb824b054e35d254ec2a105c528f651e83fc9533175c1714a978d9e19cc2ad84ea9527168c2da4a8f833a067c2c1437b87560bac19e837306f52a360a8828f024d2a260a6808494fb06440fc47178e2e1bda53ccd0f0b5d29d61398a738b4609a2005c2eb07560d34005833494df2ee40778ba284d309b42da426184c215641344a6b889a0dd20f0c20703c1185e01f80d083c3016c30b81e094d314ac1bb4a61827629823d2c02d0f49299611c808494bf14d46ac4a5b87f610fa313c34f07f6013431380c094b3010c27a81b494af04ec7344a538446060c10281e294a3020c03e81c50022014a197c3bd065d293e0a8828f04720b02526c4cd09d51b3636086cc8e431b243904a4b890a1762523c485080d03560578126819f035400780ce948b08e41644a4387ca101a197c2f506890c9e1938013065d28f6354868e947712041f2840894731a9c36784e90abe0ff2519c3e5081928c626a8a2f870214ca516c3e3081528ae32586db0a5d28a61f18408944f0c8427b4a25891a11a2511c4d50a6528861528294943f120c1c084669437164c2d64a198df216b250bc30109d1284626c84d70035283e1f28466941b0fac2344a0b853e1762503ce2f05a5281614185d8940707c429a4a01895217b24ffc19103f527d637d86e293db38842d649eb877627a61eb808493cf133c29749e584720a3c6de49e3801e06c24f0c48308d9277e01e806893bb00fc0da417b813e05ea4edc14d013e18ca4ebc4db0a65275604683910052017a4e7c08d072200a4318400b801601324e5c03100d1129e25389c987d6119a4e2c14f016a049a4e0c4611a0926f62d385ea91db016c476816293730fac23f849b08cd26d608a80e0936302bc4d6c147024d26a6093812b0176119a224c4e3089126862728582933b01fc0ba42f785f20bdc2c144978d5a125a4ccc3b9068926561f1840693230554042498b8b4e12842f64989809a261e71d805c930b055c07049738cee0b424b8c4730bf524de1178df09267020c1ec417b898a05ea490c1590581246613d813d023123fe6ee8e3091f70ad4042466987c619a2479c2e7066923be0b1805d11db184432248e585e20cb2470c6290c25237e67f83b519f9236e1518d348b9b024c01285cc91b3122420445cd840e173246acde30e1521860c981b490a33524006483787720f62419c099074a01a2418c01906551ede01880951a7d1eb634c8dce8f4b0fec060471981b2394c08d471589121762389c193036d1c4638682c28e1f0b64136470d8b4e17a2385c13b1cc91c1e012805a8e0b) (q (ReplayFast.packedGroup 6 0x146435888b3117a226c4ac888b09220c0c67c46b19b9a38fc21686b11436224445786f90a7a1b6a6face7908b60dac3d08dcd1bea36c42dd85891d0239f445e4e818d621e5a6facdcd1b6216ec2c488ad1bea22ca73cc45b076e0e2473c821108ea1fba73cc4790421373623a84791159079e1db81e6940b0bf46e646c18a7e39f2267c6c10ded116e267845b0906281272bc4cd0b2a3442502c5c70bde17a42b98565140a11a26d8c53b0a7e209222dc45b0f251b6e370852c88b7133c72b8e310f420f3c22d87710f3a14fc2c4836b0f2e11e46d8864b0db614b4287879a9b63116c3cb879f0b1210b42c987711b621e72739c52d0a221e6a51ec5891479395e3ce84cf08b61e641e787711cae39ae23c87969caf16240d48e9a9c8f160414d495991a2151c46444cf88b625643c985890f221e743cc847d0a7a133a71ec5950b5d377e3c9847d0f21369617d8e7a92b30bf446748a782e2132242cc64b0db614b2424c53b10910bf600c801305f914b626885470a591b2e29f853d103d133e18584cf0b7617ec3658dec909721642a185411095216642c854512b1212629f853d10910bf617e82ef1bbd1b8e27b85190651116e22d84710dc6282c2b285e88dc71b8c1bf845b08e2229c2e3829f1cd2172c6d28e470fda1fac3f485931d3238f43f24e4788e2172c23c85c7053e39a41e787ff1002200c74c85930ff638f610c84cf034634426d2c45b0dc611c41e8837d1c7a2832463c8c70fa211ec3f148c788fa11e43ea46e3853e1b8c6d248bb807601a2371ce9d08b60dac0ee88bb0fd21f4423d87e3118e16343f284cf13ce1b8c3658aff07a61f0a45dc47d08f222ec3ea445b853e084422d8da49c7f16ec2c488bd117e224c29e8e569b4b086410e88c380763872452c50d0f351b662a385e28a6314f429d895288b7084436c858d0a62282c22d858d076e0e1c17e85a71ce514c610886d90a2e14c40ee850d0fd20dac730888f11862292298c79d0db2163446382110a6214341b581dd0b1238fc0ee836b0a1a3692298c1dd06d6143428c85310fb938fe461880e9b4b14f42dd85891b4a20443fe8df58b263a026d2c589118514c63ef87d50fb214c43e048c788fe282a453c3f3024a11a236cc29f118e229c2e382b71cd617b422e85750db1233e1db8386918f084474e88c707d63692466c5411629231e1f581e904223a7420f84270aea15946fa864108ba282a461c53d1cf1229e1088e9d053e171c4538e6908b639ea453c2111d3a229c45dc47f141615ac2b2841e914f0dac10881dd119a229c2c488c71176230c4678899085a391a463c5891c7e231c21688b69c8f150471d48c79c8e38fc71d88c69d3b0bd41de83869c8f14f47238894919b231472388cc9c37386c2f64e999d3206b410c4e9b8b76133c29d84eb832a13aa108c211053e0e6c10e4e998036019410e44d389a63a5e2d485829d2b12241cb83b7080e0f9c1f2838c9417171c5054e9389fe109a747c5c11d1d397624483e31cb93a462448321080d359e25e8d670b593a3674684069d1f169c2c14e8d85de006c05784089d170a847344e898b0a161c46249b193621322743c3e5091239761cb84069c030a9c58c4de1810203824fac09d00a514c64fa853093cf14ec4f345e38b360aac2f148758b2e16ba232c5a90a1508466f0846510ea16341c782030a323a1c03d807f0106088411c812b071a005c00982fd05de034c02984f7042608441cc85d90a52158c30e85fd0a96380472e862d004a18c2743c201003239461e1838c90eb07741b58e5110e9398e731871c9d0b036c00d4e83829e02d40944e81885a27b273fc5b91cad38662c98e190dc539f668a8e768d6f1adc73b4e7b8b46107a73cc4d1145537861e18de08d6b1fd41ee8ae90d6a1bec70f88129cef0f7457446b187ba2ba42c986b09ceb006c129897b87de160a4bac97512f539ce2e385831ce30a2c2f64975892225d2737c4911b41378623281ed053e171c1cd821f1cde16346f04e6f871a39b600981b48d631ac42d74e6b8bda15942ec4e698b161762232c48308ca283238bc7170b5914c626885470a61399e0c884f69ccb06bc27b4e638df6387a730c5850b1222a272fc1470109396e2a3850d11713966021821e9caf19cc37c8e1e9cab0d742134a2b8b7628aa4fac9f50b6524fe215842d127d394e2d185829ca316243ce8e3f0f31393e0da821e914f228c4538e478b0e38fa232ce47138a11941bf83cb084139360af87269c9701fc0934e4786fa0f4471ec1e90246021243ac8a3114e21d42c38e3c9c7f16ec71ec53b099e28aa71dc5b90b2627b271cce210b6121d62df85bb10e938de1378ade9c6b10ac216888a9c6316e42dd88ce8ea710b4217875280070ebc0014001844e0002476c08b11d926d60ab89b48be3023c2f845cd84461732715c0a51b7536a60138da8960b14ec5824af189062bc252bc0a714ad389e1168e3883970ebc0e54499828a1262712c01f1c7937f60a98dfc9bcb054c6f24e238556179270ec09900d105ee0a6817a84b3022412c46d9853a1b62003c153000d27060a989c0906700e4419452f89a214ba70dc5750525386637d85ae949b06a42a18a4c9c2f06a42a181d7149a1b3c3264e11802a003c0da4e0f815a003c00b832d1b160caa0c7c18f038d0ce617383389c1b) (ReplayFast.packedGroup 6 0x34ba556c59b155a17924edc9db0772107a77cc147013e17d2017c2e9005e003277bc199038d3bd62848d2a9d930084052808f02363b240264ef38286372a778c3b10c293bbe04e863382b218ca776c23701093bae1d582eb066926260528133023507f61a783911311067e0fe81f9033e14ca2f8c4b9027217c2774c0b51bc93b9e0a4810102ed189e010862685af0b5c2ec4ee585ce0d241fd830c9dc702641db839b00d2004c1c24ee189aa14d2702c4811c0925de15289769dbf136c50143ff86d614ca054c0a901460ffa76ec24b04c51b3636685029db7092c15382629db336cc27b4ed7940607c46fa4dcf81ca373a6e6c5c11b0522466e68890960314ec5804df3853e37ca6d4c08d1b511c1e045870697db11fc5f64dbf81d236fa6f5c5871bd51af609986bc9a3b073c68e46d58b0e1b52390c4bb0e4235ca54bc587152d3b5623b85fa940f281c2d74ed385760ae40424ed189221792767c03700a93b365a78c33039e30da765c9630845000604680009d9337743034d15876e0f6249ec147025d248e49e89229a2732640e78b8a997f0e2402346e389b21b8a65dcb911902073c6504cb98202109a5f6c49b14192cd65f68b571a262cd263cc3e31a29091e2fe82470a9531b618c83e7081915662ac8d7292f716a44bd4ad199722b446364c71997e332c1038bdc97b3056414a4bcf979e32ec5ed820918f12f3e5e7820504162f625e7cbcf040e31c264bc2a904fd0d5664b83549d570bf41c34daf80f23aaa0edc24103b5091e6d78247040e17e2763c19103fd3b160a780b501c124ce03d89329d87054409749e3802a278a658ccb1173a074466848e985de006a473c8e711d210c447848e7885a239a742c38b09ae0bbc27b46e3802200643714d7f9d0a2fdc6bf8b389d0b31cc5a480f1183131ce07280e716b1304e742810c9707086416f8b6184720802579caf3008d25f617d8384889719b40de844b04fd258e1e08344927b0a9c483493b85520b4a495cea108d9246e7618c128ebb0aac3ae4915814604d46e148e391c62d846398c6291cf10dc473490d82b2109a41ec83f085a20f2421c84310ae10ac427490381020d12471c90d17051d6e1dd83d88487090c3ac843b1255090e21a842d0eb508ce11982428ebb0ab4471443992761d7421c89609203240c2a38900921b074c0e68b6e921725f449e89628ecb1d9448689150856246a3b2c765086210b4485497d928e25ac215897c927b10c4216893c9d8730b40738b949707324c6398b829d83095417848d7855a235a75fc6650e393af605880b30b050bfe1f682fe9d77092c6b2c1bf1ac93ae605b84249d6f0ab443248fb856623ea39eceb7086210d439e4eb7907a10f439f4eb5884a261420f48b5913a11dc45a4eb398e2322c2958c8e98ff31b4641852b18fd27a61e389e892a3254423a8477129925464ae847d12a1378615e85ea89bf3a9c6f044dd8b52160c26e84de92db1be437b86b31a0e25b422947178b261c5a42fc5430a76217a758c4af0bd13abe0738c289d5b06fc280439586de0e52425c59f04d12126424884a81a300e40684439887224ba755c08107b13aa61f68e8e9c77161471d4ea7877e0e22522cd55148a0a52752c2411a1d3a8e2dc85bb13053a861df83869d3f16ec3394e9b8dfe1b5c2804977891a17b244ccd690b5920a6365889910510ca60088019065125562ab8a3c90ab16ec4bb484790aa14f429f884690ab25542a28854927724ec3ae4e35885a10c421a875a9a5f356420f493b885e10cc49d496392c610dc498491389fe34ba3b2c7651225242612082d09107220c44588bd085622a2441c9091c6a10dc4414909910e10c44504765886e24223aec76b0eba10ac3b24e999ca20a4a44cc54511313a0672882949cfb0f8c7474e5184a2094c00d4de19ab20e246f084289b5739441d340c1818236ac0b14e7b85de0e1a73cc58d0b8e094426c85828363064c0d849778b7216f44bb4e7785de0e2a739c3e31cf5399e2dc85930a82380a72ec5d7080d290e40385430f0925be2408a4292af25bc23b847312ad25be4b7847b12a138fe24484069ac335546b082949c73161471c4e298f2e11cc3ca4cf98b1e12245884211842233e436d4e038b0a38a24f6c58513d937d62bf82929b4b01041954da38b2616544084d158b52380a108ccf904220f942408469076e0e1c00c80131d1933e672e8210958f1fec23d87d694f3200c23d87de94431e5c23d879092db35ec08b8a208d83090433c41fb8d8207ea448c7e108e61f8a3f8c53b14f22c02108c2110f251e062968da30bc11b562a186728d6b2b1c36a46b1856e17ba108c70d0421116e0e1850a8423116c0f386b50a2e116c358836b042220542dc87810b121ffc3fa8785100e39dc2a18d148423116c35a858b1ab2282c1088da507151ad635a845b03cd1b0626c8e668d6b116c358836b0d6a1b023c0c47508f225b2360c6b110291ad635a87fe8d6f10ac18383fc8d631ac422d88910a2e079c1b586c10a761e5c3d087950d6e39ca360c5bb0b121fec40587f10f0211e436048918d62162c22d88911415084623882108d63116c0f386b0940b010c19646b188b637d43588a0492b338642964891876e11c410883888db70edc1c445e18a8e16642f046b18f4237d422d836b1b9a08441c582ef0a1a))) (q (q (ReplayFast.packedGroup 6 0x37bc5d7809103a601345d48a6f1b0a2ecc0cb891d045a2eb273dc08f01ee013247ecbb9175e349c04e88fd176e2ed4173834917622dec1fc8ba701263d4c5d181351cf6365419a48fd91fa258c60e850917553d4e08180569ea32a3c1004f4f812602445d383f9164139ee1d98bbc921b05544864e3585ee0d12119c3af046536d647e8d1e983b0da404e8165175207345d74be786c214245288344978704dc1138698845b08b46f84b7b84522ef21fcc3f902162ec2431c86317510bee1df82fa86b70d6c5bd4ba5839a07445d4862116412d5e1cb8e7a93a7118c6ac49d183a62ea248ec91d174e149c08080b5174a04f43878bb2923b04cc09c8137174a2eec5d984130836274c4e8891d1b6a2eaa48ecec502062c840e88bae91f323e402b48fd80260de247cc1031761237627e82e707660cf23b1ceb1010910e62dd88f8848710e41218e35087a10dc3b147318e5a1cc421687389073247415388fc906b0aac15688dc905f20d441782ad107120d615582a71069248e62c8b5701de305a3aec75d12452efe26685028e7f03bc07a80f717cd0a661f5842284130a7c14c42058e7e08241028bc28e7f2efc1038c1c885f1cfc2174f4d81ba044247cc5bd0b7e23e2709ce1315bd3d2e009834493df29c413c89ee9e1718bc6fc8e269e0b09e456f4e978082034a732c03901a507f601181fc9c6f162c71b4e1384f227da4f8ca9504f227c24fec27913f937ae4e38279132536ee2c5826f13650a6614c8151052536ce26386ee9b3705ac2644d7981320e943ad4d6f8172049a48bc3fb06921d6247ac8f5054e245a5bdc03700a52d76008801906592c9e1f18e96964b16c46b78d0295cf2b9c7114ad1863a2652565c209040e2ff251fc3ab159527664ec8a3f164608145934a3f840e08245af4a09853e08720efc1df15a1276e14e829693b32c945ae820b16f511be1f5846e92f3006400b825492db12241908db3144d1e9e3d584790f4d231600b83f113c23c1423348a98fd611e4400482b8f5211d43d347558b8217623a9c4d514051d461928e648e9313640d68a268e8b12a43864367895e3b4a13cc36704f215942b5835d08490d9e2c5874512f109e613c83670e9205bc08080ff1366276c2ea82dd156e08ec0e88a808e930d9c0a48d790e8b0d9c13c80e3096a1d2408080ff136600843a283fb069e10fc350860b009a024455b474986ce15942b584c508450e7e1cf89de8e8b2b541b1858d0b1e0f3c193436784f202fc2e98367022a04343a2874909911d3e46281a910551d3645b81a910451d163a2858b0f2e10b43cf474988320f4c3a4474584f202fc1b38115021a1d1406b85650b16163c2b5826f1152107c2cb848d0b5e1bdc330874d0baa0b7a3a6c58f0b1622a42cb82a51b420994455824b056e21aa3a2c7450b16163c1ae88828e93055c2c685690aca17542c5851d13d6142c11d82df04dd1d1613c80bf06ce04342e984c902ae04542c685690baa162c20c826f07a6147416f8465047627aa1fbcf0b00990d9e13c874507f615942b583f706c20d9c6cd8ad487ef0fec2c685d51b021d1c69383f714d91d161b487450e911d2e6c0858d03460fda3a4c27901c61d243108a67020628240518dcf0c5e364c1b48d811b7627623a3c58d006a06d40c881b30baa1d1a355c68b0d551d262c685650ad6292451f8103036600d40da8191084a17541b087479b0208723a2c1a30b1a17546c083f7843e37ea13cc58b04f203cc1fb827114910fde1fc83f688a706a441043f98136384a1fbc27901ea26cc2c5827084f309e42c5873884f316342b685d50b16163c3a487530e9e1d341fd83f707f210c437a87470eaa3d242c9848d09361d2c28987511c3e36846f586f912da1acc3a2827908a53d262b2856b06ba107a7a3c5470ed93d16198841e9e8718446de4f418746277a79fc1411b953cf60b58f3b89461322503c597140d276e45885650ad6276c0424f398b1625e62c78882927f259449f8978927310c479c492d927224fc4964f39886e257a458c5650ad605344584ee5805a3b92756c59d1d5937960578de485f70bec22f838c9e6f0adc16e4f3593c228e606a8466943328e450c4db5833236d2418c01110613c7e78f8a289e67169c25885ec95530ab42cb8edd1552387a798c3bf13ad2f660a98bd89e5f0fac4be4f2d8906119a76ec1bf1db93cae09d813316793ca6048822311ed3c9e2c785c51e4b12042ec40c1814604d40604f238bae0872375c3e314521bac2034f219586121478fc041080d3c76156824b04f93c6e0f88297052615fc05c8de50a713c6626d85349a1716740df8eda95cf342c5734f17813e13225a2cb4501ee03ac6154c77869a31da78ac01501953c4e00f805a9e23064c4ee46eb815a01043754f0f951e07e2786c445025135ae5478d6a9d9b06647664529809e14a2785c60b0d4210fa784c01f009939ee1db8e7a9d83003c7604f07849609fa782c153024d06de021801b063206da760c0170655348600c80171d8108de0ab8d20838706fc3fe4197832e08dc0e1485190a20362781c38113c13c0623f849d08d13bfe2408e0a836f010c0db40d984c6099c0a080d890af169c2f484a90e830efc1c2473f9dfe1d04216873e885f213c42b842f0e853bfe21d843510993bf61db85329df70a8416f4d2f9a8e) (ReplayFast.packedGroup 6 0x19ac354824b1c46166c2f18d0304ca124c25c822f01523752376c5a307d62654514863b0dda21fc51c8c25077a0cfc69547818b1239ac33944a7853e12ec28884a688430fac21044a78bae146c25388c50b460fac1a2841f084a12344e28aa51e060dac3ce879b0f021e823b2c08d0c6119be2d5851c8b97175c68844bb853e1e2c3d1829f0542175c68882c3166a12ec2e5866f055a1ecc43b85170a321d92210c42108cd1d96137876519b519be2eb8d110f7d172e15387a30976232433788930936172a337c4bb0bae0a7c6888e870f46145c59a83eb10ee146433788bd11062742743c8bf079e2272464c5d7053e34443d087a309761e4425a8517166a0fac2eb85190cde220c234848d1c461c7437d85b10f3d21de46289b909360f2421047a38f461e743ddc53b0f311e8e3d18e0b1192129c2eb829f118a0fac1c08a1f1e0604b44eb848d138a19bc05c8e231eda1c7437d88731c7a21da3d1ce0b11920a8414f83eb0f721e8c29d866f1e061eea337c29f022e175c46283eb055a1b9433787230bca123423383cb0841382e2eb829f0f4234461f584a91ed2382a59ac8c90bae0a7c74383eb1e6a362a464c4bb0f2121fe2d18d110c7521e602a8b34897712ec51d83eb053e175c51c8f6f09760e3c56885d50ba2101c19284f10632108475088791d7a160c00d819d833a3b82210c3eb141a27142104879853e175c1c784bb1ede2b441f58a390b5221e4203831909ea3a8443f8f6511922c2447148c99a023b8243fc1ef1dc121e62eb829f0dda0a8413746ed95a20fac2d18995145218ec192831914721bb4287842112c6109225dcf6f0a2e3dbc25d85cb0a32126c44145cb87d60a7c2eb8a0d08ce2714213842305ea0ef428c8d4e89773dbc29e85cb053e0a843ce84bb10fe17542eb84d510f2234443b82a90a1a23242cc8ebb091a126c7b9c72111793aee46488770552283408b8f0715623aea25dcf6f0a3212ea38bc2a90e2d21e61f584a91c16169c2f68e8f02a235ba25dc29f0542175c2d886f70e02341c364853d0f3a0fac3a284bb141a119c4e28383084112ee2e5848d093612ec41cc86f10f235b445f4835906a20e27b8c5a90b4614727b7c5410f313db62ea85d10b46146c28384249ed70f540424f698b4e3d9e4e2842293632fb424d89b09ea315d42b6857b0b023d42096c12d08d93d9606380c900353d5e0998f569ec712144894d9f8902367a280c5990a0103c609980f0976b02b45da4a6b804629aa35bc4790d6d2c9e2c78b26918b0dfc4624f1b853e3c6a000c13d000135761d58d5c9af313046bc42479bb2091a784c0891e113bce0748ef2941f12045074f618b4e3ac2790c3e31e413d0604c8f40889716fc2254c798b1e31e26dfc0a31b7d3d7e15c89bc98e703a46394f5d8542087a0c8c1b3036a06447914f5b812e277a7acc357106d09ee13d8db91c5535de01f8d769eaf022c0b14f558196033c020896e9ea704245844f13840e3c4a7a7c4631a8d3cf611d81c89baf0bb46eb4a1988f60c2c2168a189e6f12a42408e0d1d3a283a76ec59d1db93b2625685e89d232ef410f4e7f81920c7c2054e49890e1d526fbc3e3083d37a62c28e7e9b3f25bc5ab8a0e95ff1334756491395860f8c4898a46832b161c2668541032a2bfa6cac485114d292e2c78a4a9b0b20a44f64d118dd610925e0c2a105b9140626885470a0108162628c5280b301641028bc098df2d5c4dc4c4993c63822489c913099131164bc82f683ef10940568eb4834307dc0d04c4385863152612c3e31452101c020832b002e0bb420f842502ae03f407046778cee098a60ec5971c05306e14e8f36943716fc12581bc927712a41f58a1e896f0aa471d8a1b0e2e1c0c25b867d12752ef60d98e49036914e62248538977711ec25d4bb981e61e92078c0f11d912bc61f283811e6a1032431c4d510c62e947228af0825b049c096815308cd08b61d7822c80b301641028c1b041630924cec07b13392ede105820718dd1aae1d884b9066a1aac21f40758d1a181c19a807500992ed607e862b1e660382487c2a7055a243a5d8c35d106d2ebe1d684b9092929ae1a785f11b3e39ea313c0a50c4d17ee1d68a6a866f0ef419784150832160c26d83368ab717ec2ad84e8975b0a847934a3994722a925d5c0391c392ea6057814702512e9e01c806896ab0e0429b4b53885a27b25a8cb5116a62d540e78c4896a7074c0e68b5296a331145a881d11885001e1478006974700d402a4b7b8b8617625a2c3231bd12c862ad8d109513175c79e4a6f8aa638e2534c0171bed29461df8a8892472d144914a2587c63a424e8ca250e2d23f6155890891f307c429c4863870214e21fcc0af025108b61748a6883832ebc5378baf03822edc284818f07f2274459041c187f22c840e08baf031e27420e0c863177a2ebc0e083f91642074c5d48bb114b22ed41168bb890c72ebc1fc8b2103a6218a46ec05314a23d2a1fccbaf07f20da404e805300262f9c5d643f996f63d3c5de836911f22e8c1fc8ba711fa2eec1da8135176e0de400880371b2a2ed446e82e717560cf427c81c691f30da404e88f897670d74197899905f214ca5d6cc1d17552e9626a84f694df2e945d5491d86ba141a19bc38d070e120c234422d845a2eac5d28bae845b008c17383b3069213e419b86930c1a)) (q (ReplayFast.packedGroup 6 0x89e0cc8426842f033c79080ca842b258c6c64199899204040a484b682cf14444cc4119831e08f2085c2590c8d042669b897d0849029e02184f50e0900be10285dc80030aa414f80a9151204ac0008c39096a0a8406a8c3d1876038c101802f169e040c0858379182a30c400e8031028223b45e3402f854209bc0e981d1186630dc288818e80030aa42eb802f0992000405381011995029e00082a90bae00bc6cd8f1701c612d405484271a8604646698cd1014e30a2000c02f053e0a84388800081ab1bd416140a7827e0662000c2a90bae00bc26480e3096a02a4150820300023b8c10a8217014e04f406a8109044e059c6628199184d089e6468c1f033311341d68cdf0e15059e07181831c4e195c32f81d30e162d240858c2a8213330c6458c2f03063c2c38540d5820203fc6748227027a2e44048810919d5029e6798cf1198204fc22683ad092a1aec356865f1e521c2c5ca8d451859000615485d7005e366c2648f1701c612d4054800119e604fc0538c2d084e350c38581190c6e33c435f844d075a1252053c10119b500064c582a90bae00bc26480a9053e0a84053800101aa33ac22682050f51035615480010bae00bc26480e30152080c0b380ff19d2346406a8b9119c2338c67240d5855200bc08b80a90baa174420e80d50afe0be469b83c9066d03562eb8d9b1e2e03520b3c2a90bae00bc6cd8f170152109c6a180d5823233a2000c08d044e04f415485d7005e366c2648f1701c612d405481010216109c6a183b9000203540848cb1023317d45758d5881ab2e7c0e88cb280030234113813d1dda297c06a810900023312084c44d075a01da06acc2f11be355a053c22701c62f8c5ee810102162f1459480911aae0ed45f2402f823200bc5ee82a901aa131401780a70226045406d8e64805f0464262802f02122f2410b8c4703a6314a084c4b50552128c250849f098a0464017810901c604cc0478199055e2f14385865f0c8e059c5ed829f05420b3c1618be0855f1314154802f008a128408c84b50946127c0848199021a0f3c5d542598cbe1c2a0ccc0fd0382085c5ff81d3181d042602280e301520a7c15080bf014a008408684190586066404781090c8e19143048ddd009a113c1028be119de3d041a58cec840b0a9c15687be8333317c62d813d17923b8c10a82171e820264042822118c231446238c5318ba0ba41d5818301223742084c1331b8100be08484b50552131408c802f014a1284071829f0542191c322865f1bba1c2c0cc810305862ca45ca821512322e020cccb49014e2f12084c4b50552131408c802f01c604240cc813302c6024c5c48103185106665ac81031831042605f8119098a0aa407184b501ae04ec08680a71792058c0498bda814f02541e48d80805f038c05482050e16197c6a48647005e029c0848b29042a085c5c0818316d5029e0e08215042e30340c18bfe805f0664102813b014e038c017810917ee024c0b1402f96523b8c10b8f41173a2dac0178b9683332e240848c0e8233131406a82a901c612d4054829f0542080c0cc811902663d5c4768647004a007c32f870b040b081407e8109169108165f881031671046625084c501c60b0c62d813d04b22fdc0528025040a040c20c8b5918be0224712805b0696183c3088c5d0316346408c8c61054e0eac3df82af1c81081626280e31832043438586210c5e311c30881890409096607180fd021230645ac870b0c5e3524308860b04b23c241c783470b9631741c8834b18c234dc62f45cb9ac63a5a0ccc0e30c06038c10180db18b204cc476801d004a034c60840d585520a7c15085d70baa174410183e315863d8c6ce80c701aa1bac07d841b1a423d946bb8199197503566ce8f63098a2b0c06a86f5096a172c0848c3b1b3a12d45618f630dea13142e581091e822f7456181091ec6131407184b50c0730ac385865f0c8e3d5c62c45cb9e820f8c2eb85d50ba2044c33c860307c6105c17680e305863d940cc85cb178a2f8412d8bd48b97172c3478b491832007c476468f8e16197c3238f5718b6096c6264679822603541f185d70cf2105c17680c70baa17447b28d771d9919e61f1860390fe09ba2e5c13d027630b2154c29f05420aa425dc6f50f4112de78b817509910aa63c5878d0552176c161826d19b502a614f80a917da271424d89b907d6108c21385a907a60cba249c9b1158502a6150829f015212ec1f585d7096e16a42e5879f1c16180c2498437080e0c043cd878f162a2b443cc45cb81520a8414f84bb0c06172c3cf8679085a1e4a301c29f0f5612dc14f80a90b9616a43d0880115521ff225bc29f0dda12dc054879e896f12dc2acc2a10f1912de2eb83eb0ab211a424682a1053e172c25b8e63107112de2dc85d707d61564234848d053e12ec3c58d6d05521c6c301878114421e4c334878f086e12da2acc29f09761a3c06a85591c1637a43cb847914761e4a376c5cb0f41156614f80a90b96205c14f868f01aa123408b80a9054212ec51d85b91cc222a433987090e3619ac3d787bd0552156464b468f853e271414c46798f3e124c3d044a7854e3c1a249c78b096e1e32054c29f0926172c05444938b460fac5f6849b1ecd02a614f84a709760a843c585d70b7e1bb451087a10f2e1e4c3c682a90b121e0417986790e121a3c331871b02be) (ReplayFast.packedGroup 6 0x341c71182ab09720bca102c49d040a17b2565c0990439262e2c7898a957b02647a08e3f00d12ac67b28a28955b163472445578aae15762ae83fc955711e44014aa194820862544ce6b0f25272625489c885ab0b542ec499187ae0f1c4c84a5f82b212ca527cd010a691e0e3c185450fb1290645d821c90b314f41b78858947311fc2ec49f5821e044c01989f494670f942408a38881f01e403e84b288130a8474843f38b1e160c2e78408878b0f147b543f187e20fcc1c389ad08d50c8e78f8e8c862f12241918409080e0c5c7b2432389120f9c1f48f650646103a2eec2190bba087250cc7a90fc12126424867292ef164c23984911131249614f8ed689bb0fb426e487792ee1f12228c87708a22492487c8fb1d31030607280c091a7005c4d64493890a124a335c3830a65045e1568d070cd617942468f07022e3812064c0c9121e234a064c2a70191283e2f582b905760f443b14a01843a064c2ee419f833e17aa434c23910d123b62d388ec93a3000428749b18b4e28020cfc19f10d1262e1f184dc92ff0fa4204497788ee1f023e3c7c708f61f024b9c07b1a7505d603e808102e912be2578084825f3b0c799812e92333484195442982aa10a2382cf610e09141e2f585750a0d244e774842491db07c443485e891d71384754487788fa1f023d1c49d10ee21fc2f785730a6a293c7804557947a155c4f646b588fa0c2c3d185550aae1ad46f648df8aca15a42f585e90a6a3bf40ac88dd84722902100c201119308e42f5419f847217040cf88c91ad521a629b88690a69116e26d89d71e6234dc1c2801908b523262b9845f0bd115fe2bf8534918b3c0c09183810e2207d429b48bd9e060e041478536915307c46fa88f890eb21d42dc87ce80df01bc572803b174921d63a2887490ff15c443bc49d0bd121d62de87c490d313843a04861862e38fa42fc1cd134d216e13882e0907f300459981cf17f920e623f8b7a9057120451947fd9d5e303a3f6cb41039a2cfa3e1c0f501de2faa3dfc44502351ece2c68d348f5316f476a407180e201323d1c54114311cc63988c7c8f0331f4631873189fa320a38bc4cd1d351c5611c8f508e230f0c52047059da626f2376c03300a51bae2ea82e28dcb0b1c57946bb877a3cba35bc821103a10ac41146ad8002087a22fc45f077e25f2352c29f05251a3e242840e881b0fa420646799eca102a188c3fb005a0c4233bc5c50b06180e1f983f10035092628882488bbb00ec0da45cb830e08ac0f145599e562d2c09a8b3a89c7138c0f7853486c30a7c0f8821c851b0d845f385090032237403d81c4840b05441468d6e805f00bc10287b08a1f163c38a4507856e0a7414944bd8b6234242f144b78422283a10ac2151a851256218842d107d123e2f4809d06d21d6a228c47d0f85113e56581c086e735741b98eea844f217c42d853f12fd02360468dc2818719dc16940a9854e25cc6854001818600040548227053e0a842eb851b0f1a09243cd878b0f2e1e543c7879307ba145c3cc86b70d4a198468542498a36145c124444b894e2ac468543c98a2e1e62124c5a307c6265443f863b0dd6309418b8eca8187030c3cf4227818614443cf41998b4e0bb4758834482ff0bb44b140c9855623aa061c001015238a41508585053e175c2e8878d0f161e5c2df80c3087610dc21687270f1e1e4c51480c7132a19a456887910f32150433986630cd21e4418083e31cfe23343cd817f18f2035c1248597054e0992061c0a90f2a00043cb829f0f160a843c68e29044e1e842d380c303321c9a061c5d10baa175c15080c300020a7c3c580a90f2a1e343cb82270f42169c3c685ab04de165c15385b10df21bdc38186a70cc219f455e8edb05a21e4c0e683e314523204064840709ea21821b8c09b02c906660af819886b335a42d8416789aa059c5d2422789221c5a0ccc5b10e021b2458c89770979030e061829f0f15030e15080c30f19059e68c85328187092c2cb8203054e059c0cc85b116322aac37c86f70e06039405181351b9e19b435986610cfa18bc32f8d031e0e098c1688df91b26191c33a822b030e024c6ea81e302c60dc4239845107ba030a0ccc2a7017e000415085d71452281c1258597054e16ac0798731156a056c05f80d704de043a0b3c1670df221d20b3c0a9000202fc2eb816714522244153824b0b7e165c2c282030cda19cc6818f07014a1af40cc82d3154219ec074870b0cca18bc1318df91bba08ac0c381e30a4a112c08d41998002059c25c879682cf0a9c12585b116322aac37c870301ca04e40518dcf0cda19f432f8d031e0e0b4432382230cea024c6ea848f02c50006000879f0ab2059c2eb86f50b2e0a9c50385af02b61bdc2648d07091a35b43d04167853e156437a80010f621ebc1558167091a36820b3c5d70992056c503400180020a7c15080d513161e82000ca930b460a842eb8001091a089c0cc835d08460fb40b34001853e2a4c2d185d70baa174400083e31586367448986eb084a0d64690849f1a56141c28780b104aa3c445478f410435000614f8559000212d405482ab1c46166c5738d0f0e36024c33683c904961b9455686bd01da2c3c38543c98b7220ac28883d30a2e0f3c439886710e2065443443798a1a375a19bcb3701de2fba157c0ed16550aa61698e2f1c3d09663f684310f9d))))) (q (q (q (ReplayFast.packedGroup 6 0x200626585328f7b1204688419f833e17a20afc7bd02be2002480c94512520dbc49a48f59d8a29140aa829485930a4c164829302a2355246bc32f0a652336155891e918f016407389d8917f12245bd48b787da394a45ac96912ce151c4b548a59202241a447c92d127224fa424c3b3066920f641e884912c9213e3ae843111ea0aac46b484986060c1c4ad483d860a0c1c4a6480d8b8a28e2275c58709d50bde17b8424900f257c18189528ffb0c1418389488fe313d428e47bb8f76108a3f7ce9d1e320cba26fcd591d6a005c697438b89be005c1c5473b855a1cea26ec5c309b6137239ac1bf0e6913764bd84dd00351f561978a228e87170c26d8b268e7b2cbc0e68b3088671cf442784330e851eee0408db6865b005c19647ab9cee1dce0238dd91b1222ea3b1c9a50b6d1d2626c84f68e33065c77046d989120e9a369cca101de308223acb8d08e91b2e5ba834916e5192e6928d311a722daa2adc55b03a21ff22adcc0901ce308a119c13504650e661cc8d148a7f0ae43b145238a462dda292c1a916c9148e655834b195d129e03d807f02ed11e604e805688eb33845c8834b19c910ee2c4864b0da60c1c274855f14790996132896c881b11ec23b87ee84cb0c842448c6d1b5600ec20687491429070e3ca84750f2505762d786f90df61b3c2ad40d58b7e3072055c79d0f1a035421d80e30a462894365815d079e070c3bd877f0b2e16bc37b86610df216ec216847901561dca0e1c5970b5e1be433685bb0a7e2e3c3d38c1c815719b415384a71c0204cc055415d887603543c685230d961b640e180e302ba0f3c3cb415d8b2e16ec23c842d0b5e1bdc33086f9005e281c0ae878b015719b42cb824b094e149413280ab07ba1c620e1c0010b2e16ec556850d1b9a11c42418e030b2e16bc37b86610f761eac0e18eda8f77165c2d786f9085a1e2c29283dd0f291b2e29180d50f760f3c3ea8a250d951fa65448c1c8fab14fc3b847bb81aa148c2e3858d0b2e1e342d786f71a0e000468687d50f7622fc72d85e28fab03543c685970b5e1bdc68387bb0f420aac7118ed1091a1e543e5c21107d63cb23ddc5a7162a378438846d9944a1e4a291c0d5079e03543dd85230d972a2445245238b2e1fc46cc40d581aa1f2c2dd85970b0a1f543c685af0dee1bec68386d90fd21bd436589cb0a1a148a365c5bb0d9630723f4c5970b5e1bdc68386f51ec612347118829116a307236cc5970b5e1be42dd8585109220f46ef4523900e253c36c894a855313442a38eac81ab165c3c685af0dee341c21d87cb0b7616ac3ea826f01aa20344e587e9183a1bd41e987df0556178c15485230a421b6c0ad8cbd19b227d411c8990901b165c2d786fb0b0a223c403c53d143103566ce8e7701a91f5623f89b9093608444e240d5890a163c0008a4b1416035402347cb8b76288460e853d0faa16ec3e58a21183a14f421b88070a321f023e5c7cb0b76165c51086cb13d90d5618083548f97165c2dd87cb118e27b429e87908f971ffc3e58790900f201c3eb85bb0a762d2a3f8c3010fe21e62403c5bb0a7a2d2a3f4c5bb0fd11ffe0008f268a4b165c2c28b250a4a286a2ebc5d71db11fa629e847d18391f2e2cb85af0df616ec2c2853d0f52307423d87ee8e6f360410f45318f2211dc3ca4209853e08247b242058b8a16941028582897b0a7c10443f9864220aa104c25103da355410483f8887b0f944958e04887714c439b8531097a10d43f484bd087610f429887ff0f96367418084850cd22c3c56887db101a233440348a58b2e16ec70145318e4e12f429884350f2514c629884bd087a16ec24288a51b3a2b445128c6f10ee28cc60e48a58b2e16bc37c883d8d9e36741808b010f3114c625e843b086a1f8c25e843b0b7614c445284710912307429e87d48a6310ec2dd883d08e212242988c1c914b10ec21e8ad1110d20f621d85970b5e1be436783e3080e0c0458088b6897b1e745c0883d0f1a229425e84ba907b05e42d58273107a1e325cec93303912e5e11d89bc970706fc43e4343868614725c0c7990f1a16ac1398b970b562e0c29d85bb170230725c1c27317052e5e2cb85ad0df21b3c58083011b3a2e0e0bc883d907a31625c0c3cf1bbd2d4e2dd8e389697288460e4b499c1a0cbc4e444af896212ba239c4730fa507f604481fc8d6b10b435a4b418b8a35c259fc0891e2517262a985c8840b15d410248a9853e22a238ac28b0e29156e2c3855a9643171c73a447988f22d4a578c2a1170517262e48b20909b04e45d7462781ea189a421c48315e11fee0498bc2892b125442147338f721ccc0af87fa907b39343cb4495907a125421b884c840b16041028f008ecf10c421e876696770afc3fac2bd010916a63fa84770fb50cfe19f85a907c607dc5164b0f890a2c3a59cc2bd15a512f62a384bc88e711cc3ea4b3782e2045259ac4b10e192cce0918b2908d616045ec4b29824611b2520c2a11482111a090c29f002e003c74c8e8103d204840424253842211aa06fc25307de037c09080bc963304a458ac2bf1e65283625285ee938b0fac5068467138a3a742134b0f8b520cfc1f181f714512bce00b83ed1d69290e6d88a42921f0a744874aeb89363d8a2abc3010aad28ce29e8880924f025c10e4841946628ea41dc927107614f442049278a7e151449342f38e12) (q (ReplayFast.packedGroup 6 0x387c37c86cf09de0c042ed8a970932066a08bc01d022e1e62185c0010545066e2a08ddf1bd20c2c0ae41178f220354055819b022e28843d18530822f066c24e80d50156377c29887a11c3e0aac37b8703022e19f43c589091be61dc20cdc54102ba0c141ce81a901aa02ac2d5826f0f1e30742df851303362a0c0df847d104d127606a878c82bb16140ae85550aa62ae224cc96f0a6111f66f9887288e71e4c35a879085c317bc26282e088db133436644498b1622da206c40d08e510f6240843c885b163c45f440187ce2182179c5b905e50ff62dd885887c30a2c2bf43df86962be2194c1f11e36386a171c58f1cf9035619480d51eba026438240d587be0ca451080d507c20b8c2cb8e03073a16fc0d4881881ab0f7c19483e1003a2b1c412889510e2151406a43e18b560adc14e8705183609c40b782de87bf1bd4194430b861622aa194c3290f410d56419840a86530ca41aa83e114420f7a1f0c2a1088e3d7404a83e1149638cc3b185fc87c3377c1efce670f210e762e489071c050ca63d08355073a1dc470f86f90d9e16e4566830106510e761aa8ddf1c3e1be42dc86d50ee10d5600e8798865325bc29886d485c7150c2a0881e84cf1ff4403420f92f22c7a0c6c47d08620c0c0c641ef8f7a12a425b41a587c619e20c6c585031a1be42d6855312a90636353855c81cf325449c8b6681b3211c21b883a81930ca43a4409b8a8a37a2037c53d06de2564455401d80de1e4c286806f0dc6071c06485ab0b2e026c2d786f90dfe1bdc38086a70dae1b240f782e3003a083c414401d8cc2377c28686e3038e2e9426a85190602358c0ce840107fa379c3c1855f0ac20f7c1f081bf1d5a099c2998ee111d2077400e803701b2038c073827116dd0366330826301b218dc35f849906aa207c42881a503190d562a28bbb104507be04d80c903de2e940ce87710a8a1e420f7c09b0a1a01bc37181c7019220a40f7820f9eba0254325409b80de377c2cb820f05c616b437c86a70136155c5d2409b80de083c1718ddf01350b8e2168796841f01bc6ef80c906aa2e9428c82e30f42083c71d43558a1a1e6c0df85970f3a07bc2d686ff0dae140425d420f886237a444641ef8f3a14342188519111206fc37a888d1c3e133c280419d9e823d72037c51900dd026e5a9879c80df026c064806f054216ac2cb85af0df21b8410784490a1a3d742238bad073a36040ee819711c606740df82710b6e360c0f7879d04fb14f41b7852e83df13545d281ef0ea20c647ad84051825083e064806f1eba111c6c081970c9501be04d820f00de0324286858d073a165451085851c7a380c37c86fb10ea10dc1aa420f80de026c13e809b144201bc2c285b10df21bfc34a820f1d3e1e721aaca2111262acc3d4886f115a1204588406f813601bc23685450891083e5d2871906a901be414871900de1dc42868545112e06fc635820f17a911b640e84371045032e15b89bc8137146424280c90b1a026c1508d83101a170c2bb8e8509ee011c10c8d890472277c34d409b8a1a163424280c91622026c2368d9507763aac42086f5105214c46f487a0813736742d582710192026c19288e3038e00540658ac285c7135477e83d7054e3b4c24e85ee81373b3c02b8b090136175c1714449912610dc440439d911210dc45c419d915a10dc44241679bce1fe2064c19d019200040558ba50b1a2dec1ce8a228193067405585ab0c0611240b387190a3209bc0008df30586032439b894882cf067400080ab0b861634792816687070fbc1c146038e8a06740558ee103e221a405543838b4e3ae4747427d90ea1f1c71c41a182a602120cec50d01562e9449580ab174a146438c85ab04de1634224819d0dc6358c4a58883107211fc1518383006e238a0cec0ab174a146438c85ab04de0c644a58a3b0f6202ac0ce894b147600547aa80e30156180c6d184d5174a0c6457585af0dee341c28c848103421084246876714f209f23d8cf651d9e238a3b3c02f1af509f613e87b08c0702ac26a851911ae3832236caeb02cd11264a585ab01562e9413787670dc614646b18449006e24421c1c38311d2180c144846c8ecf16ac0558ba506320c94427826f126239443b349318b5602ac26a8ba506320c94427894b090209bc28c893103422ac402a8910926316ac498494b82ce02aa498c26f0ecd213e0558ba50632215c511455d8aba19ca3b3c2c3005e336a064c84f0191068638c81a0886b1d9c49884350ebd24ae1cb8a2292232e4464081d319950a9e68c8a2284ff10c46f3427d8b7e02ac28f8597049616bc70186f90dee1c0c33686610cfa0a9c495827d04fe098c385862f1bf2172c4848910854f20bc15389118a8a2442234c47f08d125266898c7a85e30bc448f493f91863c8a3b4c76906de1d8249ccc95170e2dd249ac3c50a39247e0c989a090d3169c4de891f10d217a2366c59d037e1b3452642018b822a3c100492d85722b4a495c59704962ad243fc07b04722a841d2821c840b0f9443f820487f326f415c82bb078909961fc82648337071c0cb819b0a6924a6040812692433d7c53e48c99192247e48f85ea8bdb26142f641b9837217aa270c5350a6e13841c245ed8cba17b248fc9210bd119ae2278bfa8a73132c50b438380360e0c29c4449889219ac00d47798a861de2483c55509d5) (ReplayFast.packedGroup 6 0xa3c648405f80be081c5468c90842702645e8809f189606ec303861100fa2a0454283b3075e327464f82f515820e3c1e68dbd065e353c60184110a0a3af46bb41bb8426181a0c4cc93045202745b7809917a2007c04f8c4b010e2a0454281bb193a0ecc650834d1cf61814303868b0d32184409c8133026a328c61a8c21031202d404e809f136a02d420d8413066a0b946bb42138c22324c0c4c18918c506ee1ab82ed1a5a324c114809d16de027c6258a81150a328407b81bb0832308410983af193e0e5c68c8593088a30d433a850d1b4a300a109c2ed1baa238c05084e9093106ee04e8b6f013e312c65080f7192608a40438ca309720ed409c87ac82eb0b0453240bd82ea267472f825f0179061e1238046800b173c2e185c7071e080c0c38e2d058a06b427a821316c20e9c0dd836b0c42001430c85290bfa152c30f83b3005218b43b242c58ba215dc27b83a3043d061e2e882190ba2087427a85c50b820e3c10181871b5a188469180470c3214a42fc861b0c3a0b1c17485fb058a16dc34f852b08cd061e1018dad0c42011c29485f90bfa159c30d81330126187c163852b075e061c2db45c996f632fc2ec45bf857e2832090c121010a04a40f489da8b77023c3d645b1883e109c1f7852686c3161428c850d06c220ec710459b89ea0c9a2c9c4630e81113e2c3844e8b13165438b8e3c8aff231c0e0c1c10cd515e60088f148abf320c666820b17bd1576032874e8aaf056453242638b36098c75f85e48aa715745e0452d8a7a14b22a2c6ef1b6613146d38474886b367421a43618b5e387c2ca8942805f15142ab8517005e154c137402f86c22f040558545137a2f043108925005e157a1b0c545137a145c1b0807d070a0e2417e855d17821884492875d0abf32645c581d1198d1576138826f02de3bea1b0c54506c2155e2ff8d168aab06fc40743618a8a145c2a9826f0a32059408f89bd0a2e22ec27a858d076e0f640f383611dc22bbc6af875d0f6634cc66b8b8b19ba31545358cda8aa7146436d82a11df6170c1db87b30ddd15167428d19174914e60d781ad003514de728829a8a63188469384f68a5f025c45d450b9282251c2a389448a03160c2798e1089df07345c24477999e329c0e88b9487fb11dc1fe44e9882e10440c944e790622962160c07b00f20b021ffc6f90d660ffa267c0f51a3a03bc5f442af9afe1cfc1578c7301e62cf2157c73f055e2cb219bcc5d18be0d2c5ac421b92360cdc07a80e9168d065e0cb821a865b003c19644bb9e7a2df225bcd5b15310ec664e83b1194508ae2628176830f061c1158652895313640d684f687d315f43a883e8894f249c550449d83260f7a24cc0430035113e2c488a283830704227820b1815125646c832b081511f601d8a1487bf2a3c10c43298bd617a40ac871082bb15cc2be815c85470f7c581419b803239b206ac1b301a90576464853480cb019405585ab09ce0574151819b053e0ca476f82bf057a24d20cdc19b00ca02ac151815d11be0e72233c6590b950e7600089bd166a2dec43f82c08547057403284e709320a8c23385970b5e1bdc6838797073a1e82233c0ab07c307c414f84a6873b00bc7688794859310c421b87e285470194055819b02ba000424e41c383e20b220aec19b00ca02ac2d584e708ce057421682a3038619a428e41c395a60f843a1415d83360f2c0e1819b00ca02ac233893b0b561e3c0ae84950b621be4353839d1041057644885ab0a8605744418a6e83871bd4233415d8a8616bc0e186f90daa05742de8307113d119e3d0819b08fa01942cb84990b5e1be40558467096e019425444b781560f9450f848d1b42231441744678b721b3c2a186d51c520f94462846688fb066c1e5847c89531dd43bf877d055639ba23ec597093216bc37c847d0f1216ac485854311561f3c5558af688fb165c24c85af0df21a9c23e84a90ef61ddc1cec39d0ef912a603280ab03360e0424e8a2f0a6e0a8c2be82891e0511f62dc85430fd1119e1c0884306022004274406583360d4403287a086a30f4438240659c3e1be436784a91b22068c23e819b0976387c37c86cf095236440d1853b08fa0a840cd83510dc2161c2238f5d079e077403289e706d60f2c1d2878f160a119c28785791579119e70f86f71a0e1be42dc84b70542164c2e285d90ad6119c096848d002a35cc57882ad02b61e9c47888e71acd12ee2e382a1088e3d740f4806307860e942ec88fb0ada3bec72f829489530d443ce447d86a2387c37c86cf09ce37ec6c8879c87ff0ffc5744473870223e4454857d11790d4624c819b0b8612a426d8f1913ae0f44289819708e60a8476f850f073217642b2850b06621e3c70f86ff0d2a16ac441847d06a20c1c43544b7912219ca254c4730932066c150849d0b86143c25484bb12ee12dc45044bb8b560f2c44144b79c3e1be4353839d12ee0f2c44344a989ce22bc554886d03e2129e27185dc893b2d042b48a2e88e7126470f86f90b72066c2c384730ce6387c37c86cf1c522a245178cf90a72210a24cc3cf033511f670f86f90cda3c740ee853488e7150c3b8414b97822a740a584a707890e76183827e840b005c094419b8f22066c3d085970a8211cc08b81a30b9208145108e02840b163c08b81a31cae0e743cd82050a6111ce23986f50f2d066e08b81a30a82))) (q (ReplayFast.packedGroup 6 0x30d409d827a82270bd41de8d4f065e3a7469b83d90d76136c3f78bed093611fc2c182910841041600f8a8106ba0e6c69b83bd07b22034000867081cb1edc5e8404d993e32840138c0316de008402e801f076e041407283d9068e0134302868b06c6007c6508c9b1de22ec464e40e5804e300c010805d071e0e6c1cb8bd119360d3c072410596de041425a8ca1004e300c010805d19360d3c1fd83f68017009c601802100ba0edc1dc8c9f00163272082c8e306c6009c00f804309ea0f1c1e78105064e20c44bf410b98c6082c649410587420f64242832681f7009c601802500ba3c24072838f1a6e164c22280b31869034e00f839e819b0d1c1de832f004e007c1cb83d90a1a2b0c19340b3804e300c05286050c0e062c308811b003e04fc09e8ca319320efc57e825c80bf009c60180a500ba328402f87a516de02c603b8c9a8067324c0138c03014a04cc31e811b088a329402e809302c6328468c8c9b004e300c052805d00661e9425c862519461a2c20c81e5193901de177803706ca371a02fc027180600cc04785f10c4e328c64d84191a323274222834d01e100ce099802718060294610803316de023c6df86270c7a326c08d8053888a3462019c15b004e043c6108c03014a01741188c9b0f4a00a646a8624804f085c01380331b3a00a461080ad042e326c65080cd16de0d3c02940338052308410b8c9b1942009c25a805d0c161a846ce80cd16de0d3c2218217005230840138d9d015a38241e78116805300a464e8a81150a00cc00b80b1016601161dc891c8067085c64d8ca1003e00cc1a3834f00bd00ce06b8217004e01dc61a80fb008a2dbc0198d9d01a5011662582171936328401384b500ba011401181130c1619247ab83a917a103ee03b8c351942009c25a805d003e1c2c31b8d490d5e182c21f83f500a61bc45b7405380ba014a03bc0fb1946050c0858217175225bc067810516de11140148c9d003e0ee472f80d30442009c25a803917a2022403b83b51949042e65080d70052327410b8c9b004e12d402e801f1896042c5b781130046182c350843f07ea033a07dc0d70052327410b8027003e270452380cf01f6044c085c0330de503ee26280268047008c73d4029804e00a410b8d9c805300a41e78026805303ec64f83ab003e2e9c5e8821719360e4401482e719420d2401384b500ba23cc34686910d061a841878065088503ee00f8ba717a20cc401384b500ba03ec61082c107621314625810b1bca30d2085c10b1ead03ee650821719360d2402e80cd16de3c24302868b1de2328c77480fa8583328410b8c9b0692009c25a805d11e61a446a486a10e16110c61a8117015e382210bc2c1193a32846938b6f069a349c5b78f4117a2010402e8f090c0a182c6f186a1058a0fd406980ad015e085c61042c59942009c25a805d087d0b0601383cf1a5a01041bc425f9a4e2dba12ecc9104272cfc64941fd994a08a464940fb986a009c25a805d069e3c2430586491eae13fc62540e59e1202244c34027804e007c072839b174d039607d80e506d22dba0f2c3b30c2903965e88213193603ec1ae8c9d05ce0d1c02e8f090c0a1a2c4248ca4804f3284072802717a1039600f80e503ca084c5b78c9b193e01740fe41e184420212013c039004e0974072cc9f0426326c07d834700ba007c610835d06d2328464e8b6f004603947758bd10d221a4c5d38d490c1a0e3c3858e7b06e630d40f08c4a84470e3c1c8809517a1084e1b180fa83c311145d440fb804e2a4c4418ca080bf1bb45b7405b80be1472029cf091cca2f42013c01f004e014c64d805b193e0ba407d88370eb6328c64e83f500ba32841a486ab1d26312a07dc05300b6327c1a38c9b05d20fd402e899510662f440148391061a1a04344868b0c1a3bac7848c9d06be2dba02dcca1004e007c1db83d900a625bc4be8d37080e20cc5e88c9d068e326c02e836916de329478483b30c0a1a2c30a405386c6009c00f8f59193a3284020805d1b5e24cc2fa8c9f1c3a2f440dd805316dd009e00f8a81150a10040138c9d0772366418d804108060c846a7850f00021c4c02988e2804f3664650805d07460e5c5e88c9f004e078407d8230804f0e5c64f83ab07462f4418d821319420e3c00f878f004e0d3468d8b6e804f312c61081350116017400f80c7022618e46318c93004e36a410586130c1e18c432f87fb04461c2c64c805b1921085e3858c348427328402e8d9907460c6c1cb8bd1193e35340f0cb6f03770d34072c2eb075634fc784405d803e038c02e8c4b01ca2dbc369814902ee03945b786d3194203d460180e3015a085a072c36901c6062202ec0e3003e01745b781bb184203944298c02837701745b7801f194203cc0f28c028313007c02b409d8832308202fc4f511c5017607b8ca080b72a3461a401f994a32840c48c9b192608a404e8b6f01322f4400f809f1896021c1a78e7b0c0a016c65183b502721a6202dc087013a02645e8809f1896062464d8b6f003e0d3c73d81bb0c16192430386110c1203dc649807d00f62a04542805f186a04cc0fe8b3f00ba016c0b081e1193e32441c78203059e0ecc22f8a7d1932327414582f51239017e30386110c0a062464d8c93045202745b7809917a2007c04f8c4b010e084c3fd8699193204d461080b500be0e447748c9e840f) (q (ReplayFast.packedGroup 6 0x8465081bb069a2f4477580751e821a443418c9b0d423b941fd838f088222ec08b4007804630840148c9f193a001c31782571aba11140158ca3089a30d40058c4b028e050c0138c03014600a464f83ab00ba04ac650813b19363d040288c93011a2f42015cc9d0052327c17583ab1842008c01b833d000e18bc12b837709a2357431a836d1dd60d1c01980271806028c00f8a7f1506329456c854909f614842a3816518c600ac2f98185009a01ac61a404d8052327c0138c0301460bac01585f30302002c625814d0756095c1bb851f1aba11140268c99028205ec16682b104ee04aa026c28f16c1001e0148c9f193a308401180371dd60d1c17583ab0066009c60180a30016312c02e801f1b9637243858f3f0262328c61a8c9902ca318c015800706ee1a742fb818319222bf44f2828f095a04aa003c0291502147c0034037804e300c0518029193e0bac1d5805d15021a3434882571a920ddc6e4870b1e7e147c6518c351932001e56c800713ca0a3c2f382008067308464e8029193e009c601805d16de008401b80331dd500de5b78c9d069a3282011c027180630840148c9f193a0eac02e838f0046326c1c88bd1012a2dbc56e802d11e600ce34886931a9218340388dca80470e3c64e800b1896007c7a08bd100462dbc1b28427004b13143ad40238052327c02e81bb1941002e0fe8029193e002c64d8025075a04e40138c031942008c5b78037186a0134222805f1d0600ca02fc029193e002c64d8025075a04e40fe802316de009c60183fb05d201741a3835f0d563272026cca10052327c012800b19360eb409c81fd00462dbc174884d0d72095c1118374806f02942268bb91b722622005c0250272009c601805d001630846e7865f0c8e01340398036809b00940058c21004e300c0518029193e0eb402e8dd51925002e6938b6f009a30d40a7800b194101466528235045e081c64c400b811e00a464f8025075a04e402e801f0972002c0f085ba809b2dbc0478027180600a464f8025075a04e402e844d131218fc0c588f70c8600de0b0823f192500960148c9f004a0ebc6524033804e300c65083fb02b600a464f805d1842043c0518551009a2f42012cca50066326409b8ca1004e300c11a8037193601445e88025011601dc02f825e80ef009c601805117a2022c0198c99046a04dc6508ca300ee2dbc1a68df1193a36fc04e407780a22f440138c03011600cc64c8235026e3904308862102161c1a02fcd971cf5014601b8f41193501361c888e0806f00a464f8ca10066326409b823500462dbc0138c03006e01345e8808b07223d0c720404d868e360201bcca10066326409b823500462dbc01b808b01c900de0148c9f026e08d40118b6f05d2009c60183fb005a37c434282230619008e1a7808f1b2e008a019cca11946056c013801f02b20eec5328c910066326c01b8b6f022a0d3c04780230c12329449b8133026a30d461080b5130900de65280331946056400f83bb14ca00a464f8c910a56326c0138c0319261884631818314a6173432d8bd1067608b41c780948067097c6518159003e0eec5328c911942009c601805d011e00cc1a68c9d194a10641178915184100ce0138c030042328c0ac801f077629946488ca11cf6181c3088f4104262f42018cd8117a100a60148bd1006600c400f839b00d100ce0198ca306d600da019c02917a20e6c0148bd1003e01b40138c03009a326c01683bf006630d4052802917a2328400f820300a2004c018803b070a3a845b78c63088a147c1a780f11896294411081eb1922060c0f186570bee0b9c0828c9c80a300a45e8801f00d1013601480d317a100ce0148bd106d60e6c0198ca3012a00de5b7804d0122324a019c4631dc500a665080271806017401280291896022c03b8ca3076e00cc61a84631a32326c1fd8ee91842028c06088e1096a0e3c6fe85a7021100ce0148c4b004e300c65080a5026600cc3148bb900be326c3228d191bba1efa019c647006500a66508027180601740148b6f011200dc64e834d1e12014461a86270166014c64d405180522dbc02e8ca1006e32741a68f090c161a8430386830c0a1a2c1b5813d1946009c60184631a32326c1fd82e70c2a0ce422083110766162201bc36b005204f4651814d003e29441df8b6f1942009c17a8037186a118c4e98d05025204ac774800f017207d4088890f017900de17a8089004e300c31380fb019a326a014cca1004e300c02e8a81006e0bd40288c9b07f60d7c68f811b022630840588c35005238aa058cd5909b63be4058853503ea24f2058c2f5077a353c1978015001e02ec05c842309ba274a028c01f06b500de01380b1193a32841b480371842009c601815b00ba29fc54182e7069204ec09f86150766329201bcca1004e300c02e801f01fe014401b8c9b145a245a09fc3fb004a1a3434886830d420c3421f847b07261b1209dcef31a963bc2089c0ff031101de1b5813d004e300c0128ca100ba007c5408a85011604e425c88ef02c60e3c03b8647193637bc7788c9d06be044a08dc027180632845428a81003e044c1cb8c9b07f60bd41de8d4f065e046c09d8298827b2dbc044804c8277328c0138c031942326c1fd8d8b079e14442868243111e01944978961069e12e45b780ff1895046e22280271806017420c84631842) (ReplayFast.packedGroup 6 0x14c40ac8247009619c2038c4a51da601ae08c89ea80c714342608517101e00bc0148aa700b90026260802f154e145c28680290156203c13784c1078e0f5c28c83cf0b1a142c25189eb0096013c004823b1a02071c2e48011002a006418581290a6d002600484fd1992018c0b281cd0e61013e02785ff1331018e02d8474809700042e48a65154100de17e8d46805f0f3c263802f0a320dc4014804b02e622ec0358d8305b600dc014804b0a3200bc1b88173117601ac01185ff119e16345888ec71b060b6c27a850d00c60f1c1a289b902e2151441d88771bd2211421a8c7080d7171436d818680c7012c2c68519005e145c2ff817311760dc427a850d078e018c4cc81870a8a222a025c4c507ae0f1c017851906e213d428685170052012c03585ff133201c4039826f08e901ce28c88750f9a017c1b08d9f10ed01c62df87f50bdd01ae2c6806b005e14641b8804b00c6061c46d4063878e00a4755404b80d61634505804b00c501ae461802e809700a40f388cf11a6012a031c58d005e14641b88187000234d202fc5190f9a11441b0402f8a2e00ba027c9991a5a013a02ec8130a8e205a027c2f909ed00be262870d00520f3c02789b9005d013e4678b57008b135c27b402f8b1a00bc02e804f1a6a05ac262812b025234147418287002e0114213405d80520f3c00e850d101e012c0f3889b11a222cc3ce83fd06de151c589404b898e13141e383cf04a60fc4234402f805e017402583cf0039017616c82db0b1a20341e783c7098e1722025c519005e05cc02b850d101e05b4014858d006e0f3c1e384c5098e2c4408f802305ae3aac4d488e31a020144452850b169a381c0258f4680a3333464181d3172500de2e0858d05c2131c16b402f9c2a14344ce82750392238a014c3cf0052135477e8a23005e0e143a982fc805f13542c6883917da0a2429a402b856a33f2014c4d50a1a293c37a858d00520c2c1618839005e288a014c4d5005213dc2868a4f078e0f5c7708a23176600ac017890d14c900ae2e1858d08fe20e45f680231abe278c7254029854e145c28c858d08fe126c249883917da358c18589ad024e229c0a8885a804f120c0158027036600a427a80368053120c0158027036616345888a310a1a145c055818f04de203c0df8028809b1634269403788fa0e9a015c02b1462120c015858d162202ac019c5170f3d00c60df800680571714241802b16aa00c41bf82111e9e00b4588803304220bec01b802d009a15d42d08f3d053501362888ef68067009c6fd8033090617140158b55006208441bf8f4f005a176458882fb091a009c1e783cb0e2208f414082bd1ee2160c26580370492113c5448a431c621c242758d070f72388c405403781561e7a019c02b16aa00c42558210806300ac241803307a201fc09180310c6611aa019c02b16aa009c2418711006e00cc59c829d154a0a0c28880ab04de1d3c63d8c7f119a205a019c02b16aa171424180271cd2176401982b304de02ac3a78a66806f17142418aa5006e15b414385d8806f120c013802b079617143888f71154a14742c58e69050608f40e38ef700220f9450a88e5074d00ce2ec856d052500c60918e47165100b62ea856d1aa900ae0158381042200b41c082fb072e120c203402d80560e0410884ab0b8a113c016829d050a1754015838104220bec013837f06d6077438881f3079e0f2c5448f710b06132c27285110156089c5158812805b1714241802b0702009c01685d9042215b46b081f317b21c42016c463042100ae24185c5005617641448aa48057009c241856b0b1e2784092802b074e3a5c6fd89ee805715ac4f0812509062ca42c5858f004e263473283cf07960f0c1e88eed1bd627c40e88a631592157444740278056120c14f85c50bb2360c239850f1666009c734802d03d21c42016c5690ada0a7c246821d0d4a018c15283cf07960f0c38888fb167625cc11d802d09f21194137841914262adc0038a4915b62a8c1198ae2805b220c54480ab101e16747518f731302260c4b589470a7610ea015c027053e120c2e2846306fa176414f856d17b2190446e8d54804f11cc3e540238b1a3542010c3dd07fd007e2438e68801b0d3c6968c7480171d7462a400780120d74003400980122dbc0068c9b00160d3c650400b801a326c00480070016312c0148c9f004e300c02e8ca1145a0fec3ac8111083a007c1c88bd1071e16d4497852f022d007e02e8027001a28b46018c9b19420fec3ac80090222036c7a68029193e007c65183ad05d22dbc010830d0d0219fc1ba85fb088a04a461a401f801a326c0048b6f000e009c601805d083210440888ca108160fec1a78758801b001c1dc800b1896009c00680a711c600266938008801b362c56186ee801332840058c4b004e300c02e8c9b07f6002461080ff1a821a3c39640099942326c003835f003e05946318031004e300c05183fb0052327c174802d00ba008c004800c804700a464f82e90722009c60183fb005a008c0d383128047009c60180a307f600b402e8687001300240624007800e32740058c4b0052327c0138c0300ba008c25a84c51942328c01580ff16de06ec1a68bd11dd63d043488c9b0d42296a015c029193e017476289b9186a113439740238016312c0038029193e327417580271806017400f8d4116de)))) (q (q (ReplayFast.packedGroup 6 0x11c6c48071174e087a038c5c300e101de272891f07bd00e601f80390d5901ce0af873880cf135c17f4059838a21743a4405793ee27e42ec401f87c63ad400f8424802f144400b403b8322087a00bc51b152609ac0408073002e2e8c01d80430f361e3c0df80f10189010e27a8043081206ca01dca93002e09ac5d180730f3606fc2db8099007622ec03383a51d15007e05b80b4802f0164039801700ae1e6c549826b0caa192c0df85b700ee000404b85271dce003c00f806880b32a4c135805880af2a4c13580170caa01cc05f864b00ae01fc03bc07716a101fe5eb800f0a4d01de0798726802f3d74549826b002e01660398e15017e015e0528726802f016403985a3152609ac2c58057002e149c32e8cfc802f162c549826b0b4601cc02c8057053a3b1405f8015001e005c05b80df016a3584590878f03ea13547078dfb0e22022202bc0bf0162015c00a800f002e0fbc0fc81ff00aa1dc43c780830b86192c1a2858301ce13541a683490f32383c29240578bda038432e80b300fe01e439587290d363c3c02b84150e7601da02cc073017e2a4c135805901a602cc39340d3801e0154325877113b203d439340b587de005c00780e5145902ce29380e100f2015c0698b508163160405b897901ee3ad202cca9304d61dc45e7805901d21c9a051c3e3145a10940bf842280e702fc549826b1a02071c0c781c90022005403d807f00aa028c07080730ee215fc3934081952609ac2c580811a02071c0c781c90022005400c857900f601fc041805501c20d143728427014601cc0e0872501fe0aba051c06700020862040c5a3152609ac2c580ef0102028c23c8563016602c407d8eb5084a02dc05a40fb80760fbc07d82a1142903ee549826b0b46028c2b18e6901f6149c32e82de81f735e421340b1952609ac2d180a308f202c2059ca9304d6168c05184790ac6162c05880b302160414213841f0b0203ea082ca930b4609ac051810f0222278c08241118b4613cc27a8a9304d62bcc2c58001095206bc10e82df0a722c8411c815907060b2a087ca9304d63844082c9850209042e2d18a9304d6162c07f85b0820b0abc39a40ff85b6130a07dc58b0b462a4c13580a30ac602d41f785270cba0b7c1508517036502d62808eb48167028c058856300f202cc07083ef016e1402059c0b30e6902062d18a9304d602d407d8080816b29a4067834512c60f8c3dd40818b4602d4549808101fe005c4cc40ff952609ac293865d1df5020613585630b1603fc07085270cba02041a28cfd188903fe4f180b081ef240c07040b581de2a4c07b82af05b2086c05a81d104b62caa07bc0ef152609ac39a40f19332145c0cd40ef81e234b4549826b1d9e168c0518b311812301c1a6872b01ee03bc5f98be90a4e02c427a8e0e81e3168c549826b01e211e4062872b01462cc460480f701de2fcc5f481490b62027c11540a38146033a078c0f101f7015c02a807d1e9503c6078872b1332005c5348b31181203dc0778bf30a4e2fa2078c99914d23014598834f181103961f984f10929034e32580f301610296052864a819b32d466a81cd03a2323c4828ba0811f023c76040c58a461b2c1a7834d1951030605e8cfb19ee0d2c5d040bd817a33d41a68b98817b0d241a78b9a8177003c00980b9870e04b205ac0b516862e2205ac7c30ab502ce70a809f055d029605884cf014a03a43f640b1907e1cf40e981d117f102962678b4281470f8c0fb409d9ec238d204dc509031d023e00a83170659023618b80948117121412440899c2a1dc40d98671022e1e7c288808916ca31d45e68bb71a02074463240898f320c1418387d080ef192c073834d16e213bc5b14075817235d2039c18f032d009604f802480e317143d5406f87da0bda036c347086501ae14f81c280c700042f5887f0651017e2e089d080a3135400983250ea23b845d28a7d0a66020c1c2402f853e07a4550402b92f223aa014ca270039008e244824880130f3c2c68009101a00a44dc8001078e3aaa004c02900be02ac1eb802f00520f3c02f801d00121bd40118efb035a290411c8b61005627a2011c5a9102a1e1404d87da8013002401784c908e21bd402f80230a1a0f3c02887d10fce01bc3f04051879e017c011850d0a32014435487011c3e204412c8d7c80a3014403183030f9e1f143e4836f1c3214b2031c7df0f821f642188d7d0dfe1b5c154405180c601ac02887d304fe1f02035c25902cd018e3e4827f0fe5014629e8051031a1f12028c36f00a1017e011850d0a2e14641e78029101e254402f88130fba1f343f587f700960c0c028c52d0dce1a8c028405f8dea145c40b40518a7a0e52011c02f0012008a025c8130fee0dbc3ee40338ed21db2011c48509910026250800900d600ca004c3cf0052008c28684a110aa145c004804b00a213d46ce805f07a6145c027826f15c1014600480230a1a145c025826f00a1012e1eb83cf00da0f4c28b8e151b6a05942988d8d020600742af878680470f5c24f84a3079e1634260804a80130f3c0148ea70b1a0f5c28683c70982002458880730046018c00e8ec700e201ae251802f0b1a14641eb83c7079e00a475384c100e61434011804f003a13d4310807516223b1c035407593c6130424682a505aa36746248b37136a248c6d084750ebd01ce2c68577008e) (q (ReplayFast.packedGroup 6 0x8e40218071054a163415085d900ce1884279805909521434680851703ba002428c87971ba61c5415a87110db6122c1f485830b2200dc207809f00ba16bc37c86ff0dee1b8436b8d070f3a01bc1548ed1115d01be3fc88cb04fa227202ec80f037e234403b805d00de32b203bccb3196a151c4ba4037906e00dc0d28271096d019e02c800900860a842c68f5d09ee15f42bb85d91b8a20cc205848a80b313d40ce40398542111c10e88c3054208742c68038808f220c03b8476808714642c682a10b8a17646b880670b1a0a842e285d9010621fc1528009175a2a246b880710a1a145c6d7808900b21c54023828f03da1e5c237848d1dde35e47ae8043035e13cc33b8591082e023444187210f9d02360468437085622d405e408d8e42226440b40898b1a0a842e285d9010621fc03887530595020e28c82a10b8a16346b88efb17820024040cdaf013e009441b8cb902ed01c63a28705001600242c68d5307a2122a033c93f088d01665b08dd3019101162e185c50db61dca01cc0051b89007e2de8970803712c42148f32801f016400783190089003e2d383e30a1a146402c85171ec2003c1a2801b03ee3d943a48e79080a0c2c6e6401b8a323d84286834500b201f4512800f01560f8c2d385c10b1a09bc51680a3064a2b9400f80db00362a3c73c803880b30f8c2d385c10b1a064c4f18059036e28b2007c00f09e20c7428685170fe200a43cf400f80fa07bc0074059807e020201bc3e70a29003e03e8f5f03f6003c15b8506801f003c28b80091ebe143402c807d0b1a169c382870d07c60f4428c8037091e013c033808100e213da040c5c1036101c626c84f3034a01c2007c5171ebe01f40fd80110026003c38281a507a209c433884f3003a00e2007c011001e01fe12a82e280fb288c17e8ee1137a2cd442b82390e2101de44682ad10cd01ce6208c3f06962d3a037cc4f16f229ac65b400d801a31da035c59f0b82162c04e405f80be018638885c10b162df411c80011b8a087202fc6f500bd00ae7b085c11e662c54015890c80bf002c2e08001091639a202ac01704d1014631d801704d901362ff89e30171012e1dd81a0808f1164108403d9ec21d144de8b3509c223b40ba403b8b1e090c56f403990261e1c0ef87ae805f0aec29f402b988a0d12005c58f005e00e41ce858f005e00e40158033001600047b0842d1e4e0e144eb803b00a2147201dc58f005e00e4015802f00021c142168f2709c63d841c28a23036a28d201cc02f0002163c45f858f0b4e17041f1802f1be6064c01c84811dfe0c8c4e4403991da00ba019c02f000210b47b08f27006607c42704033805e163c00b839c805f169c00083e30b1e00bc01982010b82145c50082188067169c2f5802f0a2e00e40198a2c8073000400585c10a1e139c7a086ac80670f8c2e0802f0b4e1d1469e8bb5084a00cc25e80390a2e277201cc0010432069438a82f9089100ce00b884a805f0f8c2d385c1000200bc055850f0072163c13880328073015401d402f805e011c02583171e6e00f42d3800107c6017c0268061084612c401c84ae80c3169c00080dd01b6006c01c84af010a0d0420f4039857a07a401c404d805e00f4023804b00be013418b8f3700fa0e2403080011c9d0186025805f01b6006c2d3800114220c64033821d05c61064738404d805e00f4023804b00be0c5c2d385c100160f8c2c7842500c20bb47288b210656013410a406187c600bc2d38047009600f42e0858f080e19e4791806f051617aa02fc001002639640d240558b4e1ac46f084af02de33fa01ec02f008e012c02a8013007a069202ac02f008e012c18b8e1c8097169c2e0800b07c6004400a80191cf2094424a8209131612045a44047805e169c2e0800107c6163c24e804b008e0c5c02a8bab1459015618b808d0b4e17042c78d21007a3d6c7b28c128097169c1f1858f0401011e000821c8077169c1f1858f0402354c79185c10002143c04a85a707c6163c2538aa1043201840c985dd0076036c063810c8077163c00d825514223aa2017c271005d00e674c8205052d00be2e08001005e143c2d383e30b1e00ce60d8201094e2a72017c6f50b4e002c00083e304e605e40178ec50076017c01c8f27015e0e2c43c80328077003c01cc0011e4e2c64097402f8dea01cc0bc82730b4e0f8c77f802f00722d141c5804b18ad00be2c783e31dfe1bd42d3800b000200bc2448754805f01cc0bc8273071600cc62b890100aa339a005c5130016020401d80470002292c138814a801700040238a4b010200ec139807f063e0c5418e86690b1e002c0bc8733005e02ac404402f805e1d14476839c805f01dc728806b00f600ba03bc8351885002e334808100ca1ffc03f831d000200ec1398e89063e0c5402383e30b1e05e40398c59010610145fa80770016169c1ce84df040200cc10c80e903260bc460b80b7003501de039817912ae000472880890b4e23b403b8e8e811309cc47a8c1701d21d843ab876b0ede150417940838002011c2c785d880170b0c00540818076005c539407f8a3228b403f803b0dd100ce1398179015600cc0398c5680ff0004334803b067e086410f8d01012a238c53a801700e309c4471403b86c614644ca83e31cfe00041aa803a808f19a400083e30b8615bc2bb857b0b8a173c1f989951cee) (ReplayFast.packedGroup 6 0x23fc08e40259dc20132007c04d004a003c26a8029004e00c458e8e430a6900c627a85ff105600b668b8a22804f013400784d5005213d46cc400f809a0094016800f064209946c78e950db1003e055804d004a003c004878f003a009c2068031086e03646f48802806302ac0268009004a003c2868da3003a009c42a840d1b0900b6055804d004a003c286800900f601e41e8804f013e00744f184f513fe009c2078df7025202ac2b985751bfe397416f4027800612045888030804b0004026401b8352076a00ac7790fad000e00183690036000c7a9801513de17543a5800280371e3c00d8003004a2b5c1a48d2715a900960018621156e299c001828d039a001a00dc00306d21884001858d0baa360410f8dfb14e100563a3800380060f4c01d802502b2006c00a80030ba616342b485d50b1615ac1dd83d5079629940168535004e09bc1b38a5f017601a45de806e804f26cc55b801500710096012801500fa26da012c9bd0ada006c2ea8295004a15942c5856b004e0b7c16e82710202109200dc03b003600942b2856b1225006e00d801500dd006e00d804b002a16342ea8e45177a00fc02081d113e1012e00d800306c600544e189bb00de00944df89af0b1a175472281b3131e2ef410189d5072200fc30989930d0a3b944e3404180ca2b2200dc03b02a6000c00a858b07aa012c11e801b057236ec1378ab700730744003401b80060f4c01d83bb002a00942b2856b09661094222801b008200e454f81d114ed00e600a8039158a07445484041804a2c0c4fe862b15ad00e60018015068e0bac775868d04ae072c56781d11535006e00a8025137e270c4d589cd00b214ac1bd4015802a000c01285650ad6006c5cb83c4802b000c1e583d307aa00ec1dd80250ba615a42b2856d0baa15ac2128157046e3bb4042853504760a4c28981c7002a0064467812c804f16342c5805c804b0d74001c003004a009c1e780408007000c3c78027069e16342c78025079e0c9c03381d103a62a2c04d8a6c804f000c013899700da09e44c980fd1365009e4d7800301ae2734114803b0776159401284c500b6126c1e7899f0212024c07689c3075e37546ab80a10252266a012cf390007271c01d858d0b1e009c1e0800315f20bb40388d2880072b240138003065e142404640038076009c0128419143a2c6c11483d1071e16342c58b0d05d2147401d83c109f214240018a950a56096c557855715d900963c780910076009c1e0848d0aca009452a84191636287411480eb0072016c24d8109161a0ebc6ab8dd5146e028409440398b1a162c2c780571079009e3c7858d0b1e009c01c405795120d6413340418f1e16342c78039864e0102013c78f008216342c7832d0076174c2b2856b079e0e5c01c8425046e009c096403980760eec2b280391c6d00ee2b2856b0076107a020c2a3069e0d3457a403b80ee015c7a4878f0076020c2e9858d0b1e022425a83cf09920c9c04a834f0aca15ac2118279008227ea04ac0910aca15ac58d8229076a108c080870f15da05142ef849711ed022603b80831e92022401d83b9012a16342c58342812b1e3c2b2858b0b1e15ac1a284230a1202341a7824304f203f44fd408d83a22a52044cf490b1a163c69682ed00e3281403840779e921e3c2c6858f1592019c19383cf1e7101c6284806e80af2c5c7a4878f0106163c1a7834d15f62c1c1dc80a71dea01ba020c58f01fa033a01dcf490f1e015c04185d30b1a162c2c78adf09920d3c1a6803b15aa2b5c020811480af020c03b80570b1e2b7c038878f069e0d3456a8ad70772029c77a88e280e3052404f83d302fa03e4709405780e2015c1e986eb013e175416e815502ed01c62c6858b0b1e1e3c02b803b079e0c9c0448ade80af174c2ea80711e0a015a044c34f15a9020e2b2856b0846020c4e3806d935e17542c5858f04f2264c05680d10c2e263c10f89a3041610bc03683d30f1d020e4d980fd1bd501f654381d1157501de2b2856b084501c607e80f90dd501be03780711346074452e407183a6217a037c9af14c6073c53d4067935e0d3c55f406584f227ca02ec75d00ca20d202dc5d311623cea020c0410df901664d389bf09fa273201bc5870a861b02017c02f006e01360328798805f00bc05540478ae2280a01bc00100f900be0238037005d011e1a8802f001200bc00e874501962484770850d0a3210e42068c1d01b236142ca8782805f0fe4337804715a60adc585892d0b4a1d1408b845b01aa374c1508acb005d011e33785a5141d01162e0820f071900e62f583d11da500c624083e50bfe278c0268929087900160a18dc2800314343cd80370002145c286818f04de00c2000c039000a16340008dc50d5900e628b803704de00242868519173a00e4021cd810d5900e628c85170a1a016c28684a9038e145c01b826f003a1554003403780ce00dc0028044806f019c3108039035e0164254850d1a0201c428b80090a321e5c02182a10b1a1764238803717823bec2a982711a4605a4083839908c2288c24583c3024204ac023805d12161fe4658806f089a2d3c61b81d1187101be6ed8b9e80bb056c02e849100de11dc2ef80cc80df10dc215895c80bb12fc36386c30df6341c2d9880f0bc21e7201bc58d0542176401c851900e2002401b81f11446361c1cc40378072))) (q (q (ReplayFast.packedGroup 5 0x26f415e82bf001609dc0048199065e0f044b18085083201ac00c826900ea0a2c071802f1dde027c04c800f002200346198a57183d00464ec855916d22d94591822516da2d7c1d789ce801b0744006400f98ca2d6c1a78c6a8013001c2cf85e90a361e3c0008517036600bc25d8003137a0af4005878104da038c00786331dde026468c800917962d6c6338c69037631aa004c003137a0afc0038517005e000428d82bd0f1e1e542de86f50e22103400484cd032a0054275400f9dde03040148027018a13f41a78c88800f26f4017800b1e7a001a005c0cb00050006000800b0006004406580630079002e02380028003169c00180010bd60afc030802c8003000c00886f50016122c4d8800300221bd4005848b1d920afc6f0808500220a7c000802f0b8202642f48a09043e115c145819b003900260df8804800f09bc0034003805a167c02a802d0a361e3c007859f005e170454984bb004a17a400f802b00061094081851703660022001c02d0a2e146c2cf802f004a1e3c00b85c10bd2007c01581b31ec2003c3a2815d000606e40098d811bf6006c7598bcf0f09004e016851b0b3e00bc012878f0a2e17042f4801f005606cc25d8009001f005c3a2802d0b3e145c01785c10a3600cc31d83e304d217a40118013001e28b45da8425003f007c4b1400f8b82023c0108831001e01fa00bc0170059002600d864a800f0024003402f8a2200b2004c0090aa900b63cf8009809a1464004401b8dea1e5c00b842b0f6a145c3f285110dea00b454481b3068e1adc2a18241152e1934006801a805b1d3421584530fc900ae706805e80532d94642834d190d009e5b3834916d5000e0018044804b000c01540218006246200fc00318890076001891e8027000c0cf40118006282a007c01100261392004c04d0a1a013400e800f005e1e3c00482c91b4616b437f86d70f3a1e6c15487a0803b01340008027009a14340128ba50faa003c017801d10c61e540d1878f00120b242cb85ad0dfe194437d87190b0a1e5c00f8021119620b40df81d703aa0d2c106847d17a50086026800f003a009443187950f1e002416485970b5a1354010804d004a003c00e88630f2a1e3c00482c912ee1f8a013c04d004a003c00e88630f2a1e3c00482c90b2e16b437c86a71bce1f8c4bb802f11550096026800f0f1e002416485970b5a0c0401286f90d4e1e546f38792804b0134518801d809a003c00e859b009a007400085ff005a013400e800f000216ac3c78009059200940018e43006a111428687d500121e3c23a80811b5e24cc138826f14460edc19b808514fa038c166808704ee2c4422e80730266) (ReplayFast.packedGroup 4 0x395400d400981ae00b41988427084a12340048ae71a1e388c09a8dd5048a1c6c38e80eb1c821acc32781d71bba06ac5308a3f08a9003e2c384cd006600d4127824d037e0aac2a3854d0a9e166427c86630cce180433286cf0dae1c8c33d8bbf1c460b4416982450272188c3298693003a00646e881ab001e13b200ec01d06d20d8c17384ed03a62dcc6808b7e806b16642dc81bd0cc63592019c02d055616641ed8561037e35941318667091a1b5c7a28bbe802f005c5c1402d8b4600b2018c017058500ae00b887a8053005c40d4027802e2192012c0170f19002e00b826d0015008e00b82ab1d6d00861e4802c801b146c016400b952600b2003c02d0a360034514800b0a2e362c5168ec100a2168c28880a301ba3c340008ac31a5a014c73983bb000d00362d1802100a9001e006800b000d0086124808b07c6000428d85a30016122431d80fd084610941e08daf0019007e28b802c803b0d1c19a401b86a61e3a00cc3330f1d00561a5878e80270d343c7401180921e3a007c3090f1d003622284b2801712043ca400987d61e52003caa50965000e1b48621008500063a28003000e145c01788c10dea00bc000800b000626f415287950b7a209c714803710f9000e0038517000237ec003859f0bd2146c3c780010a2e06cc01784bb0006)) (q (ReplayFast.packedGroup 3 0xe017879b001a00142a3879d003e00ac2cc84f90bb6005c003802909c60f840e380310046009c76e8667194e1b5c5df801300062dc2003c01f09f2080c70b846d035206cc00a8013000e31ac6438b5d038d001600680090a9a153c00580e305563a9447e81bf048219ec327866503b235941308011049e0012004c5470a9a153c0048599037e0aac27c85db0f3a002c071801f104a138c1f081c7006221c4653844b0152092c35e824504c6030c25c87ac801300cc0df82ab001e098406b8587099a00d4125824f049a06fc155854d0a9e166400485030dbe1b7436b867d0d2e1c7c16882d31c46375424680eb01da) (ReplayFast.packedGroup 0 0x42000c00087a08007000c012802f0bc61c743688aff0f35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24090 : (runProg 6 (evenMask 217) (s24090,get4 s24090 0) p24090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4057 u14 14) u26 26) u78 78) u90 90)
  have u67 := (R (R (R (R Z4058 u14 14) u26 26) u78 78) u90 90)
  have u5 := (R (R (R (R Z4059 u14 14) u26 26) u78 78) u90 90)
  have u69 := (R (R (R (R Z4060 u14 14) u26 26) u78 78) u90 90)
  have u27 := (R (R (R (R (R Z4937 u14 14) u26 26) u78 78) u90 90) u91 91)
  have good : Claims4 f s24090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5040 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u69 69),Z6160,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2162,(R Z7096 u88 88),Z2162,Z2162⟩,Z3339⟩,⟨⟨(R u71 Z331 71),(R (R Z5352 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1474,(R Z6410 u28 28),Z1474,Z1474⟩,⟨(R u126 Z2380 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨Z578,Z5579,Z578,Z578⟩,⟨Z1712,Z6632,Z1712,Z1712⟩,(R Z2635 u52 52),Z3863⟩,⟨⟨Z811,Z5862,Z811,Z811⟩,⟨Z1905,(R Z6825 u108 108),Z1905,Z1905⟩,(R u121 Z2963 121),(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5198 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z6224,Z1129,Z1129⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7217 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3388⟩,⟨⟨Z387,(R (R Z5375 u26 26) u90 90),Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z6452 u88 88),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2433 107),(R (R Z7593 u28 28) u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3670⟩,⟨⟨Z637,Z5649,Z637,Z637⟩,⟨Z1755,Z6713,Z1755,Z1755⟩,Z2722,Z3885⟩,⟨⟨Z859,Z5972,Z859,Z859⟩,⟨(R u104 Z1961 104),(R (R Z6880 u108 108) u119 119),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z3046 121),(R (R (R (R Z4951 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1193 20),Z6296,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2266 u43 43),(R Z7379 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3447⟩,⟨⟨(R Z462 u14 14),(R (R Z5403 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1600 u91 91),(R Z6504 u88 88),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u104 Z2482 104),(R Z7656 u108 108),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),Z5700,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1802 107),Z6751,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u62 Z2789 62),Z4777⟩,⟨⟨Z956,Z6004,Z956,Z956⟩,⟨(R u71 Z2021 71),Z6905,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4991 u14 14) u78 78)⟩⟩,⟨⟨⟨Z285,Z5309,Z285,Z285⟩,⟨(R (R u27 Z1362 27) u28 28),Z6356,(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2334,(R Z7475 u108 108),Z2334,Z2334⟩,Z3572⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5517,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6560 u28 28),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3803⟩,⟨⟨(R Z779 u14 14),Z5772,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1854 116),(R Z6796 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2947 57),Z4857⟩,⟨⟨(R Z1044 u5 5),(R Z6060 u88 88),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u57 Z2093 57),(R Z7005 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3232 u64 64),(R (R Z5013 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5045 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z6178,Z1082,Z1082⟩,⟨(R Z2185 u108 108),(R Z7103 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R (R Z5358 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1481,Z6416,Z1481,Z1481⟩,⟨(R u126 Z2391 126),(R Z7548 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3641⟩,⟨⟨Z586,Z5588,Z586,Z586⟩,⟨Z1728,Z6644,Z1728,Z1728⟩,(R u116 Z2649 116),Z3873⟩,⟨⟨(R u1 Z828 1),Z5930,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u69 69),(R (R Z6835 u88 88) u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5204 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z6244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2241 107),(R (R Z7244 u88 88) u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3415⟩,⟨⟨(R u1 Z402 1),(R (R Z5380 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1557,Z6464,Z1557,Z1557⟩,⟨(R u107 Z2439 107),Z7605,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3713⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5661,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1760,(R Z6727 u108 108),Z1760,Z1760⟩,Z2732,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u20 Z877 20),Z5980,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4971 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5262,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1235,(R Z6310 u28 28),Z1235,Z1235⟩,⟨Z2304,(R Z7412 u88 88),Z2304,Z2304⟩,Z3472⟩,⟨⟨Z481,(R (R Z5410 u26 26) u90 90),Z481,Z481⟩,⟨(R Z1604 u91 91),(R (R Z6518 u88 88) u108 108),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7690 u28 28) u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3762⟩,⟨⟨(R u71 Z736 71),Z5710,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z6760 u108 108),Z1820,Z1820⟩,Z2838,(R (R Z4789 u26 26) u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z6016 u108 108),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u104 Z2067 104),(R Z6942 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u62 Z3181 62),(R (R Z4997 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5329 u26 26) u90 90),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z6364 u28 28),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2344,Z7495,Z2344,Z2344⟩,Z3579⟩,⟨⟨Z550,Z5525,Z550,Z550⟩,⟨(R u1 Z1666 1),Z6576,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),(R (R Z7755 u28 28) u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3823⟩,⟨⟨Z790,Z5784,Z790,Z790⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6800,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u121 Z2951 121),Z4881⟩,⟨⟨Z1051,Z6080,Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z7040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3258 u119 119) u128 128),(R (R Z5017 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5050 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R Z6192 u88 88),Z1107,Z1107⟩,⟨(R u107 Z2226 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨(R u7 Z340 7),(R (R Z5365 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,Z6426,Z1490,Z1490⟩,⟨Z2404,(R Z7568 u28 28),Z2404,Z2404⟩,Z3647⟩,⟨⟨(R Z596 u108 108),Z5607,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1736,Z6664,Z1736,Z1736⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R u65 Z843 65),Z5956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R (R Z6844 u28 28) u108 108),Z1931,Z1931⟩,Z3018,(R (R (R (R Z4941 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5227,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z7303 u108 108),Z2256,Z2256⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R (R Z5393 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1577,(R Z6480 u108 108),Z1577,Z1577⟩,⟨(R u107 Z2446 107),(R Z7619 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3733⟩,⟨⟨Z705,Z5671,Z705,Z705⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,Z2745,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5988 u88 88),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6891 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5287,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u121 Z1279 121),Z6324,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R Z7430 u108 108),Z2316,Z2316⟩,Z3512⟩,⟨⟨(R Z490 u90 90),(R (R Z5417 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6532 u88 88) u119 119),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z7719 u88 88) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R u71 Z745 71),Z5730,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6779,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R Z2848 u56 56),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),Z6030,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6961 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u126 Z3199 126),(R (R Z5002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5334 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6386 u108 108),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2348,(R Z7508 u108 108),Z2348,Z2348⟩,Z3610⟩,⟨⟨Z557,Z5544,Z557,Z557⟩,⟨(R u65 Z1694 65),Z6592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R Z7783 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3833⟩,⟨⟨Z803,Z5828,Z803,Z803⟩,⟨Z1885,Z6809,Z1885,Z1885⟩,(R u121 Z2955 121),(R (R (R (R Z4921 u14 14) u26 26) u78 78) u90 90)⟩,⟨⟨Z1058,Z6118,Z1058,Z1058⟩,⟨(R u121 Z2126 121),(R Z7049 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318,(R (R Z5030 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5194 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6208,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u107 Z2233 107),(R Z7198 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5369 u26 26) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1498,Z6440,Z1498,Z1498⟩,⟨(R Z2427 u43 43),(R Z7588 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3661⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5631,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨Z1746,(R Z6692 u108 108),Z1746,Z1746⟩,(R u120 (R u116 Z2704 116) 120),Z3881⟩,⟨⟨(R u65 Z851 65),Z5964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1952 104),(R Z6862 u119 119),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z3029 57),(R (R (R (R Z4946 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z6280 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,(R (R Z7349 u88 88) u108 108),Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R (R Z5398 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1588,(R (R Z6496 u28 28) u88 88),Z1588,Z1588⟩,⟨Z2461,(R (R Z7633 u28 28) u88 88),Z2461,Z2461⟩,Z3752⟩,⟨⟨(R u7 Z714 7),Z5687,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6744 u108 108),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R Z2771 u119 119),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5996,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6897 u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4985 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z5299,Z247,Z247⟩,⟨(R u27 Z1353 27),Z6340,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2323,(R (R Z7449 u28 28) u108 108),Z2323,Z2323⟩,Z3524⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5513,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1638,(R Z6544 u28 28),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R Z7735 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R u71 Z751 71),Z5739,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),(R Z6789 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2941 57),Z4839⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6046,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u104 Z2078 104),(R Z6978 u108 108),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z5007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5345 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1459,Z6404,Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R (R Z7518 u88 88) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3615⟩,⟨⟨Z573,Z5562,Z573,Z573⟩,⟨(R u65 Z1701 65),(R Z6614 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7816 u119 119),Z2613,Z2613⟩,Z3859⟩,⟨⟨(R Z807 u78 78),Z5841,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1895 u5 5),(R Z6817 u119 119),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u121 Z2959 121),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R Z1070 u69 69),(R Z6132 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2149,Z7082,Z2149,Z2149⟩,Z3322,(R (R Z5035 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5041 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z6168 u119 119),Z1076,Z1076⟩,⟨Z2171,(R Z7097 u28 28),Z2171,Z2171⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R (R Z5353 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1476,(R Z6411 u28 28),Z1476,Z1476⟩,⟨(R u126 Z2382 126),(R (R Z7530 u28 28) u119 119),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨Z580,Z5582,Z580,Z580⟩,⟨Z1723,(R Z6638 u108 108),Z1723,Z1723⟩,(R Z2637 u52 52),Z3864⟩,⟨⟨(R u1 Z817 1),Z5871,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R (R Z6829 u28 28) u88 88),Z1914,Z1914⟩,(R u121 Z2964 121),(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5201 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z6232 u119 119),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7223 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R (R Z5376 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6454 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2434 107),(R Z7594 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3677⟩,⟨⟨Z641,Z5652,Z641,Z641⟩,⟨Z1756,Z6717,Z1756,Z1756⟩,Z2723,Z3886⟩,⟨⟨Z864,Z5974,Z864,Z864⟩,⟨(R u104 Z1963 104),Z6884,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4966 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5256,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1194 20),Z6300,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2267 u43 43),Z7398,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3469⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R (R Z5404 u26 26) u90 90),(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨(R Z1601 u91 91),(R Z6508 u88 88),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2484,(R Z7674 u108 108),Z2484,Z2484⟩,Z3758⟩,⟨⟨(R u7 Z723 7),Z5701,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),(R Z6753 u88 88),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z2790 62),Z4782⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6006,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6906 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4992 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,Z5312,Z289,Z289⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z6358 u88 88),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2336,(R Z7491 u28 28),Z2336,Z2336⟩,Z3574⟩,⟨⟨Z546,Z5519,Z546,Z546⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z6566 u28 28) u119 119),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2551 121),(R (R Z7747 u28 28) u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3805⟩,⟨⟨(R Z780 u14 14),Z5773,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6797,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u57 Z2948 57),Z4861⟩,⟨⟨(R Z1046 u5 5),Z6068,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7031 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z3233 u64 64),(R (R Z5014 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5046 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6180,Z1088,Z1088⟩,⟨(R Z2186 u108 108),(R Z7107 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3355⟩,⟨⟨(R u7 Z336 7),(R (R Z5361 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,Z6418,Z1484,Z1484⟩,⟨(R Z2396 u78 78),(R Z7553 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3642⟩,⟨⟨Z589,Z5591,Z589,Z589⟩,⟨Z1729,(R Z6652 u119 119),Z1729,Z1729⟩,(R Z2665 u119 119),Z3874⟩,⟨⟨(R u1 Z830 1),Z5942,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1922 u69 69),(R Z6839 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z4938 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5206 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z6248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R (R Z7253 u28 28) u108 108),Z2253,Z2253⟩,Z3417⟩,⟨⟨(R u1 Z405 1),(R (R Z5381 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1560 27),Z6468,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u107 Z2440 107),(R Z7608 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3725⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z5665,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1761,Z6731,Z1761,Z1761⟩,Z2735,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u20 Z880 20),Z5982,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u7 Z1990 7),Z6888,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071,(R (R Z4972 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5264,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6312 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2308,(R Z7413 u28 28),Z2308,Z2308⟩,Z3477⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5411 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1605 u91 91),(R (R Z6520 u88 88) u108 108),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2507,(R (R (R Z7693 u28 28) u88 88) u108 108),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u71 Z739 71),Z5712,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z6764,Z1822,Z1822⟩,Z2839,(R (R Z4791 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6020,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6946,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u62 Z3191 62),(R (R Z4998 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5330 u26 26) u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1439,Z6368,Z1439,Z1439⟩,⟨Z2345,(R Z7497 u108 108),Z2345,Z2345⟩,Z3589⟩,⟨⟨Z551,Z5531,Z551,Z551⟩,⟨(R u1 Z1672 1),Z6580,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),(R (R Z7763 u28 28) u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3824⟩,⟨⟨Z791,Z5788,Z791,Z791⟩,⟨Z1871,(R Z6802 u108 108),Z1871,Z1871⟩,(R u121 Z2952 121),Z4887⟩,⟨⟨Z1053,Z6092,Z1053,Z1053⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7042 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3259 u119 119) u128 128),(R (R Z5019 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5052 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z6194 u28 28),Z1108,Z1108⟩,⟨(R u107 Z2228 107),(R Z7141 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R Z5366 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1495,Z6428,Z1495,Z1495⟩,⟨Z2409,(R (R Z7578 u28 28) u88 88),Z2409,Z2409⟩,Z3651⟩,⟨⟨(R Z597 u108 108),Z5610,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1737,(R Z6669 u119 119),Z1737,Z1737⟩,(R u120 (R u116 Z2698 116) 120),Z3878⟩,⟨⟨(R u65 Z845 65),Z5958,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,(R (R Z6847 u28 28) u119 119),Z1943,Z1943⟩,(R u57 Z3019 57),(R (R (R (R Z4942 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6268,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z7316 u108 108),Z2257,Z2257⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R (R Z5395 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1581,Z6484,Z1581,Z1581⟩,⟨Z2451,(R Z7627 u108 108),Z2451,Z2451⟩,Z3735⟩,⟨⟨(R u7 Z707 7),Z5683,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R Z6737 u88 88),Z1768,Z1768⟩,(R (R Z2766 u118 118) u119 119),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5990 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6892,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5288,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),Z6328,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,(R (R Z7440 u88 88) u108 108),Z2318,Z2318⟩,Z3517⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5509,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z7727 u88 88) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R u71 Z746 71),Z5732,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6780,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u57 Z2938 57),(R (R Z4797 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),Z6032,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6964,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 Z3205 126),(R (R Z5004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5335 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6392,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2351 62),(R (R Z7512 u28 28) u88 88),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3611⟩,⟨⟨Z559,Z5547,Z559,Z559⟩,⟨(R u65 Z1695 65),(R Z6600 u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z7791 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3835⟩,⟨⟨Z804,Z5831,Z804,Z804⟩,⟨Z1888,Z6810,Z1888,Z1888⟩,(R u121 Z2956 121),(R (R Z4923 u14 14) u78 78)⟩,⟨⟨Z1060,(R Z6126 u88 88),Z1060,Z1060⟩,⟨(R u121 Z2128 121),Z7069,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319,(R (R Z5031 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5195 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6212,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u107 Z2234 107),Z7203,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3384⟩,⟨⟨(R u71 Z365 71),(R (R Z5371 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1499,(R Z6446 u119 119),Z1499,Z1499⟩,⟨(R u107 Z2428 107),(R Z7589 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5636,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1749,(R (R Z6698 u108 108) u119 119),Z1749,Z1749⟩,(R u120 (R u116 Z2709 116) 120),Z3882⟩,⟨⟨(R u65 Z853 65),Z5966,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1954 104),(R Z6868 u119 119),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 (R u27 Z3031 27) 57),(R (R (R (R Z4947 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6284,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R (R Z7358 u28 28) u108 108),Z2261,Z2261⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R (R Z5399 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R Z6498 u88 88),Z1589,Z1589⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7639 u88 88) u108 108),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3753⟩,⟨⟨(R u7 Z716 7),Z5691,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6748,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u62 Z2777 62),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z5998,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6898,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5301,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R u27 Z1358 27),(R Z6348 u119 119),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2326,(R Z7457 u108 108),Z2326,Z2326⟩,Z3525⟩,⟨⟨(R u107 Z523 107),Z5514,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1644,(R Z6546 u28 28),Z1644,Z1644⟩,⟨(R u121 Z2544 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩,⟨⟨Z758,Z5741,Z758,Z758⟩,⟨Z1848,Z6793,Z1848,Z1848⟩,(R u57 Z2942 57),Z4842⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6048,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2083,(R (R Z6988 u88 88) u108 108),Z2083,Z2083⟩,Z3211,(R (R Z5008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5346 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R Z6406 u88 88),Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R Z7522 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨Z574,Z5565,Z574,Z574⟩,⟨(R u65 Z1703 65),Z6618,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R (R Z7829 u108 108) u119 119),Z2630,Z2630⟩,Z3860⟩,⟨⟨(R Z808 u78 78),Z5848,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1897 u5 5),(R Z6818 u88 88),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u121 Z2960 121),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R Z1072 u69 69),Z6138,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2151,Z7083,Z2151,Z2151⟩,Z3323,(R (R Z5036 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5042 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6172,Z1077,Z1077⟩,⟨Z2180,Z7099,Z2180,Z2180⟩,Z3351⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5355 u26 26) u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1478,(R Z6412 u28 28),Z1478,Z1478⟩,⟨(R u126 Z2386 126),Z7539,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3635⟩,⟨⟨Z583,Z5583,Z583,Z583⟩,⟨Z1724,(R Z6640 u108 108),Z1724,Z1724⟩,(R u116 Z2642 116),Z3866⟩,⟨⟨(R u1 Z819 1),Z5906,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1919 u69 69),(R Z6830 u88 88),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4933 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5202 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z6236,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7227 u88 88),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R (R Z5377 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z6456 u28 28),Z1553,Z1553⟩,⟨Z2437,(R (R Z7596 u28 28) u119 119),Z2437,Z2437⟩,Z3707⟩,⟨⟨Z644,Z5653,Z644,Z644⟩,⟨Z1758,Z6719,Z1758,Z1758⟩,Z2726,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u20 Z865 20),Z5976,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨(R u104 Z1965 104),Z6885,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z3055 121),(R (R Z4968 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5257,Z141,Z141⟩,⟨(R u20 Z1199 20),Z6304,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2295,(R Z7400 u88 88),Z2295,Z2295⟩,Z3470⟩,⟨⟨(R Z464 u26 26),(R (R Z5406 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1602 u91 91),(R Z6510 u88 88),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u104 Z2489 104),(R Z7682 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3759⟩,⟨⟨(R u7 Z725 7),Z5703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u67 67),(R Z6754 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2792 62),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6008,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6913 u108 108),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4994 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,(R (R Z5327 u26 26) u90 90),Z292,Z292⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z6360 u88 88),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2339,Z7493,Z2339,Z2339⟩,Z3575⟩,⟨⟨Z547,Z5520,Z547,Z547⟩,⟨Z1659,(R (R Z6568 u28 28) u119 119),Z1659,Z1659⟩,⟨Z2556,(R (R Z7750 u28 28) u108 108),Z2556,Z2556⟩,Z3806⟩,⟨⟨(R Z782 u14 14),Z5777,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u104 Z1857 104),Z6798,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2949 121),Z4866⟩,⟨⟨(R Z1047 u5 5),Z6072,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u121 Z2115 121),(R (R Z7033 u108 108) u119 119),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3234 u64 64),(R (R Z5015 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5047 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1092,Z6184,Z1092,Z1092⟩,⟨Z2187,(R Z7114 u108 108),Z2187,Z2187⟩,Z3359⟩,⟨⟨(R u7 Z337 7),(R (R Z5362 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,Z6420,Z1485,Z1485⟩,⟨Z2401,(R Z7561 u108 108),Z2401,Z2401⟩,Z3644⟩,⟨⟨(R Z594 u108 108),Z5596,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1734,(R Z6658 u108 108),Z1734,Z1734⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩,⟨⟨Z833,(R Z5950 u119 119),Z833,Z833⟩,⟨(R Z1923 u69 69),(R Z6840 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z4939 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5207 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z6252 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z7261 u108 108),Z2254,Z2254⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R (R Z5390 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1566 27),Z6472,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2441,(R Z7611 u119 119),Z2441,Z2441⟩,Z3729⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5666,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,Z2740,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z897,Z5984,Z897,Z897⟩,⟨(R u7 Z1992 7),Z6889,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5270,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6316,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2310,(R Z7419 u108 108),Z2310,Z2310⟩,Z3509⟩,⟨⟨(R Z488 u78 78),(R (R Z5413 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1606,(R Z6524 u88 88),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R u71 Z740 71),Z5715,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z6769 u28 28),Z1827,Z1827⟩,Z2842,(R (R Z4792 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R Z6026 u119 119),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2069 104),Z6951,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5000 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z5332 u26 26) u90 90),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6370,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2346,(R Z7502 u28 28),Z2346,Z2346⟩,Z3591⟩,⟨⟨Z553,Z5538,Z553,Z553⟩,⟨(R u65 Z1689 65),(R Z6586 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),(R Z7772 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3825⟩,⟨⟨Z794,Z5819,Z794,Z794⟩,⟨Z1873,(R Z6805 u119 119),Z1873,Z1873⟩,(R u121 Z2953 121),Z4899⟩,⟨⟨Z1054,(R Z6100 u119 119),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3260 u128 128),(R (R Z5020 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5053 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z6200,Z1110,Z1110⟩,⟨(R u107 Z2230 107),(R Z7184 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3376⟩,⟨⟨(R u71 Z361 71),(R (R Z5367 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1496,(R Z6434 u108 108),Z1496,Z1496⟩,⟨(R Z2423 u43 43),(R Z7581 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3656⟩,⟨⟨(R Z598 u108 108),Z5615,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1740,(R Z6672 u119 119),Z1740,Z1740⟩,(R u116 Z2700 116),Z3879⟩,⟨⟨(R u65 Z847 65),Z5960,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u40 40),(R Z6852 u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z3020 57),(R (R (R (R Z4944 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5234,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6272,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R Z7322 u28 28),Z2258,Z2258⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R (R Z5396 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1582,(R Z6492 u119 119),Z1582,Z1582⟩,⟨Z2454,(R (R Z7629 u108 108) u119 119),Z2454,Z2454⟩,Z3737⟩,⟨⟨(R u7 Z710 7),Z5685,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6738 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R (R Z2767 u118 118) u119 119),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5992 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6893,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4981 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5294,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6334 u108 108),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2321,(R Z7444 u28 28),Z2321,Z2321⟩,Z3519⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5510,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1633,(R Z6538 u28 28),Z1633,Z1633⟩,⟨(R u121 Z2538 121),(R (R (R Z7729 u88 88) u108 108) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨(R u71 Z748 71),Z5734,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6782 u88 88),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u57 Z2939 57),(R (R Z4798 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6036,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6967 u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 Z3206 126),(R (R Z5005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5336 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6400 u119 119),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z7514 u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3613⟩,⟨⟨Z561,Z5550,Z561,Z561⟩,⟨(R u65 Z1698 65),Z6602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),(R Z7802 u119 119),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3854⟩,⟨⟨(R Z805 u78 78),Z5833,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1893 u5 5),Z6811,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u121 Z2957 121),(R (R Z4924 u14 14) u78 78)⟩,⟨⟨Z1064,(R Z6128 u88 88),Z1064,Z1064⟩,⟨Z2136,(R Z7072 u28 28),Z2136,Z2136⟩,Z3320,(R (R Z5032 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5196 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6218 u108 108),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u107 Z2235 107),(R Z7204 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3385⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5372 u26 26) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 Z1530 126),(R Z6448 u119 119),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,(R Z7590 u28 28),Z2430,Z2430⟩,Z3665⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z5642,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1752,(R (R Z6700 u108 108) u119 119),Z1752,Z1752⟩,(R u116 (R Z2716 u84 84) 116),Z3883⟩,⟨⟨(R u65 Z854 65),Z5968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,(R Z6870 u108 108),Z1955,Z1955⟩,(R u57 (R u27 Z3033 27) 57),(R (R (R (R Z4948 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z6292 u119 119),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2262,(R Z7366 u108 108),Z2262,Z2262⟩,Z3445⟩,⟨⟨Z436,(R (R Z5401 u26 26) u90 90),Z436,Z436⟩,⟨Z1594,(R Z6500 u88 88),Z1594,Z1594⟩,⟨(R Z2477 u64 64),(R Z7646 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3754⟩,⟨⟨(R u7 Z719 7),Z5692,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6749,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u62 Z2780 62),Z4772⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z6000,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u71 Z2016 71),(R Z6900 u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4989 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5305,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u27 Z1359 27),Z6350,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2330,(R Z7464 u108 108),Z2330,Z2330⟩,Z3545⟩,⟨⟨(R u107 Z526 107),Z5515,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6548 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2547 121),(R Z7738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3791⟩,⟨⟨Z768,Z5766,Z768,Z768⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6794,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u57 Z2943 57),Z4847⟩,⟨⟨Z1023,Z6052,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3229,(R (R Z5010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5347 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u30 30),(R Z6408 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),(R Z7524 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3619⟩,⟨⟨Z575,Z5576,Z575,Z575⟩,⟨(R u65 Z1704 65),Z6620,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7837 u108 108),Z2632,Z2632⟩,Z3861⟩,⟨⟨Z809,Z5852,Z809,Z809⟩,⟨Z1899,(R Z6819 u28 28),Z1899,Z1899⟩,(R u121 Z2961 121),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R Z1073 u69 69),Z6142,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2157,(R Z7084 u88 88),Z2157,Z2157⟩,Z3326,(R (R Z5037 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5043 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6176,Z1079,Z1079⟩,⟨(R Z2183 u108 108),Z7100,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3352⟩,⟨⟨Z334,(R (R Z5356 u26 26) u90 90),Z334,Z334⟩,⟨Z1479,Z6414,Z1479,Z1479⟩,⟨(R u126 Z2388 126),(R Z7542 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3637⟩,⟨⟨Z584,Z5586,Z584,Z584⟩,⟨Z1726,Z6642,Z1726,Z1726⟩,(R u116 Z2647 116),Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5910 u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u69 69),(R Z6832 u88 88),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5203 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z6240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7234 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R (R Z5378 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1554 27),Z6460,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u107 Z2438 107),(R Z7601 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3708⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5659,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1759,(R Z6720 u88 88),Z1759,Z1759⟩,Z2731,(R (R (R (R Z4735 u14 14) u26 26) u78 78) u90 90)⟩,⟨⟨(R u20 Z868 20),Z5978,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1975 u118 118),Z6886,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4969 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5261,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1206 u56 56),(R Z6308 u88 88),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2299,(R Z7407 u108 108),Z2299,Z2299⟩,Z3471⟩,⟨⟨Z470,(R (R Z5407 u26 26) u90 90),Z470,Z470⟩,⟨Z1603,(R Z6512 u88 88),Z1603,Z1603⟩,⟨(R u104 Z2495 104),(R (R Z7688 u28 28) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3760⟩,⟨⟨(R u71 Z733 71),Z5707,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,Z6755,Z1818,Z1818⟩,Z2836,(R (R Z4787 u26 26) u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6014 u108 108),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6928 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z5328 u26 26) u90 90),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z6362 u28 28),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2342,Z7494,Z2342,Z2342⟩,Z3577⟩,⟨⟨Z548,Z5522,Z548,Z548⟩,⟨(R u1 Z1663 1),Z6572,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z7753 u28 28) u119 119),Z2560,Z2560⟩,Z3808⟩,⟨⟨Z783,Z5781,Z783,Z783⟩,⟨(R u116 Z1860 116),Z6799,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2950 121),Z4867⟩,⟨⟨(R Z1049 u5 5),Z6076,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u121 Z2117 121),Z7038,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3256,(R (R Z5016 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5049 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6188,Z1095,Z1095⟩,⟨(R Z2188 u108 108),(R (R Z7124 u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨(R u7 Z339 7),(R (R Z5363 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,Z6424,Z1487,Z1487⟩,⟨Z2403,(R (R Z7563 u108 108) u119 119),Z2403,Z2403⟩,Z3645⟩,⟨⟨(R Z595 u108 108),Z5597,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1735,(R Z6660 u108 108),Z1735,Z1735⟩,(R u116 Z2694 116),Z3876⟩,⟨⟨(R u65 Z840 65),Z5954,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6841 u28 28),Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z4940 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5222,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z7279 u108 108),Z2255,Z2255⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R (R Z5392 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,(R Z6478 u108 108),Z1568,Z1568⟩,⟨(R u107 Z2444 107),(R Z7614 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3732⟩,⟨⟨(R Z651 u69 69),Z5670,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1764,Z6734,Z1764,Z1764⟩,Z2744,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z909,(R Z5986 u88 88),Z909,Z909⟩,⟨(R u7 Z1993 7),(R Z6890 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5275,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6320,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2313,(R Z7422 u119 119),Z2313,Z2313⟩,Z3510⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5414 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1614,(R (R Z6530 u88 88) u119 119),Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R (R Z7701 u88 88) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R u71 Z742 71),Z5716,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R Z6775 u108 108),Z1833,Z1833⟩,Z2843,(R (R Z4793 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),(R Z6028 u119 119),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6955 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u126 Z3198 126),(R (R Z5001 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5333 u26 26) u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6380,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2347,Z7504,Z2347,Z2347⟩,Z3596⟩,⟨⟨Z555,Z5543,Z555,Z555⟩,⟨(R u65 Z1692 65),(R Z6588 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),(R Z7778 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3830⟩,⟨⟨Z801,Z5821,Z801,Z801⟩,⟨Z1879,(R Z6808 u28 28),Z1879,Z1879⟩,(R u121 Z2954 121),Z4903⟩,⟨⟨Z1056,Z6114,Z1056,Z1056⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7044,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3261 u119 119) u128 128),(R (R Z5029 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5056 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z6204,Z1119,Z1119⟩,⟨(R u107 Z2232 107),(R Z7192 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3378⟩,⟨⟨(R u71 Z362 71),(R (R Z5368 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1497,(R Z6436 u108 108),Z1497,Z1497⟩,⟨(R Z2426 u43 43),(R (R Z7584 u88 88) u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3658⟩,⟨⟨Z599,Z5616,Z599,Z599⟩,⟨Z1743,(R Z6690 u108 108),Z1743,Z1743⟩,(R u120 (R u116 Z2703 116) 120),Z3880⟩,⟨⟨(R u65 Z849 65),Z5962,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1951 104),(R Z6859 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 (R u27 Z3022 27) 57),(R (R (R (R Z4945 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5243,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z6278 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z7328 u108 108),Z2259,Z2259⟩,Z3430⟩,⟨⟨(R u65 Z427 65),(R (R Z5397 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R (R Z6494 u28 28) u88 88),Z1583,Z1583⟩,⟨Z2458,(R Z7631 u119 119),Z2458,Z2458⟩,Z3738⟩,⟨⟨(R u7 Z713 7),Z5686,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u3 3),Z6739,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2769 u118 118) u119 119),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R Z915 u90 90),Z5994,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6894,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3124,(R (R Z4983 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z5296,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u27 Z1352 27),(R Z6336 u108 108),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2322,(R Z7447 u28 28),Z2322,Z2322⟩,Z3521⟩,⟨⟨Z493,Z5511,Z493,Z493⟩,⟨Z1635,(R Z6542 u28 28),Z1635,Z1635⟩,⟨(R u121 Z2541 121),(R Z7733 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),Z5736,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1845 104),(R Z6783 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2940 57),Z4836⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z6044,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6972 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 Z3209 126),(R (R Z5006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5338 u26 26) u90 90),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,⟨(R u62 Z2356 62),(R Z7515 u88 88),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3614⟩,⟨⟨Z564,Z5561,Z564,Z564⟩,⟨(R u65 Z1700 65),Z6604,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),(R (R Z7814 u108 108) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3858⟩,⟨⟨(R Z806 u78 78),Z5834,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1894 u5 5),(R Z6814 u108 108),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u121 Z2958 121),(R (R Z4925 u14 14) u78 78)⟩,⟨⟨Z1067,(R Z6130 u28 28),Z1067,Z1067⟩,⟨Z2140,(R Z7078 u108 108),Z2140,Z2140⟩,Z3321,(R (R Z5034 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5197 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6220 u108 108),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7211 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3386⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5374 u26 26) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 Z1535 126),(R Z6450 u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2432 107),(R Z7591 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3668⟩,⟨⟨(R Z625 u5 5),Z5648,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1753,(R Z6708 u119 119),Z1753,Z1753⟩,Z2719,Z3884⟩,⟨⟨(R u65 Z856 65),Z5970,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6878 u108 108),Z1957,Z1957⟩,(R u121 Z3045 121),(R (R (R (R Z4950 u14 14) u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5251,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1187 20),Z6294,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2264 u43 43),(R Z7373 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3446⟩,⟨⟨Z440,(R (R Z5402 u26 26) u90 90),Z440,Z440⟩,⟨Z1595,(R Z6502 u88 88),Z1595,Z1595⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z7648 u28 28) u108 108),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z720 7),Z5696,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1799 107),Z6750,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 Z2781 62),Z4774⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6002,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z2018 71),Z6903,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4990 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5308,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u27 Z1360 27),Z6352,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2332,(R Z7470 u108 108),Z2332,Z2332⟩,Z3550⟩,⟨⟨(R u107 Z532 107),Z5516,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z6554 u28 28) u108 108),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3792⟩,⟨⟨Z777,Z5768,Z777,Z777⟩,⟨(R u104 Z1851 104),(R Z6795 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2945 57),Z4848⟩,⟨⟨Z1032,Z6056,Z1032,Z1032⟩,⟨(R u57 Z2091 57),(R (R Z7000 u28 28) u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3231,(R (R Z5011 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5350 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R Z6409 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R Z7525 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3620⟩,⟨⟨Z577,Z5577,Z577,Z577⟩,⟨Z1706,(R Z6628 u119 119),Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R (R Z7839 u108 108) u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩,⟨⟨(R Z810 u78 78),Z5858,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1902,Z6821,Z1902,Z1902⟩,(R u121 Z2962 121),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R Z1074 u69 69),Z6148,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2159,(R Z7091 u108 108),Z2159,Z2159⟩,Z3333,(R (R Z5038 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24090 ok24090)
