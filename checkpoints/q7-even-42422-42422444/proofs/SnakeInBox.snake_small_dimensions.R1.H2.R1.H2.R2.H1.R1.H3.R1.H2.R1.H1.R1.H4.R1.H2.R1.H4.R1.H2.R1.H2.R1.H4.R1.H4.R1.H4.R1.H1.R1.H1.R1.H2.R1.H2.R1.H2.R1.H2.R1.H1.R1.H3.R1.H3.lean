import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105558753935388) (lf 90117) (lf 90117)) (node (lf 11437512784544503480342) (lf 8855355995265201438784) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321435) (lf 1044931881579446308) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 1433735) (lf 1035922479140667432) (lf 1433735) (lf 1433735)) (node (lf 15235375299) (lf 9150548943038434689100) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 15973810286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)) (node (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 84664543035400) (lf 121510062301387) (lf 121510062301387)) (lf 202317723467824) (lf 963872584167505978)) (node (node (lf 1062946280693907596) (lf 8855473083357955145782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360118928) (lf 7453376395475658784780) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3318163) (lf 1053967666459263076))) (node (node (node (lf 872488965) (lf 131948912115740) (lf 872488965) (lf 872488965)) (node (lf 102816351084699) (lf 8855446067257749012544) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212113) (lf 7453277330577507614758) (lf 123710025212113) (lf 123710025212113)) (lf 3424597)) (node (node (lf 5436219409) (lf 1035933474257109032) (lf 5436219409) (lf 5436219409)) (node (lf 15302435010) (lf 1026943867054456916) (lf 15302435010) (lf 15302435010)) (lf 1925227) (lf 136348502523915)) (node (node (lf 15369281699) (lf 1116987273641525292) (lf 15369281699) (lf 15369281699)) (node (lf 8707854107422429315212) (lf 936839987327189000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899) (lf 1053947875249963072)) (node (node (lf 16040468655) (lf 981886979388538938) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 909818389160312854) (lf 186922681647172) (lf 186922681647172)) (lf 3326221) (lf 112155286634524))) (node (node (node (lf 1138699) (lf 136347495596060) (lf 1138699) (lf 1138699)) (node (lf 106115691372703) (lf 123151745450056) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 114360618450986) (lf 15772442787) (lf 15772442787)) (lf 3408225)) (node (node (lf 85232590957989897477251082) (lf 1117004865827602472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1035945575865442438) (lf 9150621006130030886998) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15906726093) (lf 117656804573224)) (node (node (lf 26940786663433) (lf 8412553067204515938358) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 1900552) (lf 16040730831) (lf 16040730831)) (lf 7986798647) (lf 136348502523976)) (node (node (lf 91882494582086001678942224) (lf 1026922976333430842) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568553951430) (lf 7453277323980437848090) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211553) (lf 981879282806915100))) (node (node (node (lf 94567664820362) (lf 1053967664244621340) (lf 94567664820362) (lf 94567664820362)) (node (lf 12953567408) (lf 1080987063388209224) (lf 12953567408) (lf 12953567408)) (node (lf 1062977070777794724) (lf 114362363281476) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391851)) (node (node (lf 4228112407) (lf 1117021358502264872) (lf 4228112407) (lf 4228112407)) (node (lf 129206509461699) (lf 9150639029324633423974) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090831) (lf 1080958477629521964)) (node (node (lf 8633859947400709554314) (lf 1116992771199664182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 90169349013516) (lf 62128917192777) (lf 62128917192777)) (lf 3080313) (lf 1026938371845161046)) (node (node (lf 3959873587) (lf 8855491099955487916090) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 999890383049900064) (lf 122610245001371) (lf 122610245001371)) (lf 3211569) (lf 1080963973643681820)))) (node (node (node (node (lf 155659) (lf 1035933474257109020) (lf 155659) (lf 155659)) (node (lf 1107989974220161190) (lf 1026926274868314176) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070935) (lf 111061680865316) (lf 14967070935) (lf 14967070935)) (lf 3244363)) (node (node (lf 1695919) (lf 1008906378532012072) (lf 1695919) (lf 1695919)) (node (lf 55531042021443) (lf 9150593979034708475980) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266164902) (lf 8191246189211708604484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785)) (node (node (lf 11476983971) (lf 8633941012189639344172) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 909811792090447880) (lf 112713566560397) (lf 112713566560397)) (lf 132507192074417) (lf 1035930178205564986)) (node (node (lf 3288719403) (lf 7527136375461634375738) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8781587004781436207116) (lf 5839167571) (lf 5839167571)) (lf 3514795) (lf 1053968765970890854))) (node (node (node (lf 4630618117) (lf 1008918473160097820) (lf 4630618117) (lf 4630618117)) (node (lf 532539) (lf 8634112159970596012096) (lf 532539) (lf 532539)) (node (lf 1859683) (lf 108862791794726) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 1812127763) (lf 112155286896680) (lf 1812127763) (lf 1812127763)) (node (lf 56630151028807) (lf 1117018059967332436) (lf 56630151028807) (lf 56630151028807)) (lf 1630361895557480490) (lf 4832067595)) (node (node (lf 56628540153895) (lf 8855446056262632734764) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 11408850952) (lf 5436465223) (lf 5436465223)) (lf 2023651) (lf 9060384840)) (node (node (lf 12819226791) (lf 1053944574500208698) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 13288128534) (lf 47834326425623) (lf 47834326425623)) (lf 3260687) (lf 125351036780572))) (node (node (node (lf 614411) (lf 1035945568885194780) (lf 614411) (lf 614411)) (node (lf 12819325111) (lf 131948912214088) (lf 12819325111) (lf 12819325111)) (node (lf 195719848542244) (lf 8781541985277836836906) (lf 195719848542244) (lf 195719848542244)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 1053959967663112232) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 44535120453641) (lf 8855491117547673960538) (lf 44535120453641) (lf 44535120453641)) (lf 16175177901) (lf 126452897726504)) (node (node (lf 58827831877675) (lf 8412580088802280210486) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 999906875724562440) (lf 14966972615) (lf 14966972615)) (lf 16712130775) (lf 1035940073541779532)) (node (node (lf 132504104607919) (lf 1116994970223018042) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040033) (lf 114359544709146) (lf 2040033) (lf 2040033)) (lf 3195173) (lf 1053936877918584860))) (node (node (node (lf 385055) (lf 1080990361923141660) (lf 385055) (lf 385055)) (node (lf 5033730115) (lf 1080989262411497544) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 111063962566726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 14966841503) (lf 8855256905078282829868) (lf 14966841503) (lf 14966841503)) (node (lf 8634004080183119200394) (lf 76967961526280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943847) (lf 963870384875814966)) (node (node (lf 26941055131685) (lf 1026920777310175286) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 93467883945996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1933532) (lf 1117010364392734806)) (node (node (lf 1466531) (lf 105558754000960) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 13288128544) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408183) (lf 918836583665713180)))) (node (node (node (node (lf 548883) (lf 112155286896668) (lf 548883) (lf 548883)) (node (lf 1531963) (lf 8043744292016778559552) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 7305793448880598712356) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 2214731789) (lf 102260219002920) (lf 2214731789) (lf 2214731789)) (node (lf 55531042086981) (lf 9150621000632472748108) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 1044957172494745668) (lf 136905372803303) (lf 136905372803303)) (lf 3219847)) (node (node (lf 15235113123) (lf 94563637723180) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301325) (lf 130849265942536) (lf 121510062301325) (lf 121510062301325)) (lf 132507057660081) (lf 105562176553024)) (node (node (lf 3154468903) (lf 8265006138411358617658) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 91262015504406) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 1080992562758418538))) (node (node (node (lf 319495) (lf 1117004865827602460) (lf 319495) (lf 319495)) (node (lf 532509) (lf 112155823800392) (lf 532509) (lf 532509)) (node (lf 15504023779) (lf 15570616358) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 47832447049751) (lf 125351037042728) (lf 47832447049751) (lf 47832447049751)) (node (lf 98530627489893313900199942) (lf 1117021358502264916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411765419) (lf 125351036682247)) (node (node (lf 127005875298467) (lf 9150638997438796218412) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 11811553288) (lf 6375989323) (lf 6375989323)) (lf 1859763) (lf 119855827861576)) (node (node (lf 26941189365801) (lf 7896125300132025040954) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672326) (lf 909831583300042774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227927) (lf 136347495235612))) (node (node (node (lf 1663115) (lf 1053962166686400540) (lf 1663115) (lf 1663115)) (node (lf 12819292319) (lf 1053959967663112264) (lf 12819292319) (lf 12819292319)) (node (lf 128108474425541) (lf 111062486171696) (lf 128108474425541) (lf 128108474425541)) (lf 3457381)) (node (node (lf 1302559) (lf 1026943867054456872) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 8855473106447699329120) (lf 50033081294923) (lf 50033081294923)) (lf 1957999) (lf 131950455947304)) (node (node (lf 90068884532267569981440010) (lf 100061195862070) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 127556905418760) (lf 1712209) (lf 1712209)) (lf 2023607) (lf 125353386082388)) (node (node (lf 132504104607889) (lf 9150566947541339553850) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 7674737332057157451802) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863) (lf 864791188308672540))) (node (node (node (lf 1187975) (lf 1117024657037197340) (lf 1187975) (lf 1187975)) (node (lf 13356277955) (lf 1117019159478976584) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 130855172161606) (lf 128108608643239) (lf 128108608643239)) (lf 3482023)) (node (node (lf 53330676293649) (lf 8486340038001930223660) (lf 53330676293649) (lf 53330676293649)) (node (lf 1679437) (lf 909804095508938760) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 1053942377691824182)) (node (node (lf 26941055082509) (lf 8486466144289054965814) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 108861046964236) (lf 132505178595533) (lf 132505178595533)) (lf 16510730462) (lf 1026943869403299936)) (node (node (lf 1458340) (lf 1026926274868215872) (lf 1458340) (lf 1458340)) (node (lf 14832853197) (lf 1900576) (lf 14832853197) (lf 14832853197)) (lf 3350935) (lf 1008908577555300380)))) (node (node (node (node (lf 1335435) (lf 123151745351708) (lf 1335435) (lf 1335435)) (node (lf 34638576050203) (lf 8855401031261475225664) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 93469628776486) (lf 193520556818512) (lf 193520556818512)) (lf 3260753)) (node (node (lf 3288473609) (lf 963875879145439272) (lf 3288473609) (lf 3288473609)) (node (lf 97926681115941660810297348) (lf 1053959967663112276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 1044949476047454278) (lf 131957033582820) (lf 131957033582820)) (lf 9060286475)) (node (node (lf 10773096719422698307588) (lf 1026915279751938092) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854109071898132676) (lf 765703198936973320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085498367919390896) (lf 981890281211904064)) (node (node (lf 7449468967) (lf 9150449853951027707962) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 122052099178518) (lf 14698569923) (lf 14698569923)) (lf 3178765) (lf 100059182333980))) (node (node (node (lf 9740061023700435124228) (lf 125351037141020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96111964126363120197550110) (lf 1053954470104891464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 96768432144426) (lf 15772475619) (lf 15772475619)) (lf 3244383)) (node (node (lf 84023517546408279781031942) (lf 112155823800360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (lf 1062978719843958954) (lf 102263909990440)) (node (node (lf 1035927981061849222) (lf 837769591886659638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 13288128520) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 126452897726536)) (node (node (lf 62125695672361) (lf 9150503897146556252218) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038151) (lf 10335027226) (lf 14967038151) (lf 14967038151)) (lf 3162395) (lf 94562832187420))) (node (node (node (lf 81000833945388945089052676) (lf 1053965465221333020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477601) (lf 1053962166686400584) (lf 4362477601) (lf 4362477601)) (node (lf 128108474179749) (lf 111063425695806) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 6375612447) (lf 1117018059967332392) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143398363182) (lf 837764098019508268)) (node (node (lf 129204227498147) (lf 1026920777310076982) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 909804095509020684) (lf 62128917192783) (lf 62128917192783)) (lf 2039929) (lf 131950455947348)) (node (node (lf 8855301943827497320592) (lf 8855464078357723643962) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610379350171) (lf 882796790993436704) (lf 122610379350171) (lf 122610379350171)) (lf 3195179) (lf 963870381587218460))) (node (node (node (lf 1302667) (lf 94563637493800) (lf 1302667) (lf 1302667)) (node (lf 13624729795) (lf 1008918473160163404) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 122059750096976) (lf 135805324288199) (lf 135805324288199)) (lf 3424627)) (node (node (lf 2617548835) (lf 864785691287486508) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 91262015422472) (lf 44535388872717) (lf 44535388872717)) (lf 202317723713616) (lf 102263641669690)) (node (node (lf 97318390243469) (lf 8412697182392592056374) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 15570403340) (lf 132505178579089) (lf 132505178579089)) (lf 135255903944894) (lf 1080987064931844192)) (node (node (lf 65424633159703) (lf 1116998268757803072) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 91270471270436) (lf 53332690034775) (lf 53332690034775)) (lf 3211591) (lf 1080966172666970140))))) (node (node (node (node (node (lf 155653) (lf 963875879145439260) (lf 155653) (lf 155653)) (node (lf 105015642841255) (lf 963875879145603136) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321431) (lf 104464611000356) (lf 15101321431) (lf 15101321431)) (lf 3408201)) (node (node (lf 1695879) (lf 864791188308672552) (lf 1695879) (lf 1695879)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1044942878440718398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)) (node (node (lf 11476967587) (lf 8265006130714777223212) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323595) (lf 747682203089190920) (lf 130306155323595) (lf 130306155323595)) (lf 132507192107241) (lf 981886982677020730)) (node (node (lf 1062944631225090188) (lf 9150620988537844842550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670224) (lf 7674737324360576057356) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326211) (lf 1080989263955099748))) (node (node (node (lf 2483101701) (lf 136347495497756) (lf 2483101701) (lf 2483101701)) (node (lf 104466155454634) (lf 8486529200181396406336) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321425) (lf 1044931881713664038) (lf 15101321425) (lf 15101321425)) (lf 3473749)) (node (node (lf 11879456909) (lf 1053947873035026472) (lf 11879456909) (lf 11879456909)) (node (lf 125358017388738) (lf 1053965465221333076) (lf 125358017388738) (lf 125358017388738)) (lf 61030076604459) (lf 94567328481308)) (node (node (lf 15369347237) (lf 1080958476085788716) (lf 15369347237) (lf 15369347237)) (node (lf 8707854109071898083468) (lf 999890383049900040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 811091) (lf 112159246352456)) (node (node (lf 11745452199) (lf 1008908577555415098) (lf 11745452199) (lf 11745452199)) (node (lf 22817710148) (lf 909820588183601174) (lf 22817710148) (lf 22817710148)) (lf 3162383) (lf 5637472284))) (node (node (node (lf 106507) (lf 981902372551442460) (lf 106507) (lf 106507)) (node (lf 12953575607) (lf 125351037141064) (lf 12953575607) (lf 12953575607)) (node (lf 8634112179769926238370) (lf 15570649130) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993)) (node (node (lf 102265185853578) (lf 125351037141032) (lf 102265185853578) (lf 102265185853578)) (node (lf 8486466157489704943750) (lf 8855491115348650704982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726061) (lf 123154362794024)) (node (node (lf 26940786647049) (lf 864791188845625398) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 15972810760) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 112159246417996)) (node (node (lf 91882494649641645491159056) (lf 1035930175722389562) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711950551) (lf 107762474844186) (lf 16711950551) (lf 16711950551)) (lf 3244321) (lf 1008900880973791260))) (node (node (node (lf 112159850864778) (lf 1080989262411497500) (lf 112159850864778) (lf 112159850864778)) (node (lf 1581232) (lf 1117015860944044104) (lf 1581232) (lf 1581232)) (node (lf 1892455) (lf 122058944790596) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 6375596055) (lf 1117024657037197352) (lf 6375596055) (lf 6375596055)) (node (lf 129207314800843) (lf 9150666053121420951658) (lf 129207314800843) (lf 129207314800843)) (lf 16175194343) (lf 1116987274916986924)) (node (node (lf 8633913991695816810634) (lf 918834385179476022) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750363153) (lf 91268860657676) (lf 53331750363153) (lf 53331750363153)) (lf 16712130793) (lf 1035945571099918422)) (node (node (lf 3691405347) (lf 9150639005135377612858) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 1071947978161569824) (lf 120410684874907) (lf 120410684874907)) (lf 3260721) (lf 1116992771199516700)))) (node (node (node (node (lf 286731) (lf 1053947873035026460) (lf 286731) (lf 286731)) (node (lf 135252682399922) (lf 1035933474257272896) (lf 135252682399922) (lf 135252682399922)) (node (lf 14967070927) (lf 114360215797796) (lf 14967070927) (lf 14967070927)) (lf 3293515)) (node (node (lf 7600842271574581133446) (lf 1035927976698888232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 46734412161093) (lf 8486529206778466173004) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 1044943978355015748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 12013854883) (lf 8855301941074556616748) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 91262015504392) (lf 121510062301381) (lf 121510062301381)) (lf 132507191877809) (lf 1053944576715079738)) (node (node (lf 3288719399) (lf 864793388674187322) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 747682203089190934) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 1080990363466727526))) (node (node (node (lf 1105927) (lf 1026932871938015260) (lf 1105927) (lf 1105927)) (node (lf 483373) (lf 8855473088855513284672) (lf 483373) (lf 483373)) (node (lf 6913040483) (lf 111061815083046) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 3422740499) (lf 5637734440) (lf 3422740499) (lf 3422740499)) (node (lf 56630687899719) (lf 1053968763756265556) (lf 56630687899719) (lf 56630687899719)) (lf 131407546245291) (lf 9328721948)) (node (node (lf 56628540203047) (lf 8855464070661142249516) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 909820588183601160) (lf 6376005711) (lf 6376005711)) (lf 2023635) (lf 5637734411)) (node (node (lf 16040452263) (lf 1080966172667084858) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 13556596758) (lf 52232641372183) (lf 52232641372183)) (lf 3293455) (lf 126450682626076))) (node (node (node (lf 1155211) (lf 1053959967663112220) (lf 1155211) (lf 1155211)) (node (lf 12819325103) (lf 136347495596104) (lf 12819325103) (lf 12819325103)) (node (lf 1603336999258325028) (lf 104465416306736) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461)) (node (node (lf 18143888236557) (lf 1117010363385823272) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 8634103170363527299168) (lf 44535120437257) (lf 44535120437257)) (lf 15906676941) (lf 126453166161960)) (node (node (lf 90067113590792198824411146) (lf 8633941017687197483062) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 127556502716424) (lf 16040714439) (lf 16040714439)) (lf 16712130743) (lf 1080976069815566412)) (node (node (lf 106114751766673) (lf 8043744288718243676218) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833494) (lf 122056126218266) (lf 16644833494) (lf 16644833494)) (lf 3162407) (lf 1080958476085461020))) (node (node (node (lf 647199) (lf 1117019159478976540) (lf 647199) (lf 647199)) (node (lf 5033746499) (lf 1117018059967332424) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 114362497499206) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408241)) (node (node (lf 35736342749213) (lf 7084387488397454164012) (lf 35736342749213) (lf 35736342749213)) (node (lf 8634058124478226456714) (lf 747674506507681800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040943823) (lf 1008906381149601846)) (node (node (lf 26941055131661) (lf 1035927976699134006) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 7453250294686092181516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577847487) (lf 1117010364661170262)) (node (node (lf 12550856883) (lf 963875879145504832) (lf 12550856883) (lf 12550856883)) (node (lf 990912328639266970) (lf 13556596768) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522871) (lf 102260219002908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637734428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228341787) (lf 8412679173491640680512) (lf 4228341787) (lf 4228341787)) (node (lf 8265145767599913156766) (lf 7674737337554715590692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178833)) (node (node (lf 3288473613) (lf 1053944574500093992) (lf 3288473613) (lf 3288473613)) (node (lf 55530505150469) (lf 9150639015030982262860) (lf 55530505150469) (lf 55530505150469)) (node (lf 136905372803301) (lf 1071984267817238596) (lf 136905372803301) (lf 136905372803301)) (lf 3416479)) (node (node (lf 1351717) (lf 963864884029227052) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 11006148616) (lf 130306155323533) (lf 130306155323533)) (lf 132506789224625) (lf 105557948629003)) (node (node (lf 4228243499) (lf 8412580091001303466042) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 262166) (lf 6107586579) (lf 6107586579)) (lf 3260681) (lf 1117021359777448042))) (node (node (node (lf 581639) (lf 117653516222492) (lf 581639) (lf 581639)) (node (lf 368669) (lf 981896874993221704) (lf 368669) (lf 368669)) (node (lf 15772459235) (lf 130853024677926) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 10256632915856606773254) (lf 128649974579240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 98531217785703672605851654) (lf 9150566962934502342742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071986469458690250) (lf 125351036682251)) (node (node (lf 127005875364007) (lf 7084387493895012302902) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 127555160375304) (lf 7449731147) (lf 7449731147)) (lf 1728691) (lf 119856096297032)) (node (node (lf 62125695688745) (lf 8265060181606887161914) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419007622332438) (lf 909834881834975254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277079) (lf 819749693805658140))) (node (node (node (lf 1155085) (lf 1117012562409111580) (lf 1155085) (lf 1155085)) (node (lf 7084410014100092207262) (lf 1080981565829988424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474425509) (lf 114361021104176) (lf 128108474425509) (lf 128108474425509)) (lf 3506533)) (node (node (lf 2214846491) (lf 1053965465221333032) (lf 2214846491) (lf 2214846491)) (node (lf 50032947060803) (lf 8855491120846208843872) (lf 50032947060803) (lf 50032947060803)) (lf 62129856929895) (lf 131950724382760)) (node (node (lf 102816082665643) (lf 963870381587365942) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523156041) (lf 127557308121096) (lf 44535523156041) (lf 44535523156041)) (lf 16577781975) (lf 125353654517844)) (node (node (lf 864788446912544912) (lf 8634085135074296856634) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275482) (lf 11006148640) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408169) (lf 100060390408220))) (node (node (node (lf 1302673) (lf 837764092583575592) (lf 1302673) (lf 1302673)) (node (lf 13624713411) (lf 1080992560946430024) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 114362765934666) (lf 135805726957799) (lf 135805726957799)) (lf 3506545)) (node (node (lf 10625612834976808796176) (lf 8633913990591875072044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921925) (lf 936825693675814920) (lf 44535388921925) (lf 44535388921925)) (lf 8855513644349823500462) (lf 1080963975187660854)) (node (node (lf 97318390292645) (lf 8634040096878999814198) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 111060070252556) (lf 132506252353743) (lf 132506252353743)) (lf 16510730430) (lf 1026943869671735392)) (node (node (lf 1499191) (lf 1035933474257174592) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 15972810784) (lf 15101305037) (lf 15101305037)) (lf 3195205) (lf 1026922976333217820)))) (node (node (node (node (lf 1597579) (lf 125351037042716) (lf 1597579) (lf 1597579)) (node (lf 105015911276715) (lf 8412697187890150195264) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818464) (lf 7231889380094826070054) (lf 193520556818464) (lf 193520556818464)) (lf 3342673)) (node (node (lf 5435957257) (lf 981890277923356712) (lf 5435957257) (lf 5435957257)) (node (lf 125907840311491) (lf 1117010363385823316) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 1071984267951456326) (lf 136355080093924) (lf 136355080093924)) (lf 112159246352395)) (node (node (lf 10773348921001831055364) (lf 1035922479140896812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8117504253868195217548) (lf 11140382728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1085497268139327664) (lf 1008911878707740736)) (node (node (lf 11879702699) (lf 918836583665827898) (lf 11879702699) (lf 11879702699)) (node (lf 119861130453186) (lf 11006148630) (lf 119861130453186) (lf 119861130453186)) (lf 3195149) (lf 102258474024988))) (node (node (node (lf 9740205138888510980100) (lf 126450682986524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11732412989545260630046) (lf 1117004865827602504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 7453277332776530870314) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 50031738724379) (lf 1008918473160097832) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 8634103164865969160278) (lf 963883583311200390) (lf 963883583311200390)) (lf 1071985919098699946) (lf 9060286504)) (node (node (lf 1035927981531652230) (lf 7896044233139708969014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 13556596744) (lf 14027448523) (lf 14027448523)) (lf 8121147479) (lf 128651921014856)) (node (node (lf 62126769446957) (lf 963872580610719802) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650887) (lf 90170288537626) (lf 16577650887) (lf 16577650887)) (lf 3244315) (lf 918828887084204060))) (node (node (node (lf 81000834017446539126980612) (lf 1080987063388209180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953567408) (lf 1117012562409111624) (lf 12953567408) (lf 12953567408)) (node (lf 1062977070778040516) (lf 114361960628286) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 2080595991) (lf 1053968763756265512) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 8855491123045232099428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246) (lf 94567060275244)) (node (node (lf 129205167038635) (lf 1035927976699035702) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 6272586616372495335436) (lf 53331750395977) (lf 53331750395977)) (lf 25233924214) (lf 136348770959444)) (node (node (lf 1080969475564880016) (lf 9150611983537613340730) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510733439179) (lf 891803990382395424) (lf 121510733439179) (lf 121510733439179)) (lf 3244331) (lf 1008906378532012060))) (node (node (node (lf 1433739) (lf 963864884028997672) (lf 1433739) (lf 1433739)) (node (lf 14161600707) (lf 1035940071327039564) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 15570960464) (lf 128108608413863) (lf 128108608413863)) (lf 3473779)) (node (node (lf 2885984291) (lf 7527136367765052981292) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 180232) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 202317723713584) (lf 102263910105146)) (node (node (lf 130304007577765) (lf 8412724203990356328502) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 7453340366678639755276) (lf 132506252353681) (lf 132506252353681)) (lf 3195139) (lf 1117015861950873696)) (node (node (lf 11437260579116744491030) (lf 918839882737614912) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105784551419033653416149022) (lf 1044926384021225508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975) (lf 1116994970222805020))))) (node (node (node (node (node (lf 286725) (lf 981890277923356700) (lf 286725) (lf 286725)) (node (lf 135802505322663) (lf 981890277923520576) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321423) (lf 107763145932836) (lf 15101321423) (lf 15101321423)) (lf 3162443)) (node (node (lf 1433759) (lf 100061195714600) (lf 1433759) (lf 1433759)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7453376426261984362564) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633)) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 765696601867108360) (lf 114912724082829) (lf 114912724082829)) (lf 132507192107185) (lf 1008908580441292858)) (node (node (lf 1062946280693858444) (lf 8855491097756464660534) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898653840) (lf 7674755338759085572108) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3350935) (lf 1080989264223535204))) (node (node (node (lf 4630585349) (lf 112155823800348) (lf 4630585349) (lf 4630585349)) (node (lf 104466155454618) (lf 8634103152771341254720) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305041) (lf 104464745218086) (lf 15101305041) (lf 15101305041)) (lf 3490133)) (node (node (lf 14026940557) (lf 1080969471201902632) (lf 14026940557) (lf 14026940557)) (node (lf 15302492357) (lf 1080987063388209236) (lf 15302492357) (lf 15302492357)) (lf 1630363545429098570) (lf 4832067591)) (node (node (lf 125355869642914) (lf 8855401020266358947884) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 127554489204744) (lf 1695823) (lf 1695823)) (lf 679987) (lf 112159514787912)) (node (node (lf 12819226795) (lf 1026922976333332538) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 11811553302) (lf 1761367) (lf 1761367)) (lf 3211535) (lf 117653515862044))) (node (node (node (lf 221195) (lf 1008923970718318620) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 126450682986568) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1044942877098541098) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 119857371897994) (lf 128649974677544) (lf 119857371897994) (lf 119857371897994)) (node (lf 44535120453701) (lf 9150639020528540401750) (lf 44535120453701) (lf 44535120453701)) (lf 16175177957) (lf 125353386082344)) (node (node (lf 1333091880732508196) (lf 7527136373262611120182) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972619) (lf 909834881834975240) (lf 14966972619) (lf 14966972619)) (lf 2040055) (lf 1026932874287022156)) (node (node (lf 106114751783085) (lf 1053944574500307002) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843415) (lf 108861986488346) (lf 1843415) (lf 1843415)) (lf 3277089) (lf 1026915279751708700))) (node (node (node (lf 918828891648401546) (lf 1117018059967332380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1597507) (lf 1035953265466703944) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 15570862148) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 12819095707) (lf 7084369473998944649260) (lf 12819095707) (lf 12819095707)) (node (lf 129207314768067) (lf 76967290437640) (lf 129207314768067) (lf 129207314768067)) (lf 16175194319) (lf 837769595577647158)) (node (node (lf 8633913991695749628042) (lf 8265060179407863906358) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 7231871351402665394188) (lf 62127843385361) (lf 62127843385361)) (lf 16712122600) (lf 1053959969877868630)) (node (node (lf 1499315) (lf 9150666026733141884986) (lf 1499315) (lf 1499315)) (node (lf 999920078253867210) (lf 11811553312) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873) (lf 864793387331960860)))) (node (node (node (node (lf 548875) (lf 1080969471201902620) (lf 548875) (lf 548875)) (node (lf 135252212596902) (lf 1053947873035190336) (lf 135252212596902) (lf 135252212596902)) (node (lf 14967070879) (lf 15570599972) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 1187857) (lf 864793387331960872) (lf 1187857) (lf 1187857)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404901) (lf 1044946177378304068) (lf 132506789404901) (lf 132506789404901)) (lf 3539321)) (node (node (lf 15235080355) (lf 9150449846254446313516) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323589) (lf 262152) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856721) (lf 1080966174479351866)) (node (node (lf 4228259887) (lf 7896071256936496496698) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 10334978070) (lf 5704933443) (lf 5704933443)) (lf 3178761) (lf 1080990363735162982))) (node (node (node (lf 73735) (lf 1035940071326973980) (lf 73735) (lf 73735)) (node (lf 483357) (lf 8855491103254022799424) (lf 483357) (lf 483357)) (node (lf 7181475939) (lf 114360350015526) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 5570224147) (lf 119852807815208) (lf 5570224147) (lf 5570224147)) (node (lf 56630687883331) (lf 1117019159478976596) (lf 56630687883331) (lf 56630687883331)) (lf 130307900137643) (lf 112155286536203)) (node (node (lf 88858040197222780681601030) (lf 8855473077860397006892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 127554757672968) (lf 7449747535) (lf 7449747535)) (lf 2023603) (lf 9328820296)) (node (node (lf 16040583343) (lf 1116994970222919738) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907479) (lf 13959299094) (lf 65427317907479) (lf 65427317907479)) (lf 3326223) (lf 128649974317084))) (node (node (node (lf 1269899) (lf 1080981565829988380) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 981902372551442504) (lf 12819325087) (lf 12819325087)) (node (lf 195719848296484) (lf 107763951239216) (lf 195719848296484) (lf 195719848296484)) (lf 3391845)) (node (node (lf 2214830107) (lf 1053962166686400552) (lf 2214830107) (lf 2214830107)) (node (lf 1477224663142154308) (lf 8855464099248444571744) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 15906676909) (lf 128651921014824)) (node (node (lf 90068884478223274941366282) (lf 8855301946572114755638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 127556636950536) (lf 16040845519) (lf 16040845519)) (lf 2023655) (lf 117656804573268)) (node (node (lf 132504104607917) (lf 8412679170193105797178) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 15570518042) (lf 1794139) (lf 1794139)) (lf 3211559) (lf 1116987273641295900))) (node (node (node (lf 81605370723245044590002182) (lf 1080992560946429980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5570617411) (lf 1053968763756265544) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 122059079008326) (lf 131407277777123) (lf 131407277777123)) (lf 3441009)) (node (node (lf 53330676293663) (lf 837764093523214380) (lf 53330676293663) (lf 53330676293663)) (node (lf 8634058123378647646346) (lf 9395339272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943791) (lf 1026920779927552054)) (node (node (lf 24741897609229) (lf 1053942375477051446) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 96766418878476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16577716415) (lf 1008926172358901850)) (node (node (lf 12550824099) (lf 981890277923422272) (lf 12550824099) (lf 12550824099)) (node (lf 999919527894007962) (lf 13959299104) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211583) (lf 963872580610506780)))) (node (node (node (node (lf 1335431) (lf 117653516124188) (lf 1335431) (lf 1335431)) (node (lf 3959840795) (lf 8486466149786613104704) (lf 3959840795) (lf 3959840795)) (node (lf 1843297) (lf 8781541981979301953572) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 5435957261) (lf 105557948629032) (lf 5435957261) (lf 5435957261)) (node (lf 55531042021381) (lf 9150666036628746534988) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117024664621465828) (lf 7674755370644922777670) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3383707)) (node (node (lf 55528088969251) (lf 981879282807144492) (lf 55528088969251) (lf 55528088969251)) (node (lf 121509793800333) (lf 891802890870751240) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919587536) (lf 105562444988480)) (node (node (lf 7449468971) (lf 8633941019886220738618) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 108856349032470) (lf 14698602707) (lf 14698602707)) (lf 3293449) (lf 1117024658043895920))) (node (node (node (lf 1368199) (lf 119852807913500) (lf 1368199) (lf 1368199)) (node (lf 1564735) (lf 1026932871938015304) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7453367402570055188518) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 10256777031044682629126) (lf 131948912115752) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98531217821735768159698950) (lf 8634085150467459645526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071986469458690218) (lf 125353654517788)) (node (node (lf 819750800901554310) (lf 837769591081353270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 12751192072) (lf 6375989319) (lf 6375989319)) (lf 135255098540210) (lf 123154362794056)) (node (node (lf 62126769446959) (lf 8412634134196832010298) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038163) (lf 936859778536783894) (lf 14967038163) (lf 14967038163)) (lf 3293463) (lf 837764092583575580))) (node (node (node (lf 42334217805837) (lf 1026943867054456860) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 1026940568519524424) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 122057602613296) (lf 130307766132933) (lf 130307766132933)) (lf 3359079)) (node (node (lf 2214846487) (lf 1080987063388209192) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 9150639026026098540640) (lf 58829979623499) (lf 58829979623499)) (lf 62129856897071) (lf 136348502523944)) (node (node (lf 129204361732267) (lf 981884780365283382) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412361) (lf 130857453862920) (lf 53331750412361) (lf 53331750412361)) (lf 16577781943) (lf 126452897726548)) (node (node (lf 1080969475564880044) (lf 8855446063959214129210) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224209946) (lf 765703198936973344) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457321) (lf 918834384642424860))) (node (node (node (lf 1433745) (lf 864785690750451752) (lf 1433745) (lf 1433745)) (node (lf 14161584323) (lf 1117021358502264904) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 15570911306) (lf 131407277777095) (lf 131407277777095)) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 8855274919476792344620) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 84664140349448) (lf 44535388921869) (lf 44535388921869)) (lf 1974385) (lf 1080963975456096310)) (node (node (lf 95119232770189) (lf 8855401025763917086774) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 114358605185036) (lf 132506252353741) (lf 132506252353741)) (lf 16510599358) (lf 1035951068658057312)) (node (node (lf 30239992635415) (lf 1053947873035092032) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155916) (lf 909831583300042784) (lf 123160135155916) (lf 123160135155916)) (lf 3227973) (lf 1035930175722176540)))) (node (node (node (node (lf 1597603) (lf 126450682888220) (lf 1597603) (lf 1597603)) (node (lf 105015911276699) (lf 8412724209487914467392) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556703776) (lf 7453250308979743342630) (lf 193520556703776) (lf 193520556703776)) (lf 3375445)) (node (node (lf 3288604689) (lf 1008911876090232872) (lf 3288604689) (lf 3288604689)) (node (lf 13691822274) (lf 1026940568519524436) (lf 13691822274) (lf 13691822274)) (node (lf 136355549880550) (lf 8191291228506517274698) (lf 136355549880550) (lf 136355549880550)) (lf 117656804573195)) (node (node (lf 11611185315) (lf 1053936877918814252) (lf 11611185315) (lf 11611185315)) (node (lf 8707800064226900869260) (lf 891803990382395400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974947) (lf 1026926277485690944)) (node (node (lf 11879702695) (lf 102260219117626) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 909817289648668694) (lf 186922681647172) (lf 186922681647172)) (lf 3244301) (lf 105557411561500))) (node (node (node (lf 79791760605864921497911300) (lf 128649974677532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106115691405471) (lf 117653516222536) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 108863060230186) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 1026932871938015272) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035941177349128326) (lf 9150611998930776129622) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177963) (lf 112159246352424)) (node (node (lf 26940786663461) (lf 8043618185729653817398) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 13959299080) (lf 14027448519) (lf 14027448519)) (lf 8121147447) (lf 128652189450312)) (node (node (lf 62126769446953) (lf 981886979388637242) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 91269800181786) (lf 122609976631495) (lf 122609976631495)) (lf 3277083) (lf 94563637493788))) (node (node (node (lf 81000834017453136398098442) (lf 1117015860944044060) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953567408) (lf 1035951066443415624) (lf 12953567408) (lf 12953567408)) (node (lf 1062977070778040484) (lf 108864805060676) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539303)) (node (node (lf 4228112411) (lf 1117019159478976552) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 9150639028225121796196) (lf 120410282221763) (lf 120410282221763)) (lf 132507192090855) (lf 94567328710700)) (node (node (lf 129205167022243) (lf 1053942375476953142) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843418185) (lf 747674506507845644) (lf 62127843418185) (lf 62127843418185)) (lf 25233924214) (lf 981902375571374166)) (node (node (lf 1080969475564863632) (lf 8855473085556978401338) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510733373595) (lf 909818389160312864) (lf 121510733373595) (lf 121510733373595)) (lf 3260715) (lf 1026920777309929500))) (node (node (node (lf 1695883) (lf 1008900880973791272) (lf 1695883) (lf 1695883)) (node (lf 15235342531) (lf 1117004865827668044) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 130855843250256) (lf 131407143526599) (lf 131407143526599)) (lf 3506547)) (node (node (lf 6644080675) (lf 864785692092792876) (lf 6644080675) (lf 6644080675)) (node (lf 1495239061920055308) (lf 108856348950536) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1657386792661942320) (lf 918836587893719098)) (node (node (lf 792728653582860428) (lf 8634085132875273601078) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 7453367388276404027404) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3227907) (lf 1035953267681312868)) (node (node (lf 11437512784544503578662) (lf 8412634137495366893632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 93469494558756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743) (lf 105557948629020))))) (node (node (node (node (node (lf 548869) (lf 1026926274868150300) (lf 548869) (lf 548869)) (node (lf 104465887019174) (lf 1008911876090396736) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101321375) (lf 108862657576996) (lf 15101321375) (lf 15101321375)) (lf 3195211)) (node (node (lf 1695903) (lf 963870381587218472) (lf 1695903) (lf 1695903)) (node (lf 55530505150531) (lf 8634085144969901506636) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 7674737355146901635140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)) (node (node (lf 15235063971) (lf 8486367059599694495788) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849541) (lf 10334978056) (lf 121509793849541) (lf 121509793849541)) (lf 132507192074449) (lf 1026922978950807610)) (node (node (lf 1433647) (lf 864793387868880954) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8781559983183671934988) (lf 1728595) (lf 1728595)) (lf 3482023) (lf 1053968765702455398))) (node (node (node (lf 2483134469) (lf 963882476215304220) (lf 2483134469) (lf 2483134469)) (node (lf 102816283967642) (lf 8855464081656258527296) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709958095056) (lf 107763280150566) (lf 123709958095056) (lf 123709958095056)) (lf 3359063)) (node (node (lf 14027202705) (lf 1116998268757737512) (lf 14027202705) (lf 14027202705)) (node (lf 1630279) (lf 1035953265466703956) (lf 1630279) (lf 1630279)) (lf 1630363545429098538) (lf 9060286492)) (node (node (lf 30239724216359) (lf 9150548925446248644652) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 1071947978161569800) (lf 5436465227) (lf 5436465227)) (lf 1666396739890462770) (lf 5637734407)) (node (node (lf 16040452267) (lf 1035930175722291258) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 13153894422) (lf 52232641470487) (lf 52232641470487)) (lf 3244303) (lf 119852807553052))) (node (node (node (lf 352267) (lf 1026938369496236060) (lf 352267) (lf 352267)) (node (lf 12953575583) (lf 128649974677576) (lf 12953575583) (lf 12953575583)) (node (lf 195719848542276) (lf 1044943976610185258) (lf 195719848542276) (lf 195719848542276)) (lf 3490145)) (node (node (lf 119859250946186) (lf 136347495596072) (lf 119859250946186) (lf 119859250946186)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (lf 16175177933) (lf 125353654517800)) (node (node (lf 1400875) (lf 864791189650931766) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 936856480001851400) (lf 16040714443) (lf 16040714443)) (lf 16712130791) (lf 1026932874555457612)) (node (node (lf 132503030849709) (lf 1080966172667183162) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040023) (lf 111061009776666) (lf 2040023) (lf 2040023)) (lf 3326241) (lf 1035922479140667420))) (node (node (node (lf 112161729912970) (lf 1053968763756265500) (lf 112161729912970) (lf 112161729912970)) (node (lf 4765294659) (lf 1053967664244621384) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 130855037943876) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 14966579355) (lf 819749695013699628) (lf 14966579355) (lf 14966579355)) (node (lf 8043708269824413548682) (lf 693631310173929480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194287) (lf 100064618414134)) (node (node (lf 1417261) (lf 8412634131997808754742) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 7453232280287582666764) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725) (lf 1080981567373705302)) (node (node (lf 1532083) (lf 918839882200711232) (lf 1532083) (lf 1532083)) (node (lf 999920078253867162) (lf 13153894432) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031) (lf 102259413696540)))) (node (node (node (node (lf 286739) (lf 1116998268757737500) (lf 286739) (lf 286739)) (node (lf 135252682399910) (lf 1080969471202066496) (lf 135252682399910) (lf 135252682399910)) (node (lf 14967038159) (lf 130852890460196) (lf 14967038159) (lf 14967038159)) (lf 3391821)) (node (node (lf 1140957193) (lf 102259413696552) (lf 1140957193) (lf 1140957193)) (node (lf 55531042054213) (lf 8634112166567665778764) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 1044949475913236548) (lf 136904835916005) (lf 136904835916005)) (lf 3187075)) (node (node (lf 12013887651) (lf 918828887084433452) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 114354578259976) (lf 114912724033677) (lf 114912724033677)) (lf 132507057856689) (lf 1116994971498381370)) (node (node (lf 7449485359) (lf 8043645209526441345082) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 909811792090447894) (lf 5704933395) (lf 5704933395)) (lf 3211529) (lf 1117019160754192486))) (node (node (node (lf 188423) (lf 1053954470104891420) (lf 188423) (lf 188423)) (node (lf 532525) (lf 9150639008433912496192) (lf 532525) (lf 532525)) (node (lf 7181492323) (lf 122056931524646) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 47832446984211) (lf 123151745351720) (lf 47832446984211) (lf 47832446984211)) (node (lf 56630687948871) (lf 1080992560946430036) (lf 56630687948871) (lf 56630687948871)) (lf 131407411962059) (lf 5637373963)) (node (node (lf 88859811084653856798556166) (lf 8855491092258906521644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1071950177184858120) (lf 5302214727) (lf 5302214727)) (lf 1859795) (lf 117656804573256)) (node (node (lf 1450033) (lf 918836584202731578) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1900566) (lf 65426780905495) (lf 65426780905495)) (lf 3162391) (lf 131948911853596))) (node (node (node (lf 1400971) (lf 1117010363385823260) (lf 1400971) (lf 1400971)) (node (lf 12819292335) (lf 1008923970718318664) (lf 12819292335) (lf 12819292335)) (node (lf 130307766132963) (lf 108863462883376) (lf 130307766132963) (lf 130307766132963)) (lf 3424613)) (node (node (lf 2214830093) (lf 1117012562409111592) (lf 2214830093) (lf 2214830093)) (node (lf 1663051) (lf 8634112177562782056544) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 128652189450280)) (node (node (lf 90068884532267570048622602) (lf 918834384642572342) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125297862) (lf 936859778536783880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023639) (lf 123154362794068)) (node (node (lf 132503030833297) (lf 9150548933142830039098) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1044942876024799258) (lf 52232909840411) (lf 52232909840411)) (lf 3227943) (lf 837769590141796380))) (node (node (node (lf 1187979) (lf 1117021358502264860) (lf 1187979) (lf 1187979)) (node (lf 6644359235) (lf 1080990361923141704) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 15570878534) (lf 128108608643271) (lf 128108608643271)) (lf 3457393)) (node (node (lf 53330676293661) (lf 837764094328520748) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478159274122) (lf 882782497342062600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911055) (lf 1035927979182309430)) (node (node (lf 3020251149) (lf 8412679167994082541622) (lf 3020251149) (lf 3020251149)) (node (lf 123709085573325) (lf 107761535320076) (lf 123709085573325) (lf 123709085573325)) (lf 16040845503) (lf 1080983766396960858)) (node (node (lf 1466533) (lf 1008911876090298432) (lf 1466533) (lf 1466533)) (node (lf 15101305051) (lf 14898937888) (lf 15101305051) (lf 15101305051)) (lf 3244351) (lf 981886979388424220)))) (node (node (node (node (lf 1597575) (lf 119852807815196) (lf 1597575) (lf 1597575)) (node (lf 3959775259) (lf 8634040102376557953088) (lf 3959775259) (lf 3959775259)) (node (lf 53332689952801) (lf 8781587017975575740452) (lf 53332689952801) (lf 53332689952801)) (lf 3244369)) (node (node (lf 2214731785) (lf 105558753935400) (lf 2214731785) (lf 2214731785)) (node (lf 97926681079912863791333380) (lf 1026938369496236116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 1044946177512521798) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 102263909990407)) (node (node (lf 55528357437477) (lf 1008900880974020652) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886822541) (lf 127554354970632) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587504) (lf 105562445086784)) (node (node (lf 4228243495) (lf 8855301948771138011194) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 111055640723478) (lf 14430134467) (lf 14430134467)) (lf 3326217) (lf 94560953106460))) (node (node (node (lf 1630343) (lf 123151745450012) (lf 1630343) (lf 1630343)) (node (lf 35738356244535) (lf 1035940071326974024) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1044942876830105638) (lf 15369789603) (lf 15369789603)) (lf 3162463)) (node (node (lf 10256777044239291965446) (lf 136347495497768) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 118211393151171) (lf 8855446079352376918102) (lf 118211393151171) (lf 118211393151171)) (lf 1071986469458493610) (lf 128649974218763)) (node (node (lf 1035923583015338118) (lf 7527109351664846848054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 13153894408) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 125353386082376)) (node (node (lf 35737416605737) (lf 8855355991966666555450) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134471) (lf 747682203089240090) (lf 14430134471) (lf 14430134471)) (lf 3326231) (lf 864785690750451740))) (node (node (node (lf 80999653353768227677749252) (lf 1035951066443415580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356162593) (lf 1035947767908483144) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132901) (lf 15570698288) (lf 130307766132901) (lf 130307766132901)) (lf 3408231)) (node (node (lf 4228128799) (lf 1080989262411497512) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 9150666047623862812768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076833839) (lf 136348770959400)) (node (node (lf 102815948431523) (lf 1008906378532159542) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843434569) (lf 9395421196) (lf 62127843434569) (lf 62127843434569)) (lf 16577650871) (lf 128652189450324)) (node (node (lf 1080961229026328720) (lf 9150593969139103825978) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350219) (lf 11140382752) (lf 122610379350219) (lf 122610379350219)) (lf 3162411) (lf 100061195714588))) (node (node (node (lf 1695889) (lf 94562832187432) (lf 1695889) (lf 1695889)) (node (lf 15235326147) (lf 1117024657037197384) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 130855440597066) (lf 131407277777063) (lf 131407277777063)) (lf 3391859)) (node (node (lf 10625756967207516225552) (lf 9150422824656682041388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336231399437) (lf 2147663880) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849) (lf 1116992772475125814)) (node (node (lf 130303739125925) (lf 9150548930943806783542) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 122055186694156) (lf 123709085556881) (lf 123709085556881)) (lf 15973728446) (lf 1053965467436007520)) (node (node (lf 34638307581975) (lf 1080969471201968192) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 127556502716448) (lf 1826911) (lf 1826911)) (lf 3162439) (lf 1053944574500093980)))) (node (node (node (node (lf 106663500660870) (lf 128649974579228) (lf 106663500660870) (lf 106663500660870)) (node (lf 105015911211163) (lf 8634085138372831739968) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 96768163708966) (lf 15101321437) (lf 15101321437)) (lf 3391829)) (node (node (lf 5436088337) (lf 1026926274868150312) (lf 5436088337) (lf 5436088337)) (node (lf 125358017388738) (lf 1117012562409111636) (lf 125358017388738) (lf 125358017388738)) (lf 136355549880548) (lf 123154362793995)) (node (node (lf 125905692565667) (lf 1080958476085690412) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 909818389160312840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974931) (lf 1053947873035026443)) (node (node (lf 12819243183) (lf 963872580610621498) (lf 12819243183) (lf 12819243183)) (node (lf 22817710162) (lf 11140382742) (lf 22817710162) (lf 22817710162)) (lf 3293453) (lf 4832165916))) (node (node (node (lf 9740205152083120300038) (lf 131948912214044) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12953575611) (lf 119852807913544) (lf 12953575611) (lf 12953575611)) (node (lf 15772442819) (lf 111062083518506) (lf 15772442819) (lf 15772442819)) (lf 3375457)) (node (node (lf 85232590831888008332066826) (lf 1080976068271767592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575395639430) (lf 8634112172065223917654) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726117) (lf 9060384808)) (node (node (lf 22542605918217) (lf 8264979114614571089974) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 14898937864) (lf 14966989007) (lf 14966989007)) (lf 7986798679) (lf 131950455947336)) (node (node (lf 91880723694654925561987088) (lf 1008908577555513402) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068487) (lf 7453232287984164061210) (lf 135804653068487) (lf 135804653068487)) (lf 3178785) (lf 963864884028997660))) (node (node (node (lf 112711552868493) (lf 1035953265466703900) (lf 112711552868493) (lf 112711552868493)) (node (lf 1581246) (lf 1053965465221333064) (lf 1581246) (lf 1581246)) (node (lf 1062975421309026468) (lf 111063828348996) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359083)) (node (node (lf 6375596059) (lf 1080992560946429992) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 8855491124144743727206) (lf 129207314784459) (lf 129207314784459)) (lf 16175194347) (lf 94567060373548)) (node (node (lf 6862972516324592599178) (lf 1080963973643829302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 9395503116) (lf 62128917192781) (lf 62128917192781)) (lf 25233924214) (lf 1008923973335646294)) (node (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 936839987327189024) (lf 122610245066955) (lf 122610245066955)) (lf 3309867) (lf 1053942375476805660))) (node (node (node (lf 1302663) (lf 1026915279751708712) (lf 1302663) (lf 1302663)) (node (lf 14161633475) (lf 8043744298613848326220) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 15571075166) (lf 135805726941383) (lf 135805726941383)) (lf 3252619)) (node (node (lf 2886000675) (lf 7896071249239915102252) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 122052099096584) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792661942320) (lf 102263910203450)) (node (node (lf 1062946280693907620) (lf 8855446061760190873654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 1044942875085275148) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260675) (lf 1035953267949748324)) (node (node (lf 11437512780695877238806) (lf 8633995066380284166208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393488019486) (lf 96768029491236) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293511) (lf 918839882200645660))))))
set_option maxRecDepth 524288 in
private def p21267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x344a338c0d51a9519a61948d4e8ccf010c6a945cd8322173201ec02d007900e60168038807700b401d403f805a00fa05ec045017904b6018812c80b7010c02d414d808e053205fc045017d0ace01982b280af010c02b42d980920b62158c03305610ad601982b481830114060412f806204ba05ac02f016902de01780b6816700bc05942d780920b5a02cc04300b10176021805c82a3011c0a842db80920b6a332cca51945196634386788c9f1a1c32c462b8d0e18aa324c6870c9d183e349860e8afb19fc2be45a38d1e168a302c68f0c09191e32486468c5b192431646258c92189232fc6710cc9196e338865a8c2319c430846518ce219422c1c6950b05195634a865e8c7b1a5432a45f18be218f230dc5f10c3518ee31d86688b8b199c2e2457b8d2215ea2f9c6910be5172634885c88a4f19f429345ef8cf6149a2c1c6750a4d004e2c180128aff15fc009457d8afa004a2bdc57b002516ce04b802d0b6517b601a8d368bc3013c67445df806e32e2173c05105cd019e025806680cb012c0324135806a04d2174c05105d10bb602882ec827300d409c4137806a04da09dc03502750596027816482bf013c0af4161809e05820b1c04f02c517660278cb2857b00dc15e40638096018a030c04b00c1031602680c48187013406140c7809a031a15fc037057d0b0601b82c0857700dc15d45b584f233422d9c5e1007116c621f801e8b5f132c2b4423b899e05fa11ccd3d01e5053e06e803103ee3502002cc590476308460e8b1f177e2e845d580dd013200b410c8047031a35042d785b30b621a3c333867f0b1a00142ee85ef029e06dc11c4005805a011c2da863b0bbe00140a8423b9756065c11d8b0917822e3c04c81411ac108ee0cb804501ba08ec06e8197165630ea161c037058508ee10c80ff02a2176434885ed04752cae5d18b2b0282359a08cc1710231359e04c85d09acb130c0c04d6389be15da5d5cc2b03ee2eaa6b0c0e10ba118362f8860c8b731a3c2dc4d5f8086024c0b8802700ad357608081248b530d24245406d8b5201b26adc0cb105d3566053833f011529fe1d58a7e9a5f34bc02d4d4d8bee1632696c02d009234b46a64cdf99be122a002c0050071181e34886069aaf013c0cd808a85d7014417541cf839e022a690c06d1a4202d2177c05105dd355616583669aa7008402d4d518b22176a6a6c327005a09ac6a64d4f805a353616482b28b5b16b40364d4b805a02d2664c417199135262c886168b47168c03646778d2619dc2934d29805a04fc01180388473086411c4d13882e0db22e8c02d0b6a18ec2e8812d001e001468945b5805a16542da8d289a8f144c0eb4d1780da345c07b4d1b802601b468d857a9a8b18ec2ef4d1d809e34722fac67f0be918062f886009a5f34bc03645a58b4a01b2664c06d06da33242d145e18bc203ca6a1c5910b39350605480b29a7f0e441fc83d29a0f00d4683414b808e052a69ecd230b8534ee2ef863b0b3d34e602580a302f201822c2c5850c3534de0ce81348bab19c42ea45898b121892683c19d1a0d18c634986308d0b1a1c34245ab8b5601b230fc6930c3d34ae1a0808a8baf1a3c2eb45cf8cfe173a2f0c5c30b2319fc2c840b9805e01b469080b8838317642f081c08b371a442cd4d118a4e344432545cd808e00c407f8d2b029a173469ac6910bb134ce0188d2a9a63034c065806d00b234be2d1868f0b3134b6300858580da16142d645a78b4e01b22fdc67f0bf534ae07f812e8bcb02a42f24d298072000c05945e18d221782693c0510676022a692cd2100d917962f2806c9a4719fc2d84d218b6219fc2d345e58b52336c05945818b02179268fc68f0b5d342e01c806d1a1616322dec6670b79172e34785ca9a3b040c0b245f78d1e17da68dc6910b49346604e80f300da345e68585be9a2b01cc0e94d13816600e42d7868f0b19344634a86749a1b013c6864d0f8b021742330c6930cc134360d281629a171a3c2d14d09806a06a4683c101026919be01a81a9020204da2c3c5870cdd032602680c88bd7138c2b9458b8b1617aa086c10b021a14d22afc39f0c4a157c2c4c5890d15341629c855a9a0714fc15583b09a03041400f4cff88360e243218621073d33f60de892a99f7040c09245e78d2a179a67cc61f0d26190267bc3f10ad119e633c852699eb0de428c46218d0e1882679c5450ae533c630e862f8d2a18ba677c3b119db1874313c6950c4d33ae0e881c9011533a60d2815e863313041f882df0631339e20c83858d0a1a1c321437d86fa01dc1c24ce587120e72671c225044e33860278103034a0582661c2791985337e028834304f20bba66ec037057a154c15d4cdb8cce16ca66cc2bd19af11bc23c853499ab079c0f84cd380fa020c00f4105820a041c29a4cd1806e0d0c15d46378d1e18da667c3f306453336267856899970cfc1c14cc98d1e184a663c11d003d33162a2854d0929330e028834305cd33062108568997f0cf465ec03704e20af265dc33d070532e619e82ba996f0e5c29981f1196b048400f4cb38212057a2aec55d089232c6341864d8d261932657c4cf195b0fcc2b44cab8a76157a654c53d0abd265e4cb822904621fe24cbc80d045a265a653ca0f045e248a652c2310466242a651c80d045e1f2a650c3f907220f4264fc12902892a261ae83611511) (ReplayFast.packedGroup 6 0xe2c1cf44a9885a052416a84a89b7b11b429a4dbb898615a26dcc4c9030136de025818100de076a6dac123030534b6028804f1a5936ce21684488d1b162c3464db180a201341ca83ea9b5f008401d8d430ccd36b603d806f03ad36ae26f85189b5301545ba48c3833a368a45cc8c311720a344554da78a3a148c1d84da5821e044429a4da3820204da6d0c0a91a41367e02483310b4536760728d9b843e030a6ccc34b0581365e289833d070136560cd81731b27040c0af4d91885a15726c7c44d1b1b32c42ad444b885a112a5c4cd8701160134113474597121c8c147874497130a441458736970b13ec34ac5870d11148634a82b084030d2c2b841fb83f61484100459f8b3e2e241998b849b170f3c16b459f864e167a6c4c19f04a5361e02781a5011536160d481349b0715ec2c74d21805e34826c0c43b0aaa14d26bfc45f099613340334169831203ec0b4814c9afb13dc0e14d7b877235e61a482c09adb0d0c6b64d2581aa349405b4d7781ca087c0d2825283bb190c20c41d583ba01d40ea498b8fd608c44c54d758ca235ce21584489ae30e241cf4d6f897a15a26b6c279057935ae324866280cb02940324d698612359e139829c9ac314c422f4d598c3e19342238523073935562ab820a9aa7056c1134d51886612ca6a7c3f105be0f926a5c6410831351621b801e8d0b1a0c2ad46438c82190c30f8685073e147c2ad4d41886e10d400f4d3d87de15a25d5c3f31755073e0e381ce9a67139c0454d318d0a32a2687c15b096933a60f3822298ef073428c4c598206058261fc55b0d0a198a5fac6850ab504be19f837b0115002e01885ff0bf6343c2d3800b025d2f1e02483330b452ec61f883ea973b09c415d4b9788d22e1e32d85ee97030bac1778273199d2df621c84b296f7024c17b802900b52c2601282c705661a566a6803a8bbb153c2b945d7833e32cc0eb45d183ce030a0e0c4bf0381173e0eb8089070116c622085b088fb11f423f853486a715442b8414f84fa09ec29a4005800a2cec04b8bea81ff09dc14e40dd8cb218cc1e840bd89ca15c2002c005187d015e0f281f0800b30ac0028b3b017a2f1c5cb819101fe011c01880dd029e04fc5b98c0918ea00841a98077014e2fac63980cb0432015c62f816708b2049400e85cf0cfe0bc414f45cf865a0ca463b8ce918d10d4e0cf804706a616ac0368d450b8a05340b381d304aa2fac2dec0cb01e50d4e0cf835303b6144c2848c73065a31da1a9c021033e09545f580cb00ae03cc0b385c303ae1644289803b18e60d541a98b088b3f0cb45c3414f81ba053a0a8c32b0b45053e07f81910b9e085c0a840dd832203742c680ff0bae05340b380a300c103766948d39181102f65e38b3b185600140a780a3014e02f45bd8bf501fe064406e421980420b2c17c803b1a86016206ec0cb02de015a05ec0dd032203fc0238031043205442ed85dd1a6a16442de85c50b4a2df405e800300762fac34a8c72829f037462c800518562cec2e8813f029e064407f8047006208640a885db0bba34d46a285910b7a17142d2859f064a2df405e800300762dcc5f5805901ea0bc41ad841506fe31ca5becd3116e5053e62c819101fe08640a885db1a46053c69c8b9c8ba32cec61585d10009173e0c880470062176c69a85910b9e169401c803f1a660c9401280210552118c5be8cbd17012d6626084b88ba3064407f85d1176208640a885db0b2234a401c8b9d00422d622e8c19101ba17440fb8c5896b334e45ac4d3b89d615c269bc43308b534c60658bea9a5f12f4696c4df096d2e5e06980db172d344e0d0850903ad037606e80d317e933a623a82bc99b314442b44cd181120dfa65cc0e904a532ce2638568817b086406e80bc994b067c0748d5898a310e425c4b8f84ce0ac2002c00518a12c2607a80590b361702002c005187d172e13b82a08b67008406585b2838310cc25c412d897a12e2002cbc7185603fc0c5800502d62fac0658057167500165e38b7317d630ac0028b3b02822c24069809d1812070403a8073014a31cc63a812d007200fc01282c918be2e3c634412d813a011c0c58031025907060a080d30b9632940e045cb8282172c652c16700c1328e13883b9190b0d2415d40578042023c02b4c3b89ea12625dac62f0c7e10625d9c021007115fe66d857e8d1f0cf41bf45cd8a1a15a21acc0a50622018a0e0c09d014a03fc0188189008e05342e681c10bb634d423184f50b22348c2d28039007e0c94001802505520e041878bb3190a1a3c338412d8b1a164c2ca85a3025a17142c0825506b1172e069809d01fe00c40c48047029a17342e585db1a6a118c5da85911a461694054803f0ce20c9415483a50582325260ec1050249172e0c48047029a07042ed8d350b2216941ab803e8423307412941f383ce089a096c0ff0b96175c096815103e608441294c218b2200f2584c099031205a45844c1d835a15c25e0c54f0ae107060c481c102992efe3098366975713042b44ba388b20a82316c62d0a4d2e8631783d086b303dc1ac81c2971f1164595c27105412c2607d8023029a354401c469586aa03d202bc0571a76053213bc27704ea14d2349c0df0b451a462a784030ae11a3e1d282c0840f081c296820e8d0f010c697467f812234c233ec03719b119ee1978d2c8cf3026c6aa46758656)) (q (ReplayFast.packedGroup 6 0x1d62370c1790f160d8467646df82f20b2c6fd46d182f230ec6ff80170542020c03f8037078e1b7c24886d10e7e1d643c1876706b60a3c1c4874b073e188c3288de30dc2133c2b483f108262d241648c888dbf0f1c36f87370efa1d846fe87508dbf0f1c61d86df0e521cfc39787391c020e241cf86bb0db6188c08b8d748dbf0f1c0bc8c3b1bfe005c1508037002a1d243aa874d0eb20aac70086bf024a1b7c08b8c1105962c523a4c17906b60a3c1d186230c3a194431387490ec710ac22347498ec61e1c3a44e01839a098a3c3c3891a060a3c0bc8351010601fc22386f51b4e1e1c164831908262d226ffc7350e9e1dc43bc83c7051e1244676c75f0eea0e246818ced074130ee00b8179054230ec39a874f0ee20f1c147875f07120e84311861d0ca2189c2238da705922cda61dc563006e00d41b087290e6e0f1c3978d710c46194461d8dff089210a4216848b09d21cea6ffc11319aa1be6353822d0df11e2e3c587671bfb0e246818ced1ae137ee0bc8037058a2ce2368c4910da137e616482cb18b91bae3758d8f0d8537de2a585649beb0b246364df38a8a15926f8c4cd0ad1363e24986d18d760d8436846f38a963012375c48f0926363c37583610de604a43c54b0984ce2c226c7c48f1b1d1bae37581290ee92cce09e8b329bdf0c2c2b44deb962604f45984de1806a2c6c60f814317f12ffe0a0813f17fd363e37381290e71359e26681231ac335840f84c05806a0f660f2820c82f315141e3856502f2359a107c037006a10c42434179810601fc209854500e200dc00b85651bc2083c1c18c6b02f20f641508d8f0d820aac35d43d9967a00dc6358c61058e1aea0bccb3d006e31ac5d6808100e200ac00b8141027e314c60581d702e605e40b3817b18822dd42b481910042023c1f883d707b20a746398bc918c20cbc17b80db0d0d083e041807f082637842a2856500e200dc00b80150922124c1508def180a0494264856907e20f5c1bf806318e631ac59e8c6116ea0cbc135820f011e2c22602c01705421ba410787390eaa1df41478b37027e3012107c017054204a41078dea8dd300dc59c813f180d083e2328037006a1b2c155856f041e1ba26f7c017054200dc36086bb0d7e1b2436282ab051e31726f6c037167205046274deb806a1cbc39487350e721cdc29f8389025210ac373820d03be19dc6a54de18a8a15940418071006a30b41c1837f1b97143467b4dc78dca352a316c53f0c5a340a31fc3891a061064313863e9b1f123c3644d678ae231e4628c08300e23782103c0350486081a003c5930bfa0b2415880070075002e0c5800a98430d9c61086168f1f334c15e478d86960af23c4c4390975176e13982e68afb15442b9414d804e065407d816d0afa176c0a6477f831e024c2d3470d821a04d2384c3970e0f0a0429a470587c2330a32fc377084d12be1a384af05020ba231ac65f0c691c0e121825e8e031a0c32684468dff138c37ec54d0ae11bde2ab85348deb0a3c378c42d088d1bbe2a882430ae91bb614684468dcb0a3c6ac46d985be0c8236bcd6708b51b4e269842f09491b3e028804f18a11b2e6338b43058e31c203dc0411b6a01ea363cb1b184e0b1c614407b808201ec363854500f51b1e6e484990ac901ee0208dc900f636d424b46b9983230ac2518c3282fb04a42698c3280f701ec00c8135008237240be86f50da60fac3c6417d80823724028804b009e1ae40be86cb0382130c25c86c70302060c25b8429035e044c26884fb0dae1122365c6cb00fa01ec36784f309a632020bec6ef0082372403e807b00a2013c0be8c4318ea156c341864d0db213cc3c484a319011b66028804b009e070426184b90efe060c2148113089105f603d8019026a01046e4807d07d605f436c84f282fb01ec00c813507d605f464046d982fa0144025804f0382130c3768181030606bc08984fb1ae61b5e324866c82fb014402784d109a605f437846b980f6006409a878f0dee1b5c1f5c129186105f626184b682df01046e4870d0dca1bfc6da870702de1c3c1e483c70e0a1c046b886230ca2161c0be8113089a0a3c37d417d8096013c0be8183035e133c6e3850082df36d438386ff00a2012c00d804f009a05bc089818303e2159c26784c30a660fac37e82a30e161c0c14882d518bd05be29e816f085215720b7c051009e14f46c7855d052210b437e870b099e12e2020cdcb00821c3436c807b00de012c02786b903ae06e45b6816f18711a5e0ca8d208083372c36c80410096013c621816f16f101066e586d90dca01ec0258019026a1ae46f5812702521c242468707024a045c5898b61011e2e6c0268bbb00a2302438484f50d2e010406d84e31b86303a6f5c6d900a2012c027801918322d8c615816b02da307c5fc850f0a26049422c831d185a309c17986fc8bd715342f54de988ba14c40f84de782e22da26f2c1491881378e08b844c8b67034c2d94de18a0e0e0a6efc05502922da26eec4d10aed34b625e8d2c9bb70a442234dd98a4e375e312839c9bab0a441ce4dd38856119a6e5c22b1b95374634185609b9f10e427484ba9b9b05246214dcb845a1a8a6dac04b009e13346da4dc98096013c0e68db89b8f0d7c37e4dc58ace06026e0c3ef1b81370e19985ab89b218ec2d546ef8a7a14e43774dc180a2013420083e89b7f) (q (ReplayFast.packedGroup 6 0x70e2128568817302e4005803717d102e6041835500e20e0c27a837f0172009400581f9023600dc015809701b20c141b18c510a2600e463881c30b1a0ce40cc869f0b450d5605c82cb001600dc635430381720094165800b03f2046c041808100e200dc01580150daa0c145d4850d0606038c1c08c6917d20bc426784c106260cc404b816116e230f40c8868702d6075c627420f82e2016a05cc00b03f200dc62e400b8b0a0b24163811b066a07e40418071006e00d40158ba701c60eac36a8305184e02e41c18c510a261b2c626846501320504005820e817300d461383ab01c60cd4015837517ce0f141e480970ece1a741aa87690172158434a84fe8b0b1a6c2c282c9058e07e408d808300e200dc01a86d5174e309c1c083550a26313234dc2c903f2020c0388037078a0dfc36a458583f200dc182436b8b0a0daa059c097016507e634d81f88d4317c41ff469b823600dc00b829d07e60c2c1f883070d361b0c3508c6b18d22f141e7876d082e2fa2361c017053a0fc434d830706160fcc59e8b3b160e0f3c3b6841716191a8600b829d07e21a6c183830b02360fdc01b82c9175a31cc5e48c7b07560f3c39181f10eba14cc29683c08bfb16241ce40b3815202ca1aac3350056038c1d5869d041f02640a0818b0b4634842c680030071019615680648237046c107835508462cfa1aac20f167e046c1078355083e17f416281f9166d17f61078b3c8b5f2d3c17b8af28b571d143a1828d0ea10d5610780371671083e08d8355041d0c0e04180710a1a0c0c1c04355858e0b2c142803706aa108c6364355806e1b52107c11b006e083c211841f03f237e4630426d97da0b245f4420f806e31b41648c79084a318c0fcc017054216bc14e411b823605e43bd81f9041e1dd429c855b0d06187c1aa82c704d90d565a0811b02f21dec10787750a72156c341861f03f200d458d84651686314459e82c504db0e8c3a7420f83f2046c0bc869f010601c401b80350056005c107826d0b561d3459f8afb07960a841d28553161a123422883830ef2122c59e836506520d542b78b348b57046c0fc826d041e020c0388b37058a2cf41c1848d0ee20a3c3a742ad899215a2136cb41041f05e40418071006e005c164826d060a31ec1c183cb041e0a82136c2c9010601c401a801704da0a84391848d07061b0c616826f827e302a136c2c70592020c038803704da0e0c36a426d806e00d436186d5184e144c3a441f983f205e401b83cb167237e415641f9823600dc01a8c2918de1c8c37486c28167032c05940b988ca06642d385fb056a0044137826d017207e40fa81dd8ab6160c34040098bfa17ec66d85a7001202d208dc41503ba00dc59c811b19ce05e408d81dd161a020c0388b3d07062d042898b31013a00d458d8c511686119419b820709ea2bec06a802b0ac21a842d54755886211723a6c03516351d2e5998b248cff127c24e843108bd1226022867e890b122429484848e3703545db41dd83ba05e41e5430598ca0b1c63741c385e200dc01a802b058e00946148ba917d2313c0cc809701aa00e42c6858f0b2a2f1c2cd858118d2070c18280ef00b22dc236acc6b0b6f0b1c63041dd823600d400b82ad058e07746168bed18c231ec04b82a10e46111460580230b6d0776163808300e200d41c1837f03ba1b54289871b0e46309c3a4c14118991c8e00b8ba28e372ffc6f046d5806a30c463281410616336462b41dd823605e436a81dd0d7d002e005800d05690ab61d2808300e200dc6358ba917d20e0c1bf8097055a2f14054867119b6164c1b18039004200945b8830f18b90d8e01b8035185237b42898c6e855b1a6c041807106fe0e0c01b83f10b9a31ba08dc037006a005c1b182ad167230a46fc8c6f0542111422c86e9180e008c69480f9023502ce021802100b216742cc85911a46168c01c8127016516de07c813f1a52046e2c785c90235083e2468553041d0e3616f84b286ab07dc0cb8d24855b0d541b0817905920b1415687950ac21a0c345861f0c8e1c6c3ac8ce5073a106c1c7838d07161dbc2db876708122bfa2dbc0d5016a16dc30082b508c6127238dc2c916810ab61648b41058a0b241568b368dd709ac16b42ad85920d541ad836302f200d41e583a516362cfc57d82ad040e102434d8b070dbf036c6d0469b80fe0312156c04300921a6c57683091675081e0cc818b16861424598417982f2081c6f982ad0dbe02040388037006a005c3758b39185237e415084931b1e076c6f646eb810201c401a801705920b1458d8b370542124c6c7845903b637aa36fc037002e0f1c3af86eb0922124c36f46eb8d861c6c0408071006e1de40ed81bd16620b2462746df8eea0a8415585279bf22ce2156c6f30dce37cc1e3872f0a861ca41c486df0d3205e401b80350056005c35d86eb0922124c39c8737054204a42158c2916362e7c61382ad013602bc293802503c6360c01d46eb840e37cc37986e70d760f1c39785430e520e2438886df0ac605e40408071006e00d40ed873f037a307c5d28c550dd607d40fb85270932312c214856f09151b8667c83a28dbf18946b84207840e37ca368c02500760a5c2f9858e840f1b7c10386d102f2124c39f873506be1c8c26583c7010601fc01a86eb185e33dc20946df8da2124c2478179078e1b7c370874f06c2) (ReplayFast.packedGroup 6 0x3a0a0d6c5450ae206b43bc46958d2a156a743c6ff09c617ac2468ca50a2d390e72185ea9a6713946994e85848e09140454e838802109a740c0ef083539fe0c28183038a059259acc25027e2cd273cc3bb029d30e621b8c389ceb060c0c281c702c936060f28d809bcf137425a4c39898a39d25fecc391bce2ff273bc0511cf1089607482249887131473b8c4283a702240e9419b8336068425a4e7d8dae1d8273dc19b02bd38760398e1c9a2b021468a41d380ee074a72bcab31cae2b1273cc273003d39de139845e9ceb00746214e73839a0612738c27f05cd39be1ad828b05f939b609e88b6826f06a409b4e6b87561b7a37bc1e50ded393e16586d099db09b45864a9f9c9e33b454f4e6988ca2c22733ce5d0a692ffe1388e5c827b04f45898bff17f139760f4801e827b04f472e4e65867e0dfa731c35b083904f60a1813d1635315e5a08c571cc305046184e5f824606122abc5570419397660f8bff1661272e1c489ca981f154c24146ed885a1bb2604cbfd181e128c6044e5b84e20afa72cc42d0949395e16a8a809cab09242f54e538aaa120a508c38b07122842728c2911ca1100e20186fe8f07134c3c14e51851e28ea125c24b09ce15ca727c38b07222a6a6ebc24b1bae088a1bbc37706de022a726cceb04c50f56252863507a9392e2a985350d3f10ec34f455d8a7a1572724c01d02491576216855c987b0fdc61e4e4787ee0b3c1e84d47872e10ec6a34e45893e121a721c4e30dfe145c65285149c0718bc70145998c0a1662658c561196236ca720c6831c7f187c1cf4c558a8e3152225cb25089538f6312831297432e843254e3b8ef238c42094e398a96315271bc11303e1129e21684a69b8f0d846e3478d8dca1e3271ac42f0a82134c719c12908d138c6679834d0ef138be1a284129c5b0d1c38382ee9c5718d42524e29803a0e6a713c24b19e6069c6744e2585220c4c711cb25089938861488cf89b2f00746cb4e1f83561c3270ec08706fd386e26883f718951d3e0de874e89fb13f470cc6730831385e2a685729c2b06f447c4e13872e308239fc00b0e7d1a5634a85009c2306e427d4e0f870e351a339c6470ce538361af835b1491382e1fb84a509a2312a704c1bb03722272703c28b19c938160a384a6987b13442b8439d898a30f217dc28b06b60e7417d86110c45380e1c583d29bff007414e496b8a7a14e44b54d978736365a5dacd3f07f22ed26fec2eb1bf70d141a38c4a9bdb01dc2094deb811201dc0eb4de1847e097a6ebc1a70ae5368611f85749b2f07b421b85348bcb00bc2f24a9185aa2a426c1c48709060d2e1a582ba8c4318843364d7d887a14d26bac227044a06940b04d51898a10c4246845a9a8f154c29a4c77899231da6a2c4d1035e1462692cd8d0de133e667c86f09a470e24690c28f0dea33e66eb865299e303141134ced87122aca2ffc63b0bfd32ae09a848a86770cec6554ce7852235622aec1170ab932ae1ba82ea8a93152429a4c3f987e194a650c42b0a721572644c6831a0931d66a2845c98c7155410643e387c614d262ac4910ac9312e2a285708e0f09fc3834c498aca12445324c43853a117a61fc625074530f6218848d08b930ee14883629843153c29a4c118a8e122a3c3c1bd0f0d1d0600587408e23002c388473b80161cea5d2c19b02c92e8e1b084f896cf0e5c00f4b4984922d225a7c1cf0a310776217853903b92d262a8857896671534218848a964b18943294b158a9a122a369c539187e1b4a57fc28508bd262e6508cf11ae11e5638482ee8f1b19ac27c478b814e076a3c3cc5317ca105c62a4385883a0e142b047838556119a3bfc28f19c91df615d848a8d4f002c353477b80161ca23bcc5450ae91dd604d8c20829b010c0a640078136001a3b8c0430efd1dbe0508d7c8cf7026c33d43b38a760eca08dc351023516162618584841f009c10746d987e21b623b6c0a71b2d1da60538d468433025410c4675813e19d234dc3270d351d9e07383048ccf023c3334761897e35422ecc1a30bb11d7e1af84188b131624655420983d608223aec2430af906760ce813a8eb3040409c4751886612fc22e474f8a021a542b0474d83ce08923a4c347034e12c42794743931608a411688008e0308a411688028dd331d464084a31885112e148844a87670e241d9411b8592046a36ac22702e6338a361c291051e22a2350c0e701851a7e21e801e8d3b09c42ef469b84d20bcc16b45fd88ea1e322e6c459024a05dc0e1856906160df21a9c35304a516160ad817e86c714e421587010ab50d562658cac86270e2c1ce430587c20312181c04300922d9a103c39b0a6907e607183ab0169046e64582cb193102e61c4853b0bfa156a032c19903223122015c4e90915002e041806500e2081c1c1800b03f2046c01b803500562ce458d8afb166e0cd45a080e30756099c62885130d962cc423282b50c0202e457683590b99081e00581f9006e2ce459b82c5167902e6021818b012616b2032c06500162c32032c0b9082a002c0fc811b006e036459c8b37066a2d041628b3d084a0c0c103806515d9081e2d0808300e200ac0218091005216b4103819703220e0459a8b2905e201640658d9d160d0c0e01b8b3915f60eac19a86a080cb15a40418071062601941c040b98e9a002e01b8035001630a418183550172)))) (q (q (ReplayFast.packedGroup 6 0x2c5a05ec40b017934fe69f80cd083535de2ad86831a9f187c6b84bf389ee2fca660ccc118ed07ae2a881eb0492082a5c2cb850ab5111e7538262881b2c94223432187e2132c16e829b06410fa62068d4f07d20f94072852b0af12d26045840b09d62d246a7c5671e292d261f483e5018614ac2978da1169215e46bb84ba9a6713a45be84bb09861762660ccc10ad23bfc0c24bff898a11725acc4bf1e392d1e0f08676968b10241ca8d4e8b130e242c440038652000a290c43316b2132c78e8521020605d479247e59d0a305c69947b788ee06aa202c54d080a13bc2b847b58fca1edc11487b48fcb08bc11587e491ef08cc11688f6917b00dc5ff46c3968e0bd45a2432386461b0c45e48b9829e0aea458c1a919711b0e45c8323051622c2191c6c311710bbe19183f105de0c6a7a1c4df0eb93d0619a83ab05693cfe2a68574842308442ba4d8b8662362a0c5c02d0282062c685458b962e162c7194f3d89be17721c6c4c107193cee16f8d2e9c8712447214f399662314c1658c4c9e6f0d7c27c4ecb9d9615a279ac1291c6635166a281449e67131c6564f3189be15ca797c4c9039a146a6aac1e51aa9155e0f285568fdf08c411487ee9c5f039c7174f2d839a09721c0c4c9099e0e02795c0a719953ca6266845e9bab0e246ea4f278986056c25c4b5985be2d62792c06100ea029418c81609e3f027478f4b57971a032c5ab4a7f879e29fa0a8c09f02a13a2e04b8e8a807b0094165803c9e1f3c3c1c04f23918612346ae4f21859200f278fc18f0b4d3c76219845e9e3709c42fe4f198a0e0d0405381a11e233c441c04f1781b2367a695c0a71a550cfe19f842308253c562b885290965332606c8cc8856711941594d2b834234aa789c61b06cd0ffe20b83fe971f0b145c74da59b4a0592757c0991d5d3c460eb8f0f995e0e0a786c32704d20b62664c32b19913c2e06b818d0b45064e02381930b4d36f613b801e807b026c01e447388e636f2784c08b1a6602f419f85189e0f0eec1db85349e0b101405e4daf811e36ba1b4c2f306d13c0e00882b0981b3034618813f16813c0611380e504453bfe05283111cc93bf611882290fcd38ae11782310f711a4616482c516950c2e18584818862138c2a6869109010c2e21884e30a9a0c2c2404b5b86be1072385c14900a2012c027804d00aa2dac5ad82d501761c2a28bc2d51c560f42185c06f1aa2131428a85170d1e0c2c66c469180fa006c271869105753bee26186ce8f13014402787889df314b429884809def015417e4db98096013c6dc4ef59632128c5934ef3819603d20f9c04f009a07ca76cc54d08723b6263ac4cb18e93bc629681f088b7132c22d4d7d8a9a35f2777c39917613bb60278051038116160ad85851dd7060c774c0a300c52f062048bc09b933b8466a4d439a86199a32ecdc90081162e2c5865c9a9b084c1e941639a9a058a688cd11088d001e04d80069dcf103c05e4ee5814a146a1eac2d507a9303e24f8c0e9dc7130c21c84b49dc3056c0ae81249c6715047194135887213a425a410b8352342409a810b03e13b7e0d4870c9dbb044c66a4bb197621a841f24edb9ab21a12101c5350916043608682029db313a42404ed789a21d7276ac49f191d080e0d4820302693b4e1dc85b49da307a40f84e93899a048c3aa4e8789c612342628e870a29308e2748c4a982f153c208857498030d341a28b7c844b039c1124bfb8a9a13a42414b1782523a4a3a5cbfb0e962c5a5fdcbfb028204fc6004bfb97f6050c6114b9981b6034c06f8b9895fb00b4017803315f9305606d80d315ed304e60b8c15065a304a60bc329066e305a036c02d013206240364ecf8486096a766cc4b194a33ca765c3ef01892e861c5842d0522111c16a8ba09b1b363437a4cef99ca0e2467743e387c6089a36cc4390db1118626584609d9313745be4ec789e60d342ba4ec5834e0592744c54102523a22761c33d05813b0674285749d5f008c7574ebf804600ea2f1c5c50bc50aa601982a90b453af605480b49d7736940af4eb9868a0f842ed4eb7879a0ff275acda50bc13ace2ac849e9d63063468b4eaf828600e2756c26b065e0aca4a9c02100750d0e29e853b12a5068e023804516b5009e065802700b1042608481a302690b0e1a1827905853aae19c832d08313a7e25f8e9e83ff00bc01881fe8aff13240bf40e183fe0384017857e9d530fbc20083e6835706ac09d4ea7835e140220dc3f908350da6193836881c307f40ff80e101693a962a7857108123a8e1a282e6970f2e1c233414b85ca0f9202ec26b065e00cc02480db0b5a16943068d350b360b5c0a580bb00b90efe1df83bd1b493a86086813882c70cbc13582b08223058c0af811109653a7e21984b49d3b137c28b4e9b89be12d23c6c3610f19180e30f86029d3310e46874e9789620ba274ac0bb1a7d3a4e0f081fc9d230e241d84e8f858e323a746c54f006e0e5420483c09d170eac0014e8983c208dc0fe4de78992073428b45558aaa301239ac00b0e69370e1eb84b29a1f130c6874cdb85d6131c19d8b808edf063c3b746d9897a379a107c093041d148626086d8816700bc059431d8092370a004c02f00110c6e18e85670635001e16580250075000e00382c919b619c400880030a411b7e02286de838b072c0e2808a8b1316241cf4e8387de) (q (ReplayFast.packedGroup 6 0x12ac4ce4197832e159c2ff864308723d14661810c8b6316c44d0464389b617fe0cb85670bfe153421c84e91e8a15cc66182028bff084c2f2ca33147628c451b838b0bb314e42af421384260ace4ce8281845a204a109c495054a084c10bc9a5042b08b440d421385660a445e7838b095602ec10a881d08561d8c109864a842b0a4410a822913e508563b182290ca227e43448d04842708541098583190614e42a0824312c1065e0cb8cc3042e37ec173828109b604362a2853509d230440868cf2895b0a442564217842e266c1158dbb121d085e0cb8cc3042e127c76c4217832e085c52a82d3947e0ace52d8c3b14ad085e10b899d045615a42618910842f0acc24a82a505a60a445e78c45042e0a442d8c9a7095b1d8c1e7ce3d0ca50b4e6dd85b0856712b42b44197832e36ec1e78dbb05a6373c2d882b305220c4c31186510ec6269c115891a8b5708ac11488f889b712646f944ab935a30ec4d341978b56065c67984ab0ad1065e6dd8197079f266c115890e832f16ac6dd819705a726841158914832f065c168c54d09d215ca0cbc2a5092a16c40cb82b3933a08ac48841978bb212841488c83191a0f3c61b82d105a6065c2b484ab0ae6324c2a78d791916119415985ff09b516c65a689a48b5716ac2a28dbb1d6916ae2d581a50bca36ec0af810f1afa16c411689a08b63069415284951d7615b41e785b1045a26722f2c22d133516c6148822d134916ae0d282a50ad2130c75d8cc50ada205c409881b10220a441e7cc91191a0f3c5e7445d893a11722aaca4b1ca229aa0a5c0090732052c00f4521801216c2281c4e91d3110fe21f8ea284c32e140d78260888712f474e440d898233da1eec4e90df90f6e2638cce874304c472941798872130c25d85d91821002e3618aee801300246f0800b0df1020e21787828103048c2668de880ff0b54369407187ee1bf201bc389168d00d65868b3f082e2cf200bc2f914fd0056147842b081a1dfa004c0150e22005c3a0800b0d3200dc01a877b00fe1cd432186a701de3a045c98be917ae2c34038841d066a038c13380250dce026c004407f8ef61d0400583c50b121cba038c00b045e1b6c2aa805702461ce40898ca10e6d005e602877b002a1d0400586e70a7a156c341861f06260e8439883891d1a1cba00ac6f3078e37cc00a848f010201c424881db193a020c1e4817907060fdc39f83dc802b15146f9807f002e00541ed8493078e0f240bc83f70422312c283850309be110c00b82a10bca16ac290877a8b571d142d587288bcb020c038801705de01840f38ee7040d14861d186230ca2002c39d86f10e6d0f7635d86c50d821afc69186cc87b715141ed857107ee0f240bc43db878e37cc24c8081010613cc21984bf00e2076c2a2807f006e005c1e4873518a205e41fb821103ce335429a83dd0ad21c8c1cd806107b6148439f86bb0d921b046c786bd0556179239fc7350e221e1c39f4c058aa2301264ec037006a326621c84e9162932567208560844314d41108eba96a73a1412f411b82362d4c7478c9898ff14c42968533090e387c77c47b9845608b43dc4b4d845624620d3c4b30972069c75d4691834a3c3208dc11b0d222d3258bcb1713360d7c4d54b1786b60d844db47e58fca3a142ee468d846e2c5c3468d04975f31fc6378335175d2fc63788d6b1cb12ebe6378bf118f62ebc7458b40990f03a437e4b83896639fa196c32d06720ccc64e475585420a7426587548bcb2e0c64a82f7190d0f7e02285e4868b0f7c1a28e70977f105c5df4b7797de2ddc0658bca96d7011c021804916d53d5e0de81bb0f2d39ae0228e6a9eab07941054a05872228127a9c53b1b213c9e0288d81003d3a5e29a83998732007a5f9cbf317c9360613f8d80863b035418e4c15865a13dc1b6478b8f16022428d4b95862a018a1eecf2702b6130c6a98f010ad20f740624b8b86f6146206dc0d301b62e5238dc71b01a6036c5c8471b8e362e2a57acc151602035457a4159898611040ac84b49acb056c6b24347868e3a5a349c0450d252efe193809f1e2e2efa545c0e5043a030a53dca3714f60a3c5454f5180e6021c1c14f4f8a7234927a6cc93188a128c64642e385c62d22477c23311dd031e06180c700fe0fc416e8e5c8c07011c0c485a68a37029c1c1431f87e60dd428d831f0146180a7a5c291187e376a241c52d0a62120a301c061063d0b36672860305993d2645c848a9e8f12743a842018a9e09c410082bc9e8b13a45be45e3813a06fc2f180f69767023c5d94f418122016a792c7a901de227a786c52d0a663692100c40f0401049e06981269a6710e46994eef81aa02da185c48d06151206246848085bb0b74777406d808e01b2013c091004d1bae19786ea9de70bcc7864b8f86522e3a773c4cf19ed3b260ba8cfa97f710e45fd4953811e254a2bfc1cd0afd3a6e25e8e9a9ce71324739465f87e6197a69bc4bf1a6d3af62a78ee69ceb12f476441a38086068a2e6c1030b9939ae19a8e6a9c5f132473a477d8a8e1df2059c0d5016533c61f78cf082570f84717412781223bca01cc0db1d7900261d5803100123d04094812b1a15002630080090b2e049c01c4f1d84e60c2414f4eff834e12c462c45278a4e31aa09dc1a902753b6e1488eda870b09641c24b25885637545928dda9d4f04a42354da18a82) (ReplayFast.packedGroup 6 0xc0428a401380260aca169c22b123d004e00982d18f7203e647682330fcd004e00980f901ba0b4410a82d3045a205a169c22d071637cc2678cad10321c0c3e981e1078e205424c85431b7e262c30e82cf0b063d14216881e85a3133c65689a313421f9c1e3899f05270fe46df8cff0c3a0334701421394e6308c53740f98566037407c8213050f08b4411421381ba085c07c822d102e004c381838b045a084c3e9853d045a207c21684aa84270e2c11684c10fa614f42ad86830c622d1c215881d1e8a391c1ee40f9935a26841c580f8832f157444740f98e0624d429e855e81bb05e403fcefd130d004e03f80f9032e084c0098a391466266c5188a3505a20e2c06e8c55146d0376169842d0a820a4c26882e71895004e07c807f032e084c6fe8287147e26745218a47085a03746fb86ef0eba12441fb84d1148a145c28f801281bb002416a854511561cb44a880dd070e0e4451e8ebd0fca01d43868313148a138c37f849107721212189c1291855037600482d50e5a03741c9428781f201fc0cb82131bfa0a94143870300120d8c1898a59085a151445687330522255462a8a570d8a04a43b183870712192c7508a4d0c7a30d475e87e51c6601d42518da518350c4e14884ad11660c4c4ae82431e5a389408b891c86270e2c3628c5514d90a1e2a28a55134a299c1c582d5050e0fdc624842f01ba145c76b8958850f1bfc3778a6512b2037621780dc8427151426f84bd1a5a3cc46258247048a0a1c1898dbb025e0fd20cbc1970426279a097c0091e0a04bc5a74313834a04443218eb4832f065c1894393948a390c37f84c907ee24441e88635095103760f085410cb203743318e0a86271b044ce419781f201fc189819706c61a64256822913e90d8e4d084ad1351065e148854509be12f40cb8f31189603a414381a504a616c41b183cf0d310d8e6ed84290bb212ca189c5e513490a1e697843f1d3503e603f80f9146628ec4cd8a31146a0e2c10989e705a60a1c27186ff032e1d7451c894f0a7a0b9e21685830c9636cc089822b121e13240e68cc0850f0b4c1c58a35147628dc2158539050e28e414984d10eba0efc4a742d383c20b46381894e852719642c186630c96129c6d981470292044c2bf890e850f28ec51b8539146a10ac1c58f43129e2d1c64442138452266a0cbc5eb09c6153421c86bf1ce903e603f83130bfe129407c854d09c61bfc2f5875d048a0a1c0cb8a3f0426296a0cbc0090bd6091412386ff07ee138c3ae8197148e1cb4525895105aa10b40f0853d01ba0e4451e8ebd0fca33ac1158911099231dc0528e731a3a06020cbc6d309c61d742a6819706c50a1e25e84391cea300466186c905cd03e625282d3094a0b442f78a4b148a14e4009822b0d762442009ca47085a0b54393872b09a21b0c72c82870526198c324864f1ae6119c23480f90a3a0e441c980130c020ac419a83d50176204a28ec51d0a2d17be2f786d394ea10b41c582910de2065c32585370aa2160c0f089608bdf0e2c7108c3b14d90b460048d2d05a217bc1c88a3d1d7a1f940e886cd8936110a2f7cf4312a207845258a45085625ac26f85ef0ca235cc24d88ab1bce045c48842d19e860a441c582d114e22584362c42b03c2150468842d19e8630ec168895a894b29545218a6b07161b1453382d5094a299427186ff0eba0fdc4ac83d11a6218ca252c38b14d610bc29c84a509a21d742558958894b0b5428b84a507ee198c377865903c22562362c4df1e861b142a684390dfe39d42f58ea319860914364c01d19551b1626f822b12321aee24d8de68bff0c4c34c831300fe1aec2ff86c10d8a1bfc1fb8229174227d2362c291045227e44fa8f4f13e51b0e16a8bf08bff0c4c2ff86c1845227a22ffc07f09be17fc2a684391cea17ac35fccc30c86080a2ffc6bb0bfe08a418946bd801212f426f8515088634b478a84b3194a14a479846bb8626179611489f0862701fc4d289ad134226741c58291062626a4710899c862726844ce83130c4a1a2c6828ca9134e24d42a684391cea17660f286430a6901fe03f899b01cf08b4408407f81ce176403f8a3f14b210b47a5451d8cb20fdc0f086ef12a101fe03f85d90bca12b407382810a391a9e7068a408bcb039c03f851d045a207a2ecc0e700fe085428ec9a9134a26744d084ad85220b545d08e1b17e101fe073807f146628ec4cd8a39146228d41c5842d0452279c381894f0a7a12ae5a38684877f07840ee407f80fe0aca0cbc2d5052212aa03fc0e7032e085403f8a5b045227b4381821385a2255203fc0e700fe065c10a822904260a442a683bf05aa12ae5d08c3d17e10efe53a870306c72574168c53d1db5084e1c58e2113e9065e4d489a513420e2c710407f80fe0a440cb8a5b06c6295a0cbc38b095a3884536407f94aa299c5358a6900fe29920bcc229045a1ff2073c179032e136c61180e70191065e2ec85e509560a040cb82910426295c53883cf1bb6147476d421385221d8c3288689079e341452d4197842a12aa0bcc1970a5614bc29982130c861a9c61184e91e8a34cc1688dcf02f2130c2f0814f077e0d243be46a789b6084a34cc22913d9084e10985d9893e1762329cce71ba1176676c8bfb198634ca109c197070e084c51d8a310bb228da321c52b1ce20d1469d45ff93f230ec4f944ab934a))) (q (ReplayFast.packedGroup 6 0x2ec44d44e589ca1452127c24f09ce15f2314c4cd1cbd18060778e628bff018c0c0437186f20dc404545ef845e08c43e245b18f6a16c4116823311d5179655c8d71154d176611887ec8b6308c43da45af8ace109428a4579867a22e2278c4f109de022a2bbc1e50a5f0d140f844ad872e145a255c6a71461129e17284b2821b04345be441b829e19f21d8ca37025222a216ac41304210b467638572855f192c32a84a6850f0d7c40842819dba32c2121c54d0a3a14d210ac1d517c907ee2a684e90af1078e207808a82f305e417a82f316dd05e662f82f916e5002e00585af05e60be45784111848601041ea40f189e615da058c0a303b502be29785331e9101fe75e84aa8027004c6f0817900fe03c408880b1002632cc1f889ed05021ff40cb8545049627bc38a82e3052627ac75e80af011503c6171807f13ce004c088828113e202c41e389eb05aa0a1a058c07f13f227c408880130ca6279c263856907e227b41c58e411a0a32a44f98e55128501fe0098111042a151412581f3032e0b4465983f100fe3af404582e3015f0de426381f303ce073c02f85191aca38b42e5831a80ff0a04088821505a20b8c0098cb307e2065c71d8235049201fc0f984c7095a0b5411886a90d4a206440a879f103a205c3e9881f071210ac2a0812907f233e471f8289052a17a431486410cae07ec0fe83b1083611a405880af03c60abc07884d71a350b4610a83c705020444009807f05c608c416a881510220b4440f400980122d4a2d5c0091d2d0e6600483988b070024793457f801234022bac00916cd1476004869e8a2f002472544c18012399a256c0091c8512ae00487e48953002469344a5801236f2233c0091a5510fe0048f08885300246a043e980123a1a1f2c0091d99071600481c487ab002474243d1801239da1e7c0091cb90dde00483768787002472643bf801231d21c9c0091aad0e360048d86839f00240e74363801233aa1a2c009198d0c060048cb485bf002465b408b8012022a00fc009003d085e26882350bb9085610b8111042a08c4263856907e2205c1c58c94842b0a0410a811100260b8c00481f303ce153c1258ebd09920ab41fa8409072a2f0437f8575184209345c484af039e0fb410f818109363b9216ac4df1a1e056c29885291a5e089c095857085030f241404111822205e64f482311025044608882df13e227dc0bc89ef0ffa0f1c16a89eb13ce0b8c1498ee713d90b7e1188013022233540898df3078e01fc40a8d710c460b8c3288db30932140c40f419783ce0934112877882f30f24088c2df042a004c08881971285044600982df022227e40bc82150a7a156c341864d060227d4189cedd1b650c060f382e3168a056c6a982e79e02031216fc217042a004c11882df032e1f4a16fc23102f232a4341861f05be0fc46df881685bf0b9c0bc4197849235520bcc111032e0a04088837d054a0c04329817885030f1410ac3cb05020b7c1f9821502210b7e16f82e7999a0b8e71587fd046623e216fc111042a0a064f582311029085610a826193f2085e1188822842b14ec76d89e702f308c4408411193e201fe118881a802701fc0888179002637dc3ae85091d9d004e004801300fe04440bc8545017a19745a980731c990446009807f04c20b9a073c009098e137c69682df1e76039c08883e902aa073c67a8b488223131c26f82df1e760e340888529034a3cc2109cf45087204362da848a81cf00240448077010e0b8a03fc01301ce0fc466687b900fd039e1898393050201fc00982130812085407383f70522339c314834514a60e246ea8e210c4629cc3288ddb0ec610a46d38a6f054e13a4608821702190d1667386410c520a441fb854505aa0d8c5278623071219447108ddb0ec6297c2148da714ba13a41538cf31822080c10bc3451a65084e14083c7042e0a041c9807f01ce084c52982d5149d084e14883891baa3884311865104261d8c16a8a5d1846297a1c9c3c90501084e710876304250dbe4f38dd513d50d8e6ea875f149d05e60bc807e850f0a441c48cf913e90a0603f828705ce01fc009828104563b9c48f4319885a2d1a140c2e7042e01fc009836f06c60efc1fb840904560a041c98703068608b4115855b0d061a2c6ac8647050a10641a883191dce1f4c48e8913085a00da1dfc6ef04560a041df853d1dce239a1dfc22b045a156c341866107e23b9c3e9840d123a10b45a3838707120f9448982cf1782134472c43939dce245a1b7c00900260b9c2008dc106c6197c741836f07263b04336853717e90e4e004865f06a20dbc27c8e851bb90d8e009807f05ce3b9c2d5407189a201c2173c2e706270a0403f4301947629dc2aa8a6306be3b52173c21700fe08b441186531021065e4f3865313f103e611489f680ff004c07c826101f2065c03f899d134a0a944cd8291111e37cc381825f092224d44d381290216309a168c3891c4103e60cb89a5002626ac4ce82d113363b9c07c42d185a2268c16ac2911ab21904335875f1c363cda168c29108020f0c4cf838919ca188c3288763134e308c71089a8832f004c0cb82d104c3131c67b4197935a269400989ab00fe0b440cb893504861bbc3ae840909a2267c29d8260832f3b9c20688ed032e26a2168c9a5135a2674329899a80270b440098e0101b90ace26f84c70d7a) (q (ReplayFast.packedGroup 6 0x1e54045837100be0c6a0e7cee70ab61a0c0e7843f871638fa0e7c42d0cc2201438c822d039e263a1cec6610e2e282421681cf0e850dbe28b801f072a07b20e7c54f1d7a1a9412581ce842f0d8400941cf898e073c21f83710a32017c2688e050301014e0ee83c503ba14f41ce8ca90d06014c30f8231045e1ca42d886a303ce07d476d8dbf0c961f041ca84291841014e1ce8ca90d06187c307853d042e08a409184cd04621764029870d0f7a1be2029c231024613341b78053132e1ef436245d9906e1ef43f84053824630e41d980530fd50ece0918cd4842f07741ce8ca90d02179c3418231042e14f433b81e703e60e9435f86ad0f421be46928d91022a38fc14a8289070e14941c780e10252145c41642178a7a32a4341861f0c9a08c41d98839042e206a1d9c63d1db6204a1cec1dd073a0ecc29e85b10e5a156c0f981e70d061a2430f865b0bb21ef4262839f0852383c17345d98b62079c0f98481860210a470943b3873a14f42ad87c70d05014e71780dd00a639ba1cec53d0ab61a0c30f839d13fa28244f8821785160e8a0fec1e70e3a0e7c1c385230a4a145c51181291c66085c0fe439d8a7a36440898cd50e4507761ce873903b90e762be81dd0cae0e7429e855b0d0608a430f848106aa0eca240c4cd024635c43de85d887670ecc11886f90f461d3c1ae8812873b077432b8123073a14f42ad8683099a048c30f84811ae21ef438046578afa32bc29e81dd0ab61a0c30f82310f7e1f4432b86be8fa3353c76d88268f7f077429e82310ab61a0c32686ed0c7a004a3dec1f3074610a457f47b59b6a359c14d801f1dce07b239cc53d0ab61a0c117823103ea353c3df46ed846220e233fc42f1e6919de39186ba8caf211c703881a8c9314f476e8d908c7b363437688248bbb14b476286910ae5157659d8b4309462ca2240c53d0ab61a2432d823110761e8c2ae8385906620ec155881286df0d7c1c2869483bb14f42be836f03ba156c341861f09021ce42ee872d05c608cc703835511f517762ad86830c3e20043fe8e070f690b9e2ee82e6890314f42ad86830c3e048c26684810862117c14283a30e861334091843108be079c1aa864889031a2432d867709011776332863d1c6a195a240ca190f7a2262235ca0f141638d444b41dd8afa0dbc24085dd0e7214f42ad86810c4e1a2432d846b05c6077433145dd8a7a156c341861f0eba177433b839f140519de344865b0d06187c29e8d7108d515762178ea68a3f10b432686771b66077c71b436f86de14f42ad86830afa192c657851e86df14f42ad868306de15746a7873886df14f42ad86830afa32bc30f864d06de19fa2eeca110bb91f1e30f81231ace335414283a30e851e761d182851acd11ae4f48a0b08d6225a2bec55907950b9e3ce880d1c6a20220f6c1ed02ae089e1738226877f15f418083be86df1f4437a836e8abb23f42ae88968cff1f1c5044461899619fc230451f8c3e147c3e8ca09142627c470389fc8a3f187c32687c70a3e0dba3e3c9fb0dda27a23e2c1e11a211b0e14886c28f7b38d450a47bb870e3aa2140c2310a720a043ee47b98226048c6d989488f6b0d543ff47b3836e24923cfc1b911fd1e5e11887a8830b060c5d281848f0f26bc1af89be8f071e74119887488d710bc09482ab08d51dee684810919d11d761f782ac8de73c340bf468d8de62182208c3611505078e20881e283bb0e2429e81dc876708c441f41f5846208bc3de41dd885e0774155846b03ea0eca29cc23104521f3a11fc231045e1eca088c23f022102860508c14887b14e434642018402396a1ffc32b07fd0f6e0e68f228007025c00143bf8afa0efa1d0c43d07410dd61ba83da84eb09d41cd430b86160fa2240c48107d10b761f882dc8afb10d42be469184361a422c5c5410b15062e0168d0a813302640c5409d813a3c2a0a8c0d902a10ffe06c83fe8b0b130c2c2474587e22ec2041c53f01051d062b7825e8e7f1cfc11688ee8e7f1fac11587bc8e6b1cd4119822b0fed1cd6479822d0f911c0638085d90e69147e6c6851f1a411cee3e8823311c91ce647f823310051cde499822d0fa11cd6380898c8e6328346b88a168e5f20f46b8884a8e5b23f411988008e571ca43ff823311f51ca611782310f751c9e39389090466202a393c22f04621f22391c70d1db61d0a386c70d131208b43ff47158e222654116880a8a5714ac0574711846208a43fb470d846208a43f446f9904a08c44fd46f3905e3b6c41e46f1850614ac24342a384ee0a8a277c4ef00111bbe14789628dcf0a3c14689ae8db70a3c55746d39b620e5428b438387060c6a364c391168d18d612682251e7d17765028a02881f18d43cd823310e50f562ee840f07a91b1641f8231141d1aee35d87f30462264a360c6c10ff208ac3e546c1845a08cc47a46bf93fa08c441546bd90aa08c450e46bb845208b440346a9944e08c443146a78a7614f44ba44838a6614b438684828a5f079c29746a5849a305a327c5390c9d192e2f7864b100d1a7e34f87c7045a23c234fc23304561fd234cc63d0f3a19f611787968cc7195c3e3822f1011195e1188233120d195607280c28c9f14ec29e89708c9708cc48246498a9a03fa321c4cb19ed18f6119823110e918d6116822b0f2d08f611e83c28afb0a6c22d425184a2082a273c79d111a) (ReplayFast.packedGroup 6 0xff41d683a71b7e147c550426d84c62c34795826d17da328c0b7c2cb17cd00d617e80351be6378412f8263048e042c2b7838f162a1474116816e871f11bc1a4877d0036071436040359be6123c0098de10ef21bf432a8475006a0c4e1318f1919d900d61318f19006a0c4c6fa8c788627105c066c0cd17910bf66f9848f002637841b082fd0c8a161c22342fd9be6123c0098361083a10641fb825f04c61bf478c80cd0caa2f220d0c1a109e50bee2b7820285c721bc1168de113c50b7e4b688c502522aaa08ac115033b04dc0ce8ae305be0b8c1e28a7515c62b541b08081126221bc3c983bf15260df40338da885c70204498886f156229d43c98ac507120e7c1df8623152618441ae828b1ded0b7e09b819d10de0b8c3c982df093a10c42a9853503ce08b44f142e3833a04dc4378ab114ea2b141e5849d04be098c1c4839f0c461844571879306aa10141238a93038a0d7414582e305f9067609b8a7510de2ac456e86e50c820a3c571849f18ca0a940ce83c515aa0d8463d841d019e0c3c5bc419d94ea2ac456e828f158a0f2c3bf8cad0c46133c3288931089a045c47041379be604dc00981370932158c0ce42cf851e388c3bf419d87920f1c12f8263035e0674569886d0f222b0c46f8adb155e0a3c3bf86230c3a19443178de1048e378c4f0892f1d2a072c0e28ac909de102c2b8419d833a218442c8289107906761e3819d156a2a8c565828f0efe188c328844d0226335411689d2833b0f1c0ce42cd8c3e0fe46a5419d86c21404335861f033a35c41168de11389067654c86e5157504de2b183c7091e04dc0ce8a51148e257453688b30712097c1cf82350c3a179c6d08de1135104de02b81e50242097c09b820c833b123c1e483c7033a1f7c42c886d109620f43d688670a860d8415582cd050a0a2c6b3882f0f92132c67b81b910a214041fc866d0c563a420cec48f07920f1c12f8263033e067422b8455089e132c26681f119aa35fc1be81d7008214cc54583cf00ee0b041418ced0a4e0b3c5ab82fb11920c4c56142fb85560ea45678aab05f62a3a0cec48f04c606741e3838f130a2b0c56f88df02520aac1ce8b1b18520b2c72d8c26871f097c131819f091e0f241e383e511a6231446d88c906c20aac1c782cd050a35821f2c25f04c6067c247819d07920f1c189839d06c20d74567897d150e0aac09483711852075c03b82c0873b097c131819f091e06741e483c7071e07c466a8d6103d201ec00f829b06fa302c59e813f18590e3e247856303de11642298121024634e40eb876916ea01bc039807718c22cf45f680cb0b56031416082c717a10c4e0ce876512e62ad455f8361025230b478c83e485c7015449842958f5a08b444942898f1a30f46e34115945e0f2408a8289144a0dc4393428993ea28b450f8a0d1b8e386c3c6411593ea28b450f836113fe0df408a8c7b078e123c5068a1714520a06145824b85560b3208ac9ff13ea287c1b08a25051a0a94630405380a604544a582310fbd045602981150496085c3da823e8497014c10b85610d0608fc140864d0f72335208ac5610d06187c08a8053042e1e744a382310fad08fe29c8736822b014c08a4217847e1cea08ac115046207f63ea87dd0ca61f5a08ac9451292194c4a340e192722504329893680a70384029872681c3014c29e81fd01c21ed46b38285042e156c341861f04520e8c4e240e180a6092c388824b00a607f41188861107a1eb429e855b0d02179c341861f0c9a356414a8289107a1adc0f3853d0e5e36fc6b8839f10a2148c292838f07e2112408a80e102521b4c433424b80a6289429e87151146156c34186810c9a187c2f38a0d1ab20a541448a0d03ce1c7c39087311ae20e7c1c385230a4a0e3c224811501c204a428b8a2883fb014c0fe824b045208c40918cd50fed092e0fe80530a7a156c3418231105e2184673883c83fb07f4029853d042f28342ad86830c3e1e720fec05313fe2894029853d1db628320eec28b0025073e1af8f3716b61d7c2808eab031e036468c405383ba0f14029824b039e14f433282311eae1a5411787c306c238aa029c53d0ab61a0c30f8053042e1ed40fe4217842e1d0c29e839d0d75085e02984cf0496073c1718cad087e1aa435e82170f2d0b8e0e7853d0ab61a0c32683130dd9085e10b874e84970b8c2d8805304960dc66da81231ace0a6c173c3cf03e10b8e0ee8053039e092c17181f503e6079c263854f06161a946eb83710a7a156c344865b0baa1a0c30f82310cc619f43de842f025238cc0898d4485c7014c3da824b839e092c2d886490bdd092e1258053039e3b9c3a1853d0fde0e2c2af424b83ba014c0f381f30a9e172c2ec41cf839e16c402982e30996073c0ee824b03ce07cc29e872d0ab61a0c344861f0cb61ef4173812106df12b400f424b85c6073c0ee80530a7a156c344865b0baa1a0c3c1861f0e5a07cc265854f06161a943de824b0cc6044c1b8867e85c7073c29e872d0ab61a0c32586e505c5073e02981cf0f6a14f42ad86830c3e07f63ce8742839f07740e7836f0a7a156c34186890d02187c32d85e7087e1aec0fe889e887f14f41cecd8d00250dbe38b853d0ab61a243a1865b03ce11ac6a3836e839f0774029853d0ab61a0c1ce853d0ab61a0c77381cf087e286a2eccee71d7a153c0f386a50496))))) (q (q (q (ReplayFast.packedGroup 6 0x97c0cf82eb03ae029c1368a510b12291a175c2e30ab20f2c131819d024605ec0e1826d00250b8e01a82e31be6067601a819d0ab23acc1e58d6708ae098c12f819f03ae338403981ef0ad233c439a42898eee1e043ab82890f2109766838d0904b9067601a819c85a715a473f8315172a3ba407f80750de5033623c88b8806b033416981f103d2335402b82630bda303401a80818102103a01ac03505a6033400981f103d2015c12a82630bda0bac60682a51dd20c8c12f8bf716fe2d2c54585b3179d0bae0f880570ab20f2c12f8caf07e6067c2eb8077014e197c2b7848305820712141c1f103d2335402b841c819b0b4c0f881e919aa015c01a8eb30afa098c2988355019a010400f8ee904be1a440cf84450a5a14cc2ac8edf093a075c17e8077011a3a0c175840f05060a142b086830c3e0e8c39f428384ca0a0c23a855d048e30240bc813f1c9e309a1a0c1f303ce16aa169c43f024600d42ac83cb04c6097c0cf81d700ee048467081ef014e01bc21482d3077e1c0c683834109e63a0c17586e88683153422442d3887e00d42ac83cb04be048c131819f03ae01bc2148301014e01dc03981ef19c234e40d7812108b2115c24e87031a0e10142b483ef19e22e041418b15070e13441a0853d01be2e1416989aa8683037c4a883430abd0a9e1a08f4d058e0a9a21fc0351d66098c12f8d39033e113409281d71aba0074053843f05420afe15f811b8236004a226c5590796098c7598167195e05ec15281c3168231945bc8c7b04da0be46d7403584aa00d2224c3ff090d10fe092801d020e15346c1442d867a146a20ec46106e20a6c020801e880b11e41ffc14f19a622e21f2c3d104e6048415042fd85fa098a1d6c3151b890e9e03e84ef0dfa0d24101417d89320484091819f03ae01bc00f87691a720f2422b845308b2158c2b481ef02fa14d41fa827f06350e3e5758b21012a2be45818b1d1cd62c8a1b2cef5163d0d5e04b80f686832d4459684a316a908e61b082388627232c15588dc85fb029c2e742a79936325c2518c4684db31ec5a082cb18c9037e29380df0b6e2cf2123cc7d18e6128c62041c5968231ec1648c6e830735e46cc8c4a81070a3c61f86f4806b020c01a40cd9dd2359c2668123062637fc66a8ec50305020e1e4825f04c637840418013104626b41aa82c514762484686814900aa3ba45b4408384be091c6f080c30e060bf41e48263038a0d540418405019a0b14686811104da249c05189cf109e377c540426d9a1a01041aa824704da119c47b87fb10621f341ae8de484db0e24218854d0dfa0fdc20f8df1048a0a9c1cf861d0c4e3a442a188f70fc50336420875b14fa00241ae80a701460332041c3c904c6097c17e8de10e06091c06181c506aa06bc0418a9b15822a04269835d051613fc31083a281070f24131825f05fa37843818247018607141aa819f010613cc03b835681071c0c6f0826d0712020c3f187fb10d620c42a181e1085e0a2c6ec4083871237841cf86230cb6020c11689de84db2ab453e84d305560d746408c710eda31f20e2c24706821014136876b139e071424f8d0d1b9a249a136c38f07120d943f187fb10ca150c13643659a420d921c7c841045a27221c2c86506cb08b44ed4341892a2f341a08a9b139e2af442780bb1a421eec55943418682134c1558c811b3231ba1a0caad1a462b6217ec3c905f90c4e6b384cd02460dc40e58df1053a09cc5ca8dff19aa2e0a17ec8711bc208b44f242c583960bf201ac03507950a1e1ad8a94806b1c0c01a42458916080c683853303e105f62b184990242114c2d540df9bf20b1459b40359bc200d40be80df1032215c3ed8837108a216c3f8842f09a614fc0f0838905562e1a06fc545048a06b42b88d9909e60d04189801301be0d846358c79175a0e141d58289108d09166f083f709b6097c122824704c606bc1ab80770826190c1b2823906c20a1a1b2c7e11042213443487f9107e07841c4842f0c5905f601a8df30a8a0e3c2a28de1006a0e9c1d684db04be0c4c11a8245048e195408582631e560d5c03b80a308260334321817d06ba2974457895706ca268a0bec8bb150a05f44b243ad92fe2b4455b8a6113aa2a942a181e1085e0aac1c4862d187a2e1a1d3cde1074e136c12f8245048e19541318f2b06ae01dc0518413019a190c1168b16874f37cc2a2838f8ae20c4c24c4365885e134c2c5435785fa075a189c25f048a37cc279807705fa344c13142fd9bc2359c6f884cd02460dc46ff8b951cfd03361ce8bec806b37cc6f0848f002600d406f80cd0fb620dc42288550fe2150c1c4826d885a0a3c3e240cd9be6123c0098361019a098c1fb801306c206bc11cce190a0103366f98de10ef2195406640df90c62134691883e819b1bf423a82631e320e3c5f68c79175a2f246358b7501be02a40fc8091047100d66f9848f002600d40668ab7159a348c55240cd9be6123c01a801305fa09b46f9848f002637842a2825f04c6091c32a810b0ade3cac1ab80cd06ba0c4a1abc357162a14c428e85cb0096014418d435786920aec16e8412862708b44d942fd9be61bf423a848f00260c4c6f986fd09a237843bc8655091e004c13181af1e3213ec335838f073a0d941ab82fc873b2f240658b74871f012c05184ee85fb187c5ab8b7701c603dc2df863707fe) (q (ReplayFast.packedGroup 6 0xd60f9804080171b6474f849a800b017400284bd04aa01ac03d805703e233540058751006a098c12f85330a5a14c40f4865d0caa0f2c0e885ed034e007c5d58061181a09cc032407b80ba01ac00284bd1c02098c12f807b09c2142c26e82c101f6036c1f28d37023503ee027823d1b29036e09681c10882049203dc0af009e33ec29083bf1cf901ae002805d00d607c466a81e9097a380413185091cf602ba035c4bd1c02098c12f8509015e013c0818d9519f6007c11e82e10ec101760358057000a09540f88cd503d201ec06d875104c617b460683cb1756097c1528ee90646195402e40db800a01ac0f8807b093e12fc0f48b5907a23d1424e407b80d607c40f4852d0a66335402b80050aca0f2412f865501b6126403d84bf16b2007c2b483d105361d841fa856f07d9036e035825f04c6067c0f8852d0aca07a42988cd5000a036c2da8475096612ec261815e81b701ac12f81f103d2015c6c2852d0a6200ac00240d198520b2461640bb8b6a11d43b0406b9bc201aa048c6ef12cd01ae0488df3000a0f2c5d582631b2a01ac21984bf0dae0702035c0911be60f2c1318d95000a2eac152806b0176049417e801d057d02ee15283cb0986070c0578d99023502be25a84b700a21482035c2631b2a01ac6ae8bfa80d707bc2618ee300d6070c23e811a812b09fc239409184c636540028091093e12742748e9e81233654002825f0ac605f40cf81ef0872123c29a806b03ae357403b84e9015d01ae21c84c31df60d1413f84b8806b3cbc73983590559002e7788564800b001401a800b00ae07c429681e90aca14c45ff82551c02098c12f81d10bda2a2c1e58061181a3ccc1528065864601765fb8bcf16fe16cc5a5400b806a098c005805d00d63664282803500ca001404a406b806a098c00580051c02019402e85af0a2a109c2628d7b05c6046a02ec035000a3804131825f001601740f7806500d6141404880958ad2107c5d74091869611fc0a7406b890a16bc28a8427098a0d24092801d0575019628881c280bb07bc68388c31aba08142628d5107ca0c7c07f400b800a37cc1e5400584c6002c0f880350a1e15a4284852d000a0f2c20f85708063301c1648c0a8017098c01a850f000a01740054017820a14d42bf84350249002e0f78035039a338c01880bd0392316469c85130a12143c00284f504aa005c1e585b5082a0dd42b4841f07de01940058a39121e266c4088a33029202ec582406580ca2fb45f5809b064e0342032c097012a01ac5cc80d11791005e0f78035039a338c01880bd039231641ed8d390a261424287800504aa0f2c1ba801700ca024406d8d3d082a068c5c082ed064a007407d81250252123434f40db882a13d42b483ef17020c9406d808f012e2d7a06dc0d118c231f47348c6a81a30db430b859112a6001c5b7409190ee08ac4474065882a09542b4841f07de2e04192806516322c9c0ca838e80cb1c6c0d1809117b62edc5c88be117c62d745ea80a90756023c34b4017806a00141e58375082a097c28985090a1e073427a82550ad2107c1f7834f00ca0d8c1208013091a005c06880db001628e408a894e81b702545f48bb917262fb45f58bef02f229fa04ac09706ae170c2e385910c36254c01d859f004a0db463040178e36005c0488365001628e200bcbdb176e2e445f08bd916ba2f7c00b8bdc8123025c1ab85c30b22254c01d802516c9019639e87250df61b74355870b0e6500c601a850f000a00c402ec25f01220f2a018c005006a142428983db039a02f406d850f0b6a15a469c81c918b213d412a8b6b0796105420f814d006204dc57a805d001602545a18aed065a019204acae916222c3c196809506d504de09b813f02de0b2c0bc8c5f174e319c5e18333016505be18d8c6118e6091c1ce82f7105d053618d814d06ca2c2c5758b030016356a0a6cc27059630b209fc16f17d904de5b782cb16e903ee0188af500ba03ec0328af716022c3c04a83de81f72bd45748ae715ca2bcc04f83de81b700d40e680bd0a26037a05ec45905c502460728eca80cb024468b405d832206645974005806a0f242488493017a015c0f88cd50a6614b40f4865d04be3a8400f8e0104c61a4454581d10a12144c030818300ca004c57e826501be0a14152827305e20b74002805d05be0e8c30e862701b633b407d8afb16522d0c5768b07162602a40a640fb827e2e6c5dd8c1301662d8206dc8c911a6236c466838907f2340a02ecbf917ae30cc5b18b9f163630646148bbd012e05b407d819500b901960c1801315fa037c13986b9181233b4123809f0aba34a4164858d18e22f14634806501b62f1a08ac31b048e05e41d84111989e31341638b30817b00d42b18493022a07bc12f812504c6007408381d1022214d405e839a822b380401ac11519aa00d40e28115033a04dc13182c5002504de0f881e90a5a335409b845505a500d601a8734838b045466a80350e6a04540f885311e52067409b8012833b04540f881e919aa015c01a82630bda303414a41378a6214b429980350932127c1e4825f04c6072c1d382890011045601a8137022a207c119891c822b067409b811504c6097c0cf81d700ee029c5ce81c485c739241504137833a048c1528137195e0f2a09bc035026d04560ce803504aa11647598114833b00d40ce82e304c6) (ReplayFast.packedGroup 6 0x1a3418c868284570b7c4198391106907fe4dd8653136107d60fa805283c310e426184e9096a042408641dd907e353c42640bb8176127a0e8c8c1119e236447086c3118d0556116883c806f002401b813980a6075a073c49d077d02e609c87591da100de00481d704ba07842618155055a074407381ff0c9e02e401b828303ba193c14a41dd8512258a01bc2350c9e0774115855b0d0608b401b422b8456156c34085e71b4208b441d422b845a1e8a0eec23d19521a0c340861f0bce36842f241d189be3cc46b185291b8502e612e81e102aa039c05c81ff0c9e156c34181d1002502e60ff89c1139a26d40ee80b883ff137c091843318861d820f0c1ff03c209740aa82b71dce08ac12f822d109e21ac592883084bf08b4432422b845a21020ffc25d02aa078415b8ee70455078612e8155056e097c0f08ee70c9e0a6c14141e184be193c12e8155098634f415b826d1dce156c34586470d02179c34485870d0608b401b81e110c500de6738827006e20b20f0c1e103fe20ac3d488550d66217c74481ce806f10ac01b426d898634f477381e10ab61a042f381ff0d16191c3448587045a1e8c412883710761abc41f843d039d097e12e8155056e097c77380e084bf09740aa82b704be193c2ad86831dce16244e68ce71361097e327855b0d12196c24b89c11122270c094842b08d213440ac813907d5055612e815505660adc136838505822a7c12f822d10a61ec442e884f10d61f8c1fc842b03c22d1c32c85e90c6635346d042c18ff627444e789d705262722136c25d02aa0acc15b82c1058a193c2ad868304da08b4169842b05be2d1c2c487d885bf0e2c1c4884285a71624424426d845a20d43eb883304da20ea162c64f0ab61a0c31882c5045a0b462c48846858b2a8454e88391d2a2a5a159c15504ba0ab426f83f50566126c0918761060e2d62160c1550c9e0afe2ad86830d1618c432382bf0abe0e2c4e542bf937a26ec3f58d3f137d0af64e08d7713990ade0918f4682ab00240eb800902a90a2676d828885370a2414acedb045a1f52144c22d0fad0a0e11687dc847b08b43d4415582aa2eac09641d18dce08f20aac25d1756048c0e881550012048c3a8827f0a5a073424e427f824607c2136c42b0d91098e11887f084bf097c4bb853f1305097e2a085431581097600485b084a304a45b1424d84621ec2123c0ef0f9509160a7870702fd07d62748ee307ba385c0aa81f4844b0d8427e40f183ce1d340628087044a03c2120c55104a1075e0eb8999045a203a0e4c1c908bd06b60d684f2847b19343728763138508ce1ae841082df05bc2aa41cd89be0734798422b93be273c4dc89db164a272200ac01302de12545bf8015179e032c5fb420786c20d74414401590d6213c420801510c9081625c84b309da364a0fbcdb5085107d6203825283b301d412982d083af08c411487fa83a3130c0bc41cd997215c20e5c0231e41072613b8206838b02bc0278521094e007a0d3c24d071905f60be89d8834713a42a683dd116215ca0bec9b71db6271a0a5c40107de052a0a6c6630e56192c61d814c827f04fc0be890c833b35d40b0c161018905f609f817c82c302140b08f00825b1d0c09686ba832b3664761851482372c3408d8be683230e5c2a4417f88761bc20bec2310f9905e6775817e82df05bc554828b051e2a320b7c28d051e29f20a4c6e302921c3a035ca8900d505360fa872c827f08cc117880e825b194c386411b858e2fa2083c08500e60762080c0e317950206550828b15050146566828f15490106146828f14f1002600483c50009002600283c7001100d6367836e8037012c028806f00fa0e0a004c70304c600d41318081003610b402081011ada002469c810706350106025805103e6010418d8db51655041e1388b2b057a048c6f540099ada00140f881e9117a007c15b851b0636028c00441018036001415c82e703de1474783401b84c6006c080812d0009040600d8101093a02041df80050a9e041c0f7801b0202127404080050b9604fc1a282631bd6146c08d413f8b960e5c38483c104c634e4795831a820f006c080800519aa07c4299852d1d420f04131810703961d041ea4107893a3034207401b803601bc03e81f3008219746da8f0f093e0a8408d4101800a154c080816f03e2097409f8107029a121c284826282df00142a98c7f0a62098c12f8509048904060028553010205bc09f8121020e0404722416f83e231fc141849e827f07bc1b740fb83de053a040c703000a0f1c04040db975a316c0fb8c2c8103098c06d813f000a02040f780fb02de36b4240817882df05f400240fb83de03ec0918dad090103ee15280fa8103127466a8191010205ba06dc263027e00140ca80db03de04840918dad06dd036e00281f119aa065406d82b9053a0f3c6b3804081b700140ca81f10a6610c406d825e832b04fc24f8195002506660f9852e832b0a9409f837d04d906460f88c0d03d217b20bec11d1cf21e3a0bccdeb1c920af20b7c37d054a004c19180d1191d04fe381813e829b154c28e848a827f098c01ac1d1000a073401a807e826f0c346f7412d83a201fa08ac395184103ee24d837d0235036e2a982fb07810346068835b06c222fa068c8d506ba22ea03dc51d093101ae53b8a3b06be298a032c1090f6e3a7a02ec0d11635))) (q (ReplayFast.packedGroup 6 0x5161fc863e827f045c16741398a9638e4092c1e5024a3d52097c28f025d04ce1b084190ce613e2097c2ab0a7e3394677862307ee196c0978570821b15440864103888a29ec148810280d701ac56b828714ed04be2688dd2825b130c6c08b7c824b19bc106410d84920822080cb9902022e32025c04b0309040e1468a4481e30aac496407f888a01fa073c10f0bb902060f38080818f065c00240bb87920012057ce270009027e04f8cc881030134063407f851a004a020c041010101966a18bb280ab063412b85e2809705e4031807502c900d62ac8004802f2cd46014005800a07ac002870303ca005c03285571d7a015437f84030616138c6a38131081201fc15684c90aee160c1fa8035009e012c6dc801305420ee41778513054e1c5203fc5570dfe015c03f8471076a1bda03fc4e306160e840924055802e015400281e50aa2093c6d1820c802f001438181e500fe01942ab8d47026602bc2bb804f1b6a36dc267801680cb00140578055024601fc08e858302261c0c0328d3303ae1c0435d8f530e2902be00287030b6101fe002855100ca01543378f5480cb00142a883d880ab015c002401d885216aa00bc12d03ad002e0398dec800b002c2a7800503ce07cc00b801d072a10241e0814f0a5d007600281e7044e005c00e800b0a9e00140f381f30212056c0ab81531bc2007c02985750486384c384814f04ee10d41e081e319aa05d40b981770ad20fd418d8379092e019200bc0051bc202ec00281e7002e002c2a781f300fe0e542908534802f0014005854f03ce07cc66a81030aea005a00ec3c5001700146f083cb000a07cc0738155001604741cc877b02260154029801d03ce1d7469e8ee702f6090c24b8c57015d039e02a80ba815f238446088d9118e232c2258dd480ab00740058005015e130c20680550b0902be005840d027e02bc25e8155000a1dec00e812f003a0532057c13f003a00140aa877b029a15340784055800a079c0f98ee10a42088c25c80af0ad60f8a00ec01d00a60554091813e803b00140aa8121001607cc0a583ca802b15ac383400b802a00740054015800a079c113810903e60054073854d00aa07b40aa8345094a053c383849f02fd039e00a800503ce089c084849700aa056c0298cd502e6019662b813880ab005400281e7044e039c02a806481cf37240024015800a079c073854d028a0052073c005001607cc07340f1887213a4086401d9e660f2a005c00503ce07cc005801d044e054c0ae82ad0bd61bfc31a80f107e9057600281e70016153400e81450546089c08481f302aa0574122834482bb0014005801d03ce15340a2849e82ab33540024145899a048c21881c880570abc6d9401d801600140f38227021215340f9851d0a6a0e6c00e814f0056067200ac54d000a079c0f983e90862005429a82751b2e2d640ce412f893e2fea032c1e703390056002877b03ce04840ce806517f5002e00281e70016089c084815b00a6005415684c907ea0ecc152849b002606540b78c8b062605540b08c8d0676139466d40f1899215b42b7812e802b002c00281e7044e056c02981530212057424b814502c2079c11380f1043e0a9400a41619dd23b243a5415d899a048c0fb845c82ab395c1558ac715222b820a2c8e103a2238c26988dc82730934453400b800a055400583f502c23352005c00503ce089c005819d00ab040c66a400b800a079c113810900ce05540f98d6f097a137c0ae85210016007c25981af1a2a074c1c9870704e6330c1bd853719aa044c09c814500aa037c411405581be28ec4b0892114e20154128414581be22da09cc1450272037c44a416183ce35bc03f8ce3020605820a2c55b0d1217540a282170252198a005c4df097a110c28c8b8b06e6108400581a71ac50556002813f03ce089c08481d502aa127462b41558f06193c09cc6850c3e08bc43d8d7110f102ee029813e80ff079c113407189da13ac0454005800a01c405d8ebd0cba01fc03983c2817704e403880050a9e073479e80bb034a1b62070c4bd1b5502ee03880050a9e073479e84df033e069474f86cc80e300240eb8071000a153c029843909d2068c2458c0f1d3e1d8405d80e1034a094c03981db02aa0edc75a415582463ca4184862881c30ae427487890872153c0fd83bd098102ee15c84e91d4901c60eb80530b620adc11f8ca90d061aec3a186e501b900de11482310f35001601b825d000a1bfc2f584e3055a03a4038800904a501c62648075038e06942ff818106221462002c0050012075a002c03704ba00140aa8ee700e21a9c2ad868303ba08b40be4071806e097400280bb02aa3b9c0fa807101c208b40fe407180a6095429e855b0d121a2c2c38647039e0784116823d00e2194c1c4882680e3209441b875f00e23cda0f0c55b0d12161c0ff8d770f0e111a0e7c68b0c8e1a242c381e1045a215435986b1039e20aa0f0c6830c3e27046b889cc82ab00dc12e800503ea02ec0f0815504be08b411587df0fb214ec2ad851f0d05097e12f893e82ab078429e855b0d0609b4116822b0a3e05542c4884a84db14f415f425f927224f449d82930f9d07860f0897b12f21f744b4829312dd078629e82bd045a0b4441c40bb806e15340f0825c800b3a4c002805300cb13a405d8065166507d601b825d001207d211ec53d0ab6) (q (ReplayFast.packedGroup 6 0xcac049808d022a16342cb86370c360d9c1788eb7198504560498952820b003c616832b0126041430b86150b2217d43038115183e028c0df8b62822b063c0c48b1b186230cc049800f185a3c6c613802505e600f41348ef3052e050c01541058126003c616808d06ce0bd41798b63184e028c60f818f020900be0078c2d185e0cac049802f16c6028c58d8c1f022a02840718c33186230ac78d81cd184d045658d8bd7001e30b4049808d0001038e049800f185a02341b382f101c5000601686170c2616440a880010075038e6618093001e30b40508c33186211d42578115058500be0078c2d185e0cac049808d00ee010c5cf802f01c6168c2d686130be20d9c17882f905ea309c6158cc3079a0fec1d28b9c820b30cc78d8c30816b00e461540939862024c0078077016a11d40fa40b5812601dc05a8105184e32f423c8570820b003c0538c2c816b003c61680931946309c053c2cb1635024e007805c80b709cc1a382e9053e3064250845902d22fe200fc1b501ed003e04680a7014a307c5b18bd71636010c010802d003e30cc0078eaf00762ecc5fc81051cc2141c02d8c290d8e07fc22c85cd0b3630640f6818918560cbc2d2405b803e30cc0538c1f163602945b1800f176639842838eaf17f201bc0e884750bfa127424c827d0321003e00f8c3317ae02945b180a7183e023403b807500de16342c785910c0a166c0078105016a30bc02d8093184e30c428384750bfa35b427982651856128417b833105b1024e65f82710d3a3c6c23f8755076e15fa02dcb1b005a008402186c702ba02740498c31184a306402d8bf91abe032c6ce8bbc80b707ac22c82f119f6059c02d40b59636008421180b50d8e30c4283837d05e2083c02d8bf902ce05ac22c8cfb183102d61dc81d1186100e606583051779003e00f8c3317ae02945b180a700de041401c800f1856062c6178ca30772309c0e882f718ae004c0ac88a8801f029c60f80a516c62f5c58d801f1866041401c8b9f0b1e17242c68d1f004201dc03782790b6a17f466e83a5076e315c05a800f0afe04645fc418b97ae007c6198105011a029c60f80a516c62c6c2c985c50b1a00b40398f17031a06246128c19031603cc0658d9b1779062e0538c1f04b22f5a082c0d901ae30bc07dc56f184900e661485930b8a163468f801f18662c6c0168bd7014a2d8c0538c1f011a03ec197815d185604141d28b9f00721d9c5de4105884615bc0958c25177a095c2de40fb8b1a010c04e8c250ade30bc075c1c7173d007e58d80a516c60084046818b01f61b1c01d80fb18520cdc00f8c2f014e307c0c78b1b005a02945b1804317ae02342c680eb0b46034c5de40fb803e30bc0c58c27014e307c0c78b1b005a02945b1802117ae01dc03983b91af60aec19f85b508c609941e68c2b06660bdc24482d7177a182c30680eb0c7616845d984d903722dea00fcbd701b202945b18b1b067202340538c1f031e062c01687710b2230c40df86c703fa01bc0fb83b70776041407d801e83ef177c761827b03de335a0dfc953163503ae2c680a7183e063c58d802d014a2d8c0218bd7011a03ac0fc85a281d7023405380a516c62f5c0c58c2701d601dc039807500de0cdc1998c29185609e438283e106ee002c66e83bd0afd03ae2ca85810b1e166c2c88c1f031e2c6c016813d17f2083c6af817105ee032c0df8c2b177a03ac3b88767067230ba0c5c1f718520cdc0538c1f031e2c6c01680a516c60084021808d03f616942cd81fd031607fe0108e6108b20a84724816700b60bc40f541fd80862c6c010813d031507ee5eb81f981aa2e7a0fbc0a7183e063c58d80a516c600840218bd7011a01dc03782710d3a337465183b7185e0ce406c818b0afe04f20facb1b185a01741658cbd184d04d62a28c4b197215ca096c0050a8a130c611813509d2140c6008573025a321c0e9838c83472fa406a8ba8823f37fc08f410b909a0aac43441098a8a15c42b9810b1be6126421c81091932068c0b088b91b92043c2f041ed85fe0a920f5c4590549078e13482f71b16166402c41598852116a086c0af000903e62a3815a815f004c2a2815b001227dc45a80f9135602bc0f38545002629bc66a8df30226048c2298da3123e14d408681b7070e257c64f8a49073e187c2e940f9801203e2084c4c31dc60424109412d82b204b400f41e182ae289c44f81b9120900fe04b803e83bb00cc024832f0b4d076e513886301de2b320ebce2d19bd074e03a807304a5074623a8d98839f021c03980850a263c42049c0930c05064618081ef0321073619382f30cf1072604081f08193087406441c79a3e17dc1d583351e0607e20ddc0250076001c04b8bde835b38a408241a5810a06920d5c1ab037a06e447e41ab924606dc50741a79b12067c0d2c07303b505ee0bd879f1431065e3db81968347373c2da8c98832f33cc4588c4a832b0c8c63041859ea20cfc108417f80e617420bec07519a105ee0de87b282f308bc43b413b827606ac679417796e22bb41638b6e82e72c1c5e482c9178905be5b88aed05922dd20b2cd791b3215c20b0c34d0b5105766148335185d05260a4879282b7123c2b2415782ae06dc67e415790fe06ec46b41558246015a09cc13900ad054e1ad8280829b06b4625414b9142225c1258898823f133421b811f08bd) (ReplayFast.packedGroup 6 0x2fe407f80231d7e077c2c6858f1bb217dc30280fd0cd215ec21780a907a60b6a01cc4931be5007e1be84931861006600a8c2900020e9458d801917ae2e7c0018c2d06fa3af41bf4019874a00546148b1b003230b41e38b9f17ae003658d830f16c60bfc615800d18620cbc135808f06060bc400f82b508c600e45d980d50b1a0aa468f86050ce202dc16c80ab015a150421784d7172d00e624e849b0a26033200fcb1b011e008417885f90b36199c02c8167019602f40e48bbc80330e9400a8c2901ae2f5a00ac019002a2caa00cc271053a2cac00c804f00fa3bb43c78c19057630c4247800906e207cc2ab80530291005613883cf060207c2007c17100c900360b189528003007c5b18b1b005a028c60f800d185e2f5c06c800f185a105c00a832b0002024c0468073007a306401c816702ea04f401f80550b1a164c2cb8c250b8a186c06480f70cea2ef40da8692807b00b406c84170656011c0c4806d0c06027c2e2859101ee06f401f4039803e2d8c58d802d0146307c0068c2f17ae03640078c2d082e0cac00085310a5a14cc0468075021e057c110821b177a309402282571d61007e0068c2f17ae03640078c2d082e0cac049808d003e0d9c30c85c501ea2f5c00a80730196017a00fc00f185a0be46138015001e30b403b82f105ea176c6154015879a005400f8bbd00722d8c0658bd6807300340008533003e0f9c1f8856707da01bc03381ef03ce0f3c0f482e50095007e0bf8000802b2f5c0068c2f01b2003c6168417011a03d40068c2f01b2003c6168417065616fc31b83fc801b024c007808d012a2f5c0fc800d184e2c6c0dd858d0b2616e42e2801f177a005407a841500160f3405f80a9173d00560068c270126003c58d81bb0b2e186c2c985c5012a2f5c0fc8c2d011a00545b180a3183e00e40058415014203dc0348c32807300545b18001001a309c02d8093001e2c6c0dd858d0c0a30b403783cd0d3630ac13c83ce803f00346138093001e2c6c0dd858d0c0a30b403980c50ece030200ac00d184e024c0078b1b037616343028bd7185a01cc0658039177a30ac06283cd0d35003658d8bd7173e03540168001001e30b40468ca318520ca400680a3183e00542c886031832043c00f804907a230aa00fcbd7194630a400680a3183e00b45cf80d5001e30b419480150b22007c01e40158002003c61681ef0029007e5eb8ca3185200340518c1f001e30b4194802d012602742c68015003e02d2060c3cd0d3630aa05acb1b0126254c01f8b630146315a04acbd71636003c61683b901c630a2034c25701f5017e0628bbc803f116400940018002007c614805f17ae00365b18b1b0042003c61683290126023400680e30b3a16ec2e186090c2e01a4613809506ce049c17882f5177a3ae46154095801e30b4046841500160f3404a82f518560f845de80cb01a603cc11480c0812b023403980590dd602d2034c0cf0431017e00f8c290002003c61680a300b6309c0348015186207ac02f80bc80d3003c6168001003e30a402d8c270652024c046858d0b2a165c2c0861b012a0db40348c3081c70e9406bc003173d01a65eb80a3183e003c61683290066024c046810d00d230942b78c3301ae30ac78e8459006a124c73640d7831e00cc5e380ed0ede004c066c45902790256000801f17ae028c60f800f185a30a41948033012613dc61980fb00d308d412b809d04b61c4a02dcbd70146307c58d800f185a30a419480330126023403b8075004a2c2401d84630b1a165c2c886050c36016c27a84f7186615bc2798c250942035c0c98ef3183212c4615405b801e30b42fb8b8f074a2f5c0518c1f065200cc049808d06d20db4615841502562ef402280d3013a00f678f8c250ade30ca00fc00100ee30c41dc80cd1af1000600f8000805f0eec1db841a803f003c6168c2f082e2f5a000cc2f00022d8c5eb8b1b01b2003c616832b0126023403b800d0c2e18e41b382f105ea0be46158c271d6e176a006c0930b22254a000c02f185200cc6178093001e30b40518c1f17ae00046158049001a30cc0c784f7013d0036615826b17ae028c60f8b1b0066003c6168c2f0126134400f800d184d007e1958025039a0bcc3ba86170c2a2efc0a185f50c0e062414b802b1de50036615804917ae03640518c1f163600cc0078c2d012601dc03a800d1832062433d809f08c613d427981c1002500366158bd70146307c0078c2d001a00540ba8cfb08b230c200acb1b027a072c5fc400d81b200cc0078c2d0656024c046858d0b26165c78b85c50c36007c1b6400197ae03640518c1f0066003c616832b01260234000858d0b2e16442fb861b0c0600541b380a1183209941788347186500065eb80d90146307c019800f185a0cac049808d00020d9c1b680a105e213d46188c33007a30640c48603001a17ec00a403d868e02543a4400d8146307c019808d00ee003413385a5184e34d402d40158126003c616832b05620eac5cf400197ae2c6c0078c2d0126023400080a3183e01dc0c6818f031230946198c19096200f400a82e8807b028c60f81891832063c6198b1b001e00f4616402f801e30b4617832b005e0414615827900d22d8c0518b1b183e063c0c480e31866306430b83470b2200f602f83091dfe309c09e803c80d330bc0178b1b020a30ac034800f185a)))) (q (q (ReplayFast.packedGroup 6 0x28ac1558c4f167204940a18c06802f005c085805301de2f940bd81b701e1014e56882ab156d013e1238928802f313c5f48043036e091a008c021006200140048047002e013c07c805311d200444964053804200142a283c7001200c400b81d5009e03e40b28047021a37cc02c894d00a6015202cc031002203e400481d5021a00c451581b700b2335422c811080b303e4515822913b901560db8c4e80a726041558974809f005c0028021021a00c400483c70076012c029804f194d014e1178924809f0e24117892b1a4224ba025c021000a37cc24c83c709d2042201dca0f1432242c09f8a26802f0014010810d001237cc1e380171442283c50c838900761264513802f1a4228b201dc37101f228040a98a2a802f0014004804700420f1c2a2804f06e203e413f8123099a37c408f8d6702ca14cc29881e707ea012c1e8803b07da07142b78031027a043400a80170fc208dc3fc404f800a00240108df3093200bc023810d0062151402781e703e633540cc85cb0226047428e814f0682122c06f822709a2046c3c5814703b6011401586da809f00840048996804f0104013404d804a04340dc8e1480930a3c0224047808e0012003c00704de2cf2023cdf3032e1dec66a4043837a06dc494403f9c1221f201ec54505a900ee3508a8b0ef1009e0218f38804300142a28df30926009c01f802100121d0a013c03b06a2001401380df000a31542a2803c8043001462a8545004200f61e38164804300146f9849318aa1514004803d007e008c0238049027604f4010404980760d440028545001237cc249803f0046011c07082a505c6172c15680e70759008e0f285ca804300142a28df3092600f401f82a5098e008401d835118aa009c07082a5000a15142e581ef01ce008c2b4823b062a01240b7816d17f90126002854510f62204097887e808f1424679819f026900f6002803b06a2037c013403b800a04e400285451be6124c01e850719e60f1c62580e9067e1434004804718aa04ec2118d7b07ee144c01384f500923994046856907ae013401d8045012201fc1458968809b2bf408886cb023600040c7804d06460104094810314f62a9c511803310bd013662e8ba718be119418e4049800a37cc01e8507189633cc07483c71b960cfa023c03f054a0b7415040458222010e0008141166d00f6002802718aa00f41e3818301bd00fe0f385ca807b001462a82011be6124c2a28c6b05420a942e58273167a0bc426381e5010231cc003856917920cbc5d68bed062a02cc5ba403b910a2224443863f111500e644180ef0f3100d645080ef0f5500c60048031114900ce300828b0dc100c611887ae805f3bec096402d8a660672012c013004a002444a8cd50452223a012c009004a2252013c039002500960918178804700c4589401580121e2c0d2819b0162030c00a401f8012007a010c3c70009007e1318990803300046348b3918da313c62e81a300920cc40128098802b33b40b780cb02e500460948000801b07940aa854b0b9604e402b811d078e0ffc092820b18c606a46f982490026090423b80df06a60df4773833e800f02e400040038012281c11888368003003400a80190002000c58d801116c600840478043005a003420a8007185a1094211833d17ae30bc06c801f18560cc413482f700462ef4026802f06ae00cc304860d0b22168401385ac8067095461582d7079a03140728c2504ae307c66c8106805f023c0108023177a013417b80d9005a00042e185c10b7e16442cd8d9f004f2ecc7a08187036230c404581cf183d008e06581e2800f003458d800706560c9c6178ed31855006600c8c2b003f003400183c50b69006600c8c2d163600341938007002b005461340198002000c006833d0702070a008c0030002018c1f98ccd00c100360018b1b082a30a40068c2d00ba0ca404d8007184e004417883670c2e16444a98b63062e32b2008c007184e026c00184150002018c14e8b6304e6254c615859705ea3c4a006cc290006108c5eb8c2f0022309c1e48b9f075600341528c3108aa070a008c00317ae108c6178b1b012e30a41638025007603ac2c640078006105400880071a9219e2008c00105e20be40318b6280072f5c0088003184e006401180a70d8e007c6188c2d09220f1c76140198006309c00082f100c62d8c17c80191859008e00883c71636025c0018c270a8a004c222815b0da205941338c288033000417882f71c3a05f42548c2a80230044004803504c100460088bd7173e2c6c04b83cb074a000c6138001014e1b1c6188c2d067a0ee428385130d1e00bc6178c33183e0ce40c786df01022ef2008c003184e2c6c0128bd7012e2e7c1e583a5003e00ec2c6858f1a3e17cc7778671002202b400c84450da20a64178839f06fa1894616868b195201aa00fc003184e000405386c7197630b200cc49f1861000e00f8137003e0bc400c8bd7173e035458d8015185230b402e8003075630bc0098c29185a0ca404b83cb007202bc6f98459091e158c5fc8ebf0b1a163c2c885f70c0a166c0118c2b1ad204ac5b180271779008e13581dd1d5a0b640c384d5094230cc2b78ec6803f2c6c00c8bd7012e2e7c1e58015185200cc142829d054a09941398c2b00920cbc00f8c2d00ba000c1d583af075200e425583a30c3a18bc6f981eb0ac6) (q (ReplayFast.packedGroup 5 0x11b42788387011a000406f837d0d323b9c1138147003200ac79288d08033228c3d680ef11a5000666a81e700020d0408e81d501be0d440198ba30cd6187c01c400195fa075c06281ad033a089c36a81671d92037c022837d05e204440d9800102ee0064080814100521a1c19a8b3e803b001466a81f3018e079c1e38df303a21344006801100121514010844501f211640918457060210a4090801d03aa15a41328535005a0fd41c3807105e202340188035009a31343688b30806b002409181d508b20f1c06f8351006600d401cc39f0356044201ac6230c3e161c32084ff1c2210640bd81bd07f22402019c003073e188c2c384ff0372010c4814031804a037c1a88031113a08bc43e4031806a00c407788971132051444d40318f4a1e8c0a287a6801f00142a283c70022003400480471be6312c0e880210ef2069c1088f5101ca00c403c81f1001e114c03d4031801214cc0f481ef027a009406f83d107da007c1b0803101de1e943d187a7059a35c2018c89909ce2ed444d401f803e08a444e402f80722222007c005004200242a282111ea2021c03c8779034e0f1c6f98c4b03a207c400780df002603e40918457060205343838204801f00146f9800f03d5009e1b0802701a100360028009001a004c6f9802f08b2335406e402f801a004c01080091ace07540268be4802f07840998003009200fa007c0051be6151422c80bd0b96012c2678ccd03ce039c18a8180801b0014006800f1be63c6c6518c4a801f00340028009078e37cc2a28021001e008c15282a104ee079c16e818519d9003e004845917a633b41be878b061e0bc45f28b0d16be050c007400d800a0f1c2a2800d02ca046a006c00d000a37cc247801703ce00bc23a811a805f00440028009004233cc62581d3034e332c5f98bec802f001400483c700421514017801703e204741ff811a805f00145f38011078e1514147800306c22fb42bc811a801b00146f9848f001215140108be7005e0a3c006889704621e8a017c009002e013c00d86b50ee61c743a380330ea5005e0ea81e117c9004600280091be615140108031021a004400b848f004600bc5f3800d051e1e14027803b144d013e0f28577029e046a01dc1d502ae2f92006c00d03560852017c0051be6005c2478009078e00840ed802f00762adc077884c807700146f98017091e0024008802103b600bc2a28023021a00c401d81d5009e06dc08b8c4d059e0144077883e80770014004800d002100be0028df3002e123c010810d006200241e38a0f143200ec691802f1459005e0088005004204340188009078e37cc2a2849902ca05540ea80171432) (ReplayFast.packedGroup 4 0x3e40b280010012011c00680111be60084007845908aa114466a813d034e1e2c0ea8cf306e206840038017002a081a00bc00901b9003e22280091ace075409e800b01be01346268c4f1662314c13380970da20bc417c806716d9002e1be8f511996029400d841306420c02001c00107ee00140048047002237cc1e3854500421264009804b001e006400f800b00060d441be878b1dce04f40f78c1d11720e1c29584d1002e08940194003801200740d781d51dce08e4001804118c20d741198083150d007606f813d03de22e2005c0050a8a00240238001004237cc24c801f0032004c1e3800b0826332c00e401f80fa14740b0401d800a00241e38df3010a031c09a81d101bd00660078021000a37cc24c80010012011c1e385450b960a94150853103ce07bc0b082dd027a069401e400f800a004c0108df3093200040048047001a00441e38545005e003c59585cb054a0a8429881e709160b7400f856f030a0d8406d400f800a00240108545002637cc24c8001008e00441e3800f08ea16d4642834919e614ac0a780e903ce104c0d381d30e8a332c0138194801f00140048001078e008406f837d1ea20cfc7738698800300140048047001a00446f983c70a8a008462584d103a2003c0f380c703e63354089801d0932004c02585cb0486))) (q (ReplayFast.packedGroup 2 0x1400480070112021c6fd8e3108160d3406282530ec2079c66a827f19c5001e00283c70a8a000c07c8165000200240108007004a00340058cd516b2037c7a881d91995002e00580de801b00140018df308b200240038025078e03e4010800d06e21a62006ccd5050a034401b814a800f00141e385450006) (q (ReplayFast.packedGroup 1 0x8c00980211be612640f28241078e04c423d847708e2037c6798c4b04060df419f801b0731000e0018001000a03e42a281248007015c000c0030002) (ReplayFast.packedGroup 0 0xbb000a151400081e5041a00142a280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21267 : (runProg 6 (evenMask 217) (s21267,get4 s21267 0) p21267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h64 h74 h76 h84 h90 h94 h100 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u74 Z576 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z585 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z587 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z588 74) 76) 108)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4981 u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1366 u28 28),Z5605,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 Z2430 127),(R Z7520 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3651⟩,⟨⟨(R u71 Z328 71),(R Z5068 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1704 65),Z5723,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R (R (R Z7768 u28 28) u52 52) u92 92),Z2660,Z2660⟩,Z3858⟩,⟨⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,(R (R Z6764 u68 68) u80 80),Z1952,Z1952⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4388⟩,⟨⟨(R Z1126 u94 94),Z5500,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u100 100),Z7016,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3326,Z4680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4999 u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1490,Z5635,Z1490,Z1490⟩,⟨Z2482,Z7582,Z2482,Z2482⟩,Z3710⟩,⟨⟨(R u7 Z344 7),(R Z5122 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5768 u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,Z2719,Z3967⟩,⟨⟨(R u90 Z899 90),(R Z5256 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1975,(R Z6813 u68 68),Z1975,Z1975⟩,(R u57 Z2941 57),Z4456⟩,⟨⟨(R u71 Z1165 71),(R Z5524 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7221 u75 75),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3380,(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5019 u78 78) u106 106),Z194,Z194⟩,⟨Z1585,(R (R Z5665 u100 100) u106 106),Z1585,Z1585⟩,⟨(R u121 Z2551 121),(R (R Z7647 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩,⟨⟨Z623,(R Z5146 u84 84),Z623,Z623⟩,⟨(R Z1816 u100 100),Z5809,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 Z2806 126),(R Z4154 u84 84)⟩,⟨⟨Z976,Z5425,Z976,Z976⟩,⟨(R u71 Z2013 71),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3033 57),(R Z4506 u100 100)⟩,⟨⟨Z1205,(R Z5545 u106 106),Z1205,Z1205⟩,⟨(R Z2241 u75 75),Z7347,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3470,(R Z4929 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z5043 u78 78),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5690 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2612 u122 122),(R (R Z7743 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R Z5188 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1909,Z5864,Z1909,Z1909⟩,Z2854,Z4242⟩,⟨⟨Z1072,(R Z5452 u100 100),Z1072,Z1072⟩,⟨Z2047,(R (R Z6949 u28 28) u92 92),Z2047,Z2047⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4598⟩,⟨⟨(R u57 Z1248 57),Z5581,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z7420 u80 80),Z2336,Z2336⟩,Z3546,(R Z4963 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4986 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1389 u92 92),(R Z5611 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 Z2439 127),(R (R Z7525 u28 28) u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3665⟩,⟨⟨(R u71 Z332 71),(R Z5095 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1720,Z5736,Z1720,Z1720⟩,⟨Z2664,Z7800,Z2664,Z2664⟩,Z3862⟩,⟨⟨(R u65 Z849 65),Z5243,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z6773 u68 68),Z1957,Z1957⟩,Z2911,Z4404⟩,⟨⟨(R u7 Z1132 7),Z5510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z7030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337,Z4696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5005 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5643,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2507,(R (R Z7590 u28 28) u92 92),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u1 Z398 1),(R (R Z5127 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1771,(R Z5777 u106 106),Z1771,Z1771⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4075 u78 78) u100 100)⟩,⟨⟨Z926,Z5295,Z926,Z926⟩,⟨(R u7 Z1984 7),(R (R (R Z6819 u28 28) u68 68) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z1172 71),(R Z5528 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R (R (R Z7250 u28 28) u75 75) u92 92),Z2204,Z2204⟩,Z3386,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5024 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u127 Z1592 127),(R (R Z5669 u100 100) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7672,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z651 u73 73),(R Z5161 u84 84),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1825,Z5832,Z1825,Z1825⟩,(R u126 Z2813 126),(R Z4170 u84 84)⟩,⟨⟨Z1032,Z5437,Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z6860 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3047 121),Z4534⟩,⟨⟨Z1217,(R Z5549 u106 106),Z1217,Z1217⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z7357 u28 28) u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3489,(R Z4933 u78 78)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5048 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1666 1),(R Z5695 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R (R Z7748 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),Z5219,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1920,(R (R Z6716 u68 68) u80 80),Z1920,Z1920⟩,(R u127 Z2862 127),Z4334⟩,⟨⟨Z1077,(R Z5467 u106 106),Z1077,Z1077⟩,⟨Z2053,(R (R Z6972 u28 28) u92 92),Z2053,Z2053⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4614⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5588 u100 100) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2345 u125 125),(R (R (R Z7446 u28 28) u80 80) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3574,(R Z4968 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4991 u78 78) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1447,Z5617,Z1447,Z1447⟩,⟨(R u127 Z2446 127),Z7539,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3675⟩,⟨⟨(R u7 Z336 7),(R (R Z5105 u84 84) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨Z2697,(R Z7815 u52 52),Z2697,Z2697⟩,Z3868⟩,⟨⟨(R u65 Z856 65),(R (R Z5248 u100 100) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1965,(R (R Z6792 u68 68) u80 80),Z1965,Z1965⟩,Z2920,(R Z4422 u100 100)⟩,⟨⟨(R u7 Z1141 7),Z5514,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z7189 u75 75) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,Z4712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5010 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5653 u100 100) u106 106),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2535 121),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z512,(R (R Z5132 u84 84) u100 100),Z512,Z512⟩,⟨Z1787,(R Z5784 u106 106),Z1787,Z1787⟩,Z2761,(R Z4097 u78 78)⟩,⟨⟨Z958,Z5308,Z958,Z958⟩,⟨(R u7 Z1992 7),(R (R (R Z6829 u28 28) u68 68) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121),(R Z4482 u100 100)⟩,⟨⟨Z1183,Z5533,Z1183,Z1183⟩,⟨(R Z2210 u44 44),(R Z7259 u75 75),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3425,(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5032 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u127 Z1598 127),(R Z5676 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2589,(R (R Z7691 u28 28) u92 92),Z2589,Z2589⟩,Z3780⟩,⟨⟨Z705,(R Z5172 u84 84),Z705,Z705⟩,⟨Z1873,Z5844,Z1873,Z1873⟩,Z2825,(R Z4178 u84 84)⟩,⟨⟨Z1049,(R (R Z5444 u100 100) u106 106),Z1049,Z1049⟩,⟨Z2030,(R (R Z6872 u52 52) u68 68),Z2030,Z2030⟩,(R u127 (R u121 Z3057 121) 127),(R Z4566 u106 106)⟩,⟨⟨Z1228,Z5564,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z7378,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505,(R Z4953 u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5054 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1689 65),(R Z5700 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R (R Z7753 u28 28) u92 92),Z2643,Z2643⟩,Z3830⟩,⟨⟨Z778,Z5230,Z778,Z778⟩,⟨Z1924,(R Z6725 u68 68),Z1924,Z1924⟩,(R u127 Z2869 127),Z4356⟩,⟨⟨Z1088,Z5476,Z1088,Z1088⟩,⟨Z2059,(R (R Z6994 u28 28) u92 92),Z2059,Z2059⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4650⟩,⟨⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5592 u100 100),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613,(R Z4972 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4995 u78 78) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1461,Z5622,Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7568 u28 28) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3692⟩,⟨⟨(R u7 Z340 7),(R Z5118 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1736,(R Z5757 u106 106),Z1736,Z1736⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7825 u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R Z3927 u100 100)⟩,⟨⟨(R Z885 u26 26),(R Z5252 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1971,(R Z6806 u68 68),Z1971,Z1971⟩,(R Z2928 u128 128),Z4440⟩,⟨⟨(R u7 Z1148 7),Z5519,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z7199 u75 75) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372,(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5015 u78 78) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1574,(R Z5659 u100 100),Z1574,Z1574⟩,⟨(R u121 Z2544 121),(R (R Z7633 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3753⟩,⟨⟨Z519,(R (R Z5138 u84 84) u106 106),Z519,Z519⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,(R Z2770 u125 125),(R Z4136 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5421 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),(R (R (R Z6841 u28 28) u68 68) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R Z4494 u100 100)⟩,⟨⟨Z1195,Z5540,Z1195,Z1195⟩,⟨(R u108 Z2220 108),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3441,(R (R Z4925 u78 78) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5038 u78 78),Z269,Z269⟩,⟨(R u30 Z1620 30),(R Z5683 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2602,(R (R Z7735 u28 28) u92 92),Z2602,Z2602⟩,Z3787⟩,⟨⟨(R u7 Z714 7),(R Z5181 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,(R Z2850 u63 63),Z4200⟩,⟨⟨Z1056,(R Z5448 u100 100),Z1056,Z1056⟩,⟨Z2038,(R Z6911 u75 75),Z2038,Z2038⟩,Z3071,(R Z4578 u106 106)⟩,⟨⟨Z1232,Z5574,Z1232,Z1232⟩,⟨Z2325,(R Z7415 u80 80),Z2325,Z2325⟩,Z3519,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5063 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1698 65),(R Z5710 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R (R Z7760 u28 28) u92 92),Z2647,Z2647⟩,Z3837⟩,⟨⟨(R u1 Z814 1),(R Z5235 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z6751 u68 68) u75 75),Z1937,Z1937⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4374 u100 100)⟩,⟨⟨Z1114,Z5482,Z1114,Z1114⟩,⟨Z2072,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2072,Z2072⟩,(R u127 (R Z3263 u125 125) 127),Z4662⟩,⟨⟨Z1361,(R Z5596 u100 100),Z1361,Z1361⟩,⟨Z2402,(R (R Z7491 u28 28) u92 92),Z2402,Z2402⟩,Z3644,(R Z4976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4982 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1378,(R Z5608 u106 106),Z1378,Z1378⟩,⟨(R u127 Z2433 127),(R (R Z7522 u28 28) u92 92),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3653⟩,⟨⟨(R u71 Z329 71),(R Z5089 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1706,Z5732,Z1706,Z1706⟩,⟨Z2661,(R Z7774 u52 52),Z2661,Z2661⟩,Z3859⟩,⟨⟨(R u65 Z843 65),Z5240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1953,(R Z6766 u68 68),Z1953,Z1953⟩,Z2905,Z4392⟩,⟨⟨(R Z1127 u94 94),Z5501,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u100 100),Z7017,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3327,Z4682⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5000 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5638,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2485 108),(R Z7586 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3712⟩,⟨⟨(R u71 Z363 71),(R Z5123 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5770 u106 106),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2735,(R Z4056 u78 78)⟩,⟨⟨(R u90 Z908 90),(R Z5274 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1976,(R Z6815 u68 68),Z1976,Z1976⟩,(R u57 Z2945 57),(R Z4470 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z5525 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z7232 u75 75),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3382,(R (R (R Z4911 u78 78) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5021 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u127 Z1586 127),(R (R Z5666 u100 100) u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2556,(R (R (R Z7650 u28 28) u52 52) u92 92),Z2556,Z2556⟩,Z3760⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z5151 u84 84) u106 106),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1817,Z5811,Z1817,Z1817⟩,(R u126 Z2807 126),(R Z4162 u84 84)⟩,⟨⟨Z982,(R Z5431 u100 100),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R (R Z6847 u28 28) u68 68) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57),(R Z4514 u106 106)⟩,⟨⟨Z1207,(R Z5546 u106 106),Z1207,Z1207⟩,⟨(R u108 Z2274 108),(R (R Z7354 u28 28) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3471,(R Z4930 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z5044 u78 78),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5691 u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2613,(R (R Z7745 u28 28) u92 92),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R Z5190 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,(R u127 Z2856 127),Z4248⟩,⟨⟨Z1073,(R Z5454 u106 106),Z1073,Z1073⟩,⟨Z2048,(R (R Z6961 u28 28) u92 92),Z2048,Z2048⟩,(R u108 Z3105 108),Z4602⟩,⟨⟨(R u57 Z1250 57),Z5582,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,(R Z7422 u80 80),Z2339,Z2339⟩,Z3548,(R Z4964 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4987 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5612 u106 106),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u127 Z2441 127),(R (R Z7526 u28 28) u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3668⟩,⟨⟨(R u71 Z333 71),(R Z5097 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨Z2665,(R Z7801 u52 52),Z2665,Z2665⟩,Z3863⟩,⟨⟨(R u65 Z851 65),Z5244,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,(R (R Z6780 u68 68) u80 80),Z1961,Z1961⟩,Z2914,Z4408⟩,⟨⟨(R u7 Z1135 7),(R Z5511 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z7175 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339,Z4698⟩⟩,⟨⟨⟨Z88,(R Z5006 u78 78),Z88,Z88⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5644,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2509 57),(R (R Z7591 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1773,(R Z5779 u106 106),Z1773,Z1773⟩,Z2749,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨Z935,Z5300,Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z6823 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121),(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R u71 Z1174 71),(R Z5529 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R (R Z7251 u28 28) u75 75) u92 92),Z2207,Z2207⟩,Z3388,(R (R Z4916 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5025 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u127 Z1594 127),(R (R Z5670 u100 100) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7688 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩,⟨⟨Z654,(R Z5163 u84 84),Z654,Z654⟩,⟨Z1831,Z5839,Z1831,Z1831⟩,(R u126 Z2815 126),(R Z4172 u84 84)⟩,⟨⟨Z1044,Z5439,Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R Z6861 u52 52) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121),Z4542⟩,⟨⟨Z1222,Z5551,Z1222,Z1222⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z7359 u28 28) u92 92),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,Z3498,(R Z4934 u78 78)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5049 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1672 1),(R Z5696 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),(R (R Z7749 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3827⟩,⟨⟨Z761,Z5222,Z761,Z761⟩,⟨Z1921,(R Z6718 u68 68),Z1921,Z1921⟩,(R u127 Z2865 127),Z4342⟩,⟨⟨Z1079,(R Z5468 u106 106),Z1079,Z1079⟩,⟨Z2054,Z6976,Z2054,Z2054⟩,(R u127 Z3255 127),Z4616⟩,⟨⟨(R u121 Z1274 121),(R Z5589 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2346 u125 125),(R (R (R Z7447 u28 28) u80 80) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3579,(R (R Z4969 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1450 30),Z5619,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2449,Z7547,Z2449,Z2449⟩,Z3689⟩,⟨⟨(R u7 Z337 7),(R Z5111 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1731,Z5748,Z1731,Z1731⟩,⟨Z2703,(R Z7817 u52 52),Z2703,Z2703⟩,Z3875⟩,⟨⟨Z864,(R Z5249 u100 100),Z864,Z864⟩,⟨Z1966,(R (R (R Z6796 u28 28) u68 68) u92 92),Z1966,Z1966⟩,Z2923,(R Z4423 u100 100)⟩,⟨⟨(R u7 Z1143 7),Z5515,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3355,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5012 u78 78) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5655 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2538 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨(R Z514 u12 12),(R (R Z5134 u84 84) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1788,Z5794,Z1788,Z1788⟩,(R Z2766 u125 125),(R Z4099 u78 78)⟩,⟨⟨Z961,Z5418,Z961,Z961⟩,⟨(R u7 Z1993 7),(R (R Z6837 u52 52) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121),(R Z4484 u100 100)⟩,⟨⟨Z1189,Z5535,Z1189,Z1189⟩,⟨(R Z2213 u44 44),(R Z7266 u75 75),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3427,(R Z4922 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z5034 u78 78),Z247,Z247⟩,⟨Z1600,(R Z5677 u100 100),Z1600,Z1600⟩,⟨Z2590,(R (R Z7692 u28 28) u92 92),Z2590,Z2590⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R Z5174 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1876,Z5847,Z1876,Z1876⟩,Z2826,(R Z4180 u84 84)⟩,⟨⟨Z1051,(R Z5445 u100 100),Z1051,Z1051⟩,⟨Z2031,(R (R Z6876 u52 52) u68 68),Z2031,Z2031⟩,(R u121 Z3058 121),(R Z4568 u106 106)⟩,⟨⟨(R Z1229 u84 84),Z5568,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7401 u28 28) u80 80) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3509,(R (R Z4954 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5059 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1692 65),(R Z5702 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R (R Z7754 u28 28) u92 92),Z2644,Z2644⟩,Z3831⟩,⟨⟨(R Z779 u12 12),Z5231,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1925,(R Z6726 u68 68),Z1925,Z1925⟩,Z2874,Z4358⟩,⟨⟨Z1103,Z5477,Z1103,Z1103⟩,⟨Z2064,(R (R Z6995 u28 28) u92 92),Z2064,Z2064⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4652⟩,⟨⟨Z1341,(R Z5593 u100 100),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R (R (R Z7452 u28 28) u80 80) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633,(R Z4973 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4996 u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1484,Z5626,Z1484,Z1484⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7570,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3696⟩,⟨⟨(R u7 Z341 7),(R Z5119 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1744,(R Z5759 u106 106),Z1744,Z1744⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7832 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3931⟩,⟨⟨(R Z888 u26 26),(R Z5253 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1972,(R (R (R Z6808 u28 28) u68 68) u92 92),Z1972,Z1972⟩,(R Z2930 u128 128),Z4442⟩,⟨⟨(R u71 Z1158 71),(R Z5521 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R (R Z7205 u28 28) u75 75) u92 92),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,Z3373,(R (R Z4907 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5016 u78 78) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5661 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),Z7637,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z609,(R Z5141 u84 84),Z609,Z609⟩,⟨(R Z1813 u100 100),Z5803,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2771 u125 125),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z968 u84 84),Z5422,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z6842 u28 28) u68 68) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57),(R Z4498 u100 100)⟩,⟨⟨Z1197,(R Z5542 u106 106),Z1197,Z1197⟩,⟨(R u108 Z2223 108),(R (R Z7310 u28 28) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3445,(R Z4926 u78 78)⟩⟩,⟨⟨⟨Z270,(R Z5039 u78 78),Z270,Z270⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5685 u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2607 u122 122),(R (R Z7736 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨(R u7 Z716 7),(R Z5183 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,Z5857,Z1897,Z1897⟩,(R Z2851 u63 63),(R Z4206 u100 100)⟩,⟨⟨Z1058,(R Z5449 u100 100),Z1058,Z1058⟩,⟨Z2041,Z6920,Z2041,Z2041⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4584 u106 106)⟩,⟨⟨(R Z1233 u84 84),Z5575,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2326,(R Z7416 u80 80),Z2326,Z2326⟩,Z3521,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5064 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1700 65),(R Z5712 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R (R Z7761 u28 28) u52 52) u92 92),Z2649,Z2649⟩,Z3839⟩,⟨⟨(R u1 Z817 1),Z5236,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R (R Z6754 u28 28) u68 68) u75 75) u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4376 u100 100)⟩,⟨⟨Z1115,Z5488,Z1115,Z1115⟩,⟨Z2076,Z7003,Z2076,Z2076⟩,Z3319,Z4666⟩,⟨⟨(R Z1362 u28 28),(R Z5598 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2423,(R Z7499 u52 52),Z2423,Z2423⟩,Z3645,(R Z4977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4983 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1385,(R Z5609 u106 106),Z1385,Z1385⟩,⟨(R u127 Z2435 127),(R (R Z7523 u28 28) u92 92),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3661⟩,⟨⟨(R u71 Z330 71),(R (R Z5092 u84 84) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨Z2662,Z7797,Z2662,Z2662⟩,Z3860⟩,⟨⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z6767 u68 68),Z1954,Z1954⟩,Z2908,Z4396⟩,⟨⟨(R Z1128 u94 94),Z5503,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2082 u100 100),Z7022,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3328,Z4684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5002 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5639,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2491 108),(R (R Z7588 u28 28) u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3713⟩,⟨⟨(R u71 Z364 71),(R Z5124 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u106 106),(R Z5771 u106 106),(R (R (R Z1764 u66 66) u100 100) u106 106),(R (R (R Z1764 u66 66) u100 100) u106 106)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4073 u78 78) u100 100)⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5282,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1977,(R (R Z6816 u52 52) u68 68),Z1977,Z1977⟩,(R u57 Z2947 57),(R Z4472 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z5526 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R (R (R Z7238 u28 28) u75 75) u92 92),Z2189,Z2189⟩,Z3384,(R (R Z4912 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5022 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u127 Z1588 127),(R (R Z5667 u100 100) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2560,(R Z7665 u52 52),Z2560,Z2560⟩,Z3761⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z5153 u84 84) u106 106),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1819,Z5812,Z1819,Z1819⟩,(R u126 Z2809 126),(R Z4166 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5432,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R Z6857 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u121 Z3045 121) 127),Z4530⟩,⟨⟨Z1210,(R Z5547 u106 106),Z1210,Z1210⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7355 u28 28) u92 92),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3472,(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z5045 u78 78),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1659,(R Z5693 u100 100),Z1659,Z1659⟩,⟨Z2632,(R (R (R Z7746 u28 28) u52 52) u92 92),Z2632,Z2632⟩,Z3806⟩,⟨⟨(R u71 Z745 71),Z5209,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1914,(R (R Z6714 u68 68) u75 75),Z1914,Z1914⟩,(R u127 Z2859 127),Z4316⟩,⟨⟨Z1075,Z5457,Z1075,Z1075⟩,⟨Z2049,Z6963,Z2049,Z2049⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z4608⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5584,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2342 u125 125),(R (R (R Z7434 u28 28) u80 80) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550,(R Z4966 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4988 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5613 u106 106),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u127 Z2443 127),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3670⟩,⟨⟨Z334,(R Z5102 u84 84),Z334,Z334⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨Z2693,(R Z7806 u52 52),Z2693,Z2693⟩,Z3864⟩,⟨⟨(R u65 Z853 65),Z5245,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1962,(R (R (R (R Z6783 u28 28) u68 68) u80 80) u92 92),Z1962,Z1962⟩,Z2916,Z4412⟩,⟨⟨(R u7 Z1137 7),Z5512,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R (R (R Z7178 u28 28) u75 75) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3351,Z4700⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5007 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5647,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2512 57),(R (R Z7592 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R u1 Z402 1),(R (R Z5130 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1779,(R Z5781 u106 106),Z1779,Z1779⟩,Z2755,(R Z4079 u78 78)⟩,⟨⟨Z938,Z5304,Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R Z6827 u52 52) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u71 Z1175 71),(R Z5530 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2208,(R (R (R Z7252 u28 28) u75 75) u92 92),Z2208,Z2208⟩,Z3390,(R (R Z4917 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5026 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u127 Z1595 127),(R Z5672 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7689 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u30 Z655 30),(R Z5168 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5840,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 Z2816 126),(R Z4174 u84 84)⟩,⟨⟨Z1046,Z5440,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R Z6867 u52 52) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4554 u106 106)⟩,⟨⟨Z1223,Z5553,Z1223,Z1223⟩,⟨Z2295,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2295,Z2295⟩,Z3500,(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5051 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1674 1),(R Z5698 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,(R (R Z7751 u28 28) u92 92),Z2640,Z2640⟩,Z3828⟩,⟨⟨Z768,(R Z5223 u100 100),Z768,Z768⟩,⟨Z1922,(R (R (R Z6721 u28 28) u68 68) u92 92),Z1922,Z1922⟩,(R u127 Z2866 127),Z4348⟩,⟨⟨Z1082,(R Z5469 u106 106),Z1082,Z1082⟩,⟨Z2055,(R (R Z6982 u28 28) u92 92),Z2055,Z2055⟩,(R u127 Z3256 127),Z4622⟩,⟨⟨(R u121 Z1279 121),(R Z5590 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u125 125),(R (R (R Z7448 u28 28) u80 80) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3608,(R Z4970 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4993 u78 78) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1453 30),Z5620,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2454,Z7551,Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u7 Z338 7),(R (R Z5115 u84 84) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1732,Z5750,Z1732,Z1732⟩,⟨(R Z2713 u100 100),Z7818,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3881⟩,⟨⟨Z868,(R Z5250 u100 100),Z868,Z868⟩,⟨Z1968,(R Z6799 u68 68),Z1968,Z1968⟩,(R Z2925 u128 128),(R Z4424 u100 100)⟩,⟨⟨(R u7 Z1145 7),Z5517,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R Z7195 u75 75) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5013 u78 78) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1553,(R Z5657 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7606,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R Z515 u12 12),(R (R Z5135 u84 84) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1791,Z5798,Z1791,Z1791⟩,(R Z2767 u125 125),(R Z4100 u78 78)⟩,⟨⟨(R Z964 u84 84),(R Z5419 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z6839 u28 28) u68 68) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4486 u100 100)⟩,⟨⟨Z1191,Z5536,Z1191,Z1191⟩,⟨(R u108 Z2216 108),(R Z7278 u75 75),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3428,(R Z4923 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z5036 u78 78),Z267,Z267⟩,⟨Z1606,(R Z5681 u100 100),Z1606,Z1606⟩,⟨Z2598,(R (R Z7694 u28 28) u92 92),Z2598,Z2598⟩,Z3784⟩,⟨⟨(R u7 Z710 7),(R Z5175 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,Z2832,(R Z4182 u84 84)⟩,⟨⟨Z1053,(R Z5446 u100 100),Z1053,Z1053⟩,⟨Z2035,(R (R Z6883 u52 52) u68 68),Z2035,Z2035⟩,(R u121 Z3059 121),(R Z4570 u106 106)⟩,⟨⟨(R Z1230 u84 84),Z5569,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7411 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3512,(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5060 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1694 65),(R Z5703 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R (R (R Z7757 u28 28) u52 52) u92 92),Z2645,Z2645⟩,Z3833⟩,⟨⟨(R Z780 u12 12),Z5232,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1928,(R (R Z6748 u68 68) u75 75),Z1928,Z1928⟩,Z2878,Z4360⟩,⟨⟨Z1108,Z5478,Z1108,Z1108⟩,⟨Z2070,(R (R Z6996 u28 28) u92 92),Z2070,Z2070⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4654⟩,⟨⟨Z1355,(R Z5594 u100 100),Z1355,Z1355⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7455 u80 80),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3635,(R Z4974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4997 u78 78) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1485,Z5632,Z1485,Z1485⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7572,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u7 Z342 7),(R Z5120 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z5762 u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7834,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3939⟩,⟨⟨(R u90 Z895 90),(R Z5254 u100 100),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1973,(R Z6811 u68 68),Z1973,Z1973⟩,(R u57 Z2939 57),Z4448⟩,⟨⟨(R u71 Z1161 71),(R (R Z5522 u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7209 u75 75),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3375,(R (R Z4908 u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5017 u78 78) u106 106),Z164,Z164⟩,⟨Z1582,(R (R Z5663 u100 100) u106 106),Z1582,Z1582⟩,⟨(R u121 Z2548 121),(R (R Z7645 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨Z620,(R Z5142 u84 84),Z620,Z620⟩,⟨(R Z1814 u100 100),Z5805,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2800 126),(R Z4146 u84 84)⟩,⟨⟨Z971,Z5423,Z971,Z971⟩,⟨(R u71 Z2010 71),(R (R (R Z6843 u28 28) u68 68) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57),(R Z4500 u100 100)⟩,⟨⟨Z1200,(R Z5543 u106 106),Z1200,Z1200⟩,⟨Z2226,(R (R Z7322 u28 28) u92 92),Z2226,Z2226⟩,Z3446,(R (R Z4927 u78 78) u106 106)⟩⟩,⟨⟨⟨Z271,(R Z5040 u78 78),Z271,Z271⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5688 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2608 u122 122),(R (R Z7741 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3792⟩,⟨⟨(R u7 Z719 7),(R Z5185 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,Z5858,Z1902,Z1902⟩,Z2852,(R Z4208 u100 100)⟩,⟨⟨Z1067,(R Z5450 u100 100),Z1067,Z1067⟩,⟨Z2042,(R Z6933 u80 80),Z2042,Z2042⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4590⟩,⟨⟨(R Z1234 u84 84),Z5578,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2330,(R Z7417 u80 80),Z2330,Z2330⟩,Z3522,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5066 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1701 65),(R Z5715 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z7762 u28 28) u92 92),Z2651,Z2651⟩,Z3840⟩,⟨⟨(R u1 Z821 1),(R Z5237 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6757 u68 68) u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2902 u54 54) u64 64),Z4380⟩,⟨⟨(R Z1123 u94 94),Z5490,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),Z7010,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3321,Z4674⟩,⟨⟨(R Z1363 u28 28),Z5602,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),(R (R Z7502 u28 28) u92 92),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3647,(R (R Z4979 u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4985 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5610 u106 106),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u127 Z2437 127),(R (R Z7524 u28 28) u92 92),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3663⟩,⟨⟨(R u71 Z331 71),(R Z5093 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1718,Z5734,Z1718,Z1718⟩,⟨Z2663,Z7798,Z2663,Z2663⟩,Z3861⟩,⟨⟨(R u65 Z847 65),Z5242,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1955,(R (R (R Z6769 u28 28) u68 68) u92 92),Z1955,Z1955⟩,Z2910,Z4400⟩,⟨⟨Z1129,(R Z5509 u100 100),Z1129,Z1129⟩,⟨Z2083,Z7026,Z2083,Z2083⟩,Z3335,Z4694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5003 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5640,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z7589 u28 28) u92 92),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3716⟩,⟨⟨(R u71 Z370 71),(R Z5125 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1765,(R Z5774 u106 106),Z1765,Z1765⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z922,Z5283,Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z6817 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4473 u100 100) u106 106)⟩,⟨⟨(R u71 Z1171 71),(R Z5527 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,(R (R (R Z7249 u28 28) u75 75) u92 92),Z2202,Z2202⟩,Z3385,(R (R Z4913 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5023 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u127 Z1589 127),(R (R Z5668 u100 100) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7671 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z5155 u84 84) u106 106),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,(R u126 Z2812 126),(R Z4168 u84 84)⟩,⟨⟨Z1023,(R Z5433 u106 106),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6858 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121),Z4532⟩,⟨⟨Z1212,(R Z5548 u106 106),Z1212,Z1212⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7356 u28 28) u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3475,(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z5047 u78 78),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨(R u1 Z1663 1),(R Z5694 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),(R (R Z7747 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5210 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1919,(R Z6715 u68 68),Z1919,Z1919⟩,(R u127 Z2860 127),(R Z4322 u100 100)⟩,⟨⟨Z1076,Z5458,Z1076,Z1076⟩,⟨Z2052,Z6965,Z2052,Z2052⟩,(R u126 Z3207 126),Z4610⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z5587 u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2344 u125 125),(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572,(R (R Z4967 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4989 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5614 u106 106),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u127 Z2444 127),(R (R Z7530 u28 28) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3672⟩,⟨⟨(R u7 Z335 7),(R (R Z5103 u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1726,Z5743,Z1726,Z1726⟩,⟨Z2694,(R Z7810 u52 52),Z2694,Z2694⟩,Z3866⟩,⟨⟨(R u65 Z854 65),(R Z5247 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,(R (R Z6788 u68 68) u80 80),Z1963,Z1963⟩,Z2917,Z4416⟩,⟨⟨(R u7 Z1139 7),Z5513,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R Z7182 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3352,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5008 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5648,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z7594 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨Z509,(R (R Z5131 u84 84) u100 100),Z509,Z509⟩,⟨Z1782,(R Z5783 u106 106),Z1782,Z1782⟩,Z2757,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z940,Z5307,Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z6828 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121),(R Z4478 u100 100)⟩,⟨⟨Z1182,(R Z5532 u106 106),Z1182,Z1182⟩,⟨Z2209,(R (R (R (R Z7255 u28 28) u52 52) u75 75) u92 92),Z2209,Z2209⟩,Z3422,(R (R Z4918 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5027 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u127 Z1597 127),(R Z5673 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2587,(R (R Z7690 u28 28) u92 92),Z2587,Z2587⟩,Z3778⟩,⟨⟨(R u30 Z666 30),(R Z5170 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,(R u126 Z2818 126),(R Z4176 u84 84)⟩,⟨⟨Z1047,(R Z5443 u100 100),Z1047,Z1047⟩,⟨Z2024,(R Z6869 u68 68),Z2024,Z2024⟩,(R u127 (R u121 Z3056 121) 127),(R Z4562 u106 106)⟩,⟨⟨Z1224,Z5557,Z1224,Z1224⟩,⟨Z2310,(R Z7375 u52 52),Z2310,Z2310⟩,Z3501,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5052 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1675 1),(R Z5699 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R (R (R Z7752 u28 28) u52 52) u92 92),Z2642,Z2642⟩,Z3829⟩,⟨⟨Z774,(R Z5225 u106 106),Z774,Z774⟩,⟨Z1923,(R Z6723 u68 68),Z1923,Z1923⟩,(R u127 Z2868 127),Z4352⟩,⟨⟨(R u30 Z1084 30),Z5475,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2058,(R (R Z6993 u28 28) u92 92),Z2058,Z2058⟩,(R u127 Z3257 127),Z4638⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R Z5591 u100 100),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u126 Z2377 126),(R (R (R Z7450 u28 28) u80 80) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609,(R Z4971 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4994 u78 78) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1455 30),Z5621,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2463,Z7560,Z2463,Z2463⟩,Z3691⟩,⟨⟨(R u7 Z339 7),(R (R Z5117 u84 84) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1735,(R Z5755 u106 106),Z1735,Z1735⟩,⟨(R Z2714 u84 84),(R Z7821 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3918⟩,⟨⟨Z877,(R Z5251 u100 100),Z877,Z877⟩,⟨Z1969,(R (R Z6804 u52 52) u68 68),Z1969,Z1969⟩,(R Z2926 u128 128),(R Z4432 u106 106)⟩,⟨⟨(R u7 Z1146 7),Z5518,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z7196 u75 75) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359,(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5014 u78 78) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1554,(R Z5658 u100 100),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z7610 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩,⟨⟨(R Z518 u12 12),(R (R Z5136 u84 84) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1802,Z5799,Z1802,Z1802⟩,(R Z2769 u125 125),(R Z4107 u78 78)⟩,⟨⟨(R Z966 u84 84),Z5420,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z6840 u28 28) u68 68) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,(R Z4490 u100 100)⟩,⟨⟨Z1193,Z5539,Z1193,Z1193⟩,⟨(R u108 Z2217 108),(R Z7294 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3430,(R Z4924 u78 78)⟩⟩,⟨⟨⟨Z268,(R Z5037 u78 78),Z268,Z268⟩,⟨Z1614,(R Z5682 u100 100),Z1614,Z1614⟩,⟨Z2599,(R (R (R Z7695 u28 28) u52 52) u92 92),Z2599,Z2599⟩,Z3786⟩,⟨⟨(R u7 Z713 7),(R Z5180 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,Z5850,Z1893,Z1893⟩,Z2838,(R Z4184 u84 84)⟩,⟨⟨Z1054,(R Z5447 u100 100),Z1054,Z1054⟩,⟨Z2036,(R (R (R Z6907 u28 28) u75 75) u92 92),Z2036,Z2036⟩,(R u121 Z3060 121),(R Z4576 u106 106)⟩,⟨⟨(R Z1231 u84 84),Z5570,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2323,(R (R (R Z7413 u28 28) u80 80) u92 92),Z2323,Z2323⟩,Z3517,(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5061 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1695 65),(R Z5705 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R (R Z7758 u28 28) u92 92),Z2646,Z2646⟩,Z3835⟩,⟨⟨(R Z783 u12 12),Z5233,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1931,(R (R (R Z6749 u68 68) u75 75) u80 80),Z1931,Z1931⟩,Z2888,Z4364⟩,⟨⟨Z1109,Z5479,Z1109,Z1109⟩,⟨Z2071,(R (R Z6998 u28 28) u92 92),Z2071,Z2071⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4660⟩,⟨⟨Z1358,(R Z5595 u100 100),Z1358,Z1358⟩,⟨Z2401,(R (R Z7466 u52 52) u80 80),Z2401,Z2401⟩,Z3642,(R Z4975 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4998 u78 78) u100 100),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1487,Z5634,Z1487,Z1487⟩,⟨(R u108 Z2481 108),(R (R Z7578 u28 28) u92 92),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3708⟩,⟨⟨(R u7 Z343 7),(R Z5121 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5766 u106 106),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R (R Z2718 u84 84) u100 100),Z3947⟩,⟨⟨Z897,(R Z5255 u100 100),Z897,Z897⟩,⟨Z1974,(R Z6812 u68 68),Z1974,Z1974⟩,(R u57 Z2940 57),Z4455⟩,⟨⟨(R u71 Z1163 71),(R Z5523 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R Z7217 u28 28) u75 75) u92 92),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,Z3378,(R (R (R Z4909 u78 78) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5018 u78 78) u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u127 Z1583 127),(R (R Z5664 u100 100) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2550 121),(R (R Z7646 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩,⟨⟨Z621,(R Z5145 u84 84),Z621,Z621⟩,⟨(R Z1815 u100 100),Z5807,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 Z2803 126),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z973,Z5424,Z973,Z973⟩,⟨(R u71 Z2012 71),(R (R (R Z6845 u28 28) u68 68) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57),(R Z4502 u100 100)⟩,⟨⟨Z1203,(R Z5544 u106 106),Z1203,Z1203⟩,⟨Z2232,Z7326,Z2232,Z2232⟩,Z3469,(R Z4928 u78 78)⟩⟩,⟨⟨⟨Z289,(R Z5042 u78 78),Z289,Z289⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5689 u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2611 u122 122),(R (R Z7742 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R Z5187 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,Z5863,Z1905,Z1905⟩,(R u127 Z2853 127),(R Z4214 u106 106)⟩,⟨⟨Z1070,(R Z5451 u100 100),Z1070,Z1070⟩,⟨Z2044,(R (R (R Z6936 u28 28) u80 80) u92 92),Z2044,Z2044⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4594⟩,⟨⟨Z1235,Z5579,Z1235,Z1235⟩,⟨Z2332,(R Z7418 u80 80),Z2332,Z2332⟩,Z3524,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5067 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1703 65),Z5717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R (R (R Z7766 u28 28) u52 52) u92 92),Z2656,Z2656⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5238,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R Z6761 u68 68) u75 75),Z1951,Z1951⟩,(R (R Z2903 u52 52) u64 64),(R Z4384 u106 106)⟩,⟨⟨(R Z1124 u94 94),Z5491,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u100 100),(R Z7014 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3323,Z4676⟩,⟨⟨(R Z1365 u28 28),Z5604,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u63 63),(R (R Z7512 u28 28) u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3649,(R Z4980 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21267 ok21267)
