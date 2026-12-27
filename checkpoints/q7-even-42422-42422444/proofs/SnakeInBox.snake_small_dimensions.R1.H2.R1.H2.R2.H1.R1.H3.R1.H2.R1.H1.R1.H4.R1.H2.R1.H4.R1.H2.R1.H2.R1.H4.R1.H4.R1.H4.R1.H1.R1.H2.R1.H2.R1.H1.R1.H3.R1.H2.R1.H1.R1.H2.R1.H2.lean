import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s26575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144034161448697946) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 1080976072969683020) (lf 1400995) (lf 1400995)) (node (lf 16040730831) (lf 8191075029336124031002) (lf 16040730831) (lf 16040730831)) (lf 3187075)) (node (node (lf 918828892453707914) (lf 1080976070956417100) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941055082509) (lf 8486484170782192386124) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 7674728344649111994430) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 99516339658901) (lf 119858848399450) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104749883086422042) (lf 15571026043) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1925351) (lf 3408249)) (node (node (lf 1286173) (lf 131953610621040) (lf 1286173) (lf 1286173)) (node (lf 6912925767) (lf 7010483400919983849484) (lf 6912925767) (lf 6912925767)) (lf 132507192090831) (lf 12215287947))) (node (node (node (lf 1335443) (lf 100066028355612) (lf 1335443) (lf 1335443)) (node (lf 1026919682631073957) (lf 1053962171786805338) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 132505178595533) (lf 1071975468905644058) (lf 132505178595533) (lf 132505178595533)) (lf 3162383)) (node (node (lf 1695883) (lf 1080987066072694880) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8855491114249139077204) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701911) (lf 972891881875308612) (lf 69825498701911) (lf 69825498701911)) (lf 3391821)) (node (node (lf 100615582834835) (lf 1035930180151722042) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341883) (lf 1044923083607244808) (lf 8523341883) (lf 8523341883)) (lf 1892455) (lf 3383707)) (node (node (lf 720662262378037388) (lf 1035940076561678412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 180325276221448) (lf 999917873928060940) (lf 180325276221448) (lf 180325276221448)) (lf 8855513644349823500462) (lf 139650057461886))) (node (node (node (lf 1237127) (lf 954857689203769388) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 8412634134196832010298) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 186922681647172) (lf 7674737335355692335136) (lf 186922681647172) (lf 186922681647172)) (lf 3391773)) (node (node (lf 3288604689) (lf 1035926880811532316) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8855491115348650704982) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245099727) (lf 3490139)) (node (node (lf 88520954929289) (lf 1144042959487877226) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228259873) (lf 1044942874816839688) (lf 4228259873) (lf 4228259873)) (lf 1071984270166769830) (lf 131951597019248)) (node (node (lf 10671579287) (lf 1053959972629332054) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 972865490374623252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507124760752) (lf 139650191679614))) (node (node (node (lf 1269899) (lf 102266796441658) (lf 1269899) (lf 1269899)) (node (lf 1044931881915941000) (lf 8634058113476532584506) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 122609976533143) (lf 972874287944171562) (lf 122609976533143) (lf 122609976533143)) (lf 3195179)) (node (node (lf 1812111379) (lf 8855401011470265925660) (lf 1812111379) (lf 1812111379)) (node (lf 1080961228892078224) (lf 8634112179761805312100) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 193520556818464) (lf 3359083)) (node (node (lf 50031738724379) (lf 9371900847131911159852) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704884293) (lf 7305577262904345001996) (lf 5704884293) (lf 5704884293)) (lf 16040943787) (lf 117659019599958)) (node (node (lf 123705863938193) (lf 1080989266974998628) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713499443340) (lf 972865490508840982) (lf 112713499443340) (lf 112713499443340)) (lf 1007723) (lf 1035944469373550603)))) (node (node (node (node (lf 155659) (lf 1144037459983581280) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 1053958873251922004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972615) (lf 972868789312208922) (lf 14966972615) (lf 14966972615)) (lf 3293443)) (node (node (lf 385035) (lf 1008923974476496982) (lf 385035) (lf 385035)) (node (lf 11879686315) (lf 8855473095452583051340) (lf 11879686315) (lf 11879686315)) (node (lf 12765696388194831515674) (lf 972886383914434622) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227975)) (node (node (lf 810733705035423890) (lf 128654941421674) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105015911211163) (lf 972854494452875272) (lf 105015911211163) (lf 105015911211163)) (lf 1925283) (lf 3506553)) (node (node (lf 18143888187405) (lf 981886985428484154) (lf 18143888187405) (lf 18143888187405)) (node (lf 963883583311200390) (lf 972865489837752332) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192058031) (lf 117659824906326))) (node (node (node (lf 872488965) (lf 1053928084913078300) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 1035951071812173920) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 132505178579089) (lf 972868789714862112) (lf 132505178579089) (lf 132505178579089)) (lf 3293455)) (node (node (lf 1433759) (lf 1144040759390879846) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8412697199984778100822) (lf 7449468967) (lf 7449468967)) (node (lf 105785658228184424664121374) (lf 972891882009526342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375445)) (node (node (lf 100615985488019) (lf 1144026466813460556) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551866551) (lf 7305703361494888349704) (lf 140200551866551) (lf 140200551866551)) (lf 1612353544697462822) (lf 85772108652572)) (node (node (lf 4228128799) (lf 963886880570130516) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 5903651739295679725588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974385) (lf 116560447463508))) (node (node (node (lf 1188959098322862084) (lf 12215287960) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 128104447402149) (lf 9371864826031473524794) (lf 128104447402149) (lf 128104447402149)) (node (lf 14497259716) (lf 1071975469308297248) (lf 14497259716) (lf 14497259716)) (lf 3211553)) (node (node (lf 10805715085) (lf 954863187030343708) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 8855446081551400173658) (lf 97318524526761) (lf 97318524526761)) (lf 140202699612319) (lf 3342687)) (node (node (lf 119307817394325) (lf 1026919682630516780) (lf 119307817394325) (lf 119307817394325)) (node (lf 4765294659) (lf 1044949471886704648) (lf 4765294659) (lf 4765294659)) (lf 131957033582820) (lf 98966516621340)) (node (node (lf 14966579351) (lf 1026940573888315482) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 7231979442191768993812) (lf 44535388921925) (lf 44535388921925)) (lf 974899) (lf 1035930175722176523))) (node (node (node (lf 42334217707533) (lf 125356540624996) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 8634103149472806371386) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 999917878962077846) (lf 1044957170749915178) (lf 999917878962077846) (lf 999917878962077846)) (lf 3457325)) (node (node (lf 10403111059) (lf 8855491083462813499420) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9372026982006338224234) (lf 105015642742935) (lf 105015642742935)) (lf 123710025179297) (lf 3506539)) (node (node (lf 87421711769747) (lf 8486484153190006341676) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042021381) (lf 8191020978444014092300) (lf 55531042021381) (lf 55531042021381)) (lf 1957999) (lf 98967590363180)) (node (node (lf 1008894837821505688) (lf 1144040761269928038) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465223) (lf 972891878788300822) (lf 5436465223) (lf 5436465223)) (lf 2089087) (lf 981902375839809622)))) (node (node (node (node (lf 548899) (lf 1080990361923141643) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1008923976489762902) (lf 99517145063587) (lf 99517145063587)) (node (lf 62128917192783) (lf 7231979445490303877146) (lf 62128917192783) (lf 62128917192783)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 1008926173499752538) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 8043744303011894837332) (lf 11879686285) (lf 11879686285)) (node (lf 14899962010) (lf 972891881472655422) (lf 14899962010) (lf 14899962010)) (lf 3408201)) (node (node (lf 954862087519273109) (lf 112162401222732) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1532061) (lf 7305586267904576503816) (lf 1532061) (lf 1532061)) (lf 23891583012) (lf 3375485)) (node (node (lf 1279039888305586188) (lf 1053944579466543162) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 972870987395973132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411994831) (lf 123157383045216))) (node (node (node (lf 2483134469) (lf 12215189656) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 1144039661892517988) (lf 100617059377319) (lf 100617059377319)) (node (lf 1080978823360118928) (lf 972874287273082912) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211543)) (node (node (lf 1187857) (lf 100067639001116) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8412724221582542372950) (lf 12819243183) (lf 12819243183)) (node (lf 123710025195727) (lf 127557845991498) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 6715326495144419672198) (lf 1026938374059753558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 7231979435594699227144) (lf 140200551833759) (lf 140200551833759)) (lf 15638257831) (lf 12215058567)) (node (node (lf 6375596059) (lf 1035944474608189524) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 7305604288900155785236) (lf 120410416455883) (lf 120410416455883)) (lf 202317723467824) (lf 119858982379610))) (node (node (node (lf 92368641532038) (lf 117659825012822) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318121808009) (lf 8634031091878768312378) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761367) (lf 1044931881579446308) (lf 1761367) (lf 1761367)) (lf 3227941)) (node (node (lf 11879456905) (lf 7822257242551085383708) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833321) (lf 8855473103149164445786) (lf 132503030833321) (lf 132503030833321)) (lf 8265145767599913156766) (lf 3490145)) (node (node (lf 7969714099905612644488) (lf 963870387358842924) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 131957033566376) (lf 1026906486276390940)) (node (node (lf 53328528777233) (lf 1144034164200161370) (lf 53328528777233) (lf 53328528777233)) (node (lf 1495239061920104460) (lf 972886381095862292) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1040503) (lf 1080966174479351866))) (node (node (node (lf 81000834017446539126980612) (lf 139650191786110) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 8855473085556978401338) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709622509721) (lf 7674728336952530599984) (lf 123709622509721) (lf 123709622509721)) (lf 3359035)) (node (node (lf 46731190509573) (lf 1008900885806055468) (lf 46731190509573) (lf 46731190509573)) (node (lf 104465886920854) (lf 118756652048396) (lf 104465886920854) (lf 104465886920854)) (lf 123709958062240) (lf 3342703)) (node (node (lf 120407194820755) (lf 112162401321036) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 5903651734897633214476) (lf 125908377247941) (lf 125908377247941)) (lf 69826572574767) (lf 963864887586111532)) (node (node (lf 2617548835) (lf 954865387798429754) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 6272613645666841002010) (lf 6375989323) (lf 6375989323)) (lf 14093884496544902398014) (lf 1080981567642140758)))) (node (node (node (node (lf 1597575) (lf 1080992562489983082) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1080981570527821910) (lf 125906229469349) (lf 125906229469349)) (node (lf 7584096337) (lf 972888580521803802) (lf 7584096337) (lf 7584096337)) (lf 3178765)) (node (node (lf 1433745) (lf 1080983767537811546) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8486484175180238897236) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 127557845893182) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 1252047976952643590) (lf 126456052383846) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 102266662387868) (lf 7231844327605877866504) (lf 102266662387868) (lf 102266662387868)) (lf 15638241445) (lf 3473789)) (node (node (lf 10537361549) (lf 963882482523619404) (lf 10537361549) (lf 10537361549)) (node (lf 5436383241) (lf 7231979437793722482700) (lf 5436383241) (lf 5436383241)) (lf 140203773452495) (lf 128654940913671))) (node (node (node (lf 188423) (lf 125355601100900) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1080992565644099690) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 1044939577892519968) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 5435957261) (lf 963869286773473308) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8855464093750886432854) (lf 16040452267) (lf 16040452267)) (node (lf 140202833862871) (lf 127558248759390) (lf 140202833862871) (lf 140202833862871)) (lf 3359067)) (node (node (lf 7896026205551422750854) (lf 1035947772337766490) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019321196232862) (lf 8191210127429340741640) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16040911047) (lf 125354527252580)) (node (node (lf 10805829787) (lf 981902378591273046) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 7010483405318030360596) (lf 129207314784459) (lf 129207314784459)) (lf 132506789224625) (lf 126456051843079))) (node (node (node (lf 221195) (lf 126455918035046) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 8412679170193105797178) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12618104419007622332438) (lf 972886382303821862) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 14027202705) (lf 8486421093999130017820) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 9372026973210245202010) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9371950412022486253726) (lf 3424613)) (node (node (lf 972865490711117960) (lf 1144014372453990444) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1663171) (lf 6272559594774731063308) (lf 1663171) (lf 1663171)) (lf 1630370142700265514) (lf 94569275416620)) (node (node (lf 123705863954589) (lf 1080987067951743072) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082829) (lf 1071975468502990868) (lf 114912724082829) (lf 114912724082829)) (lf 8523800663) (lf 1080976069815566412))) (node (node (node (lf 774704907479523466) (lf 1053944577587494970) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 8634031101774372962380) (lf 1417261) (lf 1417261)) (node (lf 119311374647448) (lf 972891880533131312) (lf 119311374647448) (lf 119311374647448)) (lf 3506491)) (node (node (lf 99516071190675) (lf 102266662355002) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 118757994225696) (lf 32439015923739) (lf 32439015923739)) (lf 1892581) (lf 3539313)) (node (node (lf 8043492070650799079562) (lf 123157517598816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276964839618) (lf 7305604284502109274124) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 110621361578709332299202606) (lf 1053936880133685292)) (node (node (lf 11476967587) (lf 1053944579600760890) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 7305631313796454940698) (lf 7449862223) (lf 7449862223)) (lf 17114579134) (lf 1035947770391609434))))) (node (node (node (node (node (lf 155653) (lf 1026943869671735392) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 963886880704348244) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1044923084815204378) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 253969) (lf 1026937273474383956) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 8412724216084984234060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12765696389844703002698) (lf 972885284402790462) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522881)) (node (node (lf 117108525703317) (lf 123157383282784) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325099) (lf 5460866824533992112136) (lf 12819325099) (lf 12819325099)) (lf 1892547) (lf 3424633)) (node (node (lf 18143888236565) (lf 139650192015486) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 7231844329804901122060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192090799) (lf 102266662117434))) (node (node (node (lf 1597587) (lf 963856092365504540) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1080983769551077466) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 1044957169676173338) (lf 132506252353743) (lf 132506252353743)) (lf 3211535)) (node (node (lf 1302663) (lf 1144037460855996512) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9371999948313946046548) (lf 4228243499) (lf 4228243499)) (node (lf 69825364451415) (lf 1044949475913236548) (lf 69825364451415) (lf 69825364451415)) (lf 3457357)) (node (node (lf 118207768879251) (lf 1053944578661236794) (lf 118207768879251) (lf 118207768879251)) (node (lf 11732696719070832476190) (lf 972868788104249352) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 61029808136231) (lf 3408255)) (node (node (lf 1302559) (lf 1053954475071193164) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 127557845483532) (lf 1663051) (lf 1663051)) (lf 9372026984762365821102) (lf 102266796302394))) (node (node (node (lf 1368199) (lf 981879286968041516) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8486421110491804434490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 186922681647124) (lf 972886381901168672) (lf 186922681647124) (lf 186922681647124)) (lf 3440925)) (node (node (lf 5436088337) (lf 1053941279321047068) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9372026971011221946454) (lf 1450033) (lf 1450033)) (lf 140202699612375) (lf 3244383)) (node (node (lf 119307817394327) (lf 954862088592457772) (lf 119307817394327) (lf 119307817394327)) (node (lf 401441) (lf 972886380290555912) (lf 401441) (lf 401441)) (lf 132506789404901) (lf 92369446854684)) (node (node (lf 12819095707) (lf 1080981570393604182) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 972867689397911572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132506722107568) (lf 981886982408585274))) (node (node (node (lf 1400971) (lf 116560447602772) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9371927876426256826426) (lf 58827831877675) (lf 58827831877675)) (node (lf 122060287959238) (lf 1044931881982099498) (lf 122060287959238) (lf 122060287959238)) (lf 3244331)) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8855473108646722584676) (lf 3959840803) (lf 3959840803)) (lf 1585320401457250336) (lf 3391851)) (node (node (lf 50031738740763) (lf 8412679162496524402732) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778626117) (lf 7453151215494289850380) (lf 6778626117) (lf 6778626117)) (lf 131407411765419) (lf 125355600994404)) (node (node (lf 123705863905425) (lf 1144039661758300260) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 972881983183503382) (lf 114362968211596) (lf 114362968211596)) (lf 1007707) (lf 1035944471856726100)))) (node (node (node (node (lf 286731) (lf 1144039659006836836) (lf 286731) (lf 286731)) (node (lf 1315106069256880132) (lf 1080980471016194132) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714439) (lf 972870988335497242) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 385055) (lf 1026938372986011734) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 9371981929517390020684) (lf 11611234469) (lf 11611234469)) (node (lf 104576584825607806998102042) (lf 8191246185913173721150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260743)) (node (node (lf 954848893111279762) (lf 131953476305008) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 104466155389082) (lf 5682263782215928414216) (lf 104466155389082) (lf 104466155389082)) (lf 1053968771944300706) (lf 3539321)) (node (node (lf 1279039888305635348) (lf 1008908583192756282) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035941177349128326) (lf 972867688861040652) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203907735759) (lf 119858848161882))) (node (node (node (lf 2483101701) (lf 1144000077460652060) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269638) (lf 1053965470321688672) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 132506252353681) (lf 1044926383752790048) (lf 132506252353681) (lf 132506252353681)) (lf 3326223)) (node (node (lf 1695903) (lf 774711505353801756) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8486484176279750525014) (lf 7449600047) (lf 7449600047)) (node (lf 105785658228184424395685918) (lf 1044949476047454278) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391829)) (node (node (lf 118208171532435) (lf 963886879764824148) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551866543) (lf 7674638242969750470664) (lf 140200551866543) (lf 140200551866543)) (lf 13208400242012120989734) (lf 94568201674796)) (node (node (lf 6375612447) (lf 981901279079645268) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385855918090) (lf 6272586620770541846548) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856716849) (lf 116560447496276))) (node (node (node (lf 92919001391241) (lf 102266662223930) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 8043735281518988918842) (lf 97318121824393) (lf 97318121824393)) (node (lf 14497259668) (lf 972870989006585892) (lf 14497259668) (lf 14497259668)) (lf 3244321)) (node (node (lf 11879456909) (lf 1026920781068402716) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 9371954915616207143002) (lf 132503030849709) (lf 132503030849709)) (lf 140202699579599) (lf 3375457)) (node (node (lf 119307280490633) (lf 1035926881885274156) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 999917873659625480) (lf 5033730115) (lf 5033730115)) (lf 1080992019110461608) (lf 100066028216348)) (node (node (lf 14966841503) (lf 1035947773143072858) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 972881983049285652) (lf 44535388921869) (lf 44535388921869)) (lf 1007699) (lf 1035930178205564986))) (node (node (node (lf 42334217805837) (lf 126456052252774) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 8855464078357723643962) (lf 129204361732267) (lf 129204361732267)) (node (lf 122060220711062) (lf 972881984928333872) (lf 122060220711062) (lf 122060220711062)) (lf 3522861)) (node (node (lf 84672462880915) (lf 98967590600748) (lf 84672462880915) (lf 84672462880915)) (node (lf 12752183462) (lf 891787501265010696) (lf 12752183462) (lf 12752183462)) (lf 123710025113761) (lf 3260783)) (node (node (lf 120407194837147) (lf 8486529189186280128556) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 1044916486805815308) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929895) (lf 837764098019508268)) (node (node (lf 1008894837821505680) (lf 1080992565509881962) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6376005711) (lf 999917874599149590) (lf 6376005711) (lf 6376005711)) (lf 69826438225983) (lf 1026938372113596502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080990363735162982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 1026938374999277654) (lf 125905424130211) (lf 125905424130211)) (node (lf 6510223437) (lf 972881983451938842) (lf 6510223437) (lf 6510223437)) (lf 3227913)) (node (node (lf 1187979) (lf 1026940572009267290) (lf 1187979) (lf 1187979)) (node (lf 11611185293) (lf 8265105231896812109908) (lf 11611185293) (lf 11611185293)) (node (lf 122060489179290) (lf 8191291221909447508030) (lf 122060489179290) (lf 122060489179290)) (lf 3457353)) (node (node (lf 1237015) (lf 116560447733844) (lf 1237015) (lf 1237015)) (node (lf 1482925) (lf 5903651732698609958920) (lf 1482925) (lf 1482925)) (lf 195719848296484) (lf 3391869)) (node (node (lf 88521223397517) (lf 1080966177230815290) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436399685) (lf 1044928581433901068) (lf 5436399685) (lf 5436399685)) (lf 131407411994799) (lf 125356406268004))) (node (node (node (lf 2483200005) (lf 102265856917562) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 1053968768856572006) (lf 127005338443943) (lf 127005338443943)) (node (lf 8855446076609906966672) (lf 1044931881311010848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227927)) (node (node (lf 1140957193) (lf 837768497206870044) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8486511197877514797142) (lf 16040468655) (lf 16040468655)) (node (lf 140202833862875) (lf 127557846040656) (lf 140202833862875) (lf 140202833862875)) (lf 3539285)) (node (node (lf 7895918115861830975622) (lf 1035945573314510934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 860289795624386718) (lf 7305766411889671651336) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407277777095) (lf 12215058571)) (node (node (lf 4228112407) (lf 1053958873117704276) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 7453178241490100633620) (lf 129206509478091) (lf 129206509478091)) (lf 132507192074449) (lf 123157517230176))) (node (node (node (lf 92369178402950) (lf 119858848268378) (lf 92369178402950) (lf 92369178402950)) (node (lf 128104984289445) (lf 8855392020763685584954) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232641372183) (lf 127557845680164) (lf 52232641372183) (lf 52232641372183)) (lf 3309861)) (node (node (lf 14026940553) (lf 8412553052910864777244) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 9371981937213971415130) (lf 132503030833297) (lf 132503030833297)) (lf 9371954918371161194654) (lf 3514795)) (node (node (lf 972865490711134356) (lf 981884785868357676) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 5903624713299868942348) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 1035913683047514123)) (node (node (lf 6509830173) (lf 1026943872423198816) (lf 6509830173) (lf 6509830173)) (node (lf 1495237412451287052) (lf 972888580119150612) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974951) (lf 1144016569262653498))) (node (node (node (lf 112710479126669) (lf 981886983549435962) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 9371981919621785370682) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709622493337) (lf 972885283463266352) (lf 123709622493337) (lf 123709622493337)) (lf 3391803)) (node (node (lf 1243008891726479364) (lf 1026915284315570220) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 104465886920854) (lf 127552745070604) (lf 104465886920854) (lf 104465886920854)) (lf 123709957996704) (lf 3408241)) (node (node (lf 120409073901723) (lf 116560447832148) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561924366530) (lf 6272586616372495335436) (lf 116561924366530) (lf 116561924366530)) (lf 69826438324327) (lf 981879286095626284)) (node (node (lf 2885984291) (lf 981886985562701882) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 6493974574551758274586) (lf 7449731147) (lf 7449731147)) (lf 140203773386943) (lf 1008926172627337306)))) (node (node (node (node (lf 1204363) (lf 1080992562758418538) (lf 1204363) (lf 1204363)) (node (lf 1026915284316102818) (lf 1144031965311123542) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 62128917192721) (lf 972891879056736282) (lf 62128917192721) (lf 62128917192721)) (lf 3195149)) (node (node (lf 1695889) (lf 1144034162321113178) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8486511196778003169364) (lf 3288719399) (lf 3288719399)) (node (lf 53332690034775) (lf 1044957172092092478) (lf 53332690034775) (lf 53332690034775)) (lf 3260747)) (node (node (lf 1252047977422446598) (lf 128655075639402) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1564735) (lf 7305631303900850290696) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 3506557)) (node (node (lf 88521223348365) (lf 981896881033134156) (lf 88521223348365) (lf 88521223348365)) (node (lf 180325276237892) (lf 972881982512414732) (lf 180325276237892) (lf 180325276237892)) (lf 140203773452463) (lf 128654941151338))) (node (node (node (lf 319495) (lf 139649252262014) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 1144042960427401322) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 7305793446681575456800) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 2214731785) (lf 981883685282988060) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9371972927815693402198) (lf 12819226791) (lf 12819226791)) (node (lf 123710025162911) (lf 130857454731374) (lf 123710025162911) (lf 123710025162911)) (lf 3391835)) (node (node (lf 88520954929301) (lf 1144034163394855002) (lf 88520954929301) (lf 88520954929301)) (node (lf 1144019320927797406) (lf 1044939576281907208) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16040911015) (lf 126454038577163)) (node (node (lf 10805829783) (lf 1008923976355545174) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 7231844334202947633172) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 131953610252400))) (node (node (node (lf 352267) (lf 128654941290602) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 8855401027962940342330) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122610110881991) (lf 999917875672891430) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 7674638256168252833928) (lf 8486457122796149047324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855234388183685070992) (lf 8486529217773582450784) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1843297) (lf 3457381)) (node (node (lf 1269787) (lf 8633913990591875072044) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 13355992209000575352874) (lf 12080971915)) (node (node (lf 123705863954585) (lf 1144037462735044704) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724033677) (lf 5903651740395191353366) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679) (lf 1080976070084001868))) (node (node (node (lf 918820095555379338) (lf 1080966175351767098) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 26941055131685) (lf 9371900864724097204300) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159866687640) (lf 999917876343980080) (lf 123159866687640) (lf 123159866687640)) (lf 3522875)) (node (node (lf 117108257235091) (lf 112162267005004) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 127556100513854) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1925349) (lf 3506547)) (node (node (lf 8043618172539944263818) (lf 125356540854372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125358554316997) (lf 7453178237092054122508) (lf 125358554316997) (lf 125358554316997)) (lf 110621361574202983892762670) (lf 1080958477629521964)) (node (node (lf 1351843) (lf 1080966177365033018) (lf 1351843) (lf 1351843)) (node (lf 14027448523) (lf 7453205266386399789082) (lf 14027448523) (lf 14027448523)) (lf 140203706269886) (lf 1080983766396960858))))) (node (node (node (node (node (lf 286725) (lf 1035951066443415563) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 1008922876978135124) (lf 55528357404707) (lf 55528357404707)) (node (lf 14966972619) (lf 7010501423015074758682) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 647185) (lf 1035944472729141332) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 8486511192379956658252) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12765696389844703002650) (lf 1044942878440718398) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3547567)) (node (node (lf 117110136316053) (lf 125356406538340) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325083) (lf 5682227753418909384712) (lf 12819325083) (lf 12819325083)) (lf 1892515) (lf 3449251)) (node (node (lf 18143888236557) (lf 918836590645182522) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 7305631306099873546252) (lf 127008023044291) (lf 127008023044291)) (lf 140203907735783) (lf 112162266767436))) (node (node (node (lf 1597603) (lf 1026906487148806172) (lf 1597603) (lf 1597603)) (node (lf 1324083581831888902) (lf 1144034164334379098) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 132506252353741) (lf 972867690203217952) (lf 132506252353741) (lf 132506252353741)) (lf 3244303)) (node (node (lf 1433735) (lf 1035953268822163556) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 9372026969911710318676) (lf 7449468971) (lf 7449468971)) (node (lf 69825364451407) (lf 127557845942340) (lf 69825364451407) (lf 69825364451407)) (lf 3490125)) (node (node (lf 100615985504407) (lf 1144016571208810554) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911309487) (lf 7010555456314998652936) (lf 105015911309487) (lf 105015911309487)) (lf 1612353545167495238) (lf 12214951943)) (node (node (lf 2214846491) (lf 1080976072835465292) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1071975467966119948) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762097385646) (lf 102266796335162))) (node (node (node (lf 1630343) (lf 1008900884732313644) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 8633995063081749282874) (lf 97318121824421) (lf 97318121824421)) (node (lf 186922681532436) (lf 972888580924456992) (lf 186922681532436) (lf 186922681532436)) (lf 3490077)) (node (node (lf 5436219409) (lf 1080962877085319196) (lf 5436219409) (lf 5436219409)) (node (lf 7583703085) (lf 8412724223781565628506) (lf 7583703085) (lf 7583703085)) (lf 122610245099679) (lf 3277151)) (node (node (lf 119307280507017) (lf 963869287847215148) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926021586976) (lf 1044943974328483848) (lf 175926021586976) (lf 175926021586976)) (lf 132506789404841) (lf 774704907143184412)) (node (node (lf 14966579355) (lf 1144031965176905814) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478159274122) (lf 972870987932844052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007735) (lf 981886982677020730))) (node (node (node (lf 1663115) (lf 117659959230550) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8412724206189379584058) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122060287959190) (lf 972881984525680682) (lf 122060287959190) (lf 122060287959190)) (lf 3309867)) (node (node (lf 10134659219) (lf 8855473069064303984668) (lf 10134659219) (lf 10134659219)) (node (lf 12148056213) (lf 9371981942711529554020) (lf 12148056213) (lf 12148056213)) (lf 193520556703776) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 8855401020266358947884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778691653) (lf 7674512144379207122956) (lf 6778691653) (lf 6778691653)) (lf 15772246187) (lf 126455112622182)) (node (node (lf 725166411895472272) (lf 1053968768722354278) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1695823) (lf 1044939577221431318) (lf 1695823) (lf 1695823)) (lf 1007675) (lf 1080980468130512980)))) (node (node (node (node (lf 548875) (lf 1053968763756265483) (lf 548875) (lf 548875)) (node (lf 1315106069726666756) (lf 1144030865799495764) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 16040845519) (lf 7010555466210603302938) (lf 16040845519) (lf 16040845519)) (lf 3482023)) (node (node (lf 647199) (lf 1035945572240769110) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 8855491109851092566092) (lf 11611234445) (lf 11611234445)) (node (lf 122610245001371) (lf 1044943977952362558) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 954862087250813074) (lf 139650057699454) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1532085) (lf 5903624711100845686792) (lf 1532085) (lf 1532085)) (lf 1876069) (lf 3187075)) (node (node (lf 1279039888305635340) (lf 1026922981702271034) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1035945575395639430) (lf 1044925282898968588) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203907735727) (lf 123157382692871))) (node (node (node (lf 4630585349) (lf 94569275523116) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1035953270835429476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069898670284) (lf 972870988738150432) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3227925)) (node (node (lf 1695919) (lf 98967322066972) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8855419057754612645974) (lf 11879702699) (lf 11879702699)) (node (lf 105785658223678075989245982) (lf 999917877820375110) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424597)) (node (node (lf 118209782145171) (lf 1026937274548125780) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551866527) (lf 972874285662470152) (lf 140200551866527) (lf 140200551866527)) (lf 16040927463) (lf 12080840839)) (node (node (lf 2080595991) (lf 1008922876843917396) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 7010456383720266088468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 202317723713616) (lf 117659959091286))) (node (node (node (lf 756688309946753158) (lf 112162266873932) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104984289447) (lf 8265096210403906191418) (lf 128104984289447) (lf 128104984289447)) (node (lf 14295793812) (lf 1044928583044513828) (lf 14295793812) (lf 14295793812)) (lf 3178789)) (node (node (lf 14026940557) (lf 1035927980323160092) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 8486529214475047567450) (lf 132503030849705) (lf 132503030849705)) (lf 140202699579551) (lf 3408225)) (node (node (lf 119307817394313) (lf 1053941280394788908) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033746499) (lf 127557845450760) (lf 5033746499) (lf 5033746499)) (lf 128108541542568) (lf 100066028249116)) (node (node (lf 1318945) (lf 1053962171652587610) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 1044939577087213588) (lf 44535388872717) (lf 44535388872717)) (lf 679987) (lf 1053944576715079738))) (node (node (node (lf 80999653353768227677749252) (lf 128655075508330) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 9371972912422530613306) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509781) (lf 1044939578966261808) (lf 123709622509781) (lf 123709622509781)) (lf 3178801)) (node (node (lf 1220629) (lf 837764099965665324) (lf 1220629) (lf 1220629)) (node (lf 12752183446) (lf 666609718919331852) (lf 12752183446) (lf 12752183446)) (lf 123709622460577) (lf 3285391)) (node (node (lf 120407060603027) (lf 8855473077860397006892) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 8781316788803793485836) (lf 125907840311491) (lf 125907840311491)) (lf 69826572574827) (lf 918828891312324652)) (node (node (lf 1008894837821472912) (lf 1144042960293183594) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449747535) (lf 6051252716781923729434) (lf 7449747535) (lf 7449747535)) (lf 14093884496544902529118) (lf 1035945568885194763)))) (node (node (node (node (lf 1204359) (lf 1144040757645852683) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1035945574254035030) (lf 125906229436579) (lf 125906229436579)) (node (lf 7583965261) (lf 1044939577489866778) (lf 7583965261) (lf 7583965261)) (lf 3260681)) (node (node (lf 1187975) (lf 1035947771264024666) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8486466160781729382484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698496154) (lf 1044949475510583358) (lf 14698496154) (lf 14698496154)) (lf 3490121)) (node (node (lf 1252017190627065862) (lf 117659959361622) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1482909) (lf 7010456377123196321800) (lf 1482909) (lf 1482909)) (lf 195719848296484) (lf 3416479)) (node (node (lf 10805813403) (lf 1144016572014116922) (lf 10805813403) (lf 10805813403)) (node (lf 4765294601) (lf 972874285930905612) (lf 4765294601) (lf 4765294601)) (lf 140203773485263) (lf 125356406300772))) (node (node (node (lf 4630814725) (lf 119858042962010) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 1080990366620844134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1080987069898670224) (lf 7231979448788838760480) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277079)) (node (node (lf 2214731789) (lf 918833290499686428) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8486529212276024311894) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195679) (lf 1071975472529522768) (lf 123710025195679) (lf 123710025195679)) (lf 3359063)) (node (node (lf 7896026202252887867526) (lf 1144031964371599446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1144019321196298414) (lf 7674701293364533772296) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 131407277777063) (lf 119856969080922)) (node (node (lf 6375596055) (lf 1080980470881976404) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 972862191839690772) (lf 120410282221763) (lf 120410282221763)) (lf 132507192074417) (lf 123157517262944))) (node (node (node (lf 1138699) (lf 123157383151712) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 9371900854828492554298) (lf 128104447385737) (lf 128104447385737)) (node (lf 12618104422856248672326) (lf 1044939578295173158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162407)) (node (node (lf 11879587985) (lf 8633913981795782049820) (lf 11879587985) (lf 11879587985)) (node (lf 132503030800529) (lf 8855491117547673960538) (lf 132503030800529) (lf 132503030800529)) (lf 9371954918371161129118) (lf 3375461)) (node (node (lf 972861642219094152) (lf 1035927981396901932) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 1035913685531148316)) (node (node (lf 10625756950164884652048) (lf 1035951071677956192) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1495239061920055308) (lf 972891878654083092) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974935) (lf 981896878281670732))) (node (node (node (lf 112711552868493) (lf 1008908581313708090) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 8855491099955487916090) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123159866687700) (lf 7674737344151785357360) (lf 123159866687700) (lf 123159866687700)) (lf 3440955)) (node (node (lf 10182981046450943836164) (lf 1144008874627416108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 765696607303057434) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3457393)) (node (node (lf 120409073868947) (lf 117659959459926) (lf 120409073868947) (lf 120409073868947)) (node (lf 125358017388738) (lf 7010456379322219577356) (lf 125358017388738) (lf 125358017388738)) (lf 110620845065368920025317422) (lf 1026915282369413164)) (node (node (lf 2886000675) (lf 1008908583326974010) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7010483408616565243930) (lf 6375989319) (lf 6375989319)) (lf 17114710238) (lf 1035947770123173978)))) (node (node (node (node (lf 1335435) (lf 92369446961180) (lf 1335435) (lf 1335435)) (node (lf 1026919682362613922) (lf 1008926175513018458) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 101553901350691461298487312) (lf 999917874867585050) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244301)) (node (node (lf 1302667) (lf 1026943870544150624) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 8855473099850629562452) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701915) (lf 972886384317087812) (lf 69825498701915) (lf 69825498701915)) (lf 3293515)) (node (node (lf 10256777031044682629126) (lf 139650191917182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341807) (lf 7674566185375712411656) (lf 4228341807) (lf 4228341807)) (lf 128108474179749) (lf 3539325)) (node (node (lf 10805813389) (lf 1008918478797406284) (lf 10805813389) (lf 10805813389)) (node (lf 180324605132808) (lf 1044939576550342668) (lf 180324605132808) (lf 180324605132808)) (lf 9372026984762366017742) (lf 128654941184106))) (node (node (node (lf 581639) (lf 98967590469676) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 1144046258962284656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107619411) (lf 7674728328156437577760) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 3288473609) (lf 1008905283047260188) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8855473100950141190230) (lf 16040452263) (lf 16040452263)) (lf 140202833862863) (lf 3440987)) (node (node (lf 84122774184073) (lf 1144039660952993892) (lf 84122774184073) (lf 84122774184073)) (node (lf 516145) (lf 8781505937789120135176) (lf 516145) (lf 516145)) (lf 15503777959) (lf 126454038880358)) (node (node (lf 12819112095) (lf 1026938374865059926) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 7305631310497920057364) (lf 129207314768067) (lf 129207314768067)) (lf 132507124957360) (lf 131953610285168))) (node (node (node (lf 614411) (lf 131953476173936) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 8412697184591615311930) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122610110881943) (lf 127557845696550) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 1204243) (lf 9371900838335818137628) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 9371972933313251541088) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332689952801) (lf 3506533)) (node (node (lf 32437673631771) (lf 9371783753541599313964) (lf 32437673631771) (lf 32437673631771)) (node (lf 5704818755) (lf 7010429357724455305228) (lf 5704818755) (lf 5704818755)) (lf 1630370142498668586) (lf 12215189639)) (node (node (lf 88521223381137) (lf 1035953270701211748) (lf 88521223381137) (lf 88521223381137)) (node (lf 114362968260804) (lf 7010456384819777716246) (lf 114362968260804) (lf 114362968260804)) (lf 3080310) (lf 963886877818667092))) (node (node (node (lf 918828891648401546) (lf 954875281389813836) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 8486466156383682871372) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159866671256) (lf 127557845778480) (lf 123159866671256) (lf 123159866671256)) (lf 3277119)) (node (node (lf 117108525670547) (lf 116560313516116) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909018) (lf 127556637384774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1876163) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 126456052482150) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 972862191302819852) (lf 1630279) (lf 1630279)) (lf 132507192090855) (lf 1080958477897957420)) (node (node (lf 11476983971) (lf 1035940076695896140) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 7674566195271317061658) (lf 14027448519) (lf 14027448519)) (lf 140203706269886) (lf 1080983766665396314))))) (node (node (node (node (node (lf 548869) (lf 1035951068926492768) (lf 548869) (lf 548869)) (node (lf 1315075282931302404) (lf 1035944474742407252) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 16040714443) (lf 972867689800564762) (lf 16040714443) (lf 16040714443)) (lf 3260675)) (node (node (lf 253963) (lf 981902376712224854) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8634112166567665778764) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844702937114) (lf 7674737351848366751806) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211591)) (node (node (lf 117110136348821) (lf 126455918166118) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550758555) (lf 5903588682303826657288) (lf 12550758555) (lf 12550758555)) (lf 1925315) (lf 3473785)) (node (node (lf 15944730714125) (lf 954865387664212026) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 7453205258689818394636) (lf 127008023109831) (lf 127008023109831)) (lf 132507192058063) (lf 116560313278548))) (node (node (node (lf 873787397950750854) (lf 1035913686403563548) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 10847144907794593103878) (lf 1026943872557416544) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556881) (lf 1044925284241145888) (lf 123709085556881) (lf 123709085556881)) (lf 3260687)) (node (node (lf 1695879) (lf 1144039659879252068) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8265123247394833252438) (lf 4228243495) (lf 4228243495)) (node (lf 105784551419033653416149022) (lf 1071975471724216388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342673)) (node (node (lf 118209782161559) (lf 1026932876501614668) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911309471) (lf 7231916385199915925512) (lf 105015911309471) (lf 105015911309471)) (lf 1612353545167495206) (lf 126452897726475)) (node (node (lf 2214846487) (lf 1144026467618766924) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 972859992816402452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372022478413690945710) (lf 112162400952396))) (node (node (node (lf 1122313) (lf 1026915283241828396) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8855355991966666555450) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307415701) (lf 127557845647392) (lf 119311307415701) (lf 119311307415701)) (lf 3522845)) (node (node (lf 9731940489) (lf 1144013271868620828) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 8486511200076538052698) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 140202699612367) (lf 3318163)) (node (node (lf 88520954912905) (lf 1008905284121002028) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 972891877848776712) (lf 1597507) (lf 1597507)) (lf 132506789388457) (lf 98966516588572)) (node (node (lf 12819095703) (lf 1008926175378800730) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 972874286467776532) (lf 1679437) (lf 1679437)) (lf 974931) (lf 1026922978950807610))) (node (node (node (lf 1155085) (lf 119858982486106) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8486529196882861523002) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761685827734) (lf 127557845729322) (lf 118761685827734) (lf 118761685827734)) (lf 3326251)) (node (node (lf 10403094675) (lf 9371981903129110954012) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 8855491124144743727206) (lf 12148048020) (lf 12148048020)) (lf 123710025179345) (lf 3457387)) (node (node (lf 85232590957989897410068490) (lf 8265123224305089069100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 972858892767887372) (lf 55531042086981) (lf 55531042086981)) (lf 130857655943338) (lf 128654135877738)) (node (node (lf 8264866511433774596240) (lf 1080990366486626406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436465227) (lf 972885281718435862) (lf 5436465227) (lf 5436465227)) (lf 3113082) (lf 981902375571374166)))) (node (node (node (node (lf 286739) (lf 1080990363466727526) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 981902378725490774) (lf 95119098552483) (lf 95119098552483)) (node (lf 1712209) (lf 972874286870429722) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 647215) (lf 1144031963297857622) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 9371999943915899535436) (lf 11879686309) (lf 11879686309)) (node (lf 14899962058) (lf 972888582937722942) (lf 14899962058) (lf 14899962058)) (lf 3342663)) (node (node (lf 954862087519248530) (lf 102266796572730) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1532077) (lf 972858892499451912) (lf 1532077) (lf 1532077)) (lf 23891583044) (lf 3219847)) (node (node (lf 1279038238836817932) (lf 1035930180957028410) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035945575865442438) (lf 972868788372684812) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203773485287) (lf 123157382692875))) (node (node (node (lf 1409392645) (lf 12080971928) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707747) (lf 1080989267109216356) (lf 100616656707747) (lf 100616656707747)) (node (lf 1008921229322190992) (lf 1044928582776078368) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 837761900137103388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 9371927891819419615318) (lf 11879702695) (lf 11879702695)) (node (lf 123710025195735) (lf 127557845958726) (lf 123710025195735) (lf 123710025195735)) (lf 3473749)) (node (node (lf 118209782210711) (lf 981902377785966678) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200551833775) (lf 8781442887394336833544) (lf 140200551833775) (lf 140200551833775)) (lf 15638257863) (lf 12080840843)) (node (node (lf 4228112411) (lf 1026937275353432148) (lf 4228112411) (lf 4228112411)) (node (lf 113813212455107) (lf 7231817312605183361044) (lf 113813212455107) (lf 113813212455107)) (lf 202317723713584) (lf 119858982346842))) (node (node (node (lf 83572548509830) (lf 116560313385044) (lf 83572548509830) (lf 83572548509830)) (node (lf 128104447402121) (lf 8486457139288823463994) (lf 128104447402121) (lf 128104447402121)) (node (lf 118761551593620) (lf 972874287541518372) (lf 118761551593620) (lf 118761551593620)) (lf 3195173)) (node (node (lf 10805715081) (lf 1053942378832674844) (lf 10805715081) (lf 10805715081)) (node (lf 97318390276241) (lf 8634112174264247173210) (lf 97318390276241) (lf 97318390276241)) (lf 9371954918371161194702) (lf 3440993)) (node (node (lf 720660063086346376) (lf 837769597792239660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (lf 131957033582760) (lf 963856091493089308)) (node (node (lf 2214846493) (lf 1080983769416859738) (lf 2214846493) (lf 2214846493)) (node (lf 1495239061920104516) (lf 972885281584218132) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1666398940255895602) (lf 1080966174210916410))) (node (node (node (lf 81000833945388945089052676) (lf 131953610391664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 8634112156672061128762) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441764505) (lf 7305793455477668479024) (lf 119311441764505) (lf 119311441764505)) (lf 3211569)) (node (node (lf 46731190509587) (lf 981879288041783340) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282282134) (lf 855760903269236748) (lf 12282282134) (lf 12282282134)) (lf 123709958062288) (lf 3309935)) (node (node (lf 120409073885339) (lf 102266796671034) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 972859992279531532) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574823) (lf 954857688331354156)) (node (node (lf 1008894837687255184) (lf 918836590779400250) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5302214727) (lf 6125039693076896153626) (lf 5302214727) (lf 5302214727)) (lf 14093884496544902529086) (lf 1080981567373705302)))) (node (node (node (node (lf 1335431) (lf 1144040758518464614) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1053959972763549782) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192781) (lf 972886381498515482) (lf 62128917192781) (lf 62128917192781)) (lf 3293449)) (node (node (lf 1302673) (lf 1053962169773539418) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8634040113371674230868) (lf 1433647) (lf 1433647)) (node (lf 122060489179290) (lf 999917877283504190) (lf 122060489179290) (lf 122060489179290)) (lf 3195211)) (node (node (lf 10256777031044682629126) (lf 125356540756068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1417373) (lf 972862191034384392) (lf 1417373) (lf 1417373)) (lf 15638241477) (lf 3441021)) (node (node (lf 10537361557) (lf 954875283268862028) (lf 10537361557) (lf 10537361557)) (node (lf 5436399625) (lf 1044931879968833548) (lf 5436399625) (lf 5436399625)) (lf 140203773485231) (lf 126455917625355))) (node (node (node (lf 73735) (lf 123156577845344) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 1144040761404145766) (lf 100617059360931) (lf 100617059360931)) (node (lf 1080987069898653840) (lf 972881983854592032) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293463)) (node (node (lf 3288473613) (lf 954862087518715932) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8634103164865969160278) (lf 12819226795) (lf 12819226795)) (node (lf 123710025162959) (lf 1044957173300052048) (lf 123710025162959) (lf 123710025162959)) (lf 3490135)) (node (node (lf 7896026205551489900678) (lf 1008926174573494362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1144019321196298398) (lf 972881982243979272) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 128108608413863) (lf 123155503997024)) (node (node (lf 6375858207) (lf 1144030865665278036) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 6272613642368306118676) (lf 129206375243971) (lf 129206375243971)) (lf 132507191877809) (lf 125356540485732))) (node (node (node (lf 106507) (lf 125356406407268) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 8043744288718243676218) (lf 128104984289417) (lf 128104984289417)) (node (lf 12618104422856248672278) (lf 972885282792177702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211559)) (node (node (lf 14027071633) (lf 9371783744745506291740) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 9371999951612480929882) (lf 797232803100295312) (lf 797232803100295312)) (lf 9371954918370892693662) (lf 3391845)) (node (node (lf 972865490711134344) (lf 1053942379906416684) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630403) (lf 6124985642184786214924) (lf 1630403) (lf 1630403)) (lf 1630370142700265546) (lf 1080949681804935196)) (node (node (lf 88521357631641) (lf 1053965470187470944) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912724082885) (lf 127557845549076) (lf 114912724082885) (lf 114912724082885)) (lf 8523800679) (lf 1035940071326973963))) (node (node (node (lf 112711552966797) (lf 1026922979823222842) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 9371999934020294885434) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008925627905638552) (lf 972888581998198832) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473723)) (node (node (lf 86321931657363) (lf 12215287976) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 855771898385514528) (lf 34638576050203) (lf 34638576050203)) (lf 123709555343520) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 119858982715482) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125358554259650) (lf 7231817308207136849932) (lf 125358554259650) (lf 125358554259650)) (lf 110621361578709332567638062) (lf 1035922479140667403)) (node (node (lf 11208532131) (lf 1026922981836488762) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 7231844337501482516506) (lf 7449731143) (lf 7449731143)) (lf 17114710206) (lf 1035947767908483083)))) (node (node (node (node (lf 1597579) (lf 98966516727836) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 1035947773277290586) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 123709085573325) (lf 127557845598234) (lf 123709085573325) (lf 123709085573325)) (lf 3326221)) (node (node (lf 1433739) (lf 1053965468308422752) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 9371981933915436531796) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034719) (lf 1044943978355015748) (lf 53332690034719) (lf 53332690034719)) (lf 3342667)) (node (node (lf 87421443301523) (lf 981886984623177786) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341791) (lf 972865489569316872) (lf 4228341791) (lf 4228341791)) (lf 127558718357668) (lf 3359103)) (node (node (lf 10537312397) (lf 1026932877306921036) (lf 10537312397) (lf 10537312397)) (node (lf 180325276237832) (lf 972888579582279692) (lf 180325276237832) (lf 180325276237832)) (lf 9372026984762366017710) (lf 139650057355271))) (node (node (node (lf 1122439) (lf 918828892184739884) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 7822338323837052616762) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 972885282389524512) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 5435957257) (lf 1026919681556774940) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9371981935014948159574) (lf 16040583343) (lf 16040583343)) (lf 140202833862815) (lf 3473755)) (node (node (lf 119307280507029) (lf 1144040760464621670) (lf 119307280507029) (lf 119307280507029)) (node (lf 516129) (lf 972885280778911752) (lf 516129) (lf 516129)) (lf 131407143297191) (lf 131951596986480)) (node (node (lf 14966595743) (lf 1035945574119817302) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 7453205263087864905748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367650955440) (lf 139650191646846))) (node (node (node (lf 1155211) (lf 139650057568382) (lf 1155211) (lf 1155211)) (node (lf 1044931881915957384) (lf 8486484160886587736122) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311441649815) (lf 1044957170481479718) (lf 119311441649815) (lf 119311441649815)) (lf 3326247)) (node (node (lf 1543675923) (lf 8412679153700431380508) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 9371981940512506298464) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 193520556818512) (lf 3457383)) (node (node (lf 32437539397651) (lf 8486421102795223040044) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042021443) (lf 7231790286609372577804) (lf 55531042021443) (lf 55531042021443)) (lf 16040943819) (lf 102265856811066)) (node (node (lf 123705863938201) (lf 1053967669210726500) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260748) (lf 972862191973908502) (lf 114362968260748) (lf 114362968260748)) (lf 1040507) (lf 1008922874092453972))) (node (node (node (lf 7527046286980976582794) (lf 1008918476918358092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 8855401037858544992332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 7305793463174249873470) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 117110136283283) (lf 117659825143894) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957843482) (lf 118761215451216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1876131) (lf 3375481)) (node (node (lf 8043618172539877081226) (lf 128655075737706) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5839052867) (lf 6272613637970259607564) (lf 5839052867) (lf 5839052867)) (lf 140203907735787) (lf 12215287943)) (node (node (lf 1368227) (lf 1053954475205410892) (lf 1368227) (lf 1368227)) (node (lf 14966989007) (lf 972865490777276442) (lf 14966989007) (lf 14966989007)) (lf 3162371) (lf 1144034161180262490))))))
set_option maxRecDepth 524288 in
private def p26575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3362677c0d719dd0efe03283be8103017c040407d80be01f211ec04304790f0603283c08487010c121423f808608fa120c043048109de031827684df018c137427180c609c2139c06304e533360318ccc84eb018c13a438b808a0e2a098c041026104de02081368273010409c407b80be01ea03fc05f00fd04d6020813482670104099417980c205e20bbc06102ed05f6030817c871b01141c6438f808a0e3a1c4c045071133fe1aa8cfe9be7034c6744cc38086330a6f8c0c71ac9357615f8d929a9706ec020813b1ab9196602c82f7054e07d432c46698a0e009a331c6f70cd1196613486630dfa196232ac6551a95196632c8d4b8076352a5dfc0c903c901e6064805f052601e25c3cb87030a060c5b14b87970e061c5df4da3835e00ec6d14def802a008c1c54ded89da10d21c8c045072137ae24a84d49bd315fc2fd469f817a356a32ec67f0d3d182600986090cb9379e03081c51bad014601f80509bcb039c0134de3837602ba6f0c13d08cd377e09080ea9bbb07dc10d46618cc209a2667c063199d376e15c85a6845b00ec1164627819e3592027c03f009d02463138090809f11c40274dd981b20ff40574dd781b237561ff80ae8c3318640384dd3806e35226e8c8ed064223d26e7c4e908cd373602d811c9b970d346a74d6b9ad602426e4c2a11a95371e06c8dc29b8b0e0456946878d0e1a5e38786969b87018c15680ae878701941e14dc185a602ba6dfc46d06e50f1603283c49b7b010c15780ae9b77038c08e4db9805201c26aacd55012118ae31580909b6f00dc08b4d4f8aaa0eb2310c6210121089e6a782269b6b16e416f4db3806e00ac0244db181760a6c6ad4daf812e02a42f585790b520b7a6adc0371aee1b1c32e8225001e00146ad4d77806e185c31b8d769ad735ac115467d8dda19f216dc5b905b5357e13c82d68c07004c0488d5f0c05199636386649b5b071c1754dab8082072422e81328d1f19fc34746198c320242311c623012136a615985ba9b4f025c16b4da58c2618726d1c0e30229368621e849b0909351e0218d469b3f0ac419c426580b60992339c7150ce5182636386089b3b179c38087150e25183e30786b09a8f0abc6a34d9b886e138235dc7150d751c0e38287028c5318a404846ab8e2a1aaa6ccc23105d5365e11a82ea9b2b071c17745f18bb212842f84d578192355a38fc7210e3e34aa6c9c401015d36460638d809b1f025c04e80788cc302446af86609b1b07d4291822c9b171bf432c4d6d8c96184e37e8612823b00e40488d6d023919c639086709b13035c27681ec8cdf198433782c68c371c3c30d466d8cda0b1a6c3ccd10be136166958cd18bce334438f46d5998e1b526c1c70f0cc135ae6b586589afb00ec6be46198c421c3430c4d8180be01e2312c62501211a2637e86889aff13542314d7d83ea089a6bdc34d08a60e0a6bcc0290c6702cc6a44605807202f4300c0910c42189430086050c2218cc6bbc04900060452337c70f0cdd35d60328d7387f602ba6b8cd6d012135a66b480909adf1bf43194d6d8c6635ae37e86249ad3189c68481149aaf017c0cd80788c5f1c343174d49809202446a486108c7b1bb431e46559aae19526b3c1ad0229359601f804e9ac71c3432a404d807e013231dc70f0c753586048863b1abf1c3c3114d559aaa18a20bdc06102f5357607281308c6b18d4376865a9ab704540248d598c5e355e38686109a9b018c6a64745830a1d1267ec06519f9081e01982069aab0894305c60b0cb9354e15d82ee9aa31c8c371c7150dc5353e32e80910c1618a26a6c2b704e5352e0fa82248cdb02443368d498e1a18826a3c1f70479014e01f80528deb16bc306c60d0de935162e885ef199333242ee4d43881e0f720bfc06102fd0cde20484ee866b0cdc05483349a8316142fb4d3f8832346a307c60f0e1134f609382ee9a77174c2ee4d3982c2062a695c5d11a5534de06b81ea9a6b176c1c084549a5f072c19c80ad09ad138e2f384e31a5e1c4a699c1fb004d34c626f86ab1a5f1c543664d2d88de040c2254d2b8bbe17c2694c4290b811ab638286ac9a4f1aa435cc7210d71349622a86a90d6b1c8435a4d238042008c2854d21856e09ba68fc2b504e134761dc83dc9a37177426f84378e061c14367442d885a026c21b4d198872110268bc02306e534560fc828b04dd344e23080ea9a23019420183550789343e07281089a1b1954386866c83cf026c05581e69a1700fc0678147009d1a2e3458d098dda18d2683c52f0715341605080a7004d340e28a8d018bce1b64382871699ff0114201838899fb10141e24cfb819e06ec0a081e499f316ec2e182b319ef10340574cf5837e1342679c0cf007e05340274cf18276039408541ef812a028c0f541e983de025c0f44cef89d60ffc21a4ced815207aa675c03f01a209440284ce9807e09540284ce781aa0b72672c2190a3d336e032835119b5338e1fe84d3808a0d3c1c544cf89a602ac2674ce1807e034c0284cdf837e13ac1ff84d499bb00fc069804e99b70f5c1fd83be99b30ff41c44cd7842a009a66ac5e3074a120c669c5e70d7233463908710999f0ae41394ccd83fa09ba665c7010daf1c5436b4cc98dfe331e390871e998b0b142d84cc383fa0ad41214cc18bc6126c21e8482997f104c65e4283858a0a0a65ec3810735) (q (ReplayFast.packedGroup 6 0x1132735c21905cd399e093846a9cc30a1440a8cd38ba2177257ac6fb10231b9c2ae480d87721252402c42509ed1fde09382ec8fdb126424847e188861f5e35887168f2f1ab433a47538772123a39dc6450e2d1c9e093846f08c905be0b784908d7f13fc0134663856e0ce2245c35b0a1d0f4627f84fd004d0a161e886bf0cc6122c14288108917399c40287270fee12cc245428580ae016c14283130f2d0b2e1658dc08e4f0f442f18cd289170f4435f86e71cc217d2243c6e909e50f4602c805d0e761f8472e87f7090e1d4c1e88e67100a122c3938055092205ac3bbc5f50b1a162c05786e9085613ca243c3d11cce2014245872700aa121c3fb84910eee108c21585f90bea070c3e4c58d015d1dde7338805091613cc0e685f90636399c402848b090e1fdc248805900ae016c0c683050c7e1f2433882fe8e77399c402848b0eee13bc239873a8eef0f447338805091617d42c5858d0bf21c9c02a842b015e070c24884870fed1ba60f081d9015d156e2398e42850b1ddc16282848917016402e8499096612e43fb87ed087a122a244c2bf0b410f467338805090e1fdc259848f1cd61f5c7338805096612242fc85f50636158c1e8805900b617942ad43d180b2017402b87170bce1914352867b07a239b4207875309e607340c6455b9ce22bd2244c81100ba015c02d880d0bea15a42ad86e90d4a1222735ce67100a12cc735848e9ce70d6c1ee4e6b877220342f08e6b0dce1bea738c3050f91122620a83d0890f399c402805900ba397424384890fc2126421e87ed08da118c2778ce30891399e73387c9061a1e5a733c5e50bce191c7338753062a1e5a737cd9d0bb939b602c805b06220bfc3e44e6b80ba016c2ae4e698e061b92733c05900ae39960e9818c9cc70ffc21580ae9cc3017402d85690afe156c4064e5f880e168272ec43b09111a3601d868d0d12182c312800b0459396e02e83f30c41396602f80c9015d0c8e17b83229c3f0f0c1e28b3d86a20f8a597c0d71c3d2c9659e8b2505562cba72bc1bf01ae3752345c03908a61c143458116967b0a7c14e8b3c9cab0acc2db8e5388021682260c4c1091d19260e080e902ed0b6e12982da80db01b432481d49c6f034471b4e51820207ec01384fd043d393e28e83749c9b12bc2474e4b826204e422e81589c93123c0bd466f84f607cc3374d5580b200ec15381af1aa919a628486689c8f0ac416e4e45897213ba721c0d503c9390618a810a8cc3016c15182f70cc138fe0f882249c7b037c6e48635022912ae36284aa9c770d4c1b94e3987fa0e2a71bc25700a138d62c585f49b7307c46dc8db29c67102c1c54db581b236d26fecdfd05f938c620483908cab0a8432a8db29c5f01040e380ae9b1f067c6c74e2d89d607b2715c4b90bf138a60e481309c4f0c5c16b4e258afe159a711c2a103ea016c01d8d549bc701046f14e21816600a40244e1f89d607aa70ec1cb0665386e15881cb1bad33de0e58cf69c33169428085a29c2f16040574e1581a235926aec1c700823572709c5210715192630d86489c230d4c1bb4e0f9bfa0bea6ecc40d1bb138361a7838899ef0afc67b4e078812381a316c62d0c39382e6b38e098c6a08aa703c461071d35b66b681d49c0b10241c44dd98be63762701c4610711380668480129bff0ff42174dfd8ce21c426fdc34f08b60e226fcc02506e937de0fd821a9beb114c08b4dd9857e16926e5c34f072136e63088d63044936de0fd821e9b630cd419982bf0be936be07281309b1b1a0c2f3466f853219bc1334d87833a3602063c0c700a136161a7837481e7061c036861d0c5a03840794d7b8052353a6b5c06d0c2618726a7c0491ab2359a309c6130091341e25c85f48e43035c2174079833a01e20cdc19b177d1c761fc8dae8c33015c30c42278076089a38dc03b1ad51c662ef8d868e2b0114683471380ba353a387c05d1b951c3601e8d8c8e0b0fc46bd46fd8bbe361237bc0451bb11bc60d38db68ddf069c6d846ed80ae36e236cc5df1a89012601b80488ab717842ad455d8bc215722acc5e10ab1155e2f085568917178c24544878bc6121a241c5e30905089601d822480e3015c038426780b6099a0b2c05902c9059e02c816680db015c03643a980ba0ea21c1c03d070508a601d8228845700ec11541178072045a08cc0390231046e01c811a822b00e408a43a780ba0e9a1d5c05d075501be02b806e84d3016c13443ad80ba0eb22f6c5df0bd90bee2f282fa8913178c24444858bc61212180c5e506010bfe2f282fe85fb179417e45ef8bbe17ba369c7050db11a8638a87128d0b1c5435046418e2a1902328c6fd0ca118b637e862c8c431c3431045ff8e1a17fa341c6850d0519ee342867a8cd71a1433546478d0a191a368c6d30da11b0636986c08d6f1b4c35b46b18da61ac2352c6d30d491a5636986948c8b1b4c32246e78dee1b9a36fc6f70dbd1a8e37b86a28d271bdc34946db8dee1b6a370c7210dc119fe33f86f08d9319fc36446a78cfe1a9a363c6c70ddd194e36386528d8b1bb4362464f8e1e193a2f3c71d0bcd1c5e38d85e68e271c4c2f347118e22179a37dc7190bcd181e38b85e68b9f1bec2e740138c0e004a2ffc5ff0025372601d8dc89acf038c01c8d669b43178c6d045f18bbe17c268fc0631a3d34860318d209a2b018c68a4cd9808a) (ReplayFast.packedGroup 6 0xe2a3dec5371d5d1eee1a883be8d3b0ea42ba86c70d391df624081668ef706b407181168eaf04ec099473f854208b233cc1b3022d15660cb8e7880ef174c2ac8e2b1a0e12e415f80770fde19e453887d10f9e27ec5298599066202bc39f8a47084e13cc0f1887a8e7f171c2e28ed08cf315642e98e2b1a0e12e419482bf0f7a0cb43dd8a350b3202bc33c8a01084e13cc0f1886e8cf3341c53f85690b8a19e438886e11dfd01de2ac8e2b1a0e0afc25c85d30b8e171403b8a7f06621cfc409880f15ce1654057875711ca1ba43f784f3153a109c7688a888eaf156471585d30e7e2ab4568831b0b92171476c473f8ab238ac2e98d0700ee29fc1988aad063617242e2858f15aa1cfc76c88e88e7f38ac68382bf0b32163c40c881b015e12e42e385c50dd21fbc2798aa1084e3b44546407785ea15647158d07057e12e403b8333037a13c4238886e80ef156471583310b92171418d8e0f155a341c2b484b90ba61cfc04d84010b32101c27984ef12da2b44238867903ca2a2403b83de8e7f15643f78e2b0b92171418d8e0f0aa62ab468382bf0ad2171c2d08abd0e7e017c3be87fd0fca19e43ed83e106b6110418b86a90eae19c45f8473f8ab238ac25c8d07057e2ab42a983310b422af42e485c50636383c39f87d90ef613ba3ecc5591c56341c15f85690fb202bc25c80d70ef613c23ecc7d90cf21fea3bdc5591a0e15a423888990cf2220239fc77b084e02bc74984710e7d1dee27984ef08e20f7c72c80c90ef60c5c0f24abd8a060f12556c5591c560c6c25c85c90b8a12440ad8dfc94ff28d42c78a3891c3101c2af87f186b20f023f7c4b91a0e11b4277846308921b9e29c8ce28ab3174c2ea8a19157a156455684b30bf217d418d83290ad2163c52d8ac10b9217142f387110cf61b8417e855702b60e8c24945598ba6175455e8a190b92171c2e28f01065e0cc4194855914b519e62e286e68ab31fc43f786790bea15a42cc858f015e2b042ac8a7f0dcf0e94360c6fb0dce155a33cc31b0fe21fbc24c84bd015e14045608cd514fe238417e86790d821212780c5d50b8e17242e98abd0fe21fbc2fc85f7093212fc25e85690b36163c0578f0114b60c344e14f019582335453f8559884e2b0423f88e10ab2259403a8ee39c3e0f7a470c42708fe058447080731c3e3b8a77fcd070ad228d4511858f1c9a28e41d185569dfb010c11f801d015d3bee40a87009df316142fa4ef786ca143a77ac1271de7123c6b8846a9de30d8c2874eef86ca2052776c3b907c13bae0358ee98df61a8c1ea46e58dca155a773c027089603f407d81e49dcb15ac2ab4ee3884e01cc1ef4ee188e6112a76fc2030a213b7605980290c311f4e2ef85e10fa61d343e64edb882a16b2404c06500c2124a3f9c8090fe6128440048098936128c4044ed5869a180a768c3611d913afe74484e0980312e423245cf8b9e2fd6358844097e3058417e4bb788da112a5d5c3f30af21b1c3144ba980ca017c21283de8f63098c3d84b7f80ca018425984928f63018c3d88b7f030a061c5db4b7f8f62017c0318b5903062dfa5c0c43b08852dd6237844a96e7103c33bc6fb0c1a16b22acc2630602156437386768deb1bd437d47c18df61ed636d850e8f63017c031806116e62fc40c48baa8f5711c476347a580ca018426184968e9b01940318e248e4b1794707463380be018418fcb8116e9015676887a5003602740988139013e1f0423881430f620ccc02a80610e9a1ed40b081d317e901563d8801b013a04c43e08143028a04fc09c846f08e2117476887a500ca017c02a80610f6a1d3439287ab02c2074c18e831f17522dc45fd8c01162603c41f886328f633b4c3d847c19da61f043d84bb99796061c5cd4b819d7e2ee40c38b808f83027400d81391daa3b443d2809f00c20ccc3a681611db638ac3e0832118253b6e04e809303d63b6a5bacb7517e93b6e3a6816100be01845da8bff03122df276cc1611bf93b5604e801b1daa04c276bc43507bd3b5676a81050f013b5676987b11a9603b476887a50bca1d343d5816108761c5c32286c1031612140e9849909e21ed2769c06500c21252768c3150f013b3e30784429d9b019402f83de9d97028404984349d931f5c2204ec7897213c2762c57f0b813b0e2ee8ec18e022eb636b851096eb2eb40c48b749d7f060c0c28b5c9d7b061c5c44ebb856a07f411f4eb99ab2045275bc12708921194233840909a5383e1318e0e9d6b330424d8eb38d761b342704eb180b60a643144eaf83ee092411f468787de0d341c1868707593ab627484d69d570fcc1a6852307053aa624883c49d4f0a9c0db86249d4b070c18481768bdf175c2f74ea3837a02ba750c0d51d3f06fc0574e9d88160e3a74dc5b907fa10c274cc2ad050e3a5e0fc826e8e3f1c7c37f4e9380823a4a74ac60d0e0d3a4e02284689d23102c2fa4e8f81ae03245b24e8d88b60d5c2fa8e8b8a720e2a333c67f0ccd3a2636887169d0f018c15b80ae9d0b037c0718b509d0707cc13f82649d0312e419a4e7f838203a409c4e7d88b639d6204838e9ae3100c73a42e1834e35c408d42d985c2026416c4e7b8872110a73cc0e702ed39de32086cc9ceb0d541c546e58a1e1b4c3724e718df618342d84e61819a01f240ac6d70a1d0bfe19082fe850b39843808285102a177c3504e6d86e2))) (q (q (ReplayFast.packedGroup 6 0x1134076816f0922056c18787930c0e1c5c381864512923c7469d88c0929334ec4ea4793884a13cc6ab83e28dc33c4c69d46c18ba2174c54546a59f1a063a333c6451cc9156e224835106e9063e0b785e10746063c30387030ab6230477c8cd3118d156e2f087110dc23e2c4638f751161063e1878f8902de12440b98f7705ea063c248817302de17841d186070e06199c36085690bea1a9421285c109e6156c27746a599a6276a333c5e10e2e191430386d30e0612440ad8f7700ca3c74076844d06b6143c3c98d3b1bea27720c7c15b0bc216a41d18de50c0e1c5c38186d30c8a1a940c78e651e3a252407686c115ea113478482a506b60f9469d8f250a2615e43338e829bcb2c641e0802500323c1c2398de49633026c1fd83d389e62c64277418f928e267403583d3031e0d6c076844c9293267c03589489aa30fec20385be8bdf15cc7c58d510bdd2fd61b286dd9dee2fd436e4f8d861e3e32693c3671a4d330666085dc9f670d9c7644fb186ca11021e1c3fb07853ebe6c38e1e9f5b10ec76443c3884a0f0a7d5c5e11f0d3e9e6d48f6a865b0cb42fc4f899f123e9c7d4cf7512fd3e9e2fa856907461b027d2c7070dbe14927d1c2d50b853dfe35087011efd3e267c48f25136d36a66d485c29f43151c2e14f899f123c9472586070e0634ec27c89e89f3f02a40f24f9d81be19927cdc12708c93e6621284f29f2f10942774f95884a16ea7c9c2d5059a02ba7c4ce4b1f113e460e988549f1f15a42e04f8d86b20f04056809b07f6101c79b85bb0a8e0b5a7c5c5730aad1f062f087c09f133e147c3c6070da63bda7c2cf2513c53e0e20380ae9f030c444614f7f9a7625f27becf2513d93c8640a8f209ef70d642854f7988d6118c093847c9e6f0fec79b4f7782ea12427bac3290bf13dce3eb84449ee30d9c68c4f6f89423afa7b6cc9119120e4c6414f6b880e169a7b4c5e11a0334042884f67857e1702360c5e10d813d962d985f499831c0435d8cc09ec7074c44e4f618b820b442a64ee59cd23b9238fccd3093a1c7a7afc3c507f60f8a783c065004e04247834f5d81f6377a414c1d310513d6e2708437886e17726f2c0650892112c1a88de49eb312845544f5780ea0f8a7aac1c30671075e0eb80ae9ea70ca42fe4f51859617027a7c6b10db93d362e485dc9e9715bc36c4f49838203a40bc4f4786b20f127a2c73b03213d0e20c8c3a9e831bcc2d64f3f864e0bb279ec46b08c6048c23e4d278876397469384409e77128c5594eb593a2231c75a89c49e730d9477d4b1d86ca2c72365c6b90d953ad60e98eb49e6f101c2e04d8d9b1a0d1279ac3810a493cce66985dd0baa2712798c3651a313cbe358870919a53cb638485dc9e571ac43848d3a9e5315bc2f742e180720b82793c1d318753c962ef8f238d423c863808cd29e3f010401f814f0e5939a67348d3a9e3b074c0c54f1b883239c278cc2b90b7939de0e984e51cee062a78bc1fd056a09da78ac1b903d52bd62f08af49e271c0c3214f118bca17844c84f0f8e021772725c5df0bc227b234ec3f30d3901b605a806c960b07247254661835e19822ebc5d716093a9e01d8ea69d6f11bc75b468b836a1a2a191c2a3064538f60d98e3c8d3f0a6c34f4b0d881e2c32583c031160d2ab65568cae8efb06c43be4e9b81b23a6a756c1bf1d590b6e06c82da9e1b06cc08a471387e61c4a387c3ef0e1d1c36152870c8e0b00f43824cd5838a33525fcc1c517f11d5e0dd8756965f06fc59746ed81661bb2328c5310ca12de615b8b788fa717943e94ccd856a3332785c54507153c261e08f0786a21132782c3750891079e0a181e69bf710246fd4f038baa17726c3c0c91b0d351e1228d4680ff033403f4ebd898612425dccbb918252c6e58d8ebd17fd2c361cb8b0c95432d345508cae9e0311841774a8786c62a1a6b5c0291ad53bfe31a811a9db307c415382249d13039409e810a9c4f094c143851d03f2086a707c1c51cf137f605c83ed0c3137d61a98dbb8a0a009a664c5d1199217b26bec5331c65347e0fe8d1e9adb0a9c38d4d6b816635aa6acc0bb009134562fa833899ab101424684d48fa3035471381e48b3f07dc121459d8b3a02b42cf4651849a07fc157823e8c3b148c3e842098c3a19441044c9f8876110261ec1f10fc930ee74484e497f312340bc4b8587ea04725bcc3031a2919960d380c10239099613286651d612c763558440963706240c18b7c963311cc0f24b13836a37d2586cc9f073232aa037c02f016a01ba585cb19163a0e4c58d4289814a025414482dc960f0a040384b058ade1492573c045008211aa307c60f0bb92b560e984e4957b02f414d8621023a18440018048955b0e546524aa1872e32ca54ec01506260c5c0844a8d83ea089a544c2a11af929fe61d839718791a566b68db287430e8434a870894e31a5c32b4a01854e356a4fdcb53034e2d3a037c18900dd25b64b68bf9030e2e124b6c18903062de2474c5d10bd923961908d2a8c5b06b46dd40f581ea2c345818185161503d607a8b07030e2c4a07ac18903062c12037c06f0c5a03d244cc4391a6904060ab8155020207ba43dc0450082119a40dc22d0c6a045a40cc045008616142a0481380860104177480f843a1ff6189821a8ff7356408d47e58536089a3edc277061e09c23ecc1f10fa30aa411647cf9a0a) (ReplayFast.packedGroup 6 0x33f42354c4b82420bba56bc2ef05da08c47aa45ef95ae260c4bc8977093a3f6203ec31720e6151c27f807d09fa312c1888d310bde3b4c013901f20ca12d427385c305aa33e22f7cc4b00fa41d442f84f9062213ec425832110b6216442985ef1099312e27e84ff09f60c44698903f09f2312a698d00f0efd312e839854700fa13ec1888c4b20c20b541668d95210e41ea625c4fb146e1fc656b8e6e80fb13e483985471a620c44728900f09f6312c3f8807d0b7a170c81884232102401203ec3110a8e13fc166807d1b2a065468b8b9109291fc66988c4b20e6151c1888e51201e13ec0ef807d0b7a170c3f8842309ce4114448c89118d60d0c61b407d8622151c27f82d5059a01f46ca90831a2e2e448284c4b9ca241cc2a38d31062213ec73f8c4b0b7a170c81884230b4e4114054823105e2097c8028121028204f48094e7fa0e6151c1888e51059a38ec6ca4e519ca241cc2a38d310b7a15a442481df202a260a728d0730a8e34c4424877f211a0b54128807d1cfe03dc3c08e509a6341cc2a384fb20c241cc2a384fb06220b541668d311b2a0dcc1a7907906b63c9453b86070d5a40e283cd0791ef134c627d84ff0efe34c427e903ea11b38ec28f508b8bbe39ba698c98312e625e44bb8d3112e14226792885e9b2b147c1228d94a10f41cc16680ab067213fc053836f0142341480f908708f604b4176508782420bb283dc5a720f542166b2825c989701f47308c4a9cff077c0d08159029e11c473f50838342018484181a090c30c84430508382d602bc21184b109e5420611885a6a0ff072c19c507da02e053a83dc42f0b7540fe769903f004d41e681485bb081a169a805c5d5201541de4d68c9f138d41d60818ee0a0e70c54837507183ee34f2837cf2512190bfe13182fea0a3065c24a4d51895e12422f7c3a50bdd29de2f285e114ed298e2f185e514c531861b7844c989f12540308026989740c42df4b9180ca41423f8c48f1aa21fc2573c4ff1ef211ac02a8ae697172e2c6308b9504fe313a5c5cb8b04f60a045c84b8b971609f4625494f8642253a836c32105f941ae1ff84d6a0d3024c04f82d6a0cf147c1eb85baa0cb05b42485059815a4162831c2ad04dd0bee13182fa9fbf025c7ef5061a05640c42de505f838204ca6d3c0a91b4d417681d905b85620b5a82cc09b05ad415e0fc8274a0ab10bc2e05053838605fa828c351004d413e15b827684cf1554133504d85de0bac0e381329ffb025c7fe504b824e34f4824c2ed208f0aec11f5045857e169a821c6b511313cf6204838a98eb114c3164ae79e7a2b9a638c3b507b92cae5958c71072a31d26bfc0a9015a0e2c6bf4ae79a0a2b9c013503f82da40fc820cfcf092940fe2478491078205b46824f9d80ba0fcc7ce502b8b8640ac2de503d8b4e170281dc099012e0ce281cc9b71a32271281bc0ed1ee5403e02180a5201d40d681885c0a067048c0a750318132026c2d34feb9fd634d2817c4bb09e540b665d8c990bd632e2815c401085d40a61ff842ea04f0af411f4abd80762af2812c41309c9408e09082f0a04310f42518d34a03f009c07e844a8d7b127435e501d824e0bc280dca370bb93f9e6b2825891230cf419f8c3091133f9c44884a31111406644d849b111d0776190884a83af07740eb5017837a0ce280ac6d9067e0cf46194d9585d6365419c501382fe0682808c1ed034119860fa86609a631274698500f8082028c19c82f0a01b04bc235500b8ba62afa1d7c3df1c3e0ebc67e500988763f52714c4671c52118a561c5d10baa2b0a51ec5d11479401e1a7838ca00b359412f50038baa39ba551c5df0bc22a8a800c4b91df13ffe2b58f349fab3f543884ffd813613627fdc58d0bed107e213841f015d3fe63068fb49b77140c6dd4ff786d611327fac3751fe7009410d45cd8b9a12127f8c11305e13fbe10880269fdb161477c85bd1c3616ea132c29904c93fae35a86fe9fd3105c61d4fe7893a12844434fe586ca3dfa7a0ceef1e811af635e8fc69e9f0d9c64f8f4f0a293f8e04d84d69fc3178438b4fdf815610ba7eec381195d3f6e20684d09a870e8c6a14e73874639ca7ecc5d11d7e0cfc38c4fd7858a1bd27eac6b9090934c61b084131a62327a35ec6bd1fa71ab464f4fd1858a16ba7e7c40507813f362ea860f1a313f2e1b08d189f93126477c4fc7887612127e2c5c71d912b5e2f08ad682df130c0b74a078ba6281a7e1cd4b08c93f061ff83b107b93b5e02f80650126028476b4fbf88520f7a51bc5d10ba628da7dec5e30bc227327ddc5d512e93ee67dc89d1093627127dcc4a1093a26e2573c0a309aa2b9a7dbc09b09a13ed620c8cc49f5f178c2f08a209ebf3d7c1f04fad855a09c2508c5d514213ea61a883c09f1b13fc27c87ce91d3128c4744f8b8ade16b27c4c4a119912b5e2ef85e315ad3dfe2f18fac9eb3174c7374f138bc639ba784c1d309c1063e0c78fa91ef93c1e1668258846f08dc19282f09d6b12747ac4e83819636026f2c5e11cdd063e2f0818f1df23dd47bf418f8622063a1e1cf251305063e7c4818f078634441d18f2513b63ad442f846f08c5332e0e98ebe9633104c26f4ab1999617721e1c31107852a2e081844c87870c3c1e1494989462ac21e1c3c309e63ebc0558b188f27151c28f46a58ad217d20c7c18f0bc21a947c4837109f2)) (q (ReplayFast.packedGroup 6 0x1845c38bb2a1830dc408650bf8bc617943e24ed582660bb20b4c0a102d12c1e11a825e82bf0fbc76a415d82ba057c301496d92da2c1a85ec09f013a0cca85dc06300c20ca418550b988da119a0eac18503a942de2238376a16b0c4c16e825ea167175478750b1804642be24a9051091d42b61b583b507c142ae26185f49b4b369437650a98832270a853c48d19e942960f8822887b30f6406683fb08610f6e308804880f70f6c03d50a386421bf2850c1db097613c284fc18f091d42762c58d06a137132c71a489d8856227280cc58d0b79228e166823104bd168e2d185ba913f16242de489d83c613da444c8892032228a43ac1cb09a1211622d8cfe8e6f0cc409943c98792140444f43c990aa0f2418988448793178439b88a1113a0d6c35088550de60c3443a826315ea0e8c662840f07920f7443f489d89f21f0444e50998652365a84bc44b212b1254707848ea12708041384f0f902a3c3a848c5d5156127fe2f28e6e8f6703341ee47378f661cdc4ff8545106d28261b884488a8716142a18a090b75168e20685a2a11f13342fc508786c23c82588c037162142164a5898f04c62792588c039007a2c42841c037017a0a640484f5d82ea3d72840c12708cd346e2ea849b1a3541ee17b855510f141e65588ef69a4b346421c8d249cc30f647305073884a0f72838c2a70455419e2ce85a1081a17e2832c2b904ed2fde1fe838e970713bc06b84f096ef2ddc0c3818317052dde5bb818917ed2c1e5838b6097632d9c5da818517812c1e5de818517610826018828104122c1a830c01f06e9417e1a98374a0af08046904fa987f63ea2828c1c502ed40e60e48136a05f146c10f502d80460dd216fc2af05bd407e074905ea02b04dc04b8d64a027100c1aa8390a023003400882269047074c411482b9146074c415457b87f215ea807c4b3092104d607281349fbb049c0ab4f2f88723cbc2214fd5a0e2412a7e7cec30b8a34027e0c21909fe3394173835301f2009a7dcc491092a0d647e743bf880a0efa7d7cab10a290ece1f1843507660f82772cd431dc93ca615e825a8dab3ca436a85109ed7130c2474d738372018406b8d729e83018c02f82950eb13756069803f03963752767c063056a02ba763c20104dd39fe06683d900f539462bf85bc9af710647a0477f80860104177877e816702cc6bd4da182c236826d4c5231991328e1ca8ca29b2b366c69d4d938e0e17723d9c8130f6535fe0a78d69820a11d2698cecf0bb918260f886091db10c8e0d78322960f02dc5834a638bbe298a53bc5df14ed1d5e07287568e3b0aac38e4bab80ba2eaa68bc0391ad11a5605d869485170a2c82b84fb043d18b602c862c99f312e42794cbd80e60eba51ccd17021528862cd85f694133be42c28d410a86386c2de49ff9fda35024abc86d1442103c698897f19f211cc2388a09142e17544ab85dd14721c1c2c284250d2628cc4ff8361197933e65108cf91d8e103c50b8957147216142d98a331d3a3f724abc5d50bba1c1c3068cc512ad34c62fa8d07142e12cc7d79002944321b467c8d311a0e285c27984f7096611cc5108a09087a35fa698ccf91a6213da6bfc5d51afd34c66988e2b142e17542398a09087235fe7878cf90d561aec27984990966288464f848306b60d841d183dd13fd34c667c85f309e534be06b8d9299f333e42fc81bd0bea0afc199830d12fd33e625c8a170966288421e886d12fe077c4678cf902c2344618689f899f328847d784991fa932e62f286a092af0c4c4ab47c9858a0d122c5c58b0f91313e1d8848e8b470acc75041d9896613ca07bc0990136168a03ec31500fa41cc2a380f70622313c698837103b1313e2128da90b7613e41ee84fb1ed50766839854700fa03dc2128ba90b860b540ec8cb9189e11e265cc5471b5216ec0ef84f3081a13ec27c85a683b313bc27b81d919f1313e21285c305aa36a42dd8ba9189e12dc20384f3033a0f7a627c6e9205e02ba07bc07d09fe0c4407b837109fa113407e810d1a62009a086c05f00ca0f8207bc3111a6203dc03e831109fe043427c84fd023e313c65c8ed3004e41947e084d70392212469782ec997311f47698467004e04b44244c4f80fa043427c90730a8e13f408f84fb01ee11f47af8df1155b2ab45a6411f9ae238e41ee410d81ee11f4839807d0a8e13fc1b6810d09f613e428d84d5023e41940b68f3d092a0ec43d084d70152169c83347a1825a119a08fc10d08fa1e84267811f10bd2b9e7aa82ec89ab135404c82cd15af359413047a19afe135435ec12d0bdf119c79e846489ab090c842819385aa096a08fc88919710436013810d00c2017c049809d202103de03e80f706e22a2a07bc3111a6201f427f84fd01ee047c0138d0502d30184032809d1bd6202207bd0730a8e17bc27e831109fe13ec03e8f5f00be009c07b816901d6048409184cf08ea25e47dc8cb882d303dc27e8f5f02d203a40c984d508ea054a26ac4fd09f234441ee84211c72135457345ef80fa13fc1b685ef023e2e44627411f81ee41940b680eb092a048c08f83b109ad17be27c807d06da0c44839854709f617bc00d809d013e02847c683390b4e135457384750f42027405084d5205917be03e836d06b60c4483984fb0d7e03dc35e80eb024217ba35ec0e915ae056c4c1897312f21af44bb4d119a22) (ReplayFast.packedGroup 6 0x30408a42db8152382208acc7516d2280416d805900122d440e08b4f0c5e045263acc7503922d3a63ac1c516a2072c5ae800316ae368c317c6350c5d28061fa8a0116c118be0018b57050e444c58142db850e2c0c6f98b5500062d5c01d81a30c52182c0018e3f16ad04560d18114850f18bc5ae81c703862d3c5a882871a12359a143cb6b0c5e2d740e58b69038606f45a980bb050e2d845008b5100b2000c5ab803b034618546d98b5505b60242500c3f907e22db45008b6285b7000c5ab80a905420a6c16d42878c5e2d740e18b5100b206f45a980bb03962da40e38b4f1d0a2dac0018b57034602a41fa845316262af463a8d0916b60a8430a8b591b660a1c5aa462f8c5e2d3c0dd90fe94030d546be462f80062d5c15381a3140218bc5a980bb1ab5280631b860b00062d5c5b581a30152280476c8dc9017a2d5416dcb5916b60a1e14382daa1cb16dc21a4f458156025c21a4eb9818202f4758d0e516a5075e05e8db28007000c0eb88af84922daa0ebc00316aa075c758462f837606e445741d783ae2c0c01580bd0092184431790d9038e070c457d133169d20ce67990d08e3b0e3c5b041d7a1d6000e00181bb16a603460e3910c802f14dc11f4003812e01445a78b03002e2d3c0018b66802f2d4c0de8b5d037e2da40dc8b510152005c11f91390a422db46b383f9055618dc88186c7017a1c7200bcb53037a2d740dc8b51015602a4051809d15da07f45ac830b05ee20cc0eb8f45115d000e58180bb00062db489c81f716aa00ac02486110c5e44340d181c3002e3a1408b4003960602ec0d191371d720004001802b1a2e2d5414f82a5221a2d6c0688b589d7302ec0d1913b0092002475c513b806e068c05d8d4f1a922d4415581c316b944e60549119047d44de1fb83f907e62d845b4884516c51c7638e8b5aa25f44bc5a94f0d8c2218bc7865135849a2daa899cd6716a144c61a08b5ca25f0d045ad510381c601646a3c1a31a2d03466a383271d31005e88c81f716aa1144012801d002e44b45b0845316d22d9c2068cf70be6072c0688ead2206036a896c40b0721378e06a8de2a2570e5c5b0511185d24362865c4d3220d3ac65b5824d16b5382612b8db49a1b1894004811499d333cc87f411b9c12046a1c2c34116a503165b685ab07da03142908297015a11441c28b4f007206cc40d8b57056a2d6475886c70af217ac894481b836600e40058625023a362c888400b8012002c40d42c78b56031414b82bb056e2d5c5ac8ce916aa2a2468682c6870b0e1486547e580b607d43f2512996d2449e22d8b66a24b2d3c1748b5c8e7f07cc39f40d18162034458180d516a6069c015809b22462d8402486110c5e046c228838ea247034458180d922430e5c5b250f188a2114c878511fa1e62d4a88ec56104ed446e317911b05d2046c5a7511b9986446629a8b6aa22f356c5ab51158aa609da889cdf31c7e2d52888c00f0459443e01f80d1015d443619f8b5ca2170e5c5b284e716cd203e5ad80b11ab236cc0028b5521be14743f28b5703ee09244075101861e4192151c05b0546189286ed0dd16060f94093910116ca0fa45b091099c1a441e1cc8b5ea2030f94093910516c20fd48808b68a20b0d5c1c45101824244045ae90ff21fb43f45b34dc785360a845ad8dc716b1440e20085f309ce135a880c127024a01041f283ef07ea0fdc5b18b6916da01942f98cf709ae139c88150dd824e05048808b6521fe2d748828b6107ee437415f8b6ca20b0d5c66c5101824e4402881c12722060564069910116c9440e747910187d20f9c1f68b6116c62db486d9012a1ff0cfc5a950fd828636aa87dc0431b6601245aa81f7005a009c1a98b5ea1f3068c0d381a5169e2d440a2845d01d204ca87bc1c90265434e87390d316a543d686a8b4ea1e7439c74750f182722d3a868d0d116a543be0fb8247047d43761fa90dd16d143b68738b64a1d7093c5b550e9853a2d72873c39721cb2c0c679ccf316cd438e1cb8b02858f09ec16350e1824a0bb2546c05b1519437e0d381a5169e2d44020806101d207ec86742278c42089c30880051ab10f6e115871b1ac600041ed4ce996d60e5c5818ce9019e43327d4c3d71f5143761f783e916c62d940328dd4987b0f5c5af4b798536089c61e81f516aa2de45ac50db8a662daa34fc69f169d436619e8b5ca1af2d9c67990cc960b071c582813708ba2d9a582c15b160a2c0c86ac14516cd434e5b58e3721a30d0c5ad4b05838e011c1ca839716ce2d7c5b28b6b028611741ff84e7160a1344011851706ea0f5c24a50cf86a6009a866c34316a5432e1c490c988be2d9a1a4c52306920fdc1c150c786060c5c69050c599ee13ba6e7cdcf08d5430e057858b1c6a0ffc2e04ca185aa170c069826094c3298459f8397194129861c98395168d25662f08a60929f0c844fb459f929e2562120c59f0481218643088708b3f167c1304a618bc6179453050b58a9a16ea5fdc4bd1c692ece1a88376906f076c278481d906e074c40e4b41872e0e4c5a04bb183a634e25c3c09f012642d23e6c1d320491ec604e809303d51d0e2f285e10f99105e20b84e48343017c03081a10e861d643d88b868f8f0c843e34b7b8f161d243c2879d074a2dea58dcb1b17612e1e3b384fb0ec52dee032805f00c22e1c5d98bfb03122dea5d9c06500be)))) (q (q (ReplayFast.packedGroup 6 0x2d5c0748b510606006c1fe8d5d07fe2d845b68b690a4606c45464115850e03a400180bf02ca2d941ff83fb092e045458180bb16a6079e1338b66822b2d4405f8b6507f62d8c1ff8b6909020ff45b68cf316a603045ad811505c2150208accf316a603045ad8b57017e2d941fe8b610a4624e41288895022a2d520e8c0e916a207440d881a516d22d4c20483ff21da2d820e8c1d108060fec5b08b6501360e5c58190d51ac907460748b5100b20c0c1f2828716ae00ec048863d0c5619740e8809b00222d7406e802116c6079c13b82f50efa2da420483ff16c22d941cb8b03160a04846b241e796c62db41f28059060600ec315865d0c521b1c2a984fb03ce12045b4840907fe2d845b28523069a15d420a83a883cf0f9401183ad07560d2c1e3837516bd07461f280dd0042102c206840716c22da45b184810efa0d346be4011850e2d5c01d80e916a2016418180dd004206bc008816503ce18f419183e508161034203862b16c22da45b1865d09021df41a682f703a20eb2191c011064617ae2968b6a8647008c008816501d22d441438b570036005400180af0952079c33e80210bd61f6c2d38b590bd20c8a2f5c03b0aa615843308b58895312a45b483f110662d8a254c57b16c20fa45b284a907de2d8a254c4a9085223822bdc4612259079e008816501d22d440d7828716ae00ec02c8303004602440f38b690af60fa41f38b6116c6118429c90128af7008c00880e916a206bc02c8303050e2d5c01d81650122006c00a800307ca02bc0f38b6916ca3a3c6eb912e8953157c2d041e787ea2d8429c8e3282cb005400d8003016202fc057840116c900460748b51035e0a1c5ab830301ba005400d802100062db400880b1017e02bc5b283fd07fe0fec5b08b6916c6148c2f5848116ce0594375869b0af61c3c0e8c5530fb62d620b2c0bf16ca0ffc5b483fb16c61204042863d0d8a0594254818109b607440f38b5280232db40748b51035e0a1c5ab803b00b20c0c5768d130c52189430586891ada11448648b610a460e0c008822c9adb03a45a88059060606bc1438b570076344c31486c70c16008c6b68b691b12148c1c68b609b1317ac1438b57060600842bd85530fb62a245ac4d6d850e2d5c0748b5100b206bc68980231c62347e5b085231ad9344e07483f907ee0fcc5b48b6116c6344c8094aed8a422db40748b51035e0a1c5ab8303004214043ed8b59151a1f46074802307f20fb41fb8b6916ca2d846898cd8850f000c68f812105d22d741438235067a0cfc5ad87d116a50a1e6c48b611a3e0ba45ae812d01d22d4400a801b00060a1c05880bf015e2d941fd840107fe2d8c24b8b6d16d217f424085eb1b8a2aba143cd8916c2347c1748b5d050e03a45a88d1f05d22d746c48b61004208fc5768b6d002a006c0018d2f21fd2bb601e81af00b20c0c00a801b00060fdc048863d0d8a368c5b28aed015e382674780d921a12bb65b283f7035e037457683fb07fe2d8c5b484810bd6059479384a89b4743ac8714d8981d22d4468f82e916ba048409680230a7a44b4809839116da2d8c2048b69092e17f424085eb113535f61d682f52229347e010824319d314c45b543039afa2db418191191afa2db46748303052e008411f913516b60a6468f4d7d99d20c0c14b8021053e2d6c2808d67a26a08fa328c65116d5347e2b08b5899d30c0c68f8b6d054a2d6478b82ab19d1347e68f8401081635565b28d4785b62d8268fc303052e005400d8021000602bc68f827716b20a645ad91190b420b5411f4d1f80360a5c00a8003015e0c0c010853b0486168411f85a705aa0ca48748b5a9a1b0c3c68f830a86072d5c15382a116ba2d641818b57052e0a845ac82a916da008488e4ce986062d7263ac2a916da000c2008dc69067101c364c55f1d51196e19f80d516a518b601d81f500b602fc6aa8dc916a2362c75382a316d206a40d98b53169e03a487e411596ae07c45b0861d0cbe362c305868f0c5a04545b4845321e904565ab8b6103e2187432d8d091b160fdc154803b19e62d4c08a8b65017e2d9c0a290f91a1a2d3a316c3f70552148c01d8cf316a60e0c006862d16d204545b280bf0c5243e45b3462d99e62d4c0d58625016203040288b5b04ae2daa170c25719c1099e0a18d8883830a94133411587fe034c5b384e7086a2dac2dc883281a33bfc83840898c162a22001c1c1160633cc5a9800316d2072c886400383822c0c6798b53000603445a74003822a2d941f581c1160633cc5a980bf18ea2d840018b57015618b40e18b5d054e0224290838f1ae211445b1805d05c118b60018b5703822c0c316829b16b633ac5aa81f116a204545b28cf316a613741f58c7516c2068c0558d670c6e18e430586c9045214841c78d7108a22d8c24084a68c5b2d4402c8e85022a2d941f580bf1a8d070608a8b65017e31d45b0800316ae02ac1cc8b6716be2dac2698e0d1bf61484299845108be2da45b68b4f14020aa440d862d16ba070c5a840c39afa2daa044c00316ae04545b280bf0112068c6b64089822a2d9405f8c7516c2000c5ab80ab00ba01640448b6316a20d540e081c3169e2d7440d8451071102fe05f80c31d6131d608a862f96ca0b6e1cb90d316050a1e5b28397050d045608a8b6a850f33a45814115850e2c0c6798b5300062d5c16d8b5b0536) (q (ReplayFast.packedGroup 6 0x336c5af4083822a02445ab80e916c200445a780dd01063ae45ad82b3055a045c5b68b590c6e148c04442a3822a00445a7830301ba0afc15c8b5d16b206cc6e64165822a002c5b481d116a200445a7830301ba12345b1805d02ca0a8c5b682bf16ba06cc08e42a382ca07445a8800b16d212345b1847f022a02445ab80e916c200445a783030a46206c3438b5d0aaa0adc5ac4165822a002c5b48011169e03740418eb916b60acc156811716da2d64318869702c904560488b5700162da40748b61000611445b38115017e3ae40068b6516b602b427382b3055a13445b68b590a462a245388164822b03a45b08011169e2d9c228800b16d207445a88015003604540d38b5305460ad672b90ec854713a404c80ad19ea05b478a411580222d3c18180dd1a2e002c5b481d116a2008c02d805d16b22d8c202848d0aca0f12048c091055e2d6c15d8b5d022a0e120b2c1d116a203a45b0847f091a1c3c5b1411581220ad45ac805b06060abc5ad8eb900222d3c01c82bb16ba06cc315865d057a2db4056800b16d207445a880e916c204542288b6709d2059467a8b6308fe1c3a08ac091055e2d6c75c8011169e0aec5ae81b3056a2d6402d830301ba0472048c091160600848758ce9047d024608a809082cb1014853411581d244aa048c00b16d200340e88b5101d22d840088b4f00720c0c01180150036000c5b28e5707fe2d4c05781a701a62c0c048845116ce139c268847f091a2d8c02e834d0c46374c34b802d00560e9c5af8b55078e393c5b5409180162da40e88b5101d22d840088b4f0606037408e805d072a2d8c5af848d19b5003600a801b000602c405f80af07fe2d92005c00b16ae003415d8011169e06d40748b6108a607445a8830301ba024408e805b00ba2d645b183090aca3c5a048c0211d7204540488b5a801b002c5ab8021001a3ae45ad82af022a02462908d66801b2d740748b6101ba00445a78b130c721a3c6b7800b16ae06d422980390606008408e82a3001a2d641c182b50a420bb4121400b85ee2d6c0748b6102ca2db4291809100222d3c0da84530606037408a800b023902460748b6100222d3c06e82ad16b20244589416585ee2d6c0088b4f036a03a45b08453060603741598165023a0c8e0e88b510046008402d805d16b20c8c5b142f780222d3c0da80e916c2114c18180dd1d720bdc5818cf316a60eb45b6811d0042016c02e8b5916c60cec2b19064875b3ae40088b4f036a03a45b0845306060e462918266867707445a8830922610bde75c82f68647101c2b1827702ea0f1217bc011169e0c0c143c1b51ab5099e34690110705079e1ff84e709a107460ad801101d504560748b6100222d3c06e80150036000c05880bf015e2d941ff83fb16d21a2c5b140e983a210245b48011169e0f940da83fd16ca02fc06e830308062d8c02e8d16812318d4544403b8812100c5b4848116c5004618180dd004603a45a88059002204540488b6d05660afc15c82bd16b62d745ac8b571d720bdc01d826703ce2d842bd8b6910662d8c3be83f11ac1079e008809116da0af45ab82b916b23724008809116da0af45ab803b01d22d4415f8b5d05722d6417b81f505662d6c75c8115015a016418180dd0046195c6c58d830c761894134816707de154c0f34267812217ac5b64091802202445ad82ad055e2d645ab82670cae0a1c2908a88850f099c32b801101222d6c1578b57055a2d64143870d16c10a1e00880ad1bdd099e0748b51002202445ad82b116ba0ab45ac82f7055e2d5c0fa8115015a0c0c06e80231b0618ec13481670aa615540f3c47f078a2d8a048c01101222d5c15d90d881233ae40488b6907f204540748b5100b20c0c0f38b610a461c6a0f3c011015a0746011871516d50246011809107da0fdc5b2833b16c1024601d8eb9022a00440748b5100b20c0c01186290c1602445ae811501d22d4402c8011015a008c7018d1e812302b415b8b5903ea18740488b60822b004405680e916a2008c00181b1034a2da45a98cf3160602445b0839703ce2d92048c46116d614bc1c8401181d22d44011811503a22d8400881b11c062da2008c01b002a000c08a80af04ce2d4c747809116da378c5ad83ed016200445ae828716ae03a45a8805906462de2133c09116da1f44133433b88c23362191c1d116c204540118e1284cf03a45a881a5022a07445b080231c260a1c5ab80e916a20164181801b002a000c08a80af01621c6a0e8c09116da006c00a8003022a02bc058828716ae03a45a880590606148c1fb90f316a6069438d4091803600540018115015e02c40088b5d050e2d5c01d80e916a20164181802301220c8c2a9855f16c6099c254856106762d6409681f51b92195c6c58d830d2e1894134816303a1099e191855f16c6148429c826716c10c8e048811500222d742f5904484cf006c00a8003022a02bc058828716ae03a45a8830307de099c0d2911e84cf016438d4091803600540018115015e02c40088b5d050e2d5c01d80e916a2016418180dd004600842f485f316d206c43648b6307e2120404886290c5618f4362860b0cba1df425682f508a2074413b8dc916b107462a98501075a44b41a68b60822b0a1c5ab811503a22d641f280e916a2099c5b0840916d206c471142678c5e04540e88b5907ca026c0088b5d050e) (ReplayFast.packedGroup 6 0x6a400b809116ae0a6c75c808d16c601741138b03006e00340038b610a42338c5af802d1a9106a6006801701222d5c14d8eb90e35045e5ae83fd000606cc0db81a9169e2da45a98e0708c233bc2758d4109ad02360038b611ae214840468b5d000e2d8467f800d002e3ae40488b570536114440d90c9169d02360038b6106aa0ff40068045002e02445ab8eb900063a1c5ac8cd91ae214843f28b6708be21145a781b516d100365b3808d169e0f940038b61008a005c1138b03000644dc5b6811716d20fac1f88b6516c635d46b8800d0b1237b45a94117a26e2db40038b6108b6436c74e40bf844e0e64581408d800e2d840058003017e023409940bf800e2d84005800321ba04e4046c46116d20fac1fc813116c9001e0058003000e023405f811708a204cc86e8138800f02445ab82db16ca07041138b03002e0a6c1158d630c22197c33f868f03a23ae408a8b6d072a2d7c5b3800b000636e40248b55000e437c1c18b5308a20a1c5a781b516d20ffc6778ead0b5217a42bc4287828604ca0e8c09116ae0b6c5b281c1002e0a6c1138b031d720f6a0e0c5230261045e0e083ef07ea2d8c08b8b6883830b6c5b2801701222d5c14d8eb9072204c608a8b6c822f0b6c5b283ff044e2c0c1ca910b187a10ba05fc01701222d5c11381168123024415d8b5d014f0cf400b40918086000c0488b651aea2d8c05f80a716c102fe0488b650086000c1fe80af003e2dac29b8e38814f02445b28043002e000c1d180a716d20ffc76780af16b204545b68555017e0ffc1138b03221610d205fc11516d62d6475c85a90cde159c5aa82490ecd029e0488b65002e002c0018b6b022a2d9c5b680a703a206ac0da8b53169e050c09840a7853e0d341f7805d1d72089c58180370016000c3128689014e1c141c18b4f222243c2053c29f1d72089c58180371cb618442908eaf1b662d52048cb6b1a8e005c75c8227160600dc29b87bd02ca2d545b4802b07d602445b681ff053e090c0e88d7116c601746a440918a6e000c2058288802f2d6c04880a7002e2d5a053c0a716ca2d6c0488045050e000c05f8b55055a2d6454486571b0607041528b6300ca02bc15982b116da2d741f6862c854b02fc5aa82ad16b22d6c1438a890cae360c0e082a5014e2d94048804516d6000c1f3862d16ba0ac4057852f0ec907060fa82a516b60244056840308162d8c5b68d5f03810ab60538b6516b62dac1138b031c4e441a05fc0a716ca2d6c0488045050e000c05f42a5814e2d945ad8091008a0a1c5b5800304a609345aa8b57017f02fc3088d630e7e1f645ac8b6d0816370a05fc227160602fc6d940a796b60244022828716d6089c5818003022a16e41fe8b6d1b8610d45ac82a5014e2d5c0fa82c704a608b45aa8d63005618446ac82ad16a50b1e0018b6b01220ff40538b57008a370c5ac81f50b7204545b6828705b209e454486571b0607045b1852f1ae1029e12682af0a6e3bf2048cb6b1aaa16e40488b57049a0b7a048cb6b1aaa16e40488b61044e2c0c0538b63058e0e545af42c787ae10c2053cd5516d616e404882271606029c05d8b53086a0ab62768b66814f01746aa811516da0aa45b083f716d616e40488287044e2c0c21a8b67221613b45b48b5303561c6a048cb61050e02440568b6b044e2c0c6da9120812302b405380a116d6089c581800304a609345aa8b5700560ab45b687d90cbe358c34786111ab22d4c1cb8b651bae0fec5b48b630e0a3aac0488b4e855b089c1568b02850f089c581865116ae0a1c5b082b58a462db4156c11522410a1e5b58521050e2d9474d8ce31ae20f82143c227160619445ab8521017e0ab4204840b16d22db4154839916be0d3c1c68b6708be0a1c5a742ad844e2c0c29090ca8547194c30b4289808a02bc00f838a802f0abc00b426783fe08fa113cb6b21ae38dc5ad41d1836a06dc892401796d609340ff801682cb39f45b34115822a2dac207816502ff3a3c868416596ce16cc200843516b613b486641178d3e2c0a08acb6b0b66100400180d9022e148417085350a662c0c5ab8b61006e10c421a8b6709ce13b45b48b53140206ac05d839516be0f5c5b1811500ba2d3c11380411b8d045e5b58e550b6603a208ac0030176356c6e382a105122d62074c4fb0a910246005800308a20226099814316cd02168638ea4810705fc5a8401196060214046808f0106022400180110566375a044c00b003a007c0328b6316d60fbc5b085330f9d020e021911680232d4c5ad913116a62c0c0088b5707ca000c00685f30106135c0448cd516c60fbc8938b608113000c1f285f309ae1144042800b1d0a1bc4684861521f5020e00184e71cc6376429a8bd680230214046808f1ab5003615e86ef16ad002e01180e916c207445a8800b07ca0fdc1fa83ef16da2da45b1848d0abe0f12005c1d116a200445a7830301ba005400d800300162da408a808301122db4191840d015e00345b28e8f1bce2d4c3328b5a801b020c0058b6901122db4191800d022a00445a7830301ba02445a981a70239024607490e716c102260748b6101222d5c291800b16d2020c006811500222d3c18180150036099c0d382b516a5020e08a809116ae03a45b08011169e0c0c0b2808305462db4291881b16ba0ac415b8b5b16b20b1c5448b650cbe1a3c755834916c6))) (q (q (ReplayFast.packedGroup 6 0x45e186903a822b08d42a282eb05de140c0968e2f1fde064a07bc5d1144a20042e98ad301ee164c2c8893b046a0bac177830d207638ba07bc5d10ffe17545578a250ba62b4c40085a901ee226c09384711a7a1fdc29f8cf708d103162b481150b0a031408b8139058a259c18989c68273171437a413186a20f1208bc59b022e04e471581308273175409c8a0f0652295a09cc5f3027213bc2388853061a21ca09cc31b0ad2103c2d686f90d0604e43e481cd0f56219c1948872827304e4194830f12a504e64f987c30f8a0cc46978138822f15a42e28b73022d04e63d588530626210a08bc117097217cc098c5d5141e365c497411785ea16642cd85690bf213bc27981bd0666045c06a81e3019e20d411a852d04bd045e2ea85c5022e1f9c3f480ae822f11c40f287350dd23b343ea84150ced045608a85d50ba61fe456387f515562b3c71582bf022e168404d8401218a11c444a41178ba6287c2ea8aab09723dd452f8e2b06620c6c3f78a990fea1fe42e485c7213a10ac392896905a6170c5fa8acd0a8e24e208ac5690ba617142c7857f15a21a8437985af0ba60b144b483131395031603b8ac88187133480640bf80460422053c06500860af47c1409180ca101474f4005800a2e5c5c6827b1725023655584a1158d022e2268478811329841cc8b42810f1404074408583a62be4793408389f6417a022cbfb113a02ba01dc043008900b62a38fc0802f01f475e84c302de42ac2fc816b1dea163419940118ad616b2007c3dd001b0f84005c0cd1b0100262f19008800f0afc7514005800a318c13f8c50800b0a0413e8c4c80070acc2db82dc8003089c0028001000e000c5ad80db053e04c2001c0030ca22d5a001c00d169e089c581800516a6000404580070162026404a800b00060a6c63a82a9054e0a845ad8b6516da2d745ac8d770c1600245a883091d4a3a640c08b550d2a0c5c85284dd04e614845b483390afe3762004c00d169e00041508b59000e0a6c5ad8227160602c46a7802d00562d7c5aa8e2716d500160038e8f044e2c0c06a8b5b2256000414e8b5d05322d6414f8b6d05362d5c04580070162026c04982271606002c29f838f08a243ec88d8610800300040028b6100122d5c00783ed07ce2db45b183550185003e0068b4f000e089c5818b651d1e03645a986ef16b5002600380091c122d92004c00516c20fac1f68b6916da14fc0b24005801a2d3c003822707d20fdc1fa8b651d1e2db40088b6880030024000800516ae003c0068b4f000e02c41138b03006e1802007c00b00b601645ac8b5103fa0212002c00f000a0026003800d169e069c5a98e8f036a2da41138b0307322d7c8738b611bf62d9a002c00916b600345a780070162026c1138b03006e18946a48abd1b160014228822d0702148438e400f801a2d3c00380b1044e2c0c0438d5a801300345a780070162089c58180d516a6069c6ad4001800e02c41138b03006e00345a78b5d036600043128d8b1ade1884308809b00122d7c00b8b570e3608940418521001e0e5c33c8b6108a2372a00bc017044e2c0c01d802b16aa07dc0038099115e08f201dc00d169e2d740d98227160600dc00380b100023522004c227160600b401d400196ba00345a7800100123c3401dc0070162089c0248b02802f2d7400380950016005c5ab803b00b601745ac8b6303fa02245c88b5e8113001c1138b0301122d6c06c839916c9022600380bf1d1e0e12041c00716ca3a3c06c912e807700345a781b3044e2c0c01d860516b501160fb90ce802f003411182f0801b001c00b80d916ca00341138b0316ce117c8954017801a005c1138b03000e0e5c0bf400d8016000c09c804516b600348888b56801b00345b0822716060ad40228b5b0536089c581800d16c2002c00181390266437400380b1072a08ac1ed8b5f072e358c0438b6b1d1e18444078b52808b00345b09123000d00ee32d8006801b001c04d9104800f002c001800716c20034022840916d206ac0da8b53169e00ec04440458076020c5b2800716c2089c8848b02807700340038b6100762d3c0da91288077001c00bd0c916c100360418b65044e2c0c883808d16b2018c0418b65001a001c5b08045002e02445ab829b044e2c0c75c803700060d3c01d862500ba2d8c2018e87015e2d7415c80a7018a33fa053c00716c201745b1840309a500ee0468b5900c6020c5b2800716c2011400b800300760e2c74380af07122d7415c80c48077362c1138b03006e005c75c800d01222d5c14d800716c2100c5b1805d0c4618ec0468b590006029c5ae81150bd2198c17a8309044a2d44007803b02cd045600b809116ae0a6c75c8227160600dc006800716c2100c5b1805d0c5619fc0418b6508162db42d5866d04f202b40468b590aee154c849408d801a005c0488b571d72388a041c115000e2d841138b03002e3ae4041852119c62d7c016808d0c261a62046c00716c20ff4041852107160d1c5fb808d16c62db400180450352045c7438b590aaa00340058713075211fc1e38dff02c62da40d581b116a62d440ca817882c7118427589fa810702345b18b6d000e2d841fe8003008a06a408b8e8716b215540488b5703ea003400b829b00162a2432b865f1b061a5c33f82690aea0bd42d48431078e0eac23f8163010506a60468b6300ba) (ReplayFast.packedGroup 6 0x27b425083a8802f0e9c4e085d500d2275c00b8f5b093217e41d389c10baa17743858683033227ac18d81c10e0e1b7c00b879b0f3a0d144bf82c306620cbc86184290b8215a42c28f3513c9070600b80690382275a1d3c01700d2275c1d389ed075a216c4bf890907b607064d190250d9a1b3c08987030382277a1edc19913d61e743cd833121363e4c19780af085217047d085850be6277c4f282890e4e34ec4e689b3079f1c0421d8b1c875b01a44eb83a713da06644f58d4113ca17e424c80171b290e9e0cc89eb00d2275c2f483a7075212744e683ad0642427c4c843ad80d2275c2f48017074e0ea424e89cd12fe334c38586830e121b440cc89eb0db20d142b4885b12120b0c272840f0b7e151477a43a9802e01a44eb8d9b19a50e7e40a81518e0217742e2833a802f005c4ef815113660d9403489d703a6230c1888f1106773f14737415180d2275c0e988c310b634b419d412b9e221a82089c6d71de1005e03489d703a6230c0cc89eb00fa01a44eb885b022626cc0e988c30206005c4e0819913d61e6c3ce854313ca07043838693089a0d6c1b88cbf1345044e00b89c1075a1aac03489d709f227940e086ff0d6a1c1c349843f0752137473d80ed0872175442d81cd08ea0e0422c839f0226011c0a84017875a1aec355819913d601a44eb81d31186216c3cd879d1a5a26cc1e781c10e121b441ed8017139a10ec64f835b06c2268c1f28499025617d21f5c54712110f9626f8d4309050f6e03489d703a6230c0cc807d13d50f3e03489d703a6230c0cc89eb0f361e742a1807c875b1c040e0c19913d61e6c3ce8cd31a7627b42a189e4833301a44eb8419032e01a44eb8199068630ea0ccc19700d23c6c4eb419780d2275c2e28f110bba1c2436883ad00d2275c0e98f808257065c0e083d100e60664075812b0b15065e0cf81971d7a07021d6c41909c90eae2638e34875327042ea806913ae3d6c03489d703a60cec46143a7893227b472580691fb2275a1c8c43d1a6901a67be8069097227042ea84b307133ef473743859e9234321c1c3930a490d5672586a0854f11cc153406980d23df2184c1c302f501a61aa806906122702034c3550706103c279885b0baa1144207806913d611cc0a689b3082a17744d187010d5634641ad839907260f7467f8aeb0d410e0e1aa85f50ad20c244e085d50bba1c1c30680690b5a27aa1aac5f90f3a1e6c5c184f109de17d41a3c401000d01a61a380691efa3be44f2879b0f3a2e0c27884ef06aa27045fb83811eca32ba1aace2b037a42721a3c85b00d23df477c89e5068e268c2388473138226cc7958fca854f1c9c1538bb686930e3465743479efa01a43cd879d10b63e640ed81e30b1617d2184c47110b50bde238846880ff02fc7fb406985ee103c21284e709d6268c03f89b300d212fc0e58309129a2424168889080d30bdc21289a300fe26cc1b0849900d2273425984af13da27042e890871a4a277c1c084f913c901a617b8425134601fc4d98361193e1ac4384806919a627b2034c07f13660bdc21289a306c2327c35486b508761e74211879b00d20b2c21584990972162c4e085bd1a6a27942a2890880d31e7417b879b1cc60a5c21289a300fe26cc1b084e70856103c24c85a90f32253418485e9096612e42c589cd138210f464f85d50d5e1aa469286a30d721ad41c083d5079e121422b89e500d206b42a18bab06f6329a184c3611c9627b48438eeb13be01f4461407f85ee10944d184eb09ce108c207834711860c241a4894d00fe01ac578844906b63baa1a4c8c30f361e7418782cb13220d244e6817b02c22ffc1a18c0e869311242258fa90ab21252184c4b5061227047de9002868f0c2419dc9c10baa0c44191cf111cdd0c2625784b91f7a3c8c4f642f7861216ec2e0879b0f3a0bdc38086d71212151c16889df1de2268c287835b06ca41cc1f189b3080a11346c78f92861315a424c8cc913da12cc25c8585139a27044f2843d09323fac17b430380ea0eba17bccd313da12e478189c08113022465442f580ae00dc6bc42e18802439216fc3b902f50b6e2648493038617f2169c0af098e123a163c2eb0e6e0bba15cd10105290ad62d185c2855b13b439042a98136026429d85a4854f3f0c27842a588ce039471442a185da0bbc15d8266853f0aec121428989863bd2143c4c30ea50a061dc9095089909ce2f08f1a84d312f42cc85f4847b34ac39186730d76173417e4131880a04c2116c021021508ae15d8e1c844f02647cf415f838e0aec199405d80ba057a112c4b709ea0ff423441f587023e9469d41d1820a112a0e0c4fb09fa3d7a0dac46f210214f469e41ab8e7634e20d4c3570719065611a8d3c832712747598484830342a44dd417f877238920bcc14b19b905be010821a82d715fc2fb4167859a40620b2c1251e7d058e2c18e16822b031408a8a1d0ba62b1c2ea8aa7126e08d469e83c8818b04540628d070baa283c2fb85f5097e1fa43f384bd065e02bc2e98aab0b8a24bc27c8aa91372221c0f1804b02c62a4409c860701da1b4c76f82e682c711cc08281588273171c2e287e0822b174456589d10ba2174c5698a250baa2abc44d8d3d04761fdc238830d21420ce207bc30d067103162e880c5159617444e885d10ba62b4c07b8ad90b0e162451288010baa2abc3ff81151275)) (q (ReplayFast.packedGroup 6 0x11c422482a709d62edc70784bb0fde11440198bdf17fe069c05a8ce30a4214f460480d1182600dc08d40b585160cd402ec33f182500ce2388449054e1fbc275815700f612ec0198b8916de01741458335011f0cfc5cd405d88a2338c290853d171e03447058037173500ce238844919c20a9c27584bb0fde136c22890b919c6148429e805d032a00ca02ec77b0c6e35bc305864b016a30a48388e0b186e00de14b833880670cd45f1833f17c100a61e18451062e0c4c18782790aca15e42f48033176e11240848a9d017e008400d80dd01ca039c01b8bdf00ba337403d80c1162e2df45ff80bb00521bc468486150091017601c844909de13dc60d84bb096e089c7738e5906723a8405880cf16fa304c6078b17053a06cc014858918321eec1e386191bfa0fa46108e8b182d00de0198bb7062e0c4c08480e5153a15942bc85e908d20f0c13c805d018200dc047852f08cd023e27784b7176e0424072844909a642e201bc31704f20c4c1e1856508d200cc5db8a9d00ba089c2bc85e90212039406084ef096e12ec72c830f0672044401080bf00363b9c0678ea10892136c15a8037011e32c470f87bb078e14041c58b11193232cc63e8ba3169a32ec14e80291bf9023e0718466806f02c42f484511c322e8c01b808f164a03541e586ed0c3e1a9c20e857119750356648829d18f100de08880d507ce00da088c1af035a2f8a01bcbe9168e32d40d683f3006d038e29c85a481ab2d3401bc059006e00a431285891ade1dec5f440c199be119202ecbb70212039406e801b0892114427884f70976336c66e807b00ba338c29c84f91b0a0f1c20f829701822f846228b1f171200e40d6858d1db9030602c8185034a2dbc5cf8ba516120fcc05d811c80bb2edc08480e5217100ce2bc85e908d215941e1831706260c3c13c8111037612ec25b817b01c601042308033176a2f4402c803d00ba13dc58d8bc11cfe0a34149829100f606945e98bc517862f1c5e783ef069a0a640f9803501820574132405d807a0c3c18b817b176a010413c822709d6079467d8e5906722f5405880d5161e2ee400083e9178e00a40d7829d0b1218641e68bd280670c3c18b817b062604442f4884b10a6058460b8033044e39640ee8339177100ce1878313062e212c42981610e5e05ec08884f7163639fc146829305220334057829717fe30646078c0b180e030401981f3007a213c0e780ef00b9038e18783c3062e06ec25d817b062604442bc85e908d21594228834120760ce433182b103ca0a5c15f84f7163639fc2b380e3109616440b08183112e30b462485551889038e5e08bb5174e2f1c5ec8bd300b2069407180c107e604721a0c30f07860c5c0dd84bb02f612dc18981110af217a42348565068213dc0f280c903ba2ee21e6c3c7079a1eec5e74589879616221a0c30f07860c5c0bd83130222114466f8b1b00be39fc1468293052201ec066872d015e0a5c1a082bd0ace164c5da8bcb17b22f4c83d8bc48b2716440c18c37188a30b483d8c488b232ffc5ef8c19181e3e746104341868216445ef8c13181638f4604459180b2060c0708be1186e31146128c3f185200e41a580330c110d065e08bcb06822f1a0ddc565062e13c42bb81bb08c916361f783f318861b9c624458987ce18622bdc33d181d15e618985790972217a2bcc565062e0c4c2788577037a423c42f45779706079427845658aca0c4c23683c3061e214c427884b064220bc2548c9f06b60d9442b84f908ae21647a5885c8aeb1aac5c0456588da0f0c18b8313109e1cb442f872f097217d42fc8853057e3dfc2b28331109115961ad8361109a107c2798bbf07c512a62f187d688d30c5c189881e87870c5c18783c31aa21924257831308d211c4254884888d30c3c1e1831708d110f6257846487870c3c18b83130786124424c843d09ae276c463899503a615d221ec5df0786124424c830f062e135c189856519a210f22b2c3c30922126418783170626428c2ef8ccb11650f0e187831709ae0c4c0ad83c3093215dc2ef86a10d9a1c8c2b2843d1e1222ca2bbc317061e135c1898995061e0c5c26b85e50d421b341e184990626276c78488c68aeb179475f45658642177c38885638e3219c42e4906c87870f0c18b830f0c9212a677984a908d50f0e187831709ae0c4c1e140d18366034229fc6a10d9a0d842098f7309ca0624774453589f63ee2299c9d303a622fa291c53d05e5137621285c289af130c8558ebd08b6123c20386491d1a11aa234c4af08d112b62578f9688b7130c22d8ebc895314f41774483849a3c5c14a447f88de2dd443d83f488d3124422dc64908c9115e10b879288ab10d4779443d931623944ed443588ba19242484423929e28c2205c15b0fd9100e2bf90aa87ff132c74843fb887a128c22a43f78baa10f424d83f687f3174450d43f788aa1adc79643f581f6009a05ac1a501690d1e06b834687db0ed4858405b80b6420a1f2c1bf1c590ea61d48d4085c3036417040c589b603120afc2e902bd000e06c800287b704f468743ad83f640ba145c46f210101ee066807a83f307e414543a990323fb21d3c5d120150cb627e8f8c83ab132419640b5816a0752044ca61011232721a2c5e51b1907061b38f0e833304145ba41138c0e1b4c77840699632044c366401780d2275c1d389c1002e) (ReplayFast.packedGroup 6 0xea2009c05d00120f0c1898317016a114401b818303a6073c19f89ad0f1e271c3c680f101de3c9400987011a7617744ea85c909f20bf4299867506ca3f4a009c43b0ce61aac35d82fd193e397424282e306ba0fc42558012818f17947a140718b0a3be46a0909b0b8213341978dc0806f030402e800907860c4c05a85e500e200dc0b089c71356240405889cb0ba634ec6ca87070e12126436f86d109ca103c20c89cf05a217042b4852506fa399a038c05d00120f0c18980b50bca01c44e389ab120202c44e58d3b0e021c2432086d1031a409427280671336103c20c83df07c6273c1a882d11f420dda058c31309f23e1c4e4407181820174189800907860c5c187807103d22154427843b0326217c05884990bf20cc40bd847d17fd02c67e386cb1e1101c6060805d00120f0c1898317016a11441878279024e016c03880c701aa07ac0d181bf037a02c47cd82f1029a399c111823506fa00a407880ef01c60c74190879f13b627a42e98d3b0e021c1c38486410dbe1b440c6852b204a37f427240e3962a2f7460a8119049209346848c05181a18540eb40d586260c5c00480b50786017406385e501360b3c02580d7019203544d680e3132e0f8c1ef8351078a13ec1bb40e388263c9a06ac43b06260c3c2548c9f1f620d6c1b083e3133e085c130825909f6120a063c90311fa10ec0c9890d016207ac06b80c91efe0d6c1b083e311f502c60de908e80e303b42288c0317b6053c06f81190c6218dc30d864f0c16035448188fd018e10ec0788b7101c62fb40288df301622ff4209807081c7081c10682e303e63ec43cb830081ab095c127825517e62fbc5f6829b1c7d03460be80230221016e0bd81c30fed00a64db832100b600a2060c313078625dc0048317116225e405a816100ba25cc068897b062e0c4c45881d309f225f469d87010e12190435586bb0da2399464f8e5d204a019c1ad83a3018103462f28f8680bb0c4c076843f00ba0c3c18983170786002407680d1089a03541b580e3022305ec7a480ab038a40340e185230715038e2268b7503d23c7c1ad80e3002e1f0442b40e3889a0dac5ba872f00620386284802681ab03b418783c3062e0c4c00480b501a22dd42f2885702262132068cb7503d23c7c6308e6d01aa034427d8b7a81ab10fc02e40d189f20f44018817b015607141c5900c819f00c41e840b581da02d45ba830f0626212a05cc499093a3be44ca40b5861e0c4c1e18989130e02d41ad8f7e816b0c4c18780b5132602e44c6845711f102e61878313062e02d44c989870786262421d88b30012262c7d886b10d561c243668d3b19a63c244c78fc9132902d61e18313061e26242f18317116600244c5808f88323c9a036c49d005101764248b7512e5016e4d6849d1355016603d82b880930ce41588f66807b0ff419b403782c2214a019c32102c234e42b1863e806304b4075402982c208f2004c029001211c40198e45006a0c3c3fb8339057634f2004c3c3062e0c4c1878977001225bc0b088b0801300a4238830f006a00f41e1831702f6304c004828f0af500260148471061e0f0c18b803502f600f4609800916fa0a442bd4009805211c41878035007a0f0c18b817b1826301c1898033183625dc277849909ee114405c8031001225cc5db814702762c5c5ef804903661fea019c30f07860c5c014803502f60c4c019803708e2016c59780591b6238ac6098983064225ba02dc4710f562ffc6cf805c80b3049c02c403780660c3c1e18317005200d40bd8471181e00dc093834317fe01665978464806f00a4238803500660c3c1e1831702f600dc607403d9d0236c201bc33d0686304c5ff8b2f1b6100d623890a0806700a423883c3062e0c4c0198b8309e23a4c41b805900b638ac0368127028200f401b8c7b18d631dc59681b71cfe35d44bb8983172a0a5c01a403d805211c4019806d024e01641e18313006e00f463d4037805211c4019806d024e0c3c02a883708c60c4c01b86f680db00a4238803308c9016e014847100662e0c187805a80b300a4238803317060c3c02c805b88ca049c02a8d5d1a0e0cd202cc02908e200cc27884db08a20c5c02c8e7f051a0cf464b8c8f18ca06c424083f1094e1b0c3628d6f00b61dec59b8cfb17c501660148471006613c40ad8279067a11945cd81271a9605045dc8d6b166d00f624089768073083c0134035894a0bd2019c033005211c425d84b909d601b401a8039007a0d0c5ca403d861e367c0474039805211c401984eb096e12e425d831706260c3c02f8291019a02d401f80af007a043c0a98127007100f609180bb00730cd4448403580b2114418b831304f22e2473f828d052601ec6228c2d184a30fc0f98035069602d401e810f07b603745f080391c021dea01ec05902a62f0423080e1040e310c326803d0bfd02d60ab81590246043a036c4eb096e12e425d8033005211c426d8317062601b40a98157007e034c087801b015e02ec1878335062602d447b40bb9aa60bb2036c31307860c3c5318279024e0cd402a897311ee25dc21d806d0176061c3f040c187c225c205dc04104f235ac58f80d3015e02d6164889080db10ec0c281a500da00bc3f04033805211c418b8313061e2edc153844901f612ec03d80330082049c02a835307ea34cc10082951bae00de16488f68067))))) (q (q (q (ReplayFast.packedGroup 6 0x10947d380b489530d3405784290b85121e24380b0867f0cfc27043f38bca0fca067c0cf1589129e2488405212912963ab82f089473b1c2b34493898a4032243c0971fc512162be85ba8903050c1774469824a0bc2232c32f015d0c961928327015d05762ea815c88c3112c224836b06b9116e282850306ba112a22bc2eb04d6343222ace1107b9114618a85768877161477c841f8a82140c702441d89462392204c5df1edd0ff60f1800687f312e400c43f581fe009a1f9c5e114d10fc6117821104b9039e073810a83a311cc0e843ef88da112213ac20104e907160e481c51a1a0bca160c2310581075e25e81d687d311ec225410182d617d482b810087cf419c2fb4019803217d21e8c10505cd09de2618276879b0b2416780ae8797026467641bd8bf606f468a43c3813602ac0f243bf899602ba1d2c4bf0bf10e7e1978a2086cf097470a825a8223096c887825c8033006408840c78032031a070c01901c100e600c803886bb00641fa42b580320ad21a6c0191f2500b600c802c81230064048434b8032121a1a3c0191b75011600c804482c700640b14341803235d219bc019219d001e00c8006863b0064861430380320f42180c0190a850bf600c8d7285f300642c542f5803240fa171c019083d0b4e00c8fee8597006435f42b9803237d215bc0191b850ac600c82ca854f006472c429f80321ba214ec0191cc50a6600c8e56852f006467b428f8032386a146c01919ad02be00c80ae804f0064013425384a61702141c3291c5509ae80f82ec83270ca43fb417f803215fc3a683b902fe064c13e82db04d60b2c69482d284fb05fc76382b702d5064e00c80ad013602ac0c9427788aa116a132c0190bf20cc43bb42478afe069211ece490925087661d83431ce108361b381c10b8e1b720f7c20303bb03b417341d780322ea421284bf059617042bf83030b15073e83485bc839b09dc83282b70bed070e7398556837f098c14141bb80322fec7318f5082030404712415d874a10ec1b3815d1ee2173c35782f9102106de2b48d06836b006440681750cd106ce1dc85670a0237620d8c4b3091e157c0d241af803219a20d6c01909662dfc08881a48357078c0ec41a5896617d20d1c0190a0e3fba0c9c3bb05a506462cb85f68203141c1df40a589861192051c36b089102562ee8e951db5010e0728132808317142e58d30807f0e5462040338bc6181a00cc77f102600cc00c830d0f4500ce409877f0eba010c3db8365014a1ea200cc5e510261dfc01987310eba010c3db8019014a1ea418a81130f4e40dc0518095008200fc0a7831303d6360427683e2814b204c39880330efe11cc23781928033204c3bf80330e621d7402180a3012a010401f8019216e0ddc0a78473062a07aa021c0a5012a010c01f821904ba09642a381a28067204c020803f0e62055c0e681010efe010401f815503be03b408281911d26126425784b9061a1d2c3d787bf00661e8a0c8c0ed03221eb43d4860f1cf504063bf8041007e204c080873083470c4c16e419381460254020803f062a07ac6bf8156832317543d6418d83162d246518caa83172c345a08b44830705d418c417d8662423a0b0cca5195e0e4c659411b848e014404c811b21dd03de04e80f682bb0e94693411d8baa0fe208dc1f709f23774189821c823313dc0df84ee822317e4278834709dd036e02581e301b503ce21585c081e308bc12c40e3999a353417540d180be0a543b840cf92922b72063c5070a120fd2060c5c10bea034c81440b985d20a7a017c02f016e09f407940b5884a170c1ef80cb016336041ef40718a8a16f2033c4b30bf101762bf85f480b70344018402985a2151c27d80290b7901662f185e5131100a618b821708ae3e8427f8058802b0d3c1ff838a802715d4380400980b600241e1831300260c3c00a884b10a621542f2805c802b016c00483c306260c5c009830f002a00a485f87910f061e2c02ec1d30355005600a803f008207bc0a7815708de043a014c313061e00a447c896f061e0024189898b00b6074c1e18989002601744c78d3b1b2a1c0424c86ab0e4e2e044c3405d861e0024189898b00b6074c1e1898909f208d44c6901d0636017438f899480bb178c75f849901721c9c2fa8993130e15a46bd402980b60f0c1898013005225dc0b0805d12e602d45c0405d80b60c4c1e1802912ee0584004897900262dd407d846f00ba3c74370897c80bb37d4224402980ba179402d800907860c4c0098029138e26ac0e980b1139634ec38087090c821aac3688191088a1394812806706b6103c1f1899a80530024189805b0786004c0b080b5170226b40148e771e3a103c20c8643136a1c0c0388d3b136102d635486b30d6219c4323870903160cfc7a682fc80b70c4c18b88ad062e0c4c45883170626207c02d88b700bb0a2c393846f081211241a781b50715016e18b8313103e0f0c45d801317021ac43848d3b032a2302009c3c3062e0c4c18780ed00ba030400988b7103e1d2445d87470876016c05a88c11a761c043558fb1019e22fa05ac313062e002402e8013115a02d41e188b7117a22ec06384f90a6603561b2839e818f035418b831319a6031c46340d588760c5c18987010e121aac3688c9f1f6213941ad88bf0832115c46240c786260c5c3a48d3b1182031c46280378a8a) (q (ReplayFast.packedGroup 6 0x244410689128c5f178430d862b0c0e1c0c3178631922e013c69d8a2c8c5f04147b4820305cd18b64f889f7041a27ba315c5e10df61b6c4b88ef112f512b62378448875f11c44028425095a3e5c0f18d81075d0fe623883f88c530ac42e04625889a03b4205cf0908163c72311c34d0b81187e049809f05b90b2e10c802d0f26007c5d48372851b13f414682ca8c3b4104248461b906221b4424804f0bc2186673785d310d506de0db8fd087ab01ac1ea46179de229e2309cd230215183e683848908020f0c67c43d5882a0f52266c41915050efe26683be855f0abc121460984321e4a2eccf91103d159686085651cd90e0e2b58383002113861ff8e8c864f13e427041c5864e07120ebc4b303ad034603180d0802b005480343fb8bb20fea2f5c42507c516ae0158d58832f17840cb43e581ae0f922a0c5db1ffd13c67b18824894f1054662443b991a2cec1ca8c84879342541e080ab1cf2129a027c313009d0bee164825a858b0d4c1bc423386ca0d8c43e41c788622a82088c82b1871013e27c8111046a013c2a281c71a7a10ec30d41c7846a0bac17781c7058a0c342a283391b3e08ca162c2350a8a161477c85411e02107a088c30d0222013c16283c88223013c08882c50c2606642784111809e044418682c59a82151485e83a8809f013c2f582c50c3642642d5823505d60c6c69e87110ce239bc2e485d512ca296c17d8ac0858b013c1628609061a16ac73742c5809e0c3416285ab147a39ba162c60f009e0c342d582c504061862307c1990bd7187411a82eb05de071c02785eb02660c3407285ab05ce080c73786fb0baa1b6c2888ab88bd71874307861d046a0bac02783290b5617ac03b8e6e8bd718742f58315046a0bac19486168bd7187411a82eb05de071c02785eb02660c3407285ab089a0b9c1ad82031cde340c2ea8ab88bd708d41778503025a1d042f5461d809e21ba30cc30d062a0b9c26b80ed0c0e288c3568b8114150b162d58d01145d013e02782c50c32186e11a8c4b05d60d1c07bc09f01ed1866162804f1e4a1862307c30d046a0bac17781c71b3e40ec19c8fe7013e183a30cc30d046a0bac17781c71b3e40ec19c809f1fce080c30788a7111e4244288460f846a0bbc096850305a513c608e8e6e858b0b14027830d023a114653b8e6e858b013c162830d03320f2653b8f251cde171c5068bf514610b1602781119e4a21c2027c2c5046a013c1e4811103a20c54175832906360bbc228861f040639bc30382e70b8e175435680ed027e33c409e844309ee13c412c87dd051d0446162804f079208d4175832905de0b1c80f80e505ce403c101895902210f2602782c5046a0bac194831b05de0f24307861f08a239bc30382030b8e175435682e701da04f4221825915262a5c16182728c1f0b1411a82eb0652013c1e4831b020a0b9c10184519f9e0fcc73785c90baa29644b18725156d0f2617782c708f60c5407283c905ce080c088ce6f1f9e1754445404f858a08d41758331065e0bbc0968d3d0a06183c1348d070972114429681110126013c5c3411185a60442307c2c5046a34f417583290c3a0b1411a82eb0652183c18a861789ae08d4175832905de04b48298d3d08fa140c0f4861700be042c58d87288c2f0bbc0968d3d05a6042c173460f846a34f428182ef025a0bac19783150bd6024c16e8d6504b2080c7e78803011e1d422f5c2d30c310b1618682c4879307a42f08af910520f22162c61b0c1e0b142f58e6f0c0e17543698a131dee074450142c58c1e186c30b87010bba17545088951058a285a30bc6d70c2e1a8408283f30c43122c226460f8c361874307461b861a186c3108e2b08e242f41fc46218c36066430bc61f062a185a162c2c504e5187e2f285c50bc20fcc2ee8f3914a1185e73785c70c2e2fd4502808f1191186e186861b0c3a181c36988691dee218a30dc30d062a1fbc30e861b0e6618743f786171ed2080c30c461d8bca178443c461b9456023c46746198a0a0b9c28183f48c2f289c04788ca8c2b1a843808cd310e1184e2f285e113f1183e35087010c1e1772308c5e50bc2164457988d500d62912307c5d510c917ae2f089570bd5158e2ef85628c17074c20b44899c56122468346098baa2862302c15901ca055a067ceb5019d180626685f48bff174c51645fb82e61252120c24104bd17be2f285e1124517362e385d3140e27f47d98a2c893b174c2e6408d811a127479d45eb8bbe178451d45cf8bca178453745cd8baa28522dbcffd09e511fe23780a308fd16ae2f285e114e916a62f0853e8b47172c220459b82e212522ccc099205108ce04c823320090e1e2c383870a8107de0fb823e8b2715d41d28473008916462f285e112b5163604d82dc8b170acc12f4589859e012c130457d866243822bdcca1015d15e62618ef285ef049c17b4575865e3fea17ac4ff05e915c62ef85e115d105260a484ee8acb13f427f83f48a870a8407281330152071c2a145638bc225022abc3c309e515561ae8ee087a702ac20683d2816722245d08b4b17d602cc60e454389fe08fc175453d9fbe34da28fc4fd05190b2e28f836d059514e617782ed09fe411a292c4bf0b85148e27e8e6d09fe0d72275c46f1411138627e85ee898b338c71985ba897f10a421080ae895f026c05581ea874b0cc41d244ab9f2a) (ReplayFast.packedGroup 6 0x962128c35b02f2111c1288d710cc2134a128c3350d19090e39983f5034f141c27541798846143c51b8ab0815b069c18a817900ae130418680ad1a1633746b280e709e613dc16a849908f217046a8856914c63324120cf59115102b618682e500ae1e4c0d3831502f208b432180ed09820cd435180ad08f20e3405b40ad861a0b9418984eb055e02b405b81850b72139c12c8243015219ba0d3c31502f2130418683130c860cd423e886109d602b405b8cdd1ed905e60bc84ea831316d412c82bd03fe090a0bcc0ff0e6606ba09bccdd1f46359206fc11903ca13da06bc62b0d35026628482a8810f0624410405789d60264043821905ca130406b830d06260c542c68e1100ad02de3418c8280af080c19a859b0a922f3464686b90876002c069811b04a22e746b28c9918aa31b402b80b7029a0514273829b18722f9464d80df08a6069c5c2409989d6035c04382e5176e13041868313042211348038219062a1b0c2258ee1055202646c88d65202a337404b80eb05be0f7a04cc549066a1a1c09b80eb02f61d4c27388610d51021e04c84eb09f6021c2838376810f021c26080d705ce167428482ae813313ac04c84c106260c3427d854905ce163419a80ed0d46158421d81791931026627582e7020a03fc260831309f615241b38cc30ca202646b2824082630d447d481310aae0f122cfce8307c5167608284471a1616722cdcfcf08450ece211869b0d2a0d942e28f0e81d308cc33c40d789d6167c074821905ca0c4c18a830d0a02166c70882030d6e163419a86b91e8a002c1d98eed01ae034c531817b00023404465459b861a03a4280821905ca080c226835b0b16112c19a854915f61a3c237864c890f0ee43a9859b20d6121a353c6a704aa326a2cfc4eb062603a410c842d05ca080c18683350a021b0c22686b70b1a167a35cc6b90ac11b0e283837486830f8c1f08f4501a60d02074c0e905cd1a562118f870d3519766c88cdd07c503a6275865d09f6130407680e91dae0c3419a85490d461a54359c0f9035d1a5623e8c988cbb03a407f867109d5196e74182dd01b20f8a260c50109d50aa60d784c100c61942074c2e709d610b41868335062603a428082a90b1a13ec2cfc54906f615822c6c35701590aa628080e9061a041427d82a884af095c44842a9885a0cd42a4865b192903a60768313062a0c342cf850101d213ec351810501fe0d9c0408cc30ca20014154858c8b4b0d5c682838e8b3b337427b411d823a19722b0cc8d0d2a325204cc09901361692260c59d035e158404f84c08b1b0acc16e458b8d66108a120c241057a162a120c5a50b1a090235fc42f0e42012c0ac46b984aa061235bc4230d360d94359ca371f5d1abe044825502c119d60698aac8bdb012c0f18156811b023433a40cf8bda144c06746a9967632541cb8c8c8d4f2ce4645839719251a8e211869b06ca111434fc7b50d5d185e3038f691a061b4c1b286168d37283419089f0855f0984157825c80d7177c2f28aef11ae2924035895c84a7094c2dd469994c639ba088c1e90db2044234bc1e90bbe20ac57b462b808218aa34ac39319091a3e437886b10d21b54438468781521a1c2a482408d1b324459b839719111a2e04c8242815b0e2c7198d71015a128a344c02307791a1e054809705b91a0e59b8395191119fe2f185e514b90ef61de90ae8cfb34ec66988168983141c3288d050b490eee1dd84c08cb3326c62f8c230cb231a233cc6150cef3c942f28a6c811b0234569849b157d19d60468ade869f11b41f7834f1e0919c676b81ae8cdf36bc23546699b3a406a231c46308d5197e0c6865f1541118e09f84628cbf111c51c4185830a197c1ca8399190d06166408b31072e31fa07acd0708021222000c96d01ea0e545bb80010cd206145d7466d87320e5c637466997760e545de466587ba35c40c64663994a32cc1cc8b4c8cc3026c058465f96660e4c59a465d9f5e1bf4453465b8cb6228420a887e8cb7104c20c88808ca73f3c41c46518ace01940d742a385462c8a326c49d1cdd192e6528b4d155a0e645fb8cb28c87008c08542a398ae0e5462c420b8546082a146c42d1d960a3231fcb2707262ca231ec56d0ad62afa21ec471024e10f231dc34d1f4118e683983c519fa0f0c7cc41d7884a075c2794637874a2ea42ba80448c6b0e9425a84b3034a08f420383c1201e008c0bb44b58652019a0e1c6d70dc6070c28744b1893212c425a8cc9069a3e3a0d5c3a504d20e7c17181ab015d18c67b58ebd076a05b401341f58baa07d2315c1391cdd107e11a8ef90b0a151420f44eb89d618ac48d804f14663d642f28d108c5f080c289462b89d625fa30dcd571b02109c27b44eb8c3613ac31585e11cde171c2e987e101da39ac27c89188c5713ac2f086a10c0e1c0436986311dee186e275861b0bc21a8438086390bb9186e27585e10c6e186a275c5e10c5e13ac4bd8fab12e513ae31585e10c3618d4275900312e918d64bd85e10c361f04737835b0baa12b44ba462b8c5618d42f08e6f0ba618ec31e8911009e27f231ec5e11cde0d8431c463b9cde0cec31cc913009e281a31ac5e112e225cc1b0833a8c57186c31586350bc218de73781990baa2454027849c8c6b1784317c6070e0634ec27c897c8c57178431586070e0618bc3188635009e17362e68e6e8c6b))) (q (q (ReplayFast.packedGroup 6 0x4c42f28a6d14aa06140e08a4880ef01dc027c501009d01de0dc80dd036234ec2ee85c50b8e01dc2ea811d0c0e1bcc36986ad037e080c288896b036e2ad20dfc2e701da110c54a87e307f106e606e811d0e0106c608e87011a7617742e285c70c0e179c36986ad0c8e069c07682e70406144456d8ae3011e238a0d3c44311b62a645278bb11535047636b86ab0d42179433f851103de047206ec0ef01ba04e60d8818681bb037409887011a7617742e785c70baa181c2f386d30d5a19ac09c82030a22299c571896b037e2b8209cc2e701da135c2218a9482631b5c35085e50bc20fcc2888a510406077402040dd89ae037469d85dd0b8a17543038ab5152a1b4c28881ef0271037638087090d421b442f285c501ba0614035813081bb1c0435081a70b8a179406e8a6a834f1c0435085e50e121b440d3804101da0b9c1018bad1482299430588d2834f2934468860b147d068e3fb8d3d0462062683f8f550921061e03383a5096606941978e5f0479041e0d1812105da1d4c82b81b281df0c3401e84eb01de140408387ef036205e6091864c820f13ac0778501020e05e42ff8e6e82f303bc2758501020e39bc7c38a06820f13ac01e81b1024503be18a84c1061a041c01e8179030e13ac32682870d42181c73786810d9a1ab42e385d3140e3b2414288cd145225543dc8a35145a287c5c0835f06d23c9c78481d31fae3f3c07784110836127c3e482ab040a180a0c3c4eb0bca171409189f7030b177477d835b1a3a002c7764179861a041c2e685e50c59041e2758501061a041c0918179033219320bcc6190247178c2f289f2820f13ac186803d02460a1c1dc87530a02126424e8107062a11341ad82e70406177438087090dae1b4428989ff0263299478488d2820f041c84a4123862a13ac186803d0d12135c091810506ea1132091c4eb0a020c3424e88210bba1c0438486d70c821b440918cb90a1e0d6c22680ed081627d2091c7010d4217944fb41018afe100c080411d8bc6172c2218a4a81d315fc08040dd948e070452940d786f633741518aad10d216e4119806f18e62cfc3778be68193210c5c08840816f156c84b408da06203ca037cb1f18860e5461f403f961629fc1cc803e80d712643a94057888e094202ac13101620f7c06485b6807b00f402b806f00aa0b2c02b803d00aa0c54189806f011a3644025806b084a0f8c5d980b0815b3a745fb85ba811b01bc02b805509820c3419a83b300d610942758313061a1634708818480d70c541868335062601bc1d984c1010201aa043cb2f112101e60f184b702c6188a02ac4eb061a0c54189805700de01e473583b300aa00f419a85010b1a0b9c1088e11021a1ae400583e1076e009c043825519d6157c2de4087816e11d4091903301d60f2c17e407980de0c3401e80790296342c07680d7066a095c64c407985ca015c26080790a8e13fc157407980de00f407c805509d6384408681ae80ab0154037830d0626130418a833500f239ac1d98d9100d701ac3344055861a0c54189805700f239ac03783b306f600f419a80550982021c0ac8155016e12bc1e5853d1bc6163481e4087862a0c4c186833500de01e4735837b007a13041d9805508ea13ac2c681850a7a40cc0d7407980de00f402b830d066a0c4c07682e501f201ec1bd80790296012c26080d709d616347b6842f014206ba03dc547211901e6260803d01f20b9402b84eb035e00740318065055e06242b3406f807a074401e8105089a0d6c02b8e6b16ea0c3419a831500f60b9c101825519d6046c2de85c308021304037806100c6027404f8ed30f6213442d385530b16196431987f30e9d01be01e8105098201ec186831500f20b9c12a8203089a0c4c6c88e6b06b63fdc1e3843f066a0b4c22580dd029a162c037407b861a015c01e81051cd601e4226835b1fee2dd419a8313062a1304803805508960b9c101821105a6142c2c58487010e01ec0a18d8701d63efc78a407b94c6053c324820306b60234207807b063e406c38087070dae1a4c289839b11be0e04471408d899e1a9c7ac808c810f0f5c2af825280ab01543d8814e80f300f40828e6b010e0414226403d80f202b47358e11007901be5e68b9d00de30e203cc03d00ae02b473580e91fee0d6c260830d030e2edc21282e703f6142c10182530abe0f7c03c81791f32126408e4187861a13040568e6b007a0d6c18a82e704060cd40bc86971a0621a2074c03d00ae130482f82190485021e830902d035e13aa01ec0570c120a6c2608057061a0cd4189831505520b7c043803d084a41cc6b88f6c807b0b7c154803d1b220cd40358614807b0b7c19a80b7007a069c1c54087861a0c54189805709820a6c154808701d210941f18d910cc903a616f833501d23212043c30d0626130414d831500ae02b4154808704aa0b9a043c2df066a021c21290731ae20612043c2df066a03a45e48081010e2e6441084ed09d2061c0c28c111ae206e4724408797322f240438c3485bf1a6c211836502f10aa619a81e908fa21846418c3709e20d94431429b889a02b602b84c105ca02b4121c54709fe1352056c0ad062a090c128c64306ed090e260805701fe090c66e8d6501260b542e081af2061090e17284c104860abc0ff836684870c541868313098202b41728057048637e412885b903fe) (ReplayFast.packedGroup 6 0x94c2c18135074e177438086ff0dae331c28a88a7111621dc20e8892826b062417540eb81d60c2417840cf81ae04d401e806f01ae033c0e0815585de0bac283812d01ee0b4a067c0d7019e04d6172831e819f0c3406b8249048a00f4061806f00ee033c18a85bd0b8616042af858d026a39340d8413588fa3de47ef87a120a237aa067c07701ae0a6408d8249048a030c2de824d08f22ab2061c0d7042201bc03b803d062a04d41d380c3061a04140e8844d05fa177438087070dfe1b5c36f8cc7019e312c14e81ae819f0d6c1018223048e15a406785130a4e2b92061c0c300de00f406b807702aa0a5a14ec0f705d50a5e0a48c4b035d055609a8231048a092408d82e509ba170c0a48475097e04940aa40c3807a01bc09a80c3020a0c7a09ac7f71a7a049c09a823101f203ac1868f548187035c17280c2849b141c89640c380de0e9c01e80d700ee0c341268583052e1a6418a8ed30312408c06142998a0e0de214bc30d01ae01dc126803d00de0914124811b0b8616341bd8aad0b020e9c1568475029e10ac0928163051f1f4c737424d807a035c03b8247049a312c328424d80ee00f406b830d048e0c5403783a70422018c69082f10242030c34c4247848a09242de40b3899e02ca06bc0d705ce0c34037824701fe08140d84247807a091c06b8315061a0b9c037807704a206c484a83bb0abe0932128c31505de36b416f424d9da608c40db818905da192421a812f09220d341f28890848f00f417381c101fe01bc06b822b86be06ba0e0c30d02f301bc0bc8a63074e39ba0dbc5c1049a16ea0bcc315061a01bc0db40d7807a0b9c03780f9026a035a0a4c01f06ee043209ac7f701ee06ba06bc06f061a0b9c07c80d6800716cc001826081af0e9c1028698810f3ff426c829708d1020e0a484f280df01dc01e830d0aea15fc3a6816b0bea0cc4041820304a606bc6ea828f053a0a6425f8315205a163472881010492312c23d806f048613c2041c0770e9a00f418682e7062a020c06b816b066215fc2fa874d0aea08b41378e25080a02bc1a680f30b8211f425f8e61171604044208847107e06140e0408385ce1d34359403d861a13ac03b803d0afe021c1298083026a05e417285f7089a415c66d8e2482f301dc2758083010e04d401e857f04a605e418a8507084a0e6c214800b03d20ddc2c68d6508fa1804152817b000220820bcc13501d200f209ac2e5007a09f412384030afe094c3a6831500ba030c81c80eb091a38942cc8ec6810f020c03b803d09d61d3418682e7062a021c06bc0ff035d021e275857f010e17dc30081010bea08ac1998f0704a21972043c4eb02f204d4321822d0e9a15fc123827d00ba07a423b84c9098e38c41a685c1085e1a2c06b408380ee00f4275857f06d2021c1868105062a0b9c129844d072a0e6c04143958e9a09f481680c286d301dc01e84eb0e9a15fc84d86010bea0c341a68e510b820c542838b2f06d2095416982e520650da601e857f0bee1804284909b0bea141c3a6834d1ca23c2c115825905ce0da46f04087810e01dc275830d007a15fc129839507320ece074839b8afe1094210816b10ea17d21ccc27d0a0e091c2bf82530e9a0b4c07c805d098e1afa1cac57f04a60e54074842508e90e561238474810f01dc01e84eb072a142418a830d007a15fc17380f90ca234848318de9010e17021cac50906d30c342bf82e7029603e43288ccd1e0e09ba1afc09d01ee3b5219ac0ff004e0d4c22442df85d60b9c1868d9f01310a6e1f6850a81df0cbc6cc40c3877a0b4a04cc2ef1d12096203bc04f061a026410180c303de01dc04c80c304060a6a061c099042201dc18a82df00ee3b4c04c8211018603bc18a868907ea0c7c40687530c920bbc176823120fd0c7e361844c85fb3b4c344802703320744243902c813301dc06182e7020a02640d1ca770345095e151850a81c342541ac83c8813301dc17380ff0132030e1868077062a038406182030422095c0f782df85963dec84a4257840604140cc825705973b4c157c44d1a460cda061c0e101860aa600e81dd803e142a061c0e101de01dc18a82e701fe041408380c303b90a8e1b58359001d030e4ac8607046639bc3698d3b0b920614287835b08921524270811306ce030c11782311ef60f9c18d82e908d6132c05782a30f660f82151ca8712be1c94521410784ee4254163822f1ef50386151810701c2080c0f7424384861442151c10701c2080c03b829b8332095a142cddf05da0cc40bd42579f9e19fc73781398baa174c55a410781c203bc03b831509ae04e410280ff020e0fa2121c6db0e0e06142ee4241830a39ba083ced3040a03fc22683150d12041c1ba40e180ee0c5417380ed01fe041410282331a7617742e281850bce1fbc283864701c2201c3e5875517621fe2119c7010d42178c2f28872840b3b4c0d74077862a01da0f7cfcf03bb19fc73781b98ba622920c2c5d30baa223206ec7a50c6101de027830d01ba01dc0c281b194c6068e7928240830b037403b81851e4a174c45440dd809e0c3403b80dd023b04743808d3b0bba22942e285c71a02080c17380ed0fc22212008cee5002101de186804f00ee068c53180ef0bce3c94737867b036217241d385d3018a1fdc53988e706362fc20d1c07701de068c0dbc3a7030b17743808f250d42)) (q (ReplayFast.packedGroup 6 0x38c00a860919ca13fc086865b07ce13f404c811f049e02e40059095005600b607c80268057016c23c802b17160f64044402b8b220902005cf5f001636041ee809b1e8d0056012803d0006086418680e300aa159417380ed062a0d6c00a802b00ae151c650802d1b0201943e98ba907be1ec4207806f08c6126403b85dd1a76171c3f087e280ef1c0438486ab0da2111426f87de80df018423a8c1f18a6319c5d18c4704fe1d1202bc00304320094173803d00aa0c34071802b01f20d6c077856501da145c181805f01261d0c16e80051ee61dba015c36d04320b9c0778565062a042c28b801b01ca0d9c1768331005601dc84d857a805708642b283c70a1a11e46298c6703e600ac1258df118fa08245d1402b8432314c2868261169a390c0158c4680ab000c012821905ce0154037860919ca13fc27e8057020a03e40138251065a341404980f7049e10c4176813f011101be001821905ce015c0828e3a80af00f418681a300ab00f40018219004a0b9c0768315061a03bc02a860907ce0cc42ac853512b2015c08285e70e2e181c32386b10e0639bc69d85c70baa06fc0d34057807a000c10c8025061a015417380ef0c120f9c19885590a6a256427f80ed062a015c120805b05d2026416e8ce701b233e4037405b80b60c9a03bc0e50d7a016e23e84e101ea373c67c405789fa0fd41198d3b0e790156001821905ce0d4c02a810506e50156001835304320b9c01e830d062a0dcc027c35301fe0f2400a895909fe145c1818d050126359432f842f0fde090201ec4fb000500ae2d5802b04150096001800d89f613aa001c04f061a016c01e80770006015400682a903320c5406180ff00ae3374012802705a608bc09883f080af030c07f8057062a035c012c02504ad035e013822f05d6041c17740c39fee035a02bc3150aea426c0be82771a463d1c1a684bf07be0f746c8836b004e0b4c078400d80ee00f402d800300aa030c18a8ba9084a0ebc00680df00ae190c116829b0c71030e18a80550006016c01e80c308fa0524006c12901ae037c1ac8353001904a632186bd0215037e06b835908a9035e1738d2305a5031616a80b08187015402d803d1a7a08bc11880c302520b9c07c8110818700f402d800300aa34f4117829b00ee426c0be8f471c22052411884bf07b9015603b8003007a030c18a805b029e10940e880c5011a037c02a805701ae17aa02ac03d062a01dc212805b018a02345d481d105ce1134101825306b601542b483d30b4e089c7cc84b1074e3ebc57281f5157503160e880c4829f000c01e80c300b6053c23d80c502aa018400d805f012602747698d65026602ca0aac44b01fe05540abc22f2099055605183f4818b0c54062822f04ad053e0618003020a3fdc02d82e70422142a098c5b904b104be1d282f8811b0b5404640d79b02032c04640d1975210942ba83a517f638441ee80af06b2078c0ec83c48187016c06181310e01030e2ee8d3b0b8e175454a8bf51569000e02d80030186035c0684107825e012206bc1990345034606183a701a1030e00180c30332016c18a827712b2035c101813481af000c061819900b60c5417380ed04ee25643f78e6f03721c5c73781130c8a174c52188d915022ec454240c3807a016c06180c5062a035c04082490c22090206bc05b007a000c17380c3062a03fc08389590481030e001805b020a0b9c10882cb055e25641018e6f0baa34043f54003807a035c02d80c314ee000c10181350253084469e82311a46044206bc05b01d6030e18a812900b600f406180770006080c040861101ae033c69e811b048a049c172814f0a7a170a09ace6f0ba634044524129862a00f406180030492016c10184d712b234f406bce6f0c2e06e2061c3150186000c02d80810c22080c73785d50ba6340455a40c3862a00f402d80030492031403b81a904aa035c06140c59a460b1a061c203018604a42ea85d3018a2a5453e8f4f156904a64ac8e6e81870dec23a80c30d5e03b429e815881af06a41bd863508ea1abc20785b30bea126409886cd0e02137c2ee8d3b0baa2aca001c003007a016c06b8d2304a208bc11881a302231fdc09380f720fe009c1ab846a81d70e9c22840d780060e9c00180d180b61142001c03d05ce03b418a805b0006135c30980c3019f12e42388f9a81872564037c7171cde191435885c70ba6069a001c2e7062a016c3098077007a016c1738315000601bc177813d04b901be01e82e701f20c5402d8077000632841628575045e169403783a517f60774057406f994240ac125806e8007184c0d4837b00060bbc04c813f027a16e4044400383520dec2ba822f049e01bc1d2800303ba0112041c959171603443b7876d0eea1de43b5815d0ee5000e09f82ed0106000c27385f48107020c2f981b680df11d404480030a7a17dc174815680b70c3406780c301ae080c0378077007a03ac0aa8231048a092418a812905ca163426e844d0b8616f41ad8569026a016c0d780f70cfa044438086d70a261f1c40541359da6124c25f412982aa092412284dd0462170c2c6847d1ef2052425f81c908cd03ae06780c301ae01bc03b803d02f20c54115801b01fe112c09a847b1f2a02d426e8581077209141a6812901d504d606b8249007a01bc06b8203018605e403b80cf089a0d6c225847b084a) (ReplayFast.packedGroup 6 0x220a020c003020e0b640188ccd004a000411c850307ea010429881be804b0c4c1738031000600946ee40318062000c01282030ca5010627c81d080630b9c0188313002a1fbc00085050a020094281800304ea0b9c07f83f51a0a017c032809320d201340df852f00820f84223805f009f2e2c7a04041812607a42178375007d009627c8001800600040ff81a70321000600082e5004a0004018c107002a0bbc096810a804b0c4c02081070062009400a811f04ee25643f7800100060bac18d804f058620741a28110809f041c2ba801502fa000c02782570a9a0074292404f820e0bbc00a80030102013c224805306a6007428540539bf20cd2027c7ef088e117c029854d000a062c4788f271155010600a87ef03d200c400080ff004a426c00185650606024c8348053065a10bc027803e8063041c00a8025213615d40be80030e9a15fc05784fb0252036485a40258626009400a80310082000c05d8188808312e407a8056806300041728001004a00c43098025002a041c0188d230006152c16c87ef00de07a4029881d164230bc6158c33184e02f432a4031804a000400a80310c1e11f2018c01500061fbc07f8565065a014c2a7828d0cbd00960018001002a13ec2a5802509ae0472012c50700061fbc07f8509035e341433880530716024c219865e80030c4c00a804105ce080c26b8001004a256409a4025820e0054001816f02fa15d4080874d0afe12fc0614001802a041c020817d0002135c0bd82e70062024c3e981e500be2c6c7ac8754800301041738015004a000c0008ff308fa341c030c57f026d0006012847d002a135c1738003002a014c0208215020e05f40bd80310036007c02f809317521f3c6df81e500021ca2020c01505ce080c02084d703dd010602082e7020e0054045803100c213ec3078ed6811702943d2812d0a3d01861738081020e005401884fb0e861a843808107002a0b9c018809d012607940308041163634ec413404185ce080c00a8041011607bc14381fb0535022e00182e7008205bc1018107002a07bc26181a321560cc44708177092d0106173810700820052018c0310a3d010617582ef065e117409685f50a3e13ec0bc402586260092018c031025a05ec19882f2804b000c17381fb01ce086a00ac30d01160b9408380150aea022c0018025045a010411f831300ef14c4021c585039e0ea2020c3130266022c012822d020e039408384770116000c0d88da700ed009608380150aea022c00180ff00820c4c15182c7004a0cc40af804304123be4059809680870c4c1518ba903fe009a020c08b01fe041c00a85750006010407081c11df235042c2850309f20cc4021823907ea341404984d106260b5c2e0837509ce11220e0c107002a15d400182670087041c04580ff2099010607f8205062603a200ac08b002a010c28080ed0006010473785c70baa1f844954133820e04cc04540e584de34840724133874a01da072c13305e5010e083808b002a08b400180e5047e411c054804305d903960458003020e070407282a083834134083401586260052099c0a9008501be00182011d76413c83285fd1b560bca00ac015011603fc00183470a02077200ac133002a07a4001881d00dd04ce27c81070392022a00ac1c10006041c16c808b01fe0e942bb84bd00a604cc10582190c3644142a88501155a005415c81d10421086610581330a0607047824211800a1caa105c4f90265082608381f380060a820e0c1c108f507763a18e6f0baa1d820e8c0031bed072600185428383022c00182d901fe04cc280850509f20d1c00a821b0aa206fe02f80051e8104ce045800301fe041c1d28133054106f6054833107cd06e61718099054e13da017cc7d17ae319c60f802f1745015e02b84f4836f139c171832f0bf106c60f4881d105a3094616827b1861025e04b84d105ae028418e41a78006069a04bc0971f6d068e1798dab0bf1022e04581a305cd069e29d90268347000c0fd87fc831307a440e8c468117022c27c81888323411c2fb418985ce146428d864b0006014a045c2e70a36022a0bcc0a10b41057682b81911d8d05565568e390cc5041e1868106829f09b4057413783f6142a098c5970b2a02ba088c111124104a62a68e50823f08040e64111923e178c7ac41078982000c48785e50c0e1c0c69d891881e3400c49840eb80061542020c5e50bc2010452840d78006035a073c51b0899037e59782b481af3fd422640c38b823a6432840bb8006153a05ccb7f034a06ac2c7863481670fa4769850507e900fe01f8343165619b431f409985c60f7a044c57f0e9a12fc311407780860bba037c54908f6311a02bc3c300ad016e3a681ae80af089c2d081bc80ab1054266403d874a2fec1a680af0856036a015c4070be9009617690f70bf100566678d4d0bed000e189800309f2000c10c802505ce0c3418a803d00aa159400a802b021a13f400582510462062417680e5060500ae00a8003043200f4012830d05ce00ac07580f9024e34f405d822f022100ae001805506da086401282e7002a159401e8315061a039c08580e50056151c6508137098a12ac1768d81114611f40c487a1016500ae0018219004a0b9c02a8565062a042c0728015061a145c176903b1c8e2b5a00ac003043201542b2803d004a0c5418682e701de)))) (q (q (q (ReplayFast.packedGroup 6 0x102207fc0eb01fe04a442688fb032a3ada094c0eb01aa265a089c0eb109a04a42398113026206b44cc899b0baa3c4a098c0eb1e4a269a094c113023f03ac08ec99701ca2662089c0eb109a03fc006810701d603fc4268471024e10f46008997134e266c1e78cd28027004c6694111865e08c42fb82b304b1042e1d281310bea17dc25e8464820f0d3c1454101874a15fc3a68575037617d207fc0ff020e23da07fc00301d625c207acf8b0726175a078cfe9082e171421b40eb86c63bec2ee85c5022503a67928f33132a32e438040e586ca3f32071c0d308610386001904a81b3000c7ea40d181360f4a067c1d11b6d03061248482817b0a2c29b8d3c801b13e4006407786c200c2006c00d00ee005427d88590ba600941c44077802a01dc0068d2d0177013418884fb064501de27d800d002a0c4478880679cde171c2e989a11da226c2017ced3034a019c259802f091e0cbc203829e805f069403381d9065e394a006c00d002a00bc03b84fb10b2174c69d8701071232e405d80c1109501de00a9089005f00bc006801509f6033c03b804d06460ca485d82eb05da02f41c240cf802a01dc064c04d0187392c73740c1865209ac7dc40bfa1760ca47ba85f7038a103426880bd9eba0c0a05dc27709863dac4708f5281671124226835d08f501de2378076805f005427d802f0149020e6f28908806305443558030805f002401784fb002a01ec2f0885a80f739bc2e9885880a304bc683402f805e13ec00a800d00f6020c0288289014b013404bce6f00af178400b40519f7a1c5c3588e6f0ba60144460808f00ad020e31a804f091212e41ff82f680f713ec00a808300f611d40268e6f0bc20fac580407b801a049c03d82a0810713ec017800d002a18d4067804f871201362ea85d3137d00be27d802f01063c9402685c50ba61b044738a9f0a7e2b7a026c5dd009e39bc380804d0ae1020e00a8083074e01ec04b4083801a049c04187930541020e00a835b00f6020a017c02f09f60054006805b074e1fc47dc8305063100be27d800d014a1fdc01783a7009f17743808e6f009e0d8455140a59c76003400a87930fee0e9c04bd08b1219022e09f82ec810723f448685df067500be1d385dd0e0e183438086ab005e172c73740778e4e0a2c79e836f089101be5db846d017e1af4084406181de0f9a02dc12708e20c9a02bc9ad133a0d8483b4051802e26d446289a50b522762027c6a11e4a1784547404d8d561a143508f250b9611044b088dd07aa29ea022cda51c41010e0ed81e302c500be2208f25005d01062f189aa8063168c350402f954a25842538a7a804b13f417a401589f213ec0008003002a000c00085631eb224fa00ac5631e45002e00080031075000618a830d020e0004012800b002a0c4c69e82390a0613e4800909b0332000c6ee858509f2000c173802f00590056001810700020104005c313001613e40e880250016161400084f9020e000c173810501f200541d580b9068e00be04990690292415200ac1070002009400580030a02038c27c857d05ce041477c8575012e03440408015008a41a40414015804a000400581070006010c173813f0a620bba005c313002a002c001806f004a002c001801502de016a00ac107004a00541d5838f001615d4000857d000600c40278efd005e1534026404f820e0004012801505ce00c41d5838f0016000c177813d009d00c60838001002a0b9c2be8e79201e35a200ac001004a002c00a8031020e000c2ba8ff30afa025c03085f48063000c7f98107006218dc07481368063041c5fd838f000615d40fb82ef1fe611cc0a2854d06ee04dc1d9818c802b002c08380250aea00042be800305ce00c4177813f027a005404b8e35071e013e017854d155900be000800b05ce04147084015820a041c2ba857d000601142a68e11003e0552005c107000200942ba8003009e07dc1758c4b0016005402882e5020e000418187b1000641a403280250afa05dc2ba8e97005e043411e81590be60302017c21500061474017833680a3041c177813f01ce11d200ac4fb00060052017d069005d002e02782e5020e009402782150002000c2ba81f7189616942be800b008a024c28d851900a22ab2005c001020e000c0128575009e07dc005405386c23492027c107000200c408382e701f2000c177813f09f6038c181805f20d2013a012c3130002009403b81071a7a08e400180570436014a03bc00300a6015c012850100df080c2f78d0101e1015e27c802480a70094000800305ce03e418982d900a6333402b81bf068d015e01284f901d5014e083800106260b9c07c800305d60bbc09f8053068e017c5c5875880a705746a6404d8cea0582012c1070002000c0128041824e0a82012c107004a00c600181f302be17dc0ff9026804b041c00082ef004a04ec09f800306260b6405d8c7d0686311a012c31305ce00940e8402f80be00ba012c1070002312c17382150b4a000c28d80250a9e000c181810d0142024c02881c6804b041c000800b98961204005401592b239bc2ea85d31265002e286831300060c0c0d0875e80030c3418980010062002c001807680170c4c000803109f2000c6ee801509ae0004018802509f2140c66685010082256437d86db0e2e1ac400182d901da14c406480050102002c1ad8f730a1e) (ReplayFast.packedGroup 6 0xb440988f330e021b5c288850f04060d6c0c882608263046416880490aea170c098857d097d04c602e8203009a3b0a08cc04d0092177438086d701e20464117820f04b60974164850f06b60a441a0411981e20c3c026811907da021c05941198232053c0554119809a012408c822f041e0bbc12e83db028a021c2274119809202142c4805d08c204041878069004e06bc7fb836b037a052c332826103ce0b842fa4101823203bc2be80ae80d3048407d828480930c4c0348049105d01a60048313009223fc2ea8069017b41e447e406980921d6c034847308b604c2034c31300d1022e2e885d5126901a6024882f009204043ad850d00d202f4045854d02f223f448683651e4105e60be85752136161425f8628817b02f42a64069809201a409ac8ff0153039447e408b809202a2034c04902021d6c0988069026a23fc481890d09421bf418d90b306b611340458448826b15d477c85851a82072c25f85c105620a4420283de80d304d447d88ff120624342508068826b3be447d8903093201a2098c50d00921532080c0490a1a1542054c8fb041a23f2024c009009102661b2899680930c5c00180490e5e02a42a2885d019203448448269074a0e7c28080af05c601d404c8e1f0a5a0692068c00310aa422400190990a023c447a1900310450326075884c8153000c024850d0a92013442c82d1015203240ac856901a2217c66986d919921c04383831b09321b5c36f8f971f32149c23c822305e233ec3ab844d02620962068c72f0aea2fec0eb83a502020a9c00b80990bd60e8c1ad86e4819302a4001804910b214342a482d1009a07a423d88550bba1c0438387090d561b7c36880d1026a03244278f3110a104d6111824f0a520e044118b1f072e1392064c47b01460e3442f8859019205e4187813482f322242678cad1b52316a068c72f02f102a6024805d0406090a024c0030a1a034402480a901e206260a481550a023ccc1aa870082ff053c3504155846a05c4134839f02830b8c05783cd00ea036a055cd9d1e6502a6024854501e23b5c046c23518960d1a024c00301a214342a482d101e205240bf818902b200e411880490a1a0564001804d011a02a40539073010f0d6c787404982aa1604021830f1f3241fc87084d880731094168808701520c3c02482f1024200e412c814502822012054c0a90156169a01cc03905262cf41ef408782aa160402180871f31062600180d10a1a152416880f102fe01340c5824f01860c3c118847500060b440bf81890242181480b82ec831314340a4822f0311062e6258003009a0344286854905a203c40bf8149035e030a0c4c507004d05fe286814902f315d40bd80a481a3000c068854501e203a605c80e882bf11cc22d40e9861e03a205cc235000605c4280815f08e602e4134839f01460f140dc810d06b642cc3c4415fa132000c2808f111cde17544dd89c3011e22e2068c0030a1a15240788179175210940ac8473061e164c27b80d107fa057c2d38ee1046212920bcc0f10a1a1524001804d0bba1c0435d818b02f205fc1188189018505e6187817882ff000c168818d04b205fc06141918892052c226418d84063b0a0c5c0030bba1c0435d82d10aea0c3c0bc817b064505e676987890e921e443c18da10f15026e168857502f605c40bc8c4b063a12fc1078293004e026c8568ee283130c3c0d7812101f62b9c6ef417f8a1211840a282ee82f715fc762816b0bea072c25f41798aea09640b8804b063905c6198846882db15bc2ef816c82df1794188898482db1bd419e8d4482af0ca417541518042055a0a7c5df0bc62742091c1af02da203208cc4c7189d00ae048802a818f3c940b0800101e20464091898102de21242758781018e25d47dd90030bba3c3c2f1870706b6053a063c0c716e9048e00088f709d61d3401b813f02a225dc2f1864c82333c940b0800102de13ac08c81231eb214044be414f92ee18340a7416f9e4a0584000816381aa25ca0b0c91d0006260a09ac3b9212d04660788287026a140436d849d1b2501e621288051f2e046403c415f975220147cb80df00860c642a2815882bb11cc27b406b80d61bf20a7c3b91a3a3bb4086840f019a16b42b4875305b6159c263814e82b310947b08f9482ab2ea421283b907be01d414885c1101a06bc0b8816282a315fc0b5909b0c020cac044413f8e9a06d40bf413d8ad2070a09ac48b050104ce4db8f311389016602c86a082630d6c31740f180ba02161018fce80bb003402e808501e2000c49340f1801a01744cf808581e20004001808500ba00341738839126224f407683d11e5e24b2078c08500ba00340988133137a274c29985d520063d6c0788f250bca178424c89e113c6263400b857f1ea504c6006805d026602144de85d5020f3c9473785e30bca278c4e484b513190216042800100060174006830d127a19dc791408580ba00340838131117e274c299813310ae11bc393849908260214271853d15fd04ce006805d12f5041e098805d001a25ec08388568263003402e812980ee26ba08ec22f1a79044e004831880bb017407fc0eb0002000c792892880bb03fc0758113023a04a445a899d1332074c2ea8f5b0bba126424d87010e12266c32086d1091e102c27280ed083211344d283511c6a01741e04129916a269c4ce899903a6)) (q (ReplayFast.packedGroup 6 0x207c7928fcf10be080c02e808510a6178c7ac8ebf011e216424c8ef910b902167b58ebd050e0e8c0ad801715ea3f8413f866680d70114010883d10aa01ac42985e30d421c044178d3b1e4a3f3c737885910be080c2e48235213214041b3884b002e1514392885d067a09ca036c0d5109d01ae01080410192011441e806b06223dac14380dd10960e8c00b850504c62164734855c80d720f442f831119a6212c38083210ce61bf40358499002e12440ad82fe8083008401a81e90bb221442ea8e6f08f62be201ac02110a217542ee870119720c4442540218042010400087f71a7a0aec1868339006a011402080210006143418a8d3d0fee0aec0008085061a0b9c08b907f20ba3d5466680f91b02124403680e90009010628680450042022c02080d511f9010628680450042022c02083f9013101e62388079075d0106048850d008a008404580990bd201041448ebd046a4264625817102ed02460108091024e11c42f681df044a3e6c25d80af046234f2048c0210a1a01140458091023a02642f480dd008303544a189ad1356178c37d8f590c1a26c47da804081333c9406a89b6812303c428680450042022c075899702de3e1a045c08b1d6e11fc11c8d3c811734b4067805c80430084043c003011600047378f250bca0c34492406d91ea23c445588ef11da37440364041936e00dc4da4021804204d40108041010e01342ee870101323bbc02685dd0dfe1ad44d889a903ea15a42fa81a509320e444d540878082008405680870356426426d80590e0217742ea81151fca26a2043cf330e0202440228f330e0e183479c8086812310942a284851f2a04f400b4087936a26dc4a18fd10ada140400b4041804202b40228091010e01342ee870101323bec04b86a106ca04fc0204099809a177438086ab0d42177c0994087809a1774383860d010e035a048c4750122151420f8b01015502460488f331e4a3bec1b289b68123011484c85011e22021c7c389a8810f17542ee90790e0e26d44d68ff912850086022850d0122088405680a9010e02e4239846101320084074c3470a9902e604888ff0baa177404389030172241c1c083f71202240c38486d10e02190477d835b0c4a22b205cc09111fe17540228087017214041c440b9868e3d7418c40918152021c0568045017211cc2128461100a3e5c0f180b101223b8418c813b046d02e6046804d0bba1c0402280871df60d6c074817f06320ca47ba8165017103a6046804d0152021c056804501ea063407440f5846208bc0598c7107da0ed4077c5fb097d03a6224844d0296097412c85b90b3d02a605488ff0baa02b4022850d0aa203a40af80ef0702241a054c045010e02b428680a908e61184117815f0a920214225825b04ba0f6c0258e4705e102a6046804d0bba1c1c306850d0a92011406b8e6f035203441c08afc810f02a447f85d5010d03a62ee87070c1a240c4858fb511d5035e4e18181198a2512068c9d512963ed44f340ad81fe047c022850d015a0f4408280d681733f6c2fb40ad815a03ac47d40ad81e202a6081808d0151021e0438a8a81530134043844c81170004001808a808b0c4c022404984463fc2022c0090092011441780ad046a0d9c0228049105e02b406480a90e5e42241d28269073e140414982e3079a3b8c583862703b102b605480ad008a1cbc417804905a213742e185bd109a10ac09783631e42217a056c04510b20614054872f105e012442e8d3b04861c0438382030dae1b7c30681790a1e3bc41ad80f50706213442f8017074a042c1718f56815301144178049015208d4056885d062e0342056c72f105e0b441d4825b10be080c2e88ec28153011442a804910b234ec38086ab08f602b44278f31015102b642a88591a761c0436b8ef1109a11ec051838d195e0e04054c31703d2208c6234045801202b447f80a9015a23fc2ea85dd0e021b5c02280fb0c41011602280ad017102f62ef80aa81731d6c1a340ad8012011405682d1009208d412d8203083e3b0479940ad808a08d469e8317015a011428680f1031203c411a80b902be027404f830f06720baa056c317008a08d46258521009209e40568475010a317462981f1021e08a45eb86570c9e081a056c0f101d2011204cc05d02822012022c0090132241c47f8119008a013402480ad070232bc23980bc8283037c7cb4099862e0464024804505a213740784045862e013408c8049008a23fc2ee87010d5602644838381029e03be23980a3069102660c6805c808b013408c804904f2143404c83c701de017c0328149021a0f7c239835b081e2e8c2ee8045074103be04c804d01de050479987070dbe18347878365136e26c407a89b48283046404c8049074a02140bc814105c612f400c85f509e6101c0a683df052209820c5c3a5036d036e2138075059e036a077c049023203bc23980a30aaa08bc107850904b60b0c224835b2166005c28786d70de6270c31e85ae81df11cc1d28019097a03bc0a0409983160174101804d01323eba0c5c05d0406013408c847308920d6c7d741198012046204cc363013105e611882fa82330c5c08c830f009a0a3c08c8ed701e1053e79888fc8233013408c85dd0e0232e418788f880d301a401341458b620d0c27241198232013402481318bba1c0435084751601046618b80490232) (ReplayFast.packedGroup 6 0x66c1e2840509e5005e68782ec8027001c18b800f09f2207c42a804d10ba177420c87090da22b52007c01b10ad001e00d8017000e003c48284f90085003e00b8007024e003c21e8471003617b401280510056077c03e8153011627244f180ed002500ae08e807900ba016c10f4025801e001c00b819500b6005c007800708e2006c4ee85490ba602b2003c017001e006c015890511fe1754025800711f6012403e907509f2099447e890709320e040294007801e012c00d802b120a005c212800703be01f42798025074a15d45fd84fb008202ba003c04b003600ac48284f9000e15d418c826702ad001e015804b0036241427c890711fe003c2128017121a001c6698f9902ba1bfc24c904311f9012e01588eb121623fc2ea85dd0e0e183402584a711f5012e015890b11fe17542ee87070dbe006c4828017001e01240ef906f09f60094484806f0a82241a024c01b0056241403484f900cd00ae007802b0092018402f40498056005c007801b0096267c024801b002e003c0408f85007b15d401e404b803626f400b802b001e175402583a50aea2fec01e8089054e00941c4404b803602f44f1402b8056012c27c80ba80d300ac02fc4f9009a0242025c02b09f2013402f8090809341d409440338baa177437f86b50e0e1b7c1c08f4b0ade1164024852a8057006c4de85d5020e003a00bc00f21120e9400b87ef1c560a0c427832f005601dc4264017801e006c42b9089105e018442e8017109a00cc27c804c8067177404a87030ad200cc0d28852802f003c00d8857211213e40258479035a214c2f182408023004400b406786320ca40ab85f7057a019a021c1270a71001e0f181db0162001c82c905b1b7a0adc03482f0800f078c05881db0b823cdc00380a700860bc46ed80698242050c18c84ef17f20c2a033c26705d500ae25c82e3022633e41a581e1033a00ac1ef4061874a2fec2ba80af069a10ac7d0405f863213ec030404b809628241b8818b00da0f8a025c31909f601aa012c1ad03160762008c5dd0e0e1834008400f8096240c025801b10aa274c01284f909f6003c0c98f111cde174c4ea400f8036012c4e9805f13b2151c01284fb10aa003c1948311017e05947ba85f708ea103406f834d1121003e02589bb0036274c42a805f13b2009427c8547035213fc27d857504e2003c23a8caf18ce0e0484240258036012c4e98855004a065427d8d3d0446019c7928ade80cf174c69d87070dbe149c00b857313b5012e02f80990096019c4858301120e174c27d808280cf012c02bc01b1209012e04c804b012e15d418084fb00d2426c0be834d015e3e8421480d30e42015c03d8fdd08de019a034c099012e012c27d83010149003e27f84fb001e13f40548069011e003204bc04b0132017c42e8097032a13ec42e81931e22049c2bc83890d42174c37980d0812f017c4e185d5012e13ec025c09900be006c42b89e10166012c0c989dd0ba602aa059c01b00be278404c841f027227742ee87070dbe02ac19481570bee088c2b485268157177438486d10e02006c02f89e1013204ac2ba801b0afe05ac2fa84a30662126420280891632267a04cc09909f202cc4f485d3015502ce2e880ab81220262012c025013213e42a383a7015604c2056cb011cdd02ae04c84ff09fa02a400683ad016502a6291847b1411026600d8f84804b017c0128ac3012313ec061402580362782007c4ff09fa003c30e8027004a060a007ca0906e211ec27f8a8b001e02ca02fc05f1206017c00d88550122274c4a3819513aa05b44ed8193131617947eb856b09f6005a048c01b13a626ec2ea8e6f09f6065a045c01b10ae022c4d7408f8206039a007c3b5001d017e04285c500bd021620c85dd0e0e1c2430686d1028901861948060800b1534002407384760ba483e404986360122037c3a5073e0b8c134806f015d00be017818680df01cc771406d833e113202fc4190439012e11a8545070e05f477c85850aea0d341df85bf01a6017a01fc0cd054e012c079837b1d3a00fa031c545046a3e5426e8587069a04940ed82f103963e6202fc545160d0166250833f0be101160a380e309ed00d6001835d045e09741ed82ee8043040401080752159008608081370b11007618780030a12009c03481210ea6040417681b303f2162200dc50d008a008400e801b006a016410d805f105e3904173405f808a008402c87590a1a007410d805f00c601bc036831520d201740028ba90aa101be28680450042007402c821b006a027c04e809300da000418682e7062a0ce483481ed00ba0434223889080db00843ad8059806a0084001872e806b008400e80450a1a00d410d875b062a0f440a4805c806b14340228021003a000c10f803500b2017c23980030ed2018c83a805d1752187c5c540358042000c01a805981aa1e1a023c35b021900d6010809d01263b4c01a81eb00b21a4438085dd0baa1e24256828b08de3f741ad837d008e0e7202cc02102fe42ec02c40359a5a1e242ea8ed3062242fc7374021804200d4005cf25001501ae1948456808310ac65e4035804220bc020803500d601b45db8109025a0bbc11a806e80d7008402088510baa39bc79285e30bca217c42984b5109500d6010806d008200d45db83ef01fa0d6c3e081af002d0106010885500d6011402085d9107a))) (q (q (ReplayFast.packedGroup 5 0x25ca00ac00512f5004e00289748023001447b400d8a020032007c0051091003600284ea800f25f4002c005000e000c00d876309f2003c003c007001a00143ad8127002208d41774011800a0044002878700ee00c402387848023007c3938f3d05150036002801b0f2a13e4002801b0f2a13ec769804e800f001c00684f9001f000c00280a1013e02740498efd05d6000407b400d8e5e0012003c00500361ce2002c00509f2003400380050a06003c3fb8d3d047200b4186800105ce046c0394005800e005400680070006006c007831501c203643fb8d3d03fa0c3418988f30002045c82e8d810009003e00d8007000620e2006c087000d002615f85bc800f001c27f8008800f002427c80070012003c27e800c801f001c417400d804e04848248c4a8013015c003c0070012001c0068029000e003400782d10036215c4de80110026278c1d2857517f6164c01e8037007e0c72009c99f10ae0b4466987010dfe1aac66386b51f9626bc2399075061e02dc4e488e9204215a403889dc8023006c00689bd000e003c2ea885700c6036c0ac89dd0ad204bc1c089e319a61c1c36f852b044600e2007c007001a00a4003801b13a6003c4cf8011062e22fa008c01b137a17542ee87090da21f32007c01b001a26f42ea89d30bba1bfc35a8857000e00444f1803713ba0e041fb89c9001e26bc44c84990d4a07d2007c57505a205ec01b830f001e026a008c5d50bba1c2436886ff198e0162007c101004201d4060400d801a13e427d80a4801b0044006801b002626f2006c01b001a003c003801108e6005c4f18ee1003203ec25e804508b60e9425e83cd0a9239d412f826100762ab200bc5e90179004e2ea85dd0e021aac4d78fcb133d003e00d8011085a27844de89d300aa003c4f1801d137a15244ee83811956404c73a848f196e126c4e44011802e006c00680070026036c011801102aa3e12008c01b137a27844ee85db004a042c4d78fcd06b60042012c01b13c627844ee89bd003626bc21c803280470034009815f000e0034009847308c2083c0518549006a3b8200bc317000d004e00383170036274c4de89e10832004c23a8017001e278c00ed0990a020fcc80140178a922774659838117ee32ba009c00d011a006c00989e313a61064003800d137a152400b80211a36272200bc01d004606ba009c01b137a274c007c5d1094234fa006c007001e085c0068007062e004c0078007042e005c23c8025074a0c3c00c8151097a0f3427d81cd052a01d46f88111015d009605e885e802f004c42e800709f2216403f8371141239b427d801706363d2c42f83a5061e062c01783e307ba) (ReplayFast.packedGroup 4 0x34b400f84eb0aa6004400984a119a61c243688b19001e008400d81690245008666987090da2128458c86ff0d6a3e2437e82ab0ba20fec01090211a7e0dfc34e40218baa3302004c00904f9007e0028160803700144bb4011800a25e2007c00512e10026186801100360c3c004800f061a36da004c00910123ddc1814009861e003c1098547003e151c769830302ea125418583b103960d3400484a8801f0c3c00784fb0046151c3c984ff003e3b4c18181751eee125418583b11f52072c31d400f8036003c011401b9da606d2007c30f00360c44007802102ce07540128ed3097d009606285c28043006c1878311001e02d40b4802105aa0b3407780b080430c3c188801b001e02d40b485bd0b8617ec79484be801f003c00d84eb00420754194857521760c2c25f845502ea0f741b5802703fe0baa010c545061e0c440108425084210a42dc85b302d20c941858173058212fa010c3df0162032c81a401b801e0c3403283b1031e123401085050616006c0e5834d0b8210a419284ea80430c340c783b100ca3dec01081c509d500862a284a9069a227a007c00f07720ed401080230a8a08042854023861a0042010c30f001e0ee4100801f84e23eb478c400f860e1252005c00b001d00760028980803710342f990448033001448b4017800a)) (q (ReplayFast.packedGroup 2 0x5c6968013000e009400e4007800a0004063800b0042005c69680130baa177438086d709d6003418b80071de20e0400783f70012006a012c5d501090086000800509d608341b280e5001e004c143801b0d3e327a00fc025003e17440109079002d00960028023862a031a010c005018e0c5400280c70016) (ReplayFast.packedGroup 1 0x1427584fb0006008c0008163000500060018001000e031a001c01500060062003d0750015000600f800100220014063800b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26575 : (runProg 6 (evenMask 217) (s26575,get4 s26575 0) p26575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h113 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u49 := (R u113 Z2507 113)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u113 Z2951 113) 121)
  have u125 := (R u121 (R u113 Z2958 113) 121)
  have u105 := (R u121 (R u113 Z2961 113) 121)
  have u89 := (R u121 (R u113 Z2962 113) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s26575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4648,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5461 u27 27),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u71 Z2013 71),Z7304,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3318⟩,⟨⟨(R Z298 u66 66),(R Z4856 u12 12),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1088,Z5727,Z1088,Z1088⟩,⟨Z2310,Z7771,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z478,(R (R Z5080 u20 20) u26 26),Z478,Z478⟩,⟨(R Z1472 u30 30),(R (R Z6695 u44 44) u52 52),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 (R u113 Z2544 113) 121),Z3859⟩,⟨⟨Z652,(R (R Z5324 u26 26) u27 27),Z652,Z652⟩,⟨(R u36 Z1773 36),Z6937,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2854,(R (R Z4256 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u12 12) u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z916 u66 66),(R Z5484 u27 27),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z2059,(R Z7394 u44 44),Z2059,Z2059⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R Z4886 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5783,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2407,(R Z7808 u44 44),Z2407,Z2407⟩,Z3672⟩,⟨⟨Z522,(R Z5110 u20 20),Z522,Z522⟩,⟨(R u32 Z1557 32),(R Z6791 u52 52),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2613,Z3881⟩,⟨⟨(R Z700 u110 110),(R Z5368 u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7031 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z2874,(R Z4312 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4774 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z968,Z5536,Z968,Z968⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7469,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3452⟩,⟨⟨(R u7 Z342 7),(R Z4947 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z5811,Z1177,Z1177⟩,Z2438,Z3739⟩,⟨⟨Z577,(R Z5189 u20 20),Z577,Z577⟩,⟨(R u32 Z1614 32),(R Z6861 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2664 u123 123),(R Z4040 u12 12)⟩,⟨⟨(R u71 Z742 71),(R Z5386 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,(R Z7078 u44 44),Z1920,Z1920⟩,(R (R Z2928 u118 118) u128 128),(R Z4368 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4799 u12 12) u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1022 u92 92),Z5562,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2233,(R Z7639 u44 44),Z2233,Z2233⟩,Z3519⟩,⟨⟨(R u1 Z392 1),Z5026,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u96 96),Z5853,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3801⟩,⟨⟨Z609,Z5276,Z609,Z609⟩,⟨(R u36 Z1723 36),Z6894,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2758 113),(R Z4156 u20 20)⟩,⟨⟨Z799,(R Z5405 u26 26),Z799,Z799⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7198 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u57 Z3129 57) 62),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5469 u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2021 71),(R Z7328 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3325⟩,⟨⟨(R u7 Z309 7),(R Z4869 u12 12),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1104 94),Z5744,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2320 u46 46),(R Z7778 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3645⟩,⟨⟨(R Z487 u66 66),(R (R Z5084 u20 20) u26 26),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1487,(R Z6727 u44 44),Z1487,Z1487⟩,(R u121 (R u113 Z2551 113) 121),Z3863⟩,⟨⟨Z663,(R Z5332 u26 26),Z663,Z663⟩,⟨(R Z1813 u100 100),(R Z6942 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2858,(R Z4280 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4747 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5489 u27 27),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2072,(R Z7419 u44 44),Z2072,Z2072⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R Z4897 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5790,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2425,(R Z7823 u44 44),Z2425,Z2425⟩,Z3707⟩,⟨⟨Z531,(R Z5147 u20 20),Z531,Z531⟩,⟨Z1592,Z6832,Z1592,Z1592⟩,(R (R Z2637 u49 49) u52 52),(R Z3976 u12 12)⟩,⟨⟨(R u7 Z713 7),(R Z5373 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,Z7053,Z1894,Z1894⟩,Z2878,(R Z4330 u27 27)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4784 u12 12) u26 26) u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1000,Z5541,Z1000,Z1000⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z7485 u44 44),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3470⟩,⟨⟨(R u71 Z362 71),(R Z4956 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1209,Z5820,Z1209,Z1209⟩,Z2443,Z3757⟩,⟨⟨Z585,(R Z5202 u26 26),Z585,Z585⟩,⟨(R u1 Z1663 1),(R Z6876 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2713 u100 100) u124 124),(R Z4060 u26 26)⟩,⟨⟨(R u71 Z749 71),(R Z5391 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1925,Z7137,Z1925,Z1925⟩,(R u57 Z2941 57),Z4403⟩⟩,⟨⟨⟨Z263,(R (R Z4807 u12 12) u27 27),Z263,Z263⟩,⟨Z1049,Z5573,Z1049,Z1049⟩,⟨(R Z2240 u123 123),(R Z7685 u52 52),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3531⟩,⟨⟨(R u65 Z424 65),Z5051,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5870,Z1384,Z1384⟩,Z2487,Z3808⟩,⟨⟨Z626,Z5287,Z626,Z626⟩,⟨Z1732,Z6898,Z1732,Z1732⟩,Z2825,(R Z4192 u26 26)⟩,⟨⟨(R Z807 u96 96),(R Z5411 u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1984 7),(R Z7283 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3211,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4699,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z5474 u27 27),Z892,Z892⟩,⟨Z2038,Z7362,Z2038,Z2038⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z4876 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1116 94),Z5753,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7787 u44 44),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3653⟩,⟨⟨(R Z492 u66 66),(R (R Z5091 u20 20) u27 27),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6757,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z3873⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5336 u26 26),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1817,(R Z6978 u44 44),Z1817,Z1817⟩,Z2863,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4753 u12 12) u20 20) u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R Z5498 u27 27),Z948,Z948⟩,⟨(R Z2079 u100 100),(R Z7440 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3424⟩,⟨⟨Z334,(R (R Z4937 u26 26) u27 27),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5796,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2429,(R (R Z7838 u44 44) u52 52),Z2429,Z2429⟩,Z3713⟩,⟨⟨Z540,(R Z5159 u20 20),Z540,Z540⟩,⟨Z1598,Z6848,Z1598,Z1598⟩,(R u113 Z2643 113),(R (R Z3990 u12 12) u27 27)⟩,⟨⟨(R u7 Z720 7),(R Z5377 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,Z7061,Z1899,Z1899⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4340 u27 27)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4790 u12 12) u26 26),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1008,Z5547,Z1008,Z1008⟩,⟨Z2189,(R Z7520 u52 52),Z2189,Z2189⟩,Z3491⟩,⟨⟨(R u71 Z366 71),Z4969,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1221,Z5829,Z1221,Z1221⟩,Z2449,Z3762⟩,⟨⟨Z594,(R Z5213 u27 27),Z594,Z594⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2718 u100 100) u124 124),Z4100⟩,⟨⟨Z773,(R Z5396 u26 26),Z773,Z773⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7154 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u60 (R u57 Z3019 57) 60),Z4412⟩⟩,⟨⟨⟨Z270,(R (R Z4812 u12 12) u27 27),Z270,Z270⟩,⟨Z1072,Z5578,Z1072,Z1072⟩,⟨Z2275,Z7707,Z2275,Z2275⟩,Z3589⟩,⟨⟨Z458,(R Z5066 u20 20),Z458,Z458⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6087 u44 44),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2503 u110 110) u128 128),Z3825⟩,⟨⟨Z638,(R (R Z5316 u26 26) u27 27),Z638,Z638⟩,⟨Z1755,Z6917,Z1755,Z1755⟩,Z2834,Z4220⟩,⟨⟨(R u1 Z814 1),(R Z5421 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z7295,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3234 u64 64),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,(R Z5478 u27 27),Z905,Z905⟩,⟨(R u36 Z2047 36),(R Z7384 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3372⟩,⟨⟨(R u71 Z321 71),(R Z4880 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5763,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,(R (R Z7792 u44 44) u52 52),Z2401,Z2401⟩,Z3665⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5097 u20 20) u27 27),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6785,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u113 Z2590 113),Z3877⟩,⟨⟨(R u94 Z686 94),(R Z5364 u26 26),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u36 Z1831 36),Z7001,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2868,(R Z4297 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4762 u12 12) u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5503 u27 27),Z958,Z958⟩,⟨(R u57 Z2086 57),(R Z7459 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430⟩,⟨⟨(R u7 Z338 7),(R Z4943 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5804,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2433,(R (R Z7849 u44 44) u52 52),Z2433,Z2433⟩,Z3733⟩,⟨⟨Z545,(R Z5167 u20 20),Z545,Z545⟩,⟨(R Z1603 u96 96),Z6853,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u113 Z2651 113),(R Z4028 u12 12)⟩,⟨⟨(R u71 Z733 71),(R Z5382 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,Z7073,Z1905,Z1905⟩,Z2923,(R Z4349 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4794 u12 12) u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),Z5553,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2213 u44 44),(R Z7614 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨(R u71 Z370 71),Z5007,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1230 u96 96),Z5836,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2453,Z3778⟩,⟨⟨(R Z598 u92 92),(R Z5221 u27 27),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6889,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2741 u49 49) u54 54),(R Z4124 u20 20)⟩,⟨⟨Z788,(R Z5400 u26 26),Z788,Z788⟩,⟨Z1954,(R Z7169 u44 44),Z1954,Z1954⟩,(R u57 Z3030 57),Z4542⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4822 u12 12),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1076,Z5713,Z1076,Z1076⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7723 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3595⟩,⟨⟨Z469,(R (R Z5074 u20 20) u26 26),Z469,Z469⟩,⟨Z1464,(R Z6335 u44 44),Z1464,Z1464⟩,(R u121 (R u113 Z2535 113) 121),Z3832⟩,⟨⟨Z647,(R (R Z5320 u26 26) u27 27),Z647,Z647⟩,⟨(R Z1763 u66 66),Z6925,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2850,Z4240⟩,⟨⟨(R u65 Z843 65),(R Z5427 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z7300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5464 u27 27),Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z7305 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u7 Z304 7),(R Z4862 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5732,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2316 u46 46),(R Z7772 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3619⟩,⟨⟨Z479,(R (R Z5081 u20 20) u26 26),Z479,Z479⟩,⟨(R u94 Z1475 94),Z6713,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u121 (R u113 Z2547 113) 121),Z3860⟩,⟨⟨Z653,(R (R Z5326 u26 26) u27 27),Z653,Z653⟩,⟨Z1791,Z6938,Z1791,Z1791⟩,Z2855,(R Z4260 u26 26)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4742 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5485 u27 27),Z917,Z917⟩,⟨Z2064,(R Z7395 u52 52),Z2064,Z2064⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R Z4888 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5785,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2413,(R Z7810 u52 52),Z2413,Z2413⟩,Z3675⟩,⟨⟨Z523,(R Z5111 u20 20),Z523,Z523⟩,⟨(R Z1579 u27 27),(R Z6814 u44 44),(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2632,Z3882⟩,⟨⟨Z705,(R Z5369 u26 26),Z705,Z705⟩,⟨Z1871,(R (R Z7032 u44 44) u52 52),Z1871,Z1871⟩,Z2875,(R Z4314 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4776 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5537,Z969,Z969⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7470 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u7 Z343 7),(R Z4948 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5815,Z1182,Z1182⟩,Z2439,Z3753⟩,⟨⟨Z579,(R Z5198 u26 26),Z579,Z579⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6865 u44 44),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2693,(R Z4052 u20 20)⟩,⟨⟨(R u71 Z745 71),(R Z5387 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,(R Z7091 u44 44),Z1921,Z1921⟩,(R (R Z2930 u118 118) u128 128),Z4390⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4803 u12 12) u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5565,Z1032,Z1032⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7641 u52 52),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3521⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5854,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2478 u46 46) u64 64),Z3803⟩,⟨⟨Z615,Z5279,Z615,Z615⟩,⟨(R u36 Z1724 36),Z6895,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2761,(R Z4168 u20 20)⟩,⟨⟨Z802,(R Z5407 u26 26),Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7261 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z3130 57) 62),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5470 u27 27),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u71 Z2022 71),(R Z7339 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R Z4870 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1107 94),Z5746,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2321,Z7779,Z2321,Z2321⟩,Z3647⟩,⟨⟨(R Z488 u66 66),(R (R Z5085 u20 20) u26 26),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6732,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u113 Z2556 113),Z3864⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5333 u26 26),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1814 u100 100),(R Z6955 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2859,(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4750 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5490 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2076,(R Z7421 u52 52),Z2076,Z2076⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R Z4904 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5791,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2426,(R Z7825 u52 52),Z2426,Z2426⟩,Z3708⟩,⟨⟨Z532,(R Z5148 u20 20),Z532,Z532⟩,⟨Z1594,Z6834,Z1594,Z1594⟩,(R Z2638 u52 52),(R Z3984 u12 12)⟩,⟨⟨(R u7 Z714 7),(R Z5374 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1895,Z7056,Z1895,Z1895⟩,Z2888,(R Z4332 u27 27)⟩⟩,⟨⟨⟨Z184,(R (R Z4785 u12 12) u26 26),Z184,Z184⟩,⟨Z1002,Z5543,Z1002,Z1002⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z7508 u44 44),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3471⟩,⟨⟨(R u71 Z363 71),(R Z4960 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z5822,Z1212,Z1212⟩,Z2444,Z3758⟩,⟨⟨Z587,(R Z5203 u26 26),Z587,Z587⟩,⟨(R u1 Z1666 1),(R Z6878 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2714 u124 124),(R Z4062 u27 27)⟩,⟨⟨(R u71 Z751 71),(R Z5392 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,(R Z7141 u44 44),Z1928,Z1928⟩,(R u57 Z2943 57),Z4404⟩⟩,⟨⟨⟨Z267,(R (R Z4808 u12 12) u27 27),Z267,Z267⟩,⟨Z1053,Z5574,Z1053,Z1053⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z7701 u44 44),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3534⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5057 u20 20) u26 26),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z6003,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,Z2489,Z3822⟩,⟨⟨Z629,Z5298,Z629,Z629⟩,⟨Z1743,(R Z6899 u52 52),Z1743,Z1743⟩,Z2826,Z4200⟩,⟨⟨(R Z808 u96 96),(R Z5412 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1986 7),(R Z7287 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3231,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4700,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R Z5475 u27 27),Z894,Z894⟩,⟨(R u36 Z2041 36),(R Z7366 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3353⟩,⟨⟨(R u71 Z318 71),(R Z4877 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1119 94),Z5754,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7788,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3656⟩,⟨⟨Z493,(R (R Z5092 u20 20) u27 27),Z493,Z493⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6764,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z3874⟩,⟨⟨Z680,(R Z5337 u26 26),Z680,Z680⟩,⟨(R u36 Z1819 36),(R Z6980 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2864,(R Z4290 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u12 12) u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,(R Z5499 u27 27),Z950,Z950⟩,⟨Z2080,(R Z7442 u52 52),Z2080,Z2080⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R Z4938 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5797,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2430,(R (R Z7844 u44 44) u52 52),Z2430,Z2430⟩,Z3715⟩,⟨⟨Z541,(R Z5160 u20 20),Z541,Z541⟩,⟨(R Z1600 u96 96),Z6849,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2645,(R (R Z3992 u12 12) u27 27)⟩,⟨⟨(R u7 Z722 7),(R Z5378 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,Z7062,Z1900,Z1900⟩,Z2910,(R Z4342 u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4791 u12 12) u26 26),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1009,Z5548,Z1009,Z1009⟩,⟨Z2207,(R (R Z7562 u44 44) u52 52),Z2207,Z2207⟩,Z3495⟩,⟨⟨(R u71 Z367 71),Z4973,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,Z5831,Z1224,Z1224⟩,Z2450,Z3763⟩,⟨⟨(R Z595 u92 92),(R Z5214 u27 27),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6886,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2719,Z4103⟩,⟨⟨(R u32 Z774 32),(R Z5397 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7159 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u60 (R u57 Z3020 57) 60),Z4420⟩⟩,⟨⟨⟨Z288,(R Z4818 u12 12),Z288,Z288⟩,⟨Z1073,Z5580,Z1073,Z1073⟩,⟨Z2281,(R Z7708 u44 44),Z2281,Z2281⟩,Z3591⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5067 u20 20),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z6095 u52 52),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R (R Z2504 u110 110) u128 128),Z3827⟩,⟨⟨Z641,(R (R Z5317 u26 26) u27 27),Z641,Z641⟩,⟨(R (R Z1760 u66 66) u100 100),Z6920,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2836,Z4224⟩,⟨⟨(R u1 Z817 1),(R Z5423 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z7296,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u66 66),(R Z5480 u27 27),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z2050,(R Z7388 u44 44),Z2050,Z2050⟩,Z3373⟩,⟨⟨(R u71 Z322 71),(R Z4882 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5769,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2402,(R Z7794 u52 52),Z2402,Z2402⟩,Z3666⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5098 u20 20) u27 27),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1553,Z6786,Z1553,Z1553⟩,(R u113 Z2596 113),Z3878⟩,⟨⟨Z689,(R Z5365 u26 26),Z689,Z689⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7005 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2869,(R Z4298 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4767 u12 12) u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R Z5505 u27 27),Z961,Z961⟩,⟨(R u57 Z2089 57),Z7461,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u7 Z339 7),(R Z4944 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5806,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2434,(R (R Z7851 u44 44) u52 52),Z2434,Z2434⟩,Z3735⟩,⟨⟨Z573,(R Z5171 u20 20),Z573,Z573⟩,⟨(R Z1604 u96 96),(R Z6854 u52 52),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u113 Z2652 113),(R Z4031 u12 12)⟩,⟨⟨(R u71 Z736 71),(R Z5383 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,Z7074,Z1911,Z1911⟩,(R (R Z2925 u118 118) u128 128),(R Z4358 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4795 u12 12) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),Z5556,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2220,(R Z7627 u44 44),Z2220,Z2220⟩,Z3503⟩,⟨⟨Z386,Z5016,Z386,Z386⟩,⟨Z1231,Z5838,Z1231,Z1231⟩,Z2454,Z3780⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,(R Z2743 u54 54),(R (R Z4128 u20 20) u26 26)⟩,⟨⟨Z791,(R Z5402 u26 26),Z791,Z791⟩,⟨Z1963,Z7173,Z1963,Z1963⟩,(R u57 Z3032 57),Z4544⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4823 u12 12),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1077,Z5716,Z1077,Z1077⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7727 u44 44),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3596⟩,⟨⟨Z470,(R (R Z5077 u20 20) u26 26),Z470,Z470⟩,⟨(R Z1469 u30 30),(R Z6595 u52 52),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 (R u113 Z2538 113) 121),Z3840⟩,⟨⟨Z649,(R (R Z5321 u26 26) u27 27),Z649,Z649⟩,⟨(R (R Z1764 u66 66) u100 100),Z6926,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2851,Z4242⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5428 u27 27),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z2007 71),Z7301,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3261 u125 125) u128 128),Z4638⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4655,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,(R Z5466 u27 27),Z871,Z871⟩,⟨(R u71 Z2018 71),Z7311,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨(R u7 Z306 7),(R Z4863 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5733,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2318 u46 46),(R Z7774 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3620⟩,⟨⟨Z482,(R (R Z5082 u20 20) u26 26),Z482,Z482⟩,⟨(R u94 Z1476 94),Z6715,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 (R u113 Z2548 113) 121),Z3861⟩,⟨⟨Z654,(R Z5329 u26 26),Z654,Z654⟩,⟨Z1805,Z6939,Z1805,Z1805⟩,Z2856,(R Z4272 u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4745 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5487 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z2070,(R Z7407 u44 44),Z2070,Z2070⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R Z4889 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5787,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2415,(R (R Z7813 u44 44) u52 52),Z2415,Z2415⟩,Z3677⟩,⟨⟨Z525,(R Z5114 u20 20),Z525,Z525⟩,⟨Z1590,Z6830,Z1590,Z1590⟩,(R (R Z2634 u49 49) u52 52),(R Z3914 u27 27)⟩,⟨⟨(R u7 Z707 7),(R Z5370 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,(R Z7033 u44 44),Z1879,Z1879⟩,Z2876,(R Z4316 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4777 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,Z5538,Z997,Z997⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7475 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u7 Z344 7),(R Z4949 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1197 32),Z5817,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2440,Z3754⟩,⟨⟨Z581,(R Z5199 u26 26),Z581,Z581⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6867 u52 52),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2699,Z4056⟩,⟨⟨(R u71 Z746 71),(R Z5389 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1923,(R Z7114 u44 44),Z1923,Z1923⟩,(R u57 Z2938 57),Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4804 u12 12) u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5566,Z1044,Z1044⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7656 u44 44),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3524⟩,⟨⟨(R u65 Z415 65),Z5048,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1331 94),Z5856,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3805⟩,⟨⟨Z621,Z5282,Z621,Z621⟩,⟨(R u36 Z1726 36),Z6896,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u113 Z2764 113),(R Z4172 u20 20)⟩,⟨⟨(R Z805 u96 96),(R Z5408 u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1977,(R Z7263 u52 52),Z1977,Z1977⟩,(R u62 (R u57 Z3131 57) 62),Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4695,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5472 u27 27),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u71 Z2023 71),Z7344,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335⟩,⟨⟨(R u7 Z315 7),(R Z4871 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1110 94),Z5747,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2336,(R Z7780 u52 52),Z2336,Z2336⟩,Z3649⟩,⟨⟨(R Z490 u66 66),(R (R Z5087 u20 20) u26 26),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6733,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2560,Z3866⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5334 u26 26),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),(R Z6957 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2860,(R Z4285 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4751 u12 12) u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),(R Z5494 u27 27),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2077 u100 100),(R Z7430 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3415⟩,⟨⟨(R u71 Z332 71),(R (R Z4905 u20 20) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5793,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2427,(R Z7827 u44 44),Z2427,Z2427⟩,Z3710⟩,⟨⟨Z535,(R Z5151 u20 20),Z535,Z535⟩,⟨Z1595,(R Z6835 u44 44),Z1595,Z1595⟩,(R u113 Z2640 113),(R (R Z3986 u12 12) u26 26)⟩,⟨⟨(R u7 Z716 7),(R Z5375 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,Z7059,Z1897,Z1897⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4334 u27 27)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4788 u12 12) u26 26),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1003,Z5544,Z1003,Z1003⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7510 u52 52),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3488⟩,⟨⟨(R u71 Z364 71),(R Z4961 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1215,Z5823,Z1215,Z1215⟩,Z2446,Z3759⟩,⟨⟨Z590,(R Z5204 u26 26),Z590,Z590⟩,⟨(R u1 Z1672 1),(R (R Z6879 u44 44) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2716 u100 100) u124 124),(R Z4064 u27 27)⟩,⟨⟨Z758,(R Z5393 u26 26),Z758,Z758⟩,⟨Z1937,(R Z7143 u52 52),Z1937,Z1937⟩,(R u57 Z2947 57),Z4408⟩⟩,⟨⟨⟨Z268,(R (R Z4809 u12 12) u27 27),Z268,Z268⟩,⟨Z1064,Z5576,Z1064,Z1064⟩,⟨Z2269,(R Z7703 u52 52),Z2269,Z2269⟩,Z3545⟩,⟨⟨Z440,(R Z5059 u20 20),Z440,Z440⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z6031,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,Z2498,Z3823⟩,⟨⟨Z632,Z5304,Z632,Z632⟩,⟨Z1744,Z6900,Z1744,Z1744⟩,Z2827,Z4212⟩,⟨⟨(R Z809 u96 96),(R Z5414 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1987 7),Z7293,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3232 u64 64),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z5476 u27 27),Z899,Z899⟩,⟨(R u36 Z2042 36),(R Z7368 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3355⟩,⟨⟨(R u71 Z319 71),(R Z4878 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5756,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7789 u52 52),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5093 u20 20) u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6770,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3875⟩,⟨⟨(R u94 Z681 94),(R Z5339 u26 26),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u36 Z1822 36),(R Z6988 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2865,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4760 u12 12) u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,(R Z5500 u27 27),Z952,Z952⟩,⟨(R Z2081 u100 100),Z7453,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3427⟩,⟨⟨(R u7 Z336 7),(R Z4941 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5802,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2431,(R Z7845 u44 44),Z2431,Z2431⟩,Z3716⟩,⟨⟨Z543,(R Z5164 u20 20),Z543,Z543⟩,⟨(R Z1601 u96 96),Z6851,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2646,(R Z4018 u12 12)⟩,⟨⟨(R u7 Z723 7),(R Z5379 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z7064 u44 44),Z1902,Z1902⟩,Z2911,(R Z4344 u27 27)⟩⟩,⟨⟨⟨Z194,(R (R Z4792 u12 12) u26 26),Z194,Z194⟩,⟨Z1012,Z5550,Z1012,Z1012⟩,⟨(R Z2210 u44 44),(R Z7603 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3498⟩,⟨⟨(R u71 Z368 71),Z4975,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1227,Z5832,Z1227,Z1227⟩,Z2451,Z3775⟩,⟨⟨(R Z596 u92 92),(R Z5217 u27 27),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),Z6887,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z4104⟩,⟨⟨(R Z780 u12 12),(R Z5398 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7163 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u60 (R u57 Z3021 57) 60),Z4524⟩⟩,⟨⟨⟨Z289,(R Z4819 u12 12),Z289,Z289⟩,⟨Z1074,Z5581,Z1074,Z1074⟩,⟨(R (R Z2289 u100 100) u124 124),Z7713,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3593⟩,⟨⟨(R Z462 u12 12),(R Z5072 u20 20),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,Z6247,Z1447,Z1447⟩,(R Z2505 u128 128),Z3829⟩,⟨⟨Z644,(R (R Z5318 u26 26) u27 27),Z644,Z644⟩,⟨(R (R Z1761 u66 66) u100 100),Z6923,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2848,Z4232⟩,⟨⟨(R u1 Z823 1),(R Z5424 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4733 u12 12) u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u66 66),(R Z5481 u27 27),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z2054,(R Z7392 u44 44),Z2054,Z2054⟩,Z3375⟩,⟨⟨(R u71 Z324 71),(R Z4883 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5780,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2404,(R Z7799 u44 44),Z2404,Z2404⟩,Z3668⟩,⟨⟨(R Z519 u27 27),(R (R Z5101 u20 20) u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 Z1555 32),Z6788,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2602,Z3879⟩,⟨⟨(R u94 Z692 94),(R Z5366 u26 26),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7007 u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2872,(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4768 u12 12) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,(R Z5507 u27 27),Z964,Z964⟩,⟨(R u57 Z2095 57),Z7463,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R u7 Z340 7),(R Z4945 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5808,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2435,Z3737⟩,⟨⟨Z574,(R Z5182 u20 20),Z574,Z574⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6855,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u113 Z2655 113),(R Z4032 u12 12)⟩,⟨⟨(R u71 Z739 71),(R Z5384 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,Z7075,Z1914,Z1914⟩,(R (R Z2926 u118 118) u128 128),(R Z4360 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4796 u12 12) u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),Z5560,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2222,(R (R Z7628 u44 44) u52 52),Z2222,Z2222⟩,Z3505⟩,⟨⟨Z387,Z5020,Z387,Z387⟩,⟨(R Z1232 u96 96),Z5842,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2463,Z3782⟩,⟨⟨Z602,Z5234,Z602,Z602⟩,⟨(R u36 Z1714 36),Z6892,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R (R Z2744 u49 49) u54 54),(R (R Z4130 u20 20) u27 27)⟩,⟨⟨Z795,(R Z5403 u26 26),Z795,Z795⟩,⟨(R (R Z1971 u110 110) u118 118),Z7179,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),Z4556⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4849 u12 12),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1079,Z5720,Z1079,Z1079⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7728 u44 44) u52 52),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3610⟩,⟨⟨Z473,(R (R Z5078 u20 20) u26 26),Z473,Z473⟩,⟨(R Z1470 u30 30),(R Z6647 u52 52),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 (R u113 Z2541 113) 121),Z3854⟩,⟨⟨Z650,(R (R Z5322 u26 26) u27 27),Z650,Z650⟩,⟨Z1765,(R Z6928 u44 44),Z1765,Z1765⟩,Z2852,Z4244⟩,⟨⟨(R u65 Z849 65),(R Z5459 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),Z7302,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3263 u123 123) u125 125),Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5468 u27 27),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u71 Z2019 71),(R Z7316 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3323⟩,⟨⟨(R u7 Z308 7),(R Z4868 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5743,Z1103,Z1103⟩,⟨(R Z2319 u46 46),Z7777,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3644⟩,⟨⟨Z485,(R (R Z5083 u20 20) u26 26),Z485,Z485⟩,⟨(R u94 Z1481 94),Z6716,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u121 (R u113 Z2550 113) 121),Z3862⟩,⟨⟨Z657,(R Z5330 u26 26),Z657,Z657⟩,⟨Z1808,Z6940,Z1808,Z1808⟩,Z2857,(R Z4276 u26 26)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4746 u12 12),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z940 u20 20),(R Z5488 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2071,(R Z7409 u52 52),Z2071,Z2071⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R Z4893 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5789,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2423,(R Z7814 u44 44),Z2423,Z2423⟩,Z3696⟩,⟨⟨Z529,(R Z5142 u20 20),Z529,Z529⟩,⟨Z1591,Z6831,Z1591,Z1591⟩,(R (R Z2635 u49 49) u52 52),Z3955⟩,⟨⟨(R u7 Z710 7),(R Z5372 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R Z7049 u44 44),Z1893,Z1893⟩,Z2877,(R Z4326 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z4778 u12 12),Z141,Z141⟩,⟨Z999,Z5539,Z999,Z999⟩,⟨Z2177,(R (R Z7484 u44 44) u52 52),Z2177,Z2177⟩,Z3458⟩,⟨⟨(R u71 Z361 71),(R Z4951 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z5818,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2441,Z3756⟩,⟨⟨Z583,(R Z5201 u26 26),Z583,Z583⟩,⟨Z1659,(R Z6874 u44 44),Z1659,Z1659⟩,Z2705,(R Z4058 u26 26)⟩,⟨⟨(R u71 Z748 71),(R Z5390 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R Z7124 u44 44),Z1924,Z1924⟩,(R u57 Z2940 57),Z4400⟩⟩,⟨⟨⟨Z247,(R (R Z4805 u12 12) u27 27),Z247,Z247⟩,⟨Z1046,Z5572,Z1046,Z1046⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z7683 u44 44) u52 52),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3525⟩,⟨⟨(R u65 Z418 65),Z5050,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5863,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,Z2485,Z3806⟩,⟨⟨Z625,Z5285,Z625,Z625⟩,⟨Z1729,(R Z6897 u44 44),Z1729,Z1729⟩,(R (R Z2769 u118 118) u125 125),(R Z4176 u20 20)⟩,⟨⟨Z806,(R Z5409 u26 26),Z806,Z806⟩,⟨(R u7 Z1981 7),(R Z7268 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4698,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z891,(R Z5473 u27 27),Z891,Z891⟩,⟨Z2030,(R Z7349 u44 44),Z2030,Z2030⟩,Z3337⟩,⟨⟨(R u7 Z316 7),(R Z4875 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1113 94),Z5749,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7783 u44 44),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R Z491 u66 66),(R (R Z5088 u20 20) u27 27),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6744 u44 44),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z3868⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5335 u26 26),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1816 u100 100),(R Z6967 u44 44),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2862,(R Z4287 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z5496 u27 27),Z945,Z945⟩,⟨(R Z2078 u100 100),(R Z7432 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3422⟩,⟨⟨(R u71 Z333 71),(R Z4907 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5795,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2428,(R (R Z7828 u44 44) u52 52),Z2428,Z2428⟩,Z3712⟩,⟨⟨Z538,(R Z5157 u20 20),Z538,Z538⟩,⟨Z1597,Z6838,Z1597,Z1597⟩,(R u113 Z2642 113),(R (R Z3988 u12 12) u26 26)⟩,⟨⟨(R u7 Z719 7),(R Z5376 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1898,Z7060,Z1898,Z1898⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4338 u27 27)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4789 u12 12) u26 26),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1006,Z5546,Z1006,Z1006⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7518 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3489⟩,⟨⟨(R u71 Z365 71),(R Z4962 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1220,Z5828,Z1220,Z1220⟩,Z2448,Z3760⟩,⟨⟨(R Z593 u92 92),(R Z5208 u27 27),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2717 u100 100) u124 124),Z4088⟩,⟨⟨(R u32 Z761 32),(R Z5394 u26 26),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7148 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u57 (R Z2948 u49 49) 57) u58 58),Z4410⟩⟩,⟨⟨⟨Z269,(R (R Z4810 u12 12) u27 27),Z269,Z269⟩,⟨Z1070,Z5577,Z1070,Z1070⟩,⟨Z2272,Z7705,Z2272,Z2272⟩,Z3546⟩,⟨⟨Z447,(R Z5065 u20 20),Z447,Z447⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z6067,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,(R (R Z2501 u110 110) u128 128),Z3824⟩,⟨⟨Z635,(R (R Z5313 u26 26) u27 27),Z635,Z635⟩,⟨Z1746,(R Z6913 u44 44),Z1746,Z1746⟩,Z2830,Z4216⟩,⟨⟨(R Z810 u96 96),(R Z5420 u27 27),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1990 7),Z7294,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3233 u64 64),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,(R Z5477 u27 27),Z903,Z903⟩,⟨Z2044,(R Z7379 u44 44),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R u71 Z320 71),(R Z4879 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5757,Z1129,Z1129⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7791 u44 44),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3663⟩,⟨⟨(R Z515 u12 12),(R (R Z5096 u20 20) u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6775 u44 44),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u113 Z2589 113),Z3876⟩,⟨⟨(R u94 Z684 94),(R Z5363 u26 26),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u36 Z1825 36),(R Z6990 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2866,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4761 u12 12) u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R Z5502 u27 27),Z954,Z954⟩,⟨(R Z2082 u100 100),(R Z7457 u44 44),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3428⟩,⟨⟨(R u7 Z337 7),(R Z4942 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5803,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2432,(R Z7846 u52 52),Z2432,Z2432⟩,Z3722⟩,⟨⟨Z544,(R Z5165 u20 20),Z544,Z544⟩,⟨(R Z1602 u96 96),(R Z6852 u44 44),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2649,(R Z4024 u12 12)⟩,⟨⟨(R u7 Z725 7),(R Z5381 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,Z7070,Z1903,Z1903⟩,Z2914,(R Z4346 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4793 u12 12) u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,Z5551,Z1015,Z1015⟩,⟨(R Z2212 u44 44),(R Z7608 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3500⟩,⟨⟨(R u71 Z369 71),Z4978,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u96 96),Z5834,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2452,Z3776⟩,⟨⟨(R Z597 u92 92),(R Z5218 u27 27),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6888,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2740 u49 49) u54 54),Z4112⟩,⟨⟨Z785,(R Z5399 u26 26),Z785,Z785⟩,⟨Z1951,(R (R Z7168 u44 44) u52 52),Z1951,Z1951⟩,(R u57 Z3029 57),Z4535⟩⟩,⟨⟨⟨Z293,(R Z4820 u12 12),Z293,Z293⟩,⟨Z1075,Z5583,Z1075,Z1075⟩,⟨(R Z2291 u124 124),(R Z7719 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3594⟩,⟨⟨Z467,(R (R (R Z5073 u20 20) u26 26) u27 27),Z467,Z467⟩,⟨Z1461,Z6315,Z1461,Z1461⟩,(R (R Z2506 u110 110) u128 128),Z3830⟩,⟨⟨Z646,(R (R Z5319 u26 26) u27 27),Z646,Z646⟩,⟨(R (R Z1762 u66 66) u100 100),Z6924,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2849,Z4235⟩,⟨⟨(R u65 Z840 65),(R Z5425 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4735 u12 12) u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u66 66),(R Z5483 u27 27),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z2058,(R (R Z7393 u44 44) u52 52),Z2058,Z2058⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R Z4885 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5782,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2405,(R Z7801 u52 52),Z2405,Z2405⟩,Z3670⟩,⟨⟨Z520,(R Z5107 u20 20),Z520,Z520⟩,⟨(R u32 Z1556 32),(R Z6789 u44 44),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R (R Z2612 u118 118) u122 122),Z3880⟩,⟨⟨(R u94 Z695 94),(R Z5367 u26 26),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7023 u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2873,(R Z4309 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4773 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,Z5532,Z966,Z966⟩,⟨Z2136,(R Z7464 u44 44),Z2136,Z2136⟩,Z3451⟩,⟨⟨(R u7 Z341 7),(R Z4946 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5810,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2437,Z3738⟩,⟨⟨Z576,(R Z5186 u20 20),Z576,Z576⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6859 u44 44),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2658,(R Z4038 u12 12)⟩,⟨⟨(R u71 Z740 71),(R Z5385 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,Z7076,Z1919,Z1919⟩,(R Z2927 u118 118),(R Z4366 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4798 u12 12) u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1021 u92 92),Z5561,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2224,(R Z7630 u52 52),Z2224,Z2224⟩,Z3506⟩,⟨⟨(R u1 Z389 1),Z5023,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),Z5846,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3789⟩,⟨⟨Z605,Z5263,Z605,Z605⟩,⟨Z1720,Z6893,Z1720,Z1720⟩,(R u113 Z2757 113),(R Z4136 u20 20)⟩,⟨⟨Z797,(R Z5404 u26 26),Z797,Z797⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7184 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u57 Z3125 57) 62),Z4564⟩⟩,⟨⟨⟨Z297,(R Z4852 u12 12),Z297,Z297⟩,⟨Z1082,Z5722,Z1082,Z1082⟩,⟨Z2295,Z7769,Z2295,Z2295⟩,Z3613⟩,⟨⟨Z476,(R (R Z5079 u20 20) u26 26),Z476,Z476⟩,⟨(R Z1471 u30 30),(R Z6675 u44 44),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 (R u113 Z2542 113) 121),Z3858⟩,⟨⟨Z651,(R (R Z5323 u26 26) u27 27),Z651,Z651⟩,⟨(R u36 Z1767 36),Z6934,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2853,(R (R Z4254 u26 26) u27 27)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5460 u27 27),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u71 Z2012 71),(R Z7303 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3317,Z4646⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26575 ok26575)
