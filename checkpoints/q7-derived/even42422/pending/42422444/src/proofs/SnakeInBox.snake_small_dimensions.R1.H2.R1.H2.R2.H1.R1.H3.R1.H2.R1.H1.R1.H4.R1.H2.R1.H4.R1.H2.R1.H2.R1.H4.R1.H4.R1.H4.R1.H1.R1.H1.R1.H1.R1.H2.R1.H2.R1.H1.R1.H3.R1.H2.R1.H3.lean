import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 918828887084269612) (lf 125355399856260) (lf 125355399856260)) (node (lf 128656552321218) (lf 128657491050586) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076604459) (lf 8781623031379431981064) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 94568470126724) (lf 112155286634507) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486540) (lf 981890277923356724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1130500273425743892) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 7969732111551181389844) (lf 2007219) (lf 2007219))) (node (node (lf 10134659209) (lf 900805692213329948) (lf 10134659209) (lf 10134659209)) (node (lf 136352328261814) (lf 112162400469046) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 101166210834470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 7969786161343779700768) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 105557411659816) (lf 121506572181645) (lf 121506572181645)) (node (lf 1017928978064261315) (lf 123158187999296) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504023779) (lf 1130525566756962392) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 936853181466968126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 8412580083304722071596) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 137998105485324) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 8781316788803793485836) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 12214255627) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 1008918473160097844) (lf 3288703017) (lf 3288703017)) (node (lf 14967054487) (lf 1130512368188047382) (lf 14967054487) (lf 14967054487)) (node (lf 2040053) (lf 7010456384819777716246) (lf 2040053) (lf 2040053))) (node (node (lf 14563942537) (lf 8412553052910864777244) (lf 14563942537) (lf 14563942537)) (node (lf 12953559227) (lf 8043645209526441345082) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 1130514568553513002) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 972878685588357156) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 1053942375476805672) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 123158724870216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 134156258156770) (lf 6272586614173472079880) (lf 134156258156770) (lf 134156258156770)) (node (lf 3473717) (lf 7969930297422576746566) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 15772115115) (lf 8634031084182186917932) (lf 15772115115) (lf 15772115115)) (node (lf 7449747535) (lf 1130512367248523272) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 8781370831999322030092) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013723795) (lf 1008926169741606923) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 1035951066443415604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 909811795379175450) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315284664) (lf 8191327228716233981974) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590831888008332066826) (lf 8412634117704157593628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 8486457139288823463994) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690018337) (lf 12349038660) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326229) (lf 999900283486847014) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 9150593979034708475980) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 8191093033839028895752) (lf 135805189808295) (lf 135805189808295)) (lf 3309887))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 900819985864507444) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734856) (lf 1130500272888872972) (lf 123159329734856) (lf 123159329734856)) (node (lf 958547) (lf 936849886958714892) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 85765396955164) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8412553067204515938358) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 1130522264463933472) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056381) (lf 8781442897289941483546) (lf 2056381) (lf 2056381))) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 9150639005135377612858) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441489) (lf 138002668585028) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 7969903263730184568880) (lf 3522845) (lf 3522845))) (node (node (lf 8338730055520019054755) (lf 1053962166686400552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216090248) (lf 123159530176596) (lf 118761216090248) (lf 118761216090248)) (node (lf 827465) (lf 855758700554993672) (lf 827465) (lf 827465)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 7527091331768779194412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 125359358771296) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 6051198665889813790732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828892453707908) (lf 327691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450151) (lf 1053947873035026484) (lf 1450151) (lf 1450151)) (node (lf 12544308436063486623812) (lf 1130517865612050452) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 7969759133148945661972) (lf 2023603) (lf 2023603))) (node (node (lf 12416458903) (lf 1116978477548339228) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909034) (lf 116560447045686) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 1130512369261789222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 8781505950983259668512) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 123151745187880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042054213) (lf 9150639008433912496192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 5534653800828964536328) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 7674755366246876266558) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 892973) (lf 7969669056758351577100) (lf 892973) (lf 892973))) (node (node (lf 5436088337) (lf 12482723851) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 13690830900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16577716423) (lf 1130525562327777302) (lf 16577716423) (lf 16577716423)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495))) (node (node (lf 972865490509791368) (lf 7379562406379015110684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559197) (lf 7527172404258653405242) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1130534359763107882) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 8191327236412815376420) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 954865381221548072) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503794375) (lf 9150620998433449492552) (lf 15503794375) (lf 15503794375)) (node (lf 134156258156708) (lf 8781343808202534502408) (lf 134156258156708) (lf 134156258156708)) (lf 3408183))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 16040935654) (lf 6494001588452941152268) (lf 16040935654) (lf 16040935654))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1117018059967332404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297288) (lf 1130525562596212762) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056315) (lf 7969714100451206758426) (lf 2056315) (lf 2056315))) (node (node (lf 102814874558611) (lf 8265096193911231774748) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 8486484160886587736122) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315872) (lf 138003608961118) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277079) (lf 7969903258232626429990) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 125358016593996) (lf 4899512329) (lf 4899512329)) (node (lf 1108012517094375590) (lf 7674593206973476683784) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440961))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1008906378532012084) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097864) (lf 909804098797781004) (lf 15034097864) (lf 15034097864)) (node (lf 974899) (lf 7969849200743446724620) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 954848888546983964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1130496975964553252) (lf 14564368585) (lf 14564368585)) (node (lf 2007229) (lf 7969849208440028119066) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 126454307012636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1130514570432561222) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277089) (lf 972881985465417790) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 1035951066443415592) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 125358553464916) (lf 58829979639883) (lf 58829979639883)) (node (lf 991305) (lf 891787497708224520) (lf 991305) (lf 991305)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498250) (lf 828743704692031500) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647185) (lf 1008900880973791243) (lf 647185) (lf 647185)) (node (lf 1564843) (lf 954873077803057204) (lf 1564843) (lf 1564843)) (node (lf 121510599237781) (lf 1130488178931875862) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 7969849205141493235732) (lf 1859795) (lf 1859795))) (node (node (lf 14564139159) (lf 7527091322972686172188) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276715) (lf 123157516910646) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 1130522264866586662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 426024) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 7010393326728413020168) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 8191327250706466537534) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 109962706092076) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990906280989769868) (lf 1130491476527284232) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726117) (lf 828747003226963980) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 954873077803057159) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1117009263874179124) (lf 3691421747) (lf 3691421747)) (node (lf 999917878626533526) (lf 1130494776270176282) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2040055) (lf 7969759134248457289750) (lf 2040055) (lf 2040055))) (node (node (lf 972878685320413320) (lf 8412580074508629049372) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244511) (lf 9150485882748046737466) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 138000521003056) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 1053944574500093992) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 136352864600136) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 7010483398720960593928) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 8634103141776224976940) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223439) (lf 1130485979237498892) (lf 6510223439) (lf 6510223439)) (node (lf 909393) (lf 7969741114352389636108) (lf 909393) (lf 909393))) (node (node (lf 46731190509573) (lf 1053967664244621323) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680279) (lf 15704342580) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 1130500274231050272) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 828753601236353050) (lf 2056427) (lf 2056427))) (node (node (lf 102265051635858) (lf 116558702215196) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115691389105) (lf 8412724206189379584058) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212065) (lf 1130514569895690302) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 13690830888) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 9150639015030982262860) (lf 5973286921) (lf 5973286921)) (node (lf 8121016421) (lf 8781415865796572561416) (lf 8121016421) (lf 8121016421)) (lf 3178821))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 900822184887795764) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 1130525561656688652) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 8781623033578455236620) (lf 811091) (lf 811091))) (node (node (lf 1252030384766599174) (lf 10469310492) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1130507971080994852) (lf 16711885001) (lf 16711885001)) (node (lf 9445858999802391134396) (lf 8781587012478017601562) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 86322065875085) (lf 954857684640038952) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 112163071557696) (lf 6644342851) (lf 6644342851)) (node (lf 9445746396616225063072) (lf 1130534361642156102) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227941) (lf 130854232637508) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 136353669906516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196221107966115880) (lf 1071931485487398920) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 8043618180232095678508) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 136354743648356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1140957193) (lf 105557411659787) (lf 1140957193) (lf 1140957193)) (node (lf 1958079) (lf 1053952271081603124) (lf 1958079) (lf 1958079)) (node (lf 1098999269653364884) (lf 1130496975025029142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991349) (lf 7969930269934786052116) (lf 991349) (lf 991349))) (node (node (lf 12416360585) (lf 7379535384781250838556) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029082) (lf 136351656640566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 138001058709546) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 8191102056431446442020) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 954863182198259752) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 6493920521460625080328) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 972886377069330500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 8633995055385167888428) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298815628) (lf 1130500272620437512) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906676909) (lf 8781343810401557757964) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1008922871206674443) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1053962166686400564) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 138001058578458) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023607) (lf 8191210135125922136086) (lf 2023607) (lf 2023607))) (node (node (lf 50029725442067) (lf 8043681221830785957916) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432179320012849182) (lf 9150503897146556252218) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15101321435) (lf 1130522265537675312) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 891813892429758502) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 981890277923356712) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 65428391780391) (lf 6493992579054663139336) (lf 65428391780391) (lf 65428391780391)) (lf 3522875))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532859376786292772) (lf 9150638997438796218412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448785) (lf 1130493675819008012) (lf 5436448785) (lf 5436448785)) (node (lf 7315529777) (lf 7969759128750899150860) (lf 7315529777) (lf 7315529777))) (node (node (lf 10182981046450943836164) (lf 15704342535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 7527109351664846848054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843417) (lf 1130512368859136032) (lf 1843417) (lf 1843417)) (node (lf 208915397509228) (lf 7674611231267590848538) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 119859250946194) (lf 8412724189696705167388) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 1130534361105285182) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375389) (lf 8191327239711350259754) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 1035944469373550632) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013001) (lf 119860995244116) (lf 119311039013001) (lf 119311039013001)) (node (lf 843817) (lf 7969786148149640167432) (lf 843817) (lf 843817)) (lf 3342661))) (node (node (node (lf 95118293049477) (lf 1053928081825431563) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 1116994970222805044) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1130491477332590612) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 7969687075554907602964) (lf 2023669) (lf 2023669))) (node (node (lf 1237139) (lf 9150359765465805717532) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 1130496976098770982) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303889002688) (lf 7969732118148251156512) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223348365) (lf 1116987273641295912) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 972888582535184458) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 15435874344) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 125358956118106) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930565173291) (lf 7969903241739952013320) (lf 59930565173291) (lf 59930565173291)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1053936877918650412) (lf 125355869642884) (lf 125355869642884)) (node (lf 128657491853515) (lf 136354072559706) (lf 128657491853515) (lf 128657491853515)) (node (lf 109412288176133265261609034) (lf 5534689831825006821388) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112160656171140) (lf 125351036780555) (lf 112160656171140) (lf 112160656171140)) (node (lf 8707709974640019669132) (lf 1008911876090232884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 138001058529300) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 6494001592850987663380) (lf 2056439) (lf 2056439))) (node (node (lf 12416376981) (lf 918820090991247388) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 8265096208204882935862) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 138001058676774) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 972878685319921696) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 109955995041832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412128323) (lf 9150611986836148224064) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772459235) (lf 1130534362850115672) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 972881979022803006) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 9150449846254446313516) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323595) (lf 137998776573974) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 6272568601973985820684) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 864793387331960839) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 1026932871938015284) (lf 4362477613) (lf 4362477613)) (node (lf 14564253847) (lf 1130514567211335702) (lf 14564253847) (lf 14564253847)) (node (lf 2007269) (lf 7969687076654419230742) (lf 2007269) (lf 2007269))) (node (node (lf 14564139169) (lf 8633913981795782049820) (lf 14564139169) (lf 14564139169)) (node (lf 12685107373) (lf 8633941019886220738618) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 1130517867088445482) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7969849213937586257956) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 1116992771199516712) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8486529204579442917448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 7010456377123196321800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506485) (lf 8191327257303536304202) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 9150539918246993887276) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 828752500785184780) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1117015860944044084) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1130514567479771162) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812229816) (lf 8781623039076013375510) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590957989897477251082) (lf 8633995046589074866204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 9150539925943575281722) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 138001998348358) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 1035937872303685672) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 123158993305676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846534) (lf 6494001586253917896712) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3350935))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 918834384642424884) (lf 103915728511147) (lf 103915728511147)) (node (lf 123159329734856) (lf 1130507969470382092) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007735) (lf 972878683977744396) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 819740897712603164) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 8633913996089433210934) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 1130525562998865952) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105581) (lf 936849887898239002) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 128655343566906) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 138003205521476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 7969930285327948841008) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 827433) (lf 7674701293364533772296) (lf 827433) (lf 827433)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 10847144912192706764806) (lf 8486322023603420708908) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921925) (lf 126458870415456) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 6124985642184786214924) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 139275) (lf 837764092583575563) (lf 139275) (lf 139275)) (node (lf 1564849) (lf 1116998268757737524) (lf 1564849) (lf 1564849)) (node (lf 12544308436063486623764) (lf 1130522263658627092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 7969786154746709934100) (lf 2056419) (lf 2056419))) (node (node (lf 14563942551) (lf 10469408796) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957909018) (lf 8634058111277509328950) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 972865486348386336) (lf 3416479) (lf 3416479))) (node (node (lf 8117414155484147122316) (lf 125351036878888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 128655746220096) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 6124949611188743929864) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7969903271426765963326) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 8486403088396713525292) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510062301325) (lf 1130484879457419272) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 8781325796003048243212) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 1053947873035026439) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1008922871206674484) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 1130534358420930582) (lf 14966907031) (lf 14966907031)) (node (lf 8121147447) (lf 7969714098252183502870) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429716) (lf 7527136358968959959068) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 8043681238323460374586) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 101166881923120) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 828755801064947750) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 981886979388424232) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 126457259802696) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8634085127377715462188) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 909421) (lf 828753600296828940) (lf 909421) (lf 909421))) (node (node (lf 46731190509587) (lf 1053965465221333003) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461588500) (lf 15301640244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449987481672) (lf 1130534358689366042) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1007723) (lf 8781370839695903424538) (lf 1007723) (lf 1007723))) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 8634058113476532584506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 138004682702958) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 7969930279830390702118) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 1008918473160097832) (lf 3422871587) (lf 3422871587)) (node (lf 5973352521) (lf 8634112166567665778764) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365720617126) (lf 7969741112153366380552) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506497))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915460059277) (lf 1053942375476805684) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 1071933684510654476) (lf 1007715) (lf 1007715))) (node (node (lf 1237015) (lf 1026906483658653724) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 792723702625468452) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 8191210137324945391642) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305586188) (lf 9150638988642703196188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 7822338327135587500096) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 1130517868967493702) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326241) (lf 111063023042628) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 15033172008) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 8634112170965712289876) (lf 58829979607107) (lf 58829979607107)) (node (lf 991273) (lf 936823494653018120) (lf 991273) (lf 991273)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 126456052375714) (lf 7084387488397454164012) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928551710733) (lf 126459138850916) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234498218) (lf 7010429357724455305228) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 253963) (lf 1026915279751708683) (lf 253963) (lf 253963)) (node (lf 1958059) (lf 981894675969933364) (lf 1958059) (lf 1958059)) (node (lf 1098999269854716114) (lf 1130491477466808342) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1859763) (lf 8781505944386189901844) (lf 1859763) (lf 1859763))) (node (node (lf 10805747849) (lf 9150404801462079504412) (lf 10805747849) (lf 10805747849)) (node (lf 105015911211163) (lf 125356540198966) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1130525563401519142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 837769590141796392) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 112163608428616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8634112179769926238370) (lf 7969624018563054534664) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 8781623061066245931070) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380184383498) (lf 7822338316140471222316) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1062963875027697804) (lf 1130493675550572552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726093) (lf 7453178237092054122508) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812127763) (lf 13422362635) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 14227767348) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621060246) (lf 765696607303057434) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16712130743) (lf 7969786155846221561878) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 8633941003393546321948) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570974) (lf 109963645616186) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12913153249393756454942) (lf 1130512369932877872) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 7969786164642314584102) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 1116994970222805032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 8412670172889455689804) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 7969714090555602108424) (lf 6912794663) (lf 6912794663)) (lf 3440955))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 9150611975841031946284) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 693631316683603980) (lf 53331750395977) (lf 53331750395977)) (node (lf 909361) (lf 6494019602851450667020) (lf 909361) (lf 909361))) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 16643981364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777877) (lf 138001058627616) (lf 1777877) (lf 1777877)) (node (lf 2056411) (lf 7969741122048971030554) (lf 2056411) (lf 2056411))) (node (node (lf 119857237680274) (lf 8634058096983858167836) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691389089) (lf 8634085135074296856634) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 1130517868430622782) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 7969849217236121141290) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 981901273039798312) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 128656551526476) (lf 119311039013063) (lf 119311039013063)) (node (lf 6913040425) (lf 828759097586614280) (lf 6913040425) (lf 6913040425)) (lf 3195205))) (node (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 954865381221548084) (lf 103915728511117) (lf 103915728511117)) (node (lf 1745107) (lf 1130534357749841932) (lf 1745107) (lf 1745107)) (node (lf 811059) (lf 7010438369321756573716) (lf 811059) (lf 811059))) (node (node (lf 1252030385236402182) (lf 6862963500321660567580) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076626847213796245654) (lf 8486403093894271664182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1130512369127571492) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8191327230915257237530) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 1026915279751708712) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130517869235929162) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 936857586492899398) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 15301640232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 8634085152666482901082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227)) (lf 3539277)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 8633913990591875072044) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386380) (lf 128658296356966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7674512144379207122956) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 425995) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176731369638) (lf 1117002666804314164) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098999269854716052) (lf 1130500273559961622) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 958565) (lf 8191327227616722354196) (lf 958565) (lf 958565))) (node (node (lf 14563844233) (lf 7527109337371195686940) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150619963546) (lf 7379562422871689527354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 1130507971483648042) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 7969759141945038684196) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1008906378532012072) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 116561655005256) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778560549) (lf 7969660047360073564168) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 936859778536783940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 9150503889449974857772) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 138001058430984) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 6272613637970259607564) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1053958868151468043) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1117012562409111604) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130507970409906202) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 972859988790247446) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 8486403079600620503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405495) (lf 112162668904506) (lf 106115691405495) (lf 106115691405495)) (node (lf 15034212570) (lf 1130525564072607792) (lf 15034212570) (lf 15034212570)) (node (lf 3195157) (lf 909828290939273254) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 1026926274868150312) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 119860458373196) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 828752500516749320) (lf 61029808136231) (lf 61029808136231)) (lf 3162431))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532859376786292748) (lf 128654404042796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223433) (lf 1130494775330652172) (lf 6510223433) (lf 6510223433)) (node (lf 663601) (lf 7969786150348663422988) (lf 663601) (lf 663601))) (node (node (lf 10182981059645083369476) (lf 15704342539) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578646) (lf 7822257256844736544822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 1130514567882424352) (lf 16711885001) (lf 16711885001)) (node (lf 2105595) (lf 7969759136447480545306) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 125356808634426) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490593) (lf 138001997414468) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 972878686393663536) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 1053958868151468072) (lf 15235080355) (lf 15235080355)) (node (lf 118761216090310) (lf 8412724220483030745172) (lf 118761216090310) (lf 118761216090310)) (node (lf 8121016393) (lf 8191147077034557440008) (lf 8121016393) (lf 8121016393)) (lf 3162439))) (node (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 12482723892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 1130494775867523092) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 8781343814799604269076) (lf 2056437) (lf 2056437))) (node (node (lf 1499287) (lf 819740897712701468) (lf 1499287) (lf 1499287)) (node (lf 136902151184567) (lf 8265060179407863906358) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002698) (lf 1130500274633703462) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 6494001599448057430048) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 11543085096) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 8634058116775067467840) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 972891876976427088) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 972891881070067792) (lf 3309863) (lf 3309863))) (node (node (lf 94569074278532) (lf 1117021358502264872) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 8634112174264247173210) (lf 129207314768067) (lf 129207314768067)) (node (lf 59930564976683) (lf 7969930263337716285448) (lf 59930564976683) (lf 59930564976683)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 1116987273641361452) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173263995074) (lf 8634103170363527299168) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 109412288176133265261609002) (lf 5682263784414951669772) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112161729912964) (lf 128649974317067) (lf 112161729912964) (lf 112161729912964)) (node (lf 8707709976289488437388) (lf 1026926274868150324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651))) (node (node (lf 14563860629) (lf 1035913683047710748) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115739) (lf 8412670160794827784246) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 7674701306558673305632) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 116553870114856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 125357211287616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 1071961172301348926) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106663500726404) (lf 3277151) (lf 106663500726404) (lf 106663500726404)) (node (lf 2751766537) (lf 105564659515436) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 138002266234954) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 6493929530858903093260) (lf 893029) (lf 893029))) (node (node (lf 5435957257) (lf 1026922976333217803) (lf 5435957257) (lf 5435957257)) (node (lf 35737416572945) (lf 1053954470104891444) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967005383) (lf 1130517865746268182) (lf 14967005383) (lf 14967005383)) (node (lf 2007253) (lf 8191048005539336503318) (lf 2007253) (lf 2007253))) (node (node (lf 14564139145) (lf 9150422815860589019164) (lf 14564139145) (lf 14564139145)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 1130522265135022122) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8781505953182282924068) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 12214255656) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512067) (lf 9150611991234194735176) (lf 13490512067) (lf 13490512067)) (node (lf 134155788370084) (lf 7674539163777948139528) (lf 134155788370084) (lf 134155788370084)) (node (lf 3522869) (lf 8781623067663315697738) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 116559775957036) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 1130517864806744072) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 7969732107153134878732) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 1053962166686400523) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 15033172020) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054346960968) (lf 1130517866014703642) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1121531563521802424) (lf 6272613645666841002010) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957988797898440714) (lf 9150503880653881835548) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738356162593) (lf 116560715481146) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 138002266783818) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 7969849215037097885734) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 1053952271081603112) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 8634103159368411021388) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720846502) (lf 828753600028393480) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375425))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 954863182198259764) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027423944) (lf 76974068891660) (lf 14027423944) (lf 14027423944)) (node (lf 974947) (lf 7453340366678639755276) (lf 974947) (lf 974947))) (node (node (lf 14295474325) (lf 837755296490520604) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091735) (lf 9150422830154240180278) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 1130534359092019232) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 972878684917268506) (lf 2105565) (lf 2105565))) (node (node (lf 1279039888305635348) (lf 8634112140179386712092) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933327044768) (lf 136351925076026) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 138003608223812) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211553) (lf 8191327243009885143088) (lf 3211553) (lf 3211553))) (node (node (lf 29139809902627) (lf 14630469672) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829174317131) (lf 8634103163766457532500) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121000009) (lf 7969849198544423469064) (lf 8121000009) (lf 8121000009)) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 8633895976193365557292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 128657893703776) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900137643) (lf 6272559594774731063308) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 139271) (lf 954857684640038923) (lf 139271) (lf 139271)) (node (lf 1958065) (lf 12885426228) (lf 1958065) (lf 1958065)) (node (lf 12544308434414017740820) (lf 1130525562193559572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 972878684514615316) (lf 2056403) (lf 2056403))) (node (node (lf 12416376969) (lf 6863008536317934354460) (lf 12416376969) (lf 12416376969)) (node (lf 11585104749883086422042) (lf 119858981978166) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675210) (lf 936839990213214246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7969885240535582031904) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 126450682724392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412128261) (lf 136352327729216) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007331) (lf 6272523563778688778248) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8781560010671462629438) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 8633977040986658373676) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 6051225687487578062860) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 1053947873035026443) (lf 1204243) (lf 1204243)) (node (lf 12886352044) (lf 1026937269984591924) (lf 12886352044) (lf 12886352044)) (node (lf 16577519767) (lf 1130491477735243802) (lf 16577519767) (lf 16577519767)) (node (lf 7986798647) (lf 7969732112650693017622) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684649324680) (lf 8043645193033766928412) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 8265042167208377647162) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 138001058758704) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 7969759143044550311974) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 1026922976333217832) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457260597442) (lf 9150639012831959007304) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449927779) (lf 6125039683181291503624) (lf 7449927779) (lf 7449927779)) (lf 3522871))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 7449976913) (lf 7010510422517748121612) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801122323) (lf 15033171975) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1130494776672829472) (lf 15101272277) (lf 15101272277)) (node (lf 1007707) (lf 7969732114849716273178) (lf 1007707) (lf 1007707))) (node (node (lf 120409073885339) (lf 8486457122796149047324) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 9150566947541339553850) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 138001460527166) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326231) (lf 8191327237512327004198) (lf 3326231) (lf 3326231))) (node (node (lf 6644097059) (lf 1053954470104891432) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 9150621000632472748108) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 12214255668) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 1130517865075179532) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 7969930265536739541004) (lf 1007699) (lf 1007699))) (node (node (lf 10256632915856606773254) (lf 1035913683047612444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 1130500274499485732) (lf 15101272265) (lf 15101272265)) (node (lf 1941693) (lf 936833390257668122) (lf 1941693) (lf 1941693))) (node (node (lf 88521223397525) (lf 128653330300956) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 1130522267014070342) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424547) (lf 114361557975108) (lf 3424547) (lf 3424547))) (node (node (lf 55528357437477) (lf 1035953265466703912) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 126458065109076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 598057) (lf 972852292208853000) (lf 598057) (lf 598057)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 7379535393577343860780) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 9150639028225121796196) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 666609715228344332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647199) (lf 1053936877918584843) (lf 647199) (lf 647199)) (node (lf 1564839) (lf 1008916274136809524) (lf 1564839) (lf 1564839)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 972858889278619668) (lf 1728691) (lf 1728691))) (node (node (lf 12416458901) (lf 100066027552796) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 126456051843126) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1130534359494672422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 900819985864507432) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 8781280757807751200776) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 8781650082664010203198) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 8265060173910305767468) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 7674539165976971395084) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 13690830859) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 1008926169741606964) (lf 3959873587) (lf 3959873587)) (node (lf 1108004269683425430) (lf 1130496975293464602) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023655) (lf 972878684648833046) (lf 2023655) (lf 2023655))) (node (node (lf 50029859676187) (lf 9150449837458353291292) (lf 50029859676187) (lf 50029859676187)) (node (lf 1432179870104240158) (lf 8043699252721969889338) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1576312652513787934) (lf 1130514568956166192) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 12482723880) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899528773) (lf 8634031101774372962380) (lf 4899528773) (lf 4899528773)) (node (lf 61029808365607) (lf 8781370829800298774536) (lf 61029808365607) (lf 61029808365607)) (lf 3473723))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 125355869110316) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1130488178260787212) (lf 5436448841) (lf 5436448841)) (node (lf 7449747505) (lf 765688907030675468) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801122309) (lf 15301640203) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161703) (lf 7084387493895012302902) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 1130507970812559392) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 8781397861293667696666) (lf 2056379) (lf 2056379))) (node (node (lf 119859250954395) (lf 9150566931048665137180) (lf 119859250954395) (lf 119859250954395)) (node (lf 141300197744801) (lf 9150593969139103825978) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179297) (lf 1130522266477199422) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 7969903260431649685546) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 1008922871206674472) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 136353133035596) (lf 114912455614601) (lf 114912455614601)) (node (lf 991335) (lf 7010555456314998652936) (lf 991335) (lf 991335)) (lf 3227973))) (node (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 1008908577555300404) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1130485979774369812) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 7969669061156398088212) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 7379472334386467536924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 8633977046484216512566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1130514568150859812) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 8781623041275036631066) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186381) (lf 1035922479140667432) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 9150539929242110165056) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 1130522267282505802) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 972886383511928902) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 1053968763756265512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084363) (lf 7969885227341442498568) (lf 61030211084363) (lf 61030211084363)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 9150422824656682041388) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 136354877866086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893035) (lf 7969660049559096819724) (lf 893035) (lf 893035))) (node (node (lf 3288473613) (lf 837769590141796359) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 13422362676) (lf 1450033) (lf 1450033)) (node (lf 14564352199) (lf 138001058545686) (lf 14564352199) (lf 14564352199)) (node (lf 958549) (lf 5903651740395191353366) (lf 958549) (lf 958549))) (node (node (lf 14564139157) (lf 7822257242551085383708) (lf 14564139157) (lf 14564139157)) (node (lf 9224218816401005428890) (lf 7527136375461634375738) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853149) (lf 138000118349866) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 1026920777309929512) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 119860189937736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 5903633718300100444168) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391797) (lf 972891874627551300) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 112161729380396) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1130507969201946632) (lf 5436465223) (lf 5436465223)) (node (lf 1067481769849749676) (lf 7010483400919983849484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 14630469684) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 137999044608026) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583256) (lf 7969903249436533407766) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 9150485866255372320796) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575611) (lf 8265096210403906191418) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 1130534360165761072) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 936849888703545382) (lf 3227925) (lf 3227925))) (node (node (lf 15101075617) (lf 1116998268757737512) (lf 15101075617) (lf 15101075617)) (node (lf 5973286983) (lf 8412724216084984234060) (lf 5973286983) (lf 5973286983)) (node (lf 127008828350631) (lf 7674584199774221926408) (lf 127008828350631) (lf 127008828350631)) (lf 3244351))) (node (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 11068532857727317475340) (lf 136350985551916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 1130496974353940492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657385143260282928) (lf 101164465553420) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10537312403) (lf 16643981323) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 8043618185729653817398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777865) (lf 1130517866417356832) (lf 1777865) (lf 1777865)) (node (lf 2056429) (lf 7674638252865355120666) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 8634112156672061128762) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890961617) (lf 138002265882692) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473693) (lf 7969849220534656024624) (lf 3473693) (lf 3473693))) (node (node (lf 12013887651) (lf 1117009263874179112) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211819656) (lf 8486511196778003169364) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121016361) (lf 936849886690279432) (lf 8121016361) (lf 8121016361)) (lf 3211591))) (node (node (node (lf 112711552835717) (lf 94560953106443) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 900825483422728244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 1130496974890811412) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7010483405318030360596) (lf 2007267) (lf 2007267))) (node (node (lf 12282159251) (lf 837755296490618908) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8633995060882726027318) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844703002650) (lf 101166210785318) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 100059182432296) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130525566220091472) (lf 7181459523) (lf 7181459523)) (node (lf 3326247) (lf 999913478834339920) (lf 3326247) (lf 3326247))) (node (node (lf 125355869642914) (lf 15704342568) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173263995074) (lf 126458467762266) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076801099) (lf 8191291192222633558024) (lf 61030076801099) (lf 61030076801099)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 10846928731713944436742) (lf 11543150636) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128657491845314) (lf 9150612004428334268512) (lf 128657491845314) (lf 128657491845314)) (node (lf 109412288176133265261412394) (lf 5903624713299868942348) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112161730035853) (lf 327687) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450155) (lf 1035933474257109044) (lf 1450155) (lf 1450155)) (node (lf 48933972254741) (lf 1130514567077117972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7010510426915794632724) (lf 2023635) (lf 2023635))) (node (node (lf 10805764233) (lf 1053928081825628188) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 9150539923744552026166) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 137999849914406) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 119852807651368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55530505183301) (lf 126456722931776) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 7969885257028256448574) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 7822320301741961707564) (lf 3288670217) (lf 3288670217)) (node (lf 121509793849485) (lf 138003608412254) (lf 121509793849485) (lf 121509793849485)) (node (lf 893005) (lf 7010438364923710062604) (lf 893005) (lf 893005))) (node (node (lf 3288604689) (lf 1053944574500093963) (lf 3288604689) (lf 3288604689)) (node (lf 4362477609) (lf 1117004865827602484) (lf 4362477609) (lf 4362477609)) (node (lf 14161600663) (lf 1130522263792844822) (lf 14161600663) (lf 14161600663)) (node (lf 2023543) (lf 8781343815899115896854) (lf 2023543) (lf 2023543))) (node (node (lf 828750302433935496) (lf 102265050841116) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1130525563669954602) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 7969903257133114802212) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732817) (lf 864793387331960872) (lf 35736342732817) (lf 35736342732817)) (node (lf 127007083520195) (lf 125357748158536) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008066820260004) (lf 7969687068957837836296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359031) (lf 8781650096957661364312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130522262853320712) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 6272640659568023879692) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 14630469643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 1053967664244621364) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248486494280) (lf 1130522264061280282) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1153058410180837560) (lf 7010483408616565243930) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85232590957989897410068490) (lf 112160655638556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 8265123232001670463546) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 138002669437008) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 8781505954281794551846) (lf 3227927) (lf 3227927))) (node (node (lf 3422855203) (lf 1117002666804314152) (lf 3422855203) (lf 3422855203)) (node (lf 48933166948361) (lf 9150611993433217990732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 7010510420318724866056) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408193))) (node (node (node (lf 614411) (lf 3375485) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 981884780365135924) (lf 103915460059301) (lf 103915460059301)) (node (lf 15034097868) (lf 1130512367516958732) (lf 15034097868) (lf 15034097868)) (node (lf 974931) (lf 7674701295563557027852) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 864776894657396764) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026697) (lf 1130494776941264932) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105533) (lf 855768596159643674) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635340) (lf 9150620974244193681436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602263833815416992) (lf 7527172407557188288576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191888) (lf 138004682096708) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244321) (lf 8781623053369664536624) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 1026943867054456872) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 8120999977) (lf 8781505937789120135176) (lf 8120999977) (lf 8120999977)) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 9150404810258172526636) (lf 12282290339) (lf 12282290339)) (node (lf 59928551710789) (lf 136354475212896) (lf 59928551710789) (lf 59928551710789)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 1400999) (lf 918844280247222324) (lf 1400999) (lf 1400999)) (node (lf 12544308436063486509076) (lf 1130534358286712852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056371) (lf 7674701299961603538964) (lf 2056371) (lf 2056371))) (node (node (lf 14563860617) (lf 7084369465202851627036) (lf 14563860617) (lf 14563860617)) (node (lf 105016045559963) (lf 9150593966940080570422) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 1130517866820010022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 7969903254934091546656) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 136347495333928) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8486421118188385828936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 6493884492663606050824) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 7969930293024530235454) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 9150485875051465343020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472298815690) (lf 1130488177992351752) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 12885426187) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1035944469373550644) (lf 1466419) (lf 1466419)) (node (lf 1108007568621060294) (lf 1130493676758532122) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16712130791) (lf 828753600967917590) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878685320429704) (lf 8265006121918684200988) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356244535) (lf 8486403096093294919738) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 1130507971886301232) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 1035930175722176552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 128656283091016) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 6493974564656153624584) (lf 7449927751) (lf 7449927751)) (lf 3359035))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1130484879725854732) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 747674508521160716) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004465157) (lf 15033171979) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680295) (lf 1117021358502264884) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 1130496975696117792) (lf 14564368585) (lf 14564368585)) (node (lf 1007675) (lf 6272640667264605274138) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421857) (lf 119859250413626) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212113) (lf 1130512370872401982) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 8781623047872106397734) (lf 3162395) (lf 3162395))) (node (node (lf 87650737709102135901454371) (lf 1117004865827602472) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436416009) (lf 126457528238156) (lf 5436416009) (lf 5436416009)) (node (lf 843877) (lf 7969759126551875895304) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 864793387331960884) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 1130522263121756172) (lf 6107586627) (lf 6107586627)) (node (lf 1007667) (lf 8191327223218675843084) (lf 1007667) (lf 1007667))) (node (node (lf 1252017190627065862) (lf 1116978477548240924) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653869361651925158) (lf 7822320307239519846454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 138001058660388) (lf 16711950553) (lf 16711950553)) (node (lf 1810621) (lf 7969903251635556663322) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397517) (lf 136349911810076) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 9150503900445091135552) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397715736690848) (lf 1130525565549002822) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195173) (lf 118759604551748) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 1053967664244621352) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 128657088397396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8120770601) (lf 999873890375729160) (lf 8120770601) (lf 8120770601)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7527109346167288709164) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 128658162139236) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224435015574619766954) (lf 7305577262904345001996) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 9961593097067841011718) (lf 11543085067) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1958055) (lf 1035937872303685684) (lf 1958055) (lf 1958055)) (node (lf 1098997070630109332) (lf 1130494776001740822) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056518695862450) (lf 7969903248337021779988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942549) (lf 7084387479601361141788) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029098) (lf 128655075131446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 1130500274902138922) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 918834384642424872) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 8412670170690432434248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315693667) (lf 6124985639985762959368) (lf 7315693667) (lf 7315693667)) (node (lf 3211569) (lf 936857579513495620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 8412634126500250615852) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 1130496974085505032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676941) (lf 7969687071156861091852) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1035947767908483124) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568620961942) (lf 1130500273828397082) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16577781943) (lf 7969849206241004863510) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 105563585773596) (lf 32437539397651) (lf 32437539397651)) (node (lf 1432179870104207390) (lf 8486421110491804434490) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1576312102422429726) (lf 1130517867491098672) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326223) (lf 101166210383910) (lf 3326223) (lf 3326223))) (node (node (lf 12953329821) (lf 954868679756480552) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 6125057697579801018376) (lf 65428391780423) (lf 65428391780423)) (lf 3506491))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 126455380754476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 1130491476795719692) (lf 6510223437) (lf 6510223437)) (node (lf 892977) (lf 7453250294686092181516) (lf 892977) (lf 892977))) (node (node (lf 10182836931262867980292) (lf 15435874315) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65425170161687) (lf 7379535399074901999670) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950553) (lf 137999447261216) (lf 16711950553) (lf 16711950553)) (node (lf 1007725) (lf 6494019610548032061466) (lf 1007725) (lf 1007725))) (node (node (lf 981886983818403986) (lf 119857237147676) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557105825) (lf 123157785346106) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 1130525565012131902) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 7969930282029413957674) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 1026937269984591912) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 8412697198885266473044) (lf 119310502125705) (lf 119310502125705)) (node (lf 843849) (lf 7674638242969750470664) (lf 843849) (lf 843849)) (lf 3260741))) (node (node (node (lf 81000834017453136196747268) (lf 864776894657298439) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 1026922976333217844) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 1130488178797658132) (lf 1794259) (lf 1794259)) (node (lf 111830139851395718072385586) (lf 7674539170375017906196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 8633850931400998748188) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9150485880549023481910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 6125057710773940551712) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 1053936877918584872) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 116561118134336) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1130525565817438282) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 1117019159478976552) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 123159932829786) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084331) (lf 7674755336560062316552) (lf 61030211084331) (lf 61030211084331)) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 102266124582956) (lf 2751782921) (lf 2751782921)) (node (lf 12249124497688531337228) (lf 136355146301546) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 12214255623) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 981896874993221684) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054535) (lf 1130507970141470742) (lf 14967054535) (lf 14967054535)) (node (lf 958517) (lf 6272586621870053474326) (lf 958517) (lf 958517))) (node (node (lf 12416458889) (lf 8043618171436002656284) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 7822284280641524072506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 1130512369530224682) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 1035927976698888232) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 9150593976835685220424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076771388835266596) (lf 7969669054559328321544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 999913472794427460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 8265096202707324796972) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 137997836648456) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 14227767307) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1026943867054456884) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1130512368456482842) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284696) (lf 7969930271034297679894) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85231410240267290920763402) (lf 109961632350236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 8412670162993851039802) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018385) (lf 138001461477438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 972878685722574886) (lf 3277077) (lf 3277077))) (node (node (lf 123158188531868) (lf 12885426216) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166964745) (lf 8634085144969901506636) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 7969732104954111623176) (lf 131407143297191) (lf 131407143297191)) (lf 3277119))) (node (node (node (lf 13422895236) (lf 3506553) (lf 13422895236) (lf 13422895236)) (node (lf 11068532859376786243596) (lf 837769590141796404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556937) (lf 792710508485935116) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 909828289194442764) (lf 958563) (lf 958563))) (node (node (lf 14295408787) (lf 774704900767809564) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040025) (lf 972865488294707232) (lf 2040025) (lf 2040025)) (node (lf 2056413) (lf 7969786158045244817434) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236557) (lf 8634103132980131954716) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 126456320278586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 114357464334404) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 972874282441408560) (lf 3490077) (lf 3490077))) (node (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 9150593983432754987092) (lf 118760746303624) (lf 118760746303624)) (node (lf 991333) (lf 972878683709308936) (lf 991333) (lf 991333)) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 105557411561483) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 918839882200645684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 792714906532446228) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251))) (node (node (lf 10805764245) (lf 864776894657495068) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 9150503894947532996662) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844702937114) (lf 134702523793446) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 7969759139746015428640) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 102258474123304) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 119859653066816) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1130534362313244752) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 999917876880851032) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 16643981352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 9150639022727563657306) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030076801067) (lf 8191327221019652587528) (lf 61030076801067) (lf 61030076801067)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p36202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a851c8550e8d42863a3909f90aa1cc284ec0970e621c0c3a380f4a137195462250998caa329284bc6551989423e0cb819b195141c6003839ca0df018c0328cb4a0db32dc0cb8c9aa0ab05e481e504b90c61d0a823c1ef140d41060259070a07f025c82087148eab211c3aa50358da227f2817c6d5045a26d267bc10d096904de09b828b1a7904de09b8cf70dc21b7414e829104f91eb602686d5012e410c39883430e060d043bb82cd040d04de14a9047205e056c83c8ccb211e33dc1348d291a9604dc6728353209a32ac0cb9054826f423c67b82711a7a40d462580a304d234a468a81c9009a411c817815b20f2332c022808300ca091c36a904b0f5a0d041a182a9207e1e546bf86fd084a1bec3bf8d671af208bc017836d026e005a82dd0630ee540d6817815b20f240d46655047a05e056c83c8ccb211e33dc1388d3d052a345410d8c4b206b352c08f811919ca0574647502fa11e33dc1388d3d20da312c82d9035043640bc68a5035a11e411c67290771996416c166906d1896012467b82691a5241bc37e87430ee6412468a82eb195640d484ac19701d941be82d908f19ee09c469e906d1896028c024904719ca1a3c341871500a641bc0158c8f022a424e14a82f2a0ef05bc83c505ba08e339436a905b068141be02480ff00a600ac647506da08e339408f8d4aa08f423c67b82711a7a1b4c82580a7052a3454026906d189641bc1668d4b05ca04946558d83206a03b43a186fd0ec606c429e8541208d41be14a8d1520da312c026908f19ee09c469e80a72096068c36a834120ee0d0c08681af19561d8c81a86fd0e8603ba836d08f19ee0a5468a82711a7a1b543d68341068641ba3d6d08f19ee09c469e821b04d234a40e482cd20da1eb2848c8630ee5423e67b828b211542364328750a1171b8436e829105013f5e20486d30da23fec2128d711ace35fc027843d06d60ec48438d850a7614f47eb508990c61f6a843c43d009e066c04b90858e621c0c841c7df07354206432872e99ef33dc6a5507f8dfa41f63b181b0a0f706bc04b90410ec541e636a86d302a941de37086db0daa0d0483ac28b06cd41ce37e871500a541c60599069812e1cc481bc7030e8e03ba67bd037052234a437086df0daa0a541458d151a7a09241258cf718e60114040815b20d20d041a1835319ca41bc62581fb0232007c8188186a0df086c053904b009a06bc3b387030e32014c0178d66a0d30a446949037051634f41248cf7049631cc0228081052a34540e482cd05ca41a4655506d809a081c3b986fd0e2a028c825906d0006014a834c04503f6007c8188ccb032e02cc834906d0232312a836c04d043603b4103906b8e92211c3bc5069999602cc0cb804d0dc21b7c6478187023e312c015821b0146419e076805320cb1d0c831c8630e2941863b2905f90ca1cea82ec40907d9416e1a98d4aa0b302a46bf5057884a100a82ad055206b02b40599034a0ab012c36a8341059a0a5407a8d150e96072410390538e0e1dea828c11f1895413e3bd80970e0e1cd2101c6d50da641120fec1fd0036080a826c6d505ca0d4c1a0504b8daa1b4c0c781911996411465550498392081a823c53b1b091eb63d68caaa08b02fc0ac50438552025c3ca904190c61cb281fc6d30da202ac15487950dfa1cb404b843b087a40e281ec043010140ee36986d10892111481ccd711ff635e281bc2950516345469e884b843a25ea387c70f109540d68188cca90cf219c36c50338d1619ec2d050318daa1b4c0ac502f85c6352a3d6c2e51a951c4e352852509251c4638887ac8e170c2c3d787b10e261c2c3cd87a9058a086416c5017a02e1eba816c6a509a21b0a0ecc1d903b61a5a815c0fb05e540a609d81648f3b21ac3ce501b8db2152c80d8868a04f075c0125025808a07fa811c7130f8a0d22810c34905b6407e3e287a790ea1e9a80ec801203721ac415501983560d223cfc6a508e6134c29380e509291c363cf83490e1a1f2280bc8750f3540561638feb8db23fac3cf46bd8d321af2429c8530ced200e42e8802902b205443a8758a027206c41887b6a0231ffc807c875102940363ad900b90ba1e7a2c9c01f0042164a804c3290de1401e31b842e88e311b4238838f002e1f4443186faa00b18cc28d83f9085d400e42d885d105940060ea81d31ff13ffe18c82911ff13ff61bb83fe9ff70ddc2034bcd8b9e177c5e646c78de61b1a18ec6d506460c727fcc6d506393fde35886c48f77218c3dd4ff5864e1bc27f9c6b507593fc63f08fef908e1d227f6c6d9106a3fae42e886c83af07540eb869689631ad41d684b09fd31ac435f4fe78a4210d27f2c6850d2212ca7f1c6f50d8d3f8635786c4903f218c40f4fdf8a4210e27eeca2306462c927edc55908d13f6636886d516c53f5e1cd845d0fb6218c3fa44b7896e1a1c25845658db61b7c2b8455f8aca157c37845578aae153c3784fd5988613dc6244fd38ab214ea7e8c3d507593f3e1ea84689f9b1b641a3886910d61f1a7e5c5290de13f2636683e70c423f1e27d8fc58db220547e1c87510cd3f06366862f1f7f09647dec6d90f1e21344374fbb8d9a0f9c2804fb9817a03140c34fb7818a054a7dac6910d0e3ece2e482970b853ec634c86ab0d793ebe36782b5065e0c227d6c62708313eae151862904b13ea622a845b1781) (ReplayFast.packedGroup 6 0x2a241448cb69513028c02a83c719791c2e171828b0e15241e4838cb70dc21b7c0648187151231e48aa8caf16e60a241ac8cb905f240d46589139042e04346174b73920e453a544c6d112d9241e37086df0192061c656835919720be481a86c90da21b5454489071266248c1a290ff197608541718cb095131b7c064835919720be481a867b0da21a348ad8495054e2dcc544515b995a0d6465c82f9206a1b440928c2f043632c41718cbb068a2e2a5b9c0d316e5455613890dea29f0a2c65b513d836e061a89dc1bd0ae143c642d87c88e1732c410d8cb68b470edc65e43598dc20d640d186df22aa168c0c386d112da31dc33d868d15a2034c8a78bee8b4740d438583590da22c5c10185a30db61b848a0913d065a068c1b18289192e1ebc10c8c948b471b6c3709141227a0cb40d1836305a60a240d186d10cf61a2c36e8ad10f5e339c0f785a3182d40de36c885910d621a2641c1af206e1d9a1acc70b228244f419686e10db643c41ac8363195a080c64982d3051233321acd1550e16450489e86e10dba456c63b820320ee31d462782d3190631ec1ac828f190244ec63e515b8e16450489e86d30daa452c8ad513b8502092c89d515b8e1645548a0913d19721b7c33d86d10d1a06dc4b6812315a212540698beea2b3006401e818d02ad455688e9154a2af211c39951558e16450489e832d0dc21b6c8aa835f022a0d8a8aac70b065a450489e915119221b4458b870b05a60a2465851518dc21b6c08180ff06c1400e80185488e171c2c7ec514f89a61252385c6d10e162c5a3d7c6d30daa05640aa86e10dbe007c00c80b903f609c40c647038e0633ea385c2b5206a1b2436887af183e1a64355870b15a11ebe15a86d115a21a7c368914f171640d4364830b0f5e21d43cd82ff1a7e0a541458ad11a0634b410a82c4a29f40d43649151056a453a8a9c6ab05b208741a351518da240d43648a6b0566453e18587af10ea1f148a6c2a7068d408e81187aea29706dc0aa514985f20bc242dc85d10b5451e65d8203193d451617c8360900321ac40051438d3e0acc1635141868644dc7ec513d8da21b5489e513f9fa6425a89ed137164544ee3688a5aa27332c465d868f0d061b4436a8c9105ee0b4c89b8ae286a30d4465c51378da243c41978b8aa26b08d43c188550eee44ce85d91318b561922897c2b3058944b66a884471ab144ae36886d5048a007c818512981720562892c6d30daa4492893c6d30daa00a40158c63190a449605c817102ad1cee39d88650e2d212e425897aa24732d43008cc290970a54425821d1a053f567ea8c2ea24311242229106a23f0884673511d817240c2425c84b05321c0a63ccc79223a313c0ae8c54a23b058c0af8c7698f331e4656816118ad43fe34f90fea237336c0c88ca2a1ff0acc87f50f3a1e632440c78c92a233333c0c78191196a080c64c511781da02cc0578c769917025c84087808eff218c3bf4c599916316462e51158aa612d2889c44b088e110487c907118d635cc1ea9111807a017a887c6d30da234847fd8d1e8f5b1b440e487ad205e27f2886c6d30da2100c87c8409005201c2882c8550eed43ee059909ca0c7028c04e8c28a09b085410d8c329917093c1258ce88c8b195466e42e58daa0b94826834106860a44322810d21ed1916101906f0c8a333c1018cb5021a040c0888c3718fa322c87787198ece1bf642a87188c8b080c37e810d020630bc3228c7720c643ba37ec10d0206044432286fd0e2a1d8c6458c3121de31e2645c6d3035e06d40ae853d191614ec2a08c8c8c8b0134368872d0ee6025c223844b21f6086c85d864513f943ee36986d118863fec62050ef809a086c8774703826e0a5436a910921f64414381820305ca41346588341199a0d0c0c7810d020630d463d804902ba41ea381c295220a43ec09b86d3192e1c0c0c8819f199a344c7e986551a1d4416032829119f143ee053910519991c0e14a8c97009604dc88480970e621c0c3a390fb2217012c07751098da61b44223844b220f342c7fd8d08a13b012c84e51058146440e08f8c34a1f702b405990faa20302ac04b50ff858a405c18550fd90ea1eba87dd031196143e636986d11ff6100c63384251ad543de05380a3186143d608f8c36a1e706440cb8cac98b3092462c50f18da22c5a877c02b00a543b668585bb1ad142968528072a1d7219439150e99a1e42dc62d50e78da61b446588cc30b763fec65f4fc38cee1b647e1884ea1cb35ac2558d7ca1c7319c2558c70a1c3190460050df808a020286ec8650f01427e84f8776a1b7013485d50d9812e01c486bc72d10c61c8286ac03d0101434e36a8b5ea1a31b8436f8107219f04040c350cd8dc21b7c01e803f031541c6223844b1ad11c263f280970e121cda383c7730ef61bf438387150fc641c2865c70321931cc404b50c78caa348a862c0970e5a1cc437e87030e2a1f7c838d07100ad430e42a87dea1831dec41387e2a17f01340278d08a17b338c8268d48a177072410450b99a6642d62dd90b4a16f1b4c368905686cf1b8436d86d50d1e1a0c1798367068142d61b983a286a71b541668353068142ce83b8cd086a70d4c69650b18da61b44223844b215f34d47fd8d32a15b3fec6b750ab997e3fec66150a980a6000c07650a78caa351a852c7230f2f21943cb50a1a142)) (q (ReplayFast.packedGroup 6 0xb543278fc2a3ff028c8ff520599b6480e0848d44a3eb342c69a91f384361eb28ddcd730dbe1b6c36a856d2376336a89ac06300921b4c36891f523e644d47fd82931ade349c6b2802f076e480c6be90b718e2026414682971a76344c12581c9043608bc02b86fd0f05480e0318049014a10f41468297053234ec6898d57043606648f65135a3e647d403180490da235dc146829705320a4c69d8d131aae349c05181c90436066490183e92269480e02486d1240147ce03186d30da2066c27b828d052e0a6414991f31a36471c6a88d2f080e028c1b49131219547ce8f9844f05260a5c14684f7033647d403186d30da248147fd90b7080e0da4904920d00921b4432485ab219634249018d32a197012422490cb24154836051809918c1482e02487df0eee0e741db8d071a62072410d8208a41313dc0cd80630092478c68b910f19f2347404c80290892086c904520585260a5c14680491a4234d468592038436072436886490b5608243bb88550f061ef411782a3066947ce14b828d09ee066c03186d30da247cc9018ffb080e0da48989204a4130edc8f6d1ed012d48160cd8063240a343c69b8d6b1ac2086c0518449240f0edc86252058336018c02480a5087e421c6848d330392086c827520380921b446b98d351a16029421f81c904364806898904ea3e70a4c27b91f2a3ff0a2c69a51fd8496284a8fdc04923f30eec1d051f780260e6a8f9d1f3221d47d68fa91f70532355a8fbc3070526349a8fad1f723ea0a648e351f5a3ee13dc09d813d00c6012436986d1089247e42278299234647d46a851f989ee47dc36f86d30dba1b448fc8403080e0da421c80690532421c8d151f9853235428fbc30723ee0a4c8e251f7860e13dc09d813d00c6012436986d1089247cc22782931a42478c8fac403013200a420490d8a3e713dc36986d123de101c1b4908723e30a4c691508780c602941dd9086a3df0a4c69051ed8e621bf402b51eb816646f28f4c56308d1479e63890b71af9479663990b71afd468e6ab8d5318c613dc8d151e39a4e317469184f7216e34828f0cd7119b241c4220815f21f1477e0038054a3bb327c65191dba35a0fca8ecc733108e209439788650fd2347c8878ccf1a4e0fb420485330a7a150c2a08d231a4a0f4c23151d78da61b548dfc307169d45463698ccf237e349c29981ab22a22dfa39bc737012d475618391d38da21b548d751d1995213dc65151cf9b0a13dc81c51cd9956111c65151cb90aa1d1c8de51c9a21e111c69450398da61b4481c51c78da61b446a78d571ff613dc6a851c5a21e13dc69351c3876e34728e0c409080546fe667815d18f946f602480eea377150c5ab51b9824e448e8918cca87e718041f951b78da613dc4ab51b5873246ce341868d097146c637e87f89233057c48c51af8c022d8a8d6c307002600540a383eb0469431602490c4a3570c1c59345a387360edc6b342d786d2168c1cd42d185ae0b447e150fba1f632628d4cffb1aed469e15082a3137d41c68388d71088635e28d2c72d012d468e85b8d5094270d141838a12a34341bc65a81c9209d42ae36986d1088a1124855519f8da61b4422284491aa23fec6a750ada15a35da8cec34516fd466e27b8b7ea3331b4c69084f717f945ee2dd917aa32f0b541678fc2a32b18045a5504fa09e08228c9c601180145de36986d1088e112c8bb4cef9a320984677485190d6214433b51798da61b548bc832f169d46463698b7ea31f000c077518d816603ba8c5c049042e00b40294b0b8c862c2a8c4c3070665461e37e87989907056c6415185a07e016a8c1c02f1a994606050917f8436419a63dc0290056316c8928c7aa2fb012401783c900a9448636986d1224145ee1db839ca0cf012485488270ef6081c008800520cd42a6024871d0e9642a281dc44d2075427e84f820aa2f31b4c586517799b63fec66c5175809203ca8b9c8470f7d45c62228096a2df34bc1698c9aa22f02cc0cb8065060e0b4c09f911722db428c3a9516ba2822c8a840c017012e420437f5169904e1e1a8b3d167199509860e98260a2cf0c1c69447d590aa1f528b2c28719f11f963e187e4a2c71f044138756a1af435c04b5161808a09a48afc1d303f545763978096a2b7345c1838d2ea2af43c41a642618da21b541308244a293056c0d75139809202640378055223b1bf43925117816603b281ac307045d33b6032822e98ef455c04b41278da22b4408e812720ee1b4436a8b6318ee080c1ac8ced14b61b8434786830d921b7487f832d05ee0a3c144828099db40c400c801f20ee080c3478683048e44ac0fd8c5919da0a2c14482f698ef047481a86d103c6049c83b8a8915a207ac52d4a898dc21b74483c285050e0a0a093d03506b2047402881270da20bf460f867b0d161b742f385a1182d049e101911d024d1ec643587b08e1701240508191035e03b41a8d0a30ecd04763858c77023a045465c411d86b21c2c63b8351196e0b3407d8c9121e6012c079874310c61c544838c2f197204746638a8916e700bc65e4907823232e21a8c90706a2241c1ac868f0d064524483870b22a231da483c28b0e1631dc1ac868f0d060a24177810322711ca63c388270e511c2e1ac82cd206a032465c82f9120e042408f8123192230bc663804b00561c2c65d9139033a445c3a188630e2a) (q (ReplayFast.packedGroup 6 0x45bc0798c9aa1d31cb443187950e2a1b4436a8d330436432c123824503a6462c67950cb8da60aa41a2865519b23f4c6b550c580c6066402480970e6221543bb87df0732431468590ed1a6a086c1048015074543160318049012e1cc442a87df0da60dcc168853b07360efc1dd8d119a22154c68742d186e6012404b873110aa1f7c1684c2180c6066402480970e6221543ef8d2119f2431468f84ab1841431602490b48e1701d42fe832d0da61a3c34186d10daa34a46bc828f1a2a4314838843b07d212ac6bf82f719563f4c8a080b305a63394571813b0e154316694828f1a2a06640318049012e1cc442a87df218a35c425582cf195543163698373218a0efc1dd8d831afe154c29d50c580920e6a2fec29703320a342fe864f09560a4c67c8d17193242f610d908f85a6419a327c64f1acb110c8f745fd8332018c02480970e6221543ef85fd0c9e309e0cc806309560a4c67c8c21859e3262327c2931a3d17f6369853b009247bc1b9839b077e0eec14985b59a46154c69242cf81660b4c84e40758da61b4489a8075059e3fec6b7864f18420b546ab85b5211e063c85e45b59b0a16d422580630092072414585bb0bfa413a16acc2100c6066416a4c21813202948f342d59b0a1b443698ffb1ade112c02480970e5a218c39082d51a7619546be90b70bfe31c216ac6d10da63fec16a8d851ade112c02480970e6221543ef82891b0a35bc22580491a2616ec1d0464fa26a01d46c286d10da60b3c7fd8d6f0896018c693828f1a2616ec61082911aae06643274c2180ea349c05182871a75193e1478d1305aa1b443698ffb1ade0a1c86285fd843634ea16ac6d10da63fec6b783b71ac90b3e89a80751b0a35dc16780a31a760a2c6ab828705a916e62e683058b762d72167d13500ea36146bb82cf1aae0a446938601060a16d614a8d12860b01d4368828b1a76086c4fe42cfa26a01d46c282cf051e0b568ea8d26859f44d403a8d85088e018c0cc8049012e1cbc43287811a260b3c6938601060e072411a42cf80ea344c89a8d85088e018c0cc8049012e1ccc42387bf09f2309c36482871a76086c327830506723f6416a82cf0bfa3f0a182c64f00c6066418292090b7216d47e144f590aa1f7c85a42d18b760e8a03ad13505a201d427a8c212196026405282952345432e03a913505a213d46108d592076066c03180490da61b4404b872d10c61c8486582951a5e19542ff91a2a1970a2427a4c218336018c183828918421b4c368840706d2008c14482291ff640ec02486e10dba1b5404b90e90e621ccc42a88470fbe1efc8bd8339066a432c85b8281143e47e48e082a31a6547e616685ab04254706024839d05460edc69850cb8daa432c69b517b8da21b545b186d31ff640ec02486410caa47e469950e9a076012404b8733108e1efc36a8d3d066a432e15389b48bff092c8e092028b4700b402b44f580ea0b4489a85a30bfe028c04c80a523460a2c27a45ffa26a0b4403a85a31ab21b4c368840706d23fec81d819b00c6012404b873110aa1f7c874828b0bfe432c2dd9086a1d344d46ac8049238e34148bd8d4c8b471b4c368840706d21a0c7fd868b0b9a40ec0cd806300921b5418385a3012e026405290f923ca2d7c2dd90e88b471a0c34585cd0da21b54902873110aa1f7c81d80490b4635c2843c7031a0517fe6a78d0923e634ca03ac0750bfe0a3c14a8d1a8bff44d403a8d592076066c03185ff05220a1c8e38d051a5e16ec051821b240e35326acc1371ab101d616891352076066c03180490dc21b4c36e86d10806101c2048023003a0da403a828f0512471468e8d17210e00bc1db80a323c6025c034872d0502218c39087d100e60e4462c859503fd01d616886d30da2101c01186d50bfe0a1c12280751843028c05284f5a41a42dc69b4075848e44d434186d10da60b447fd868b0b9a100c27a903b0336018c09980490dc21b7c36a868d012e1cb44318715242247ec22790b700ea12e4257810b020a062463c892680eb018c02480970e5a218c39086d10da6100c20486c902760c1403a910d18b6308463085bb043648228fdc6df0dba1b4436a843900fe483c36891faa423012468a8d711a7a359c10d802f076e015a2ffc2d10da61b442038369226a471469490870bfe02648f1520f827648165b1864116bd480e0148072a3f725b48fac64112d117fe89a903b00c6066c02480970e6221543ef872d10c61c8434186d10da60b447fd868b0b9a1b548e28cf90b762d7c09d91fb23c600a48e0807085a313dc89a903b0336018c9028d2105a2354414a828b23fe47d2168c4f7240a348489a8d79184a13d481d819b00c6012436486d10daa0c1c5b185f70bfe480c1448d350146025c39988470f7e0ce419a834519b63514168810923a1482e29e8534a40744d427b8d79240a3484183903b0336018c0248d0b232e025c0508cdb24160b4c90191d0a4170cb434786830daa2b9c17b810905dd465e27b8d0b0da21b541838b630bfe17dc61284f503361b2439988470f7e465c19c5205a26a13dc81d819b00c60124148828f050e35446858d350146025c39988470f7e482c19c833505a60d1490291d0a41744d481d80630336012427b82871a6a028c1478d0b043635e41488d51184a13d436483050b62482604b873110aa1ddc827820b039a) (ReplayFast.packedGroup 6 0x3f5e14a8a1f8caa34ba50ac73110aa1f7c1dd804906e60e6a2dcd0d30b76195467d45a3a18e345a1bac0750da61a3c34186d10daa0cb41ba80a10146026405288f30b720c1c2d1828921f228547e98cdb19b23334255828d05ee324c67282d30c022b8a50ac32d0a561a3c34186d10daa35cc8728d071a1e0bdc169828d15c618046bf45a380ea0dd40508099014a285405188f30b720c1c02886d30d161a0c36a83990a760a2414685a323ca173485b8cdd1a1e15542dd8d6307ba2cba50ac6d318da3f4c62b45a387321b4c34586830da21b5414685cd0b463f4c66d8ce5199a180418245a39ae635fc30085a291e71b4c6688fd31a6d16e636985b51fa60a1c66745b5850e348a2d1c3990d161a0c36886d50b72343a1bac6e10da61b7436886d50b4608a4183837507c63fec2da8a1511e60a246998d6121f201a41258281143d35862208297207123ce36986d100ea101c7fd8d5b06d2100c204822902661b8436f86dd0daa34246b0828d1a663f5c87c8d6b00d2092c7e9828119b206240af88f29faf086c0e4802f00920f0c02b87150e2e218c43287730fa608242e783909ac31b443698ffb07c604cc37086df0daa40e422090f91ad601a47e991e10312249a50ac5b500ea0dd42d18307089610f47eb829712331b4c368840706d214ec201830704520cb437086db0dba1b541468d61216e3f4c2a9845f05020d8c48c8d63142a0a8c58d4d63877e0edc6b149198dc21b7c09981890daa34c46308cd1076e24626b0c0630092343c69b8d610392086c01783b700ae1c5443186fb002e02c40598c89194a040c6a34fd78da61b4403a853b0806018c09986e10dbe1b546b38fd723ca35fc1db8fd308be33940c489188b6b1b4c03a83750a7614f4368840706d2100c2048ffb0b4606640318049012e1cb4398886310aa1c843fa87df0e8e16d46ad802f221a1e541448d33231a43e41258072a31b0f0c22e510d86ea1b4c3688075080e3fec29d840308120da42d180630332012404b872d10c61fd439888550fbe16d46ad802f0e5e219437f87210a7a07241678017194204e4250910d1ada0f3422e45b5809216d41cd83bf076e358c2a98d6086eb168c183819900ea012436983750a7614f4862918d1ad212ac65180b301de1d0c431876323820a5c6bc84411ae63f4c66d81b5068a0a2469a51c199460cb434786830daa342c17b91a385a62b9a8c6c0750b460dd486286d30a7614f4183819900c6111c21d83e9231a0a5c8658d7f0e861d247e98863108e33943b18785051206d411982a31a79463636886d50da614ec196868f0d06463414690710e16345425582d305ee2b8a8c6c32d0dc21a3c34186db0da21b548c684ab05ee450459181bd06c5463619686e10da61b6c36886d51ad634cc7e98cd906c643a61a28b22a18b1b4c29d853d033201241cc8443087a41c46118d731fa6336c14682971a6a342c10d834500b61c640da43758b46066403a80630092025c39888550e8e0dd486291d51ad212ac8c68ca2a18b0dd403181990092025c39888550e8e01d486582972189432e024918d0e15431603a85a300c6066402480970e6221543a386d10f2a0724167870b214b30943244d07a1ca3292612c0490b56087c827470b9ae212ac65542cf8332018c16743758b46018c0cc8049012e1cc442a87df0e5e219418380750a561b4c364870b23aa309429d8c2306ea0e6a611c3bf077635d42a98d7286eb1e04031801506ea08d42fb8fc68e17308c38582971af11c2e2d180630332012404b873110aa1f7c39788650f021d4403a86d3235a0a5c29d839b077e0eec3854c239846168c18386d51a0e342c69a821b1369341e2d180630332012404b873110aa1f7c39788650f021d44114832d0da246b414d91310745308e611828d1af1308e2d180630332012404b873110aa1f7c39788650f021d4403a86d3235a16d429d828d1afe0e6c2a98929877e360a385cd7f0aa6360a2dac0491845168e0cc807500c61b4c36886d50b460f8c7fd8403080e102401185b50e120a3c1498245050e091c38590391a1234cc6ad8441043600bc87c90a521951c2e36886d31ff6112c21e8d6723ca4844017911d00e51c2636986d10a76100c1f1832d02661b8436f86db221e3474225843d076e34a469190b71fa6117c62e8189051a333c1b1815f1a2e0d1449445b58da61b4420383691ff601242da828f05260a1c04b872d0e62218c42a87150fbe484438490e91a111c26024839b07460edc2dd8d068b6b1b4c368840706d20f8c024910f0e1216d22d1c19900ea1b4c2fe870b0b46112c8388441088e47242558d73051e47347e9910905a6336c8c082871a69168e0cc807500c6012404b873110aa1f7c3a385a3051e3484862917b9a3e12ac8c68c98a18b0a3c1b985b580921b4c29d839b077e0eec2da4c2387760e6a2d1c70b00c6066402480970e6221543a3807518420a1c86287950b4635a425582cf1945168e03a819900c6012404b873110aa1d1c3ca84f90b451e560248d090956463464b45a38092025c39888550eee1d1c39688630f2a0cb434786830d921b4436a90e909560bdc89a821b0b46091412382a922821904827820b03960b4c61192088b471cc442a87770e5a218c38a8049004607040e98209040e16ac16983ad192a0ebc2d151358092)))) (q (q (ReplayFast.packedGroup 6 0x117c0c48d5b23c235b41e3893892531b4c29d807502661b4436a8399089641c46bf84030aa6117c1438d6322ce2caa479c6d30da20a3481d8d850896111c8d490e086cf06640888063009223cc14680970e6221543ef874706ce308c3ca88f302220664031804900ea0a3404b873110aa1f7c3a3836718461cb443187630e2a1b4c29d853d0a561a3c34182cf1a0e3f4c49484ab05ee324c8bc81b4925333640d8918b02b6057c679915518cd0d9e369853b009235fc865855312520d9a479c19900c6012404b8733108e209403a86d30daa46fc47981991b0301d429b48f582be46da1fec5bb17f9044647a83fd1a0a044403a806300920a346ac8fd71a231b4c3458683073216ec2e68bfc99df1f74610c8650fd10ff61fe88f5887a110421d828d20710ff60cc811100ea018c02486d30da20a3404b872f0e62219442a87510f021fa43ef87470e060ff486587951ff612ac16791dd050e30821fec6d3051a018c0cc8049012e1cc442a87df0e061cbc43287e90f021d4439688630fea1c5429d853d0da234246b882cf194212846b683cd08ba10241fe84031ad10ff603a806307fa0fcc1438d1e8e0701241dd836686eb47dc0a3411180ea018c02486d30da20dd429981111aae353c0cd8ffb1aa20a346ac80970e5e21943f488f51a2114ce36986d1087e10ec856411186ea01d436986d5051a43840888b4f060e4592088c6d300c60664024809700ea1b5438183cd022246fc3998847104a1cbc43287e9033201d4031853282230ebc03181990092025c3998847104a1cbc432875100ea0da40098015075a051c2d58307209e0b3c10b853719de36040888ca88e071cbc43287510e5a218c38a819900ea018c0248703231e0c1c0a3800300a9463e39788650fd201d40318287221e0fb42058d1ca1c31b4c34586830da235c42e690e117f9461602480970e5a218c38a8057000a413a879d1931a3534461f9835291eb1b443698ffb1aa20db46a6453391e614cc22983ed050e443a479c2871a4d1eb629b8d128e071cb443187150092477a1fec19900c6012400391ad00ae347c10b826119e50dd60318049087a0eec14683fd1aae066c1ba43fd851a0eec21e8063009206641bac0970e6221543ef836787320e6c1d0836906e643e48768d7886a70a1c68d42e58092344203ac07506ea0b9405080a3014a16e414588f285cb0b9414a82e507fa0dd436986d11a9e3fec14b912d23090b961a983fd0da601d429d853d0a5604cc36886d511ea18fc8e491e523ce3f4c2a982e51ff612ac87983670e061eb48bb90b1239a02cc8c091bd059a1d0c1a088630686350e3b181b48f5b018c02480970e5a1cc443188550e2a1d1c1488d4304361eb4029918f1931350e8f58c9a85cb1a0c3468d0919b234cc25a818f05ca350a8f3c0630da61b446878d371ad6341c10d8ffb032e35cc22387ad0522348a8f2c28b239323d431f83fd06ea1b4c3688d4f230a3fec89648f586ea356414c88f4a3830a646ac48f580ea0dd4369853b06a60ff429e80630da234146a785b91ff612ac149818f1aa2327c68d918507d202cc0e491bd0e861d2443188470ec61e140d8813b04690d4e1ba8353052e3564220829523090d4e22783fd0da601d429d83750dbe1b6c47a8d590882461414590c70956127c2b8865500c604cc8368c9b01660d4c84e518587fa01d41ba806300923f5e6a784ab193e02cc0cb906891eb0dd414683fd0da61b4414c8d4f11ea3fec21d8d5091eb0ff403a837500c601246828d4f1a5e086c255849f193e35540cb83cd23090ff603a86d30a760dd4031804907fa23d414b8d59052a112c7eb85b9077e063c869c0970e5a1cc443188550e2a1f7c688c055135f001c1cd48f587fa34441cc837500ea018c02486d30d161a0c36a88f51ab217342258c230fbe21543988097031e04f447990d31fa633342dd821b135d434e34183990d1617346878a158b76434a2dcc6d30b7123d61fe86d300ea14ec1ba91c11a220ff450a844300ea1b4c29d837502661b8436f86dd0da20a641498d531a5e354468d90b71fa6100c63182810312335422f815f049623d250ac3fd00ea1b4c29d8375142a47061df82991faf354c2a98d54942b0ff468880630092285404b872d0e62218c42a87150fbe0e6c1b4800706e643e402b8d350436342a50ac37500ea1b4c0c782990b73354c7e98cd487fb34441ba83fd052e3f5c6ac43fd877610f468886d300ea14ec29e837500c601248868d590b7204f404b8a1507f916e634183990d1617342dc510d877610f402482990526346c6828d2f0392086c7ec839b06d20dcc87c8d509fb31b443f188270ef644c41044d1185120dd403a806300920a346ac844b1fb2308c3ef88550e62025c0c78d1105163352688c6d31fa60a2c6a94c2388960e64369853b009234441b4837321f243b461183a0a1f31b4c36884069a23112c369853b00920e6c1d183bf0b7634427ecc375051a35647ec85bb051634127ecc04900ea1b4c29d853d06ea0e641468d5907763f641fe844b0d061a2c2e6806321f2434a1fec44b07321b4c368872d0e62218c42a87f50fbe11741cd83a108120da41fe90ec9fb30eec1ba828d1ab2112c36980750a7614f4031804906e60e6c3ed87df10c621543fa873108ba0f9c7ec90f9827a025a863c6551a65) (ReplayFast.packedGroup 6 0x17fe37086d30db635646948d85051e3f4c68a836319ca086c1a289b88bfb0b5481d83750da61b446bf8d7d0896111c5958ffb1ae50ff68588d3c87e30b541498d1b07e2443c1f184450bfa349a1f8c4491aca1c2469342d5822201d44d782d507e20a5458586d313c90fc614c82d5935e0dd403a806300921b4c3689039012e1cbc43287510f021fa43ca82d507fa475c6ac8d4f1ff6354430083f307e2004c00a8409028208c40ad82470496021c63143fd85aa1e541ba903900c601244d780970e5e21943f4872d10c61c8403a86d30da20ff46a98d5918ce354485b85ff18c50ff616a82e780ea475a16ac79506ea40e4031804907fa0a3c04b8733108e209439888550e8e346c68c82d500ea356c29b8cf285ab0ff414783751a46346c3ca903900c6012408880970e66211c412872f10ca1fa403a86e10da61b6c173917923220d8c7e982d485cf0a3c03182cd05ce43ea16ac53705a91e5614b83fd87fa0dd481c80630092025c3998847104a1cc442a874700ea291c3ca87ac948f26bc03a87038da6086c4f243fd80ea0dd4381903900c6012404b8733108e209439888550fbe0ff468a8c230f590ff61ba870320721a0c34583990b9a01d436983fd02220e640318049012e1cb4431871524211c0e1ba903900c61b445238ce70e063412673c0630092025c39788650f021d444d78075060e051c0a1801102b608bc123824b0492339c36890a4948f291c1ba90391fae26bc149910f19f246a41d780630092025c39788650fd201d43688649184a119400a905ca07306640c785b912513f5e7eb89af00ea018c02480970e5e21943a88781207234141838147028600440ad822f048e092c1248ce798b6437c67350398e6221543bb80490da2086c8994fd7935e0a4c68d8199238646a26b6c40908c9291e1ba91f0935f0dd408880750da61b4469b89af1ada34f452384550522464c68b4a47852a33ec69e86e10da61a2c34186dd0da21b541cc85bb0b9a2fec5a48fd7045218041168d35148e42dc1404d6d935e0cb431f91c0935f044403a8063009234bc0cc85331a7a025c39787310e66219442a88470ea21e043f48747104a26bc69984551ada0a3c8ed8d169adb34bc0cc807519f6441c29b8d3a935f04442998075135e0a3c8654533822201d436986d50526427a1bac11100ea1b4c34786830da21b541ba843d088210ec29990391ac20a6422a8d6d1ff612ac6a88d0b20da17f26b6c441087a10ec81c853300ea1b4c36a8d091a9e35a410d82931ada1c22836c2f71946287e18382d315b9115636986d1215d0dd650f8455026e19541ba4b0b8436421a1bac3750222287c22a8137218e018c09980491616025c0cd906d095634ea585c72f10ca1fa45858fd78522345a585c6d10da63fec69a807500c60fcc1b68d3088ab2c2c32a8a1f1fae0a3c031804900ea0dd458590f30332025c39788650fd21e043a8872d10c61c5409984549faf2c2c50f8375221a43840cc81971fae24a2870ca1f161643cc5858655143e018c02480970e5a218c38a83751616443481c8d150436438402b83cd1b06128c1678caaa1c3018c02480970e5e21943f4875100ea009c0038003000a00a41f6814121c231cc204815b048e0222870c0630092025c39888550eee01d410d9043040e0b348bc4455a07234a48b391ad21c211541f6510d8caa35c2585c11106ea01d403180491a5e34cc8658199051e025c67d873110aa1d1c8838b0b1a75441e25591349617066403180491615287e14c829706ea287c0cc81971252353c7ebc4ab193d287e03186d1143e341414987031a35287e031804906ea287c04b872f10ca1fa43c087510e5a218c38a80750da61b443248fd7060e43840a380130022115461283ed220d3f5e50f8293079e46a250fc11100c61b44697819905260a5c68b8cfb0e0707248524375822201d4369868b0d060e641ba8703052a04dc2e6865507fa33ea381c11106ea01d4381828f219645ec1ba8703051e01d40888fd68e0704441ba806300921c0c04b8199143e3562381c73110aa1f7c38149af87321a0c34585cd0da633ec1fe8d3c86eb0a64088829706ea066488643758776018c0249195012e1cb4397873110c6219442a87150ea21e043ef837521c20c1c682821b135e015a1bac0630092044404b873110aa1f7c39788650ea208a403a915b06e946568ca83bb052646a603186d119f2086c8989184a32b04448c7c2931a2d45ee0cc90f29faf432c1dd80630092025c396872f10c6219438a87510f023f5c870830721e719546ac50e180ea018c02481470006004402b82a1045d432e36986d5213f456c5a74fd79a2e19546944d81a3ae34ba2d1c5a31a511f6e02b871510c61f6c1cd4d6d860e26aa088c2890221356e024917a99e71b4c36886d51ade349c6c28ffb060e46546bb42d580ea018c6c28d2705aa319c6bb435186a206d2633c37307e52c2e04b8733108e20946c049298332066c6ab411185160442479d09f012d044608880750da61b441468d5906ce353c7fd8d51050e43ca1b3cd591a223412088c11100ea1b4c34786830da206641b388f30a760a3429e892916563fec25582f7239a45e4633910905a62c2a633c6d31afe432c7e9874319ca218c6a14b2b8da614ec03a81330dc21b7c36890711ad6100c85b8fd30aa6)) (q (ReplayFast.packedGroup 6 0x32c41688193022244fc65642d180ce01d465b80a305a1024e14b835304c201d436986d51912080c83c815902b602e414982e7012606740d08193022233cc64d8c751932324c24f802b20ee3f4c6538c511a0e092c1e6913885cf09841a98c89040632bc36986d502b202e414980ad00920fc438e8cf9192e342c03280ef0e861d2443188470e2a1ccc17380968e3b1b4432486d307e209841a98c89040632bc36a815901720a4c05680490b5632a410d8d5d217601940e4877b184a209c38e874b148e0b9e347868305ee098403a81270dc21b4c36d843b07d20b9c2fe8fd306c532a6130916f1936087c83343f184c20d4c6448caf052601241f88cfb19f231ec68980652242025c396822720e50fc613083531912080c65786d30daa056414980ad07e2086c6ae8d651952423c6514d658da21922650d08f194132a60e48065009216ac61290bb088a1dec654882705a642a21f8c2611a6a45bc64d83f100ce42726aed08f1931322603a8cb7198632fc65880a3043632242558c91199306748474c8980ea0a4c65a81c900ce32dc05186d10222332485590a486a70a5c1cc8353040633cc1308caf0526322469a8d5b9a1642f46514cf380ea1b4c341868d033a064c0888c930a76331e2aa84b4995f028405190b3241932261b9844300ce1b4c36a8159015a080c02480970e5a1cbc398886310ca215438a86ff0e8e1ddc63e8c8901de325a644c6d30daa056405c80ad040601240e480170056320463a821b05a6412263ec6d30daa056405c8d1718fa43bc67c435380ea330c14b83730886098403a8cb70dc21b4c34786830db632c410d8293196a07241a9853b1912331c250855309aa155464882f7198a0d8c65682d307760d145744c8980920efc7ec839a86a701d4658821b052632d40e4844300ce028c02486d102224802173c2e71a1e32248778d3684c301d409386d30da21b541468261197635640ac802106a618045fdc4071aa10d4e1a98261851201d436986d10daa09845fd8ffb18ab101c65f802102b12fee130828d00ea049c02486d30daa2fec101907902b2056c05680b9050e31546338caf0c02342c6b48ca3190e127c169802b1aea03c43a188630e720364673c4871ab932be1018d211932067448c4c679956323c6b8819d0056127c4f08d830e86218c39c80d9090e359a62ac2870da61b540ac80ad040601d4093804902220dd448c910f1a16328c0e482d301da1d2442387790c82083248cc6d30daa0564056820300ea049c0248067088e180467c8c9905a603b43a488470e66025c0508099199e41dc62e437580ea044436986d502b202b410180491a5236144f0806520761d2442387331232025a130c28d00ea012436986d104c20f8c203802106d240c46658cb121ce112c1d187e3104e1dec1438075009232d410f90ba84c31b4c1ba853b07320a34341868d04c2080c611c4d9096909861cc907100ea01246658cb119862cac2dd837304c20e8c65787e30386085c413877b04110dd6341828d0d160e642e6807500921b4c368811106ea0f8c203802106d240c465e8ccb21ce0edc225839d11ae1f7c42a8731012e026417390b718a90dd6341828d07321a341ba8bfa9233028404c891897f70a1c595c07523712c2e032909c8b6b1a0c34583990b9a1fa42da4a479356328a4f0c049195626ac68a49b9833a32ac65189af8c0232624d5c2d301d924e610191b49233339483b8c728fd334a42dd8cf88b6b33e464c82d316290dd610184b885cf01d40508099014a3374636907719890b568448714822306740d08ca90406332203ac6d30da201d408880a3014a0b54173920d1a6e42dc8ff8299026e0a5467d82910fd2345a173c28b05ab044405180750b6a360414485b500ea04440518099014a0b541ba86d30da20b9c6318d591a0a42dc6a887e98c02087c4f047ad9a0a3564369868b0d061b442e68d4f0b762fea173c2e70b691c0e08482f68b6b01d408880a30da61c0c68b828f0b6a33ea381c28922ca01d436985b5843e27921bac6d30daa34dc6a991bf0b690b5608880a300ea1b4c36a828d231e34bc183829719f6087c4d5411180ea044416a83750f5a04dc14a83fd0e0644223d6c29906e90fc669a84451a750dd603a86d30daa0fc48df83748a670d14590437585aa14cc81d83750da61b448968d591aae3fec2258b2a8a670a5c29982d5012a01243f487ad233e34146ab8d4f043612ac64f80b3237a1d0c43187152306014a3d6c7e90f5a14cc1f8811100ea1b84369868f0d061b6c36a830712323f4c1b185fd16420bdc1a284ab19b1246648c86d50da601d41f883070a66344c10d89aa92330b54299912104360fc418386d500ea1b4c4d547e98f5a14cc1f882d506ea01d409986e10dbe1b4c368844308921fa46ab8d510a7616e47e990b70806154c22f818918c6358c0af89388fd30b54224844306ea044403a83070fd2246486247e984521b8436986dd0daa35dc85b828118e2092c50c47ad87e20b541ba80750da61a3c34186d10daa354c14b83071a1e1eb46b58ffb1ae6111468390e505a60bdc56e47ad85aa0a5c1ba8443089235cc48c8d7c8bfb45e48c843f185aa0dd408880750dc21b4c36d86d107e240ec1fe85fd0bfe112c22387091fa62cac1b191771ff635443cac34523211c2636986d12159) (q (ReplayFast.packedGroup 6 0xb4c689406b860e1b4c36886d5113a2b7457183e90e3a18041f580b31a2a072416780f50e921d1c42388550e0a1e143a98017045e04fc013806b048e056c0408c7286a7024c8d986d30d061a341a94305a3aa345216bc28d04c21a3c341809305ee01d43698c371a36348467c8c991a520b4c22382d707320c1416783751fa60f54667809b222231721bac6d3093e14ec03a8c370dbe1b6c36e8d230ae2027c62e842f007a06e404143058da6471458642d78d161a0c68f85cd0fd22c52093c68f0d060bdc03a86d30daa30d46168c3d1faa287a049c093051a0984093810701260a3413082d709560e6409386d30da20c146a88cd5238e3564300836707aa4344888895302be318a1b3cd5719aa1b7c36986db0da215b46a9854317e50c16255839904c241bc183830523aa342c66d8709009a40ec8eb91bb232e0f5404b9111013631aa182c4ab0732473c8eb42d7824e041c341868b0b9a049c37086df0da21b5416b8d511a0a353c6ac83670b7618045ae813b219e259216bc6830d16173418382d71a1635a450a8d7885af0c1c341868b0b9a1b7c36986db0da21b5416b853b094215c4182860116ba16c42d78d08860b1a0c34585cd0da61b4436a8d151ae2360c1de85b316922d7459783e708be2cda16bc3070da21b548d78d8505a313dc8eb4261a2460472093c0750da61a2c34186d10daa30d461e8c4318960c1c3008b4b1faa12ac2e68305188104466b980a919b5024e03a8c37020e34841468d29088e33e40268075186e32d483786e10dbe1b4c3458683199e024c04b809b01523174691803d222217142d891991a4e14ec22f90cf0105024e694844719f2013439888550fbe024c2558d1f06e61fa41d140938e66211c412872f10ca1d44694844719f2349c27b91510282344400991d880eb024c14a86d30da21b5413085ff012601d40888291196904460888075196e32c410d86d10da609847fd8cbf07c60b4404a808f0126049c024868b0d060dd409b85cd21ce40bc4ba90bb21161c1c85b83bb1989098604982910da61b5413081590032007c1018111012601d40938375026e0b9c16b90772116212c0fd8c5888ab211c39f42d785a201d409391190c02446a168c09305ae0a5416842d788aa024a168c2d70da61b4436a85ff05ae044436886d31ff6024c03a8049196232fc65b821b05a204dc22585bb0522468216bc093052a024c16b845588aa0a2c65744558146024c03a914e85af0b5c0498075024e0dd4321813686eb0a6404942d781260a4416b806500ce348216bc075024e0444049826105220a6417381370092025c39688630e2a31f430091f31a150986049829105322caa088c28b012701d436986d10daa024c65d815900422fec03a8093024e0444682828f1a36180414b8d588223019c03a8093228e32ec36986d502b202e4642907902b6098465791271a5e43bc38b88650e4604440cf81911aae33542dc907718c61034038411184c2024c6978075228e32ec36986d502b202e46428caf21de1c544318743015a46f2049c26100ea1b4c36880931ff60dd4147829705ae064c088853b19e6080c65b8ccb195a156484b42d78da21b4c7fd80750daa315436886d30daa17fc03a8049196e41bc66580a30896025c39888550fbe0b5c87c43758da21b4c0498ffb04c201d40248375011e025408890f919e60da410184a1197a32dc65f8cb11ac600bc10d87da86eb098436886d301263fec1f1807506ea115465f8d090146080c10d8ca086eb098404986d10da61b541ba85ff82b20fc6010840686eb0b441f180750092332c65b8cb121ce112c051821b197a0edc8c28707001a0822168c6d10da63fec03a8049052643e40109031197a32dc65f8cb1196a00bc1db80a30436015c38a88630ee644ca049c075024e024c1ba828f1656080c4dc809306ea0a3c59586d30daa056405c80ad04c232bc10182d1009201442ff8d691946348403283f1012e358481d8d73123235da2ffc09306ea0a3c59586d30daa056405c80ad04c232bc101804900a2019c2ff809720e21114223843b1b0a35fc48ccfd3093e04a22ffc075024e0a3c49c43f1a3961cc21bac2d10126098403a86d307e2080c1ba819d0326044464d8cab19263f4c84c437584c2024c16883f1195e080c1ba8d5b08a90dd6049826105a20fc4101868f0d060bdc03a812706ea08a448c83fd088a111c1f4843b0bfe35fa48cd12b048e019c36986d502b202b483c815b195e080c02480970e5a1cc443188550e421c543a389e11232291c63d806f18b6014c134911e948f019c02480970e6221543bb872d10c61c841238075024e086c821864122f2413c10583e7000a070c1698073192a09a462849198092326c4d58cfa86eb1b4c36a8159017202b483c815b04062464633837487e301d46658cb7198632fc6588067088e0fc40ce8111095632421f8c0a30092025c39688630e2a086c051807500922dcc02942d18126098403a812705a20a3c5958203195e26e41f849af868a06ba1f8cb2b0da61b540ac80ad04060e648388075024e01241f88067012e24e639888550e8e46f438ec9af19550fc60248d211946019483442e79a6a345c3008d3c85a3098404982d10da61a0c10183990d1a0b9c1a9cc230a750b9e049826112720b461cc907100ea1b4c6658cb71986) (ReplayFast.packedGroup 6 0x3f4c27b8533823e3522117c6e10db6047c1af41278da63f4c0358075024e3f5408487e883671b4c7e98d2709ee1fa403a90f481eb01ac0cc80630dc21b4c36d86d10daa0d8c07a8cf919f633341838345014e228c5918b2107d213dc04b8d13034f1cb429d88630a7a350a07ac6db0dc201ac1b1813d0da61b5402680f50a7614f42a9853303660c1c0d38735007a193c3a88ce10e7e08bc3c382a513691e1e36886d516460f9c58e845f0f0e335a39fc68f0d061b4436a844307d21cfc66c422f83920c1c026819900c6025c167872f045e324a3a8c6d10daa0d1459183e7163a117c02f47358aa601d436986d10daa30c462390f7068a2c8c59083e707d22c74167845f185a30fc58d84ab076631020d3c06b027a013407a86db0dc20d8c369853b0a7a14cc0d983070aa601d461c8cd11a72193c3a887350f7e069c6969117021a326a3dfc6d10daa2c8c1f38b1d08be34c43c3c3c516351d4634786830da21b5422183e91a661cfe59184ab05ee450239ac07518720724183804d0332018c04b82cf0e5e326c117c8650f0208bc123873e83671b4c29d85530a7a1b6c37083630da21b5468b8ccf1a4a0d14053864f03662c8c1f383e9163a309c22f8d1f1a3a0ecc58d464f8d1e1a0c2fe80fb05ed06ce0cc80630d1e1a0c09d81b30ed2211c399809707d2193c89b84ab05ed14ce026819900c61b8436f86dd0da21b5414081890a660c1c0e487510e6a1e1c62b824b013a286c11783e919151e1e3c383070e6a1b8436f81890da21b541a280a714262c8c48b824b07d231e4167810118a11e1e03a86d5186247f46144751860e1b546688c6102be249a299c19900c61b4c3688d1718ba333c0af809d068a0d4e0d98933125a1da41f48c76860b1ccc04b40f5809a1b6c370806b06c6066403186d10daa0c141a98751060e1e1c29984f719c60d140538b2307d2025c39988470f7e462407a810d1a9114ce36d86e106c61a3c34185328f0f1a3c3418d3b0ee713dc299c7e90a6617f23a8c0690db61b841b1844f1a2e333c8f187948a67043417b43538dc21b7c36e86d5050206241a983070a661cd427b8ce323fa31c239ac6d30daa2c8450c83450496315a299c6d30daa33446308d3b02be13dc48f43538da6345c62e8ccf1a4e057c1a284f712590c1603a86d30daa30dc61c8c311faa0c1c299413d80d60d4c09e8305023e340a182c13d19f20c1c0358cfb0dc21b7c36986db0daa0d8c6668345164213dc3ed8d12827b01ac1a9819900c61b4c0268305027a14ec2aa87510ee60c1c0e488f7048e2274117811f0f0e209c39a8d47122310ec88048f78372435247ac5c90c91227608f8d2c8ee706640318d171a46349405587728ea31b4c29d85550a56013437086df0dba1b4436a8281086a227418387511a6e31b41258a1b14320f9c50b4751809a0664031843b11ea318463780ab012e0b3c3988c5110aa1d4487148f588760c1c36a809f081a0b3c50b824b020e326a44ec19900c6345c62e8d231a4a02743b9c43b012e309c3988d1f10aa1d461b983b9210504f60268199027a1dcc18381c9113a35f421d80631a7602ac04b872f10ca1d443c0822f048e435482a815b191a02c409f4773913a349a09ec6e10dbe1b4c36e86d5050210d409e830711ea1dcc69b8d7d049613dc50c48f598e2227627b884b823e1fa6370868f0d061b6c177835f0bf91dce36986d5081a285c59a824b09ee34ea09ec6d318ba349c69184f702790c1603583530dc21b7c36986db06c60c143b987db8a761eb626c85708ee701340cc80630e120c1c0e487730e5e21943a88781045e091c86a873f02b6050c09f80b323a11dce3a18d3719ba35f405391708e8710ec04b80ab0152334239fd0d121a91c2636d86df0ada1b4c68b8ccf1a4e348c1a2837589ee150c5bc43058db61b8403583630dbe1b4c34786830dba10d40c483750a7615c425082f706090dd637086dd05021b7c36986db0daa15b4384830706ea13dc48f8b35168e2c8450c806d0356315a384c6db0dbe15b468b8c5d199e349c691840d068a150c5b643538332018c03a8c35188a30dc61c804d015610ec18381c9012e1cbc3998865108e1d443c087bf045e091c1258249185230cc022835320aa30ac04080b102b604fa1a9c307033201d436f86d30db630c41a983450a7646242b882d3094230b2321c121096517fe08f8d3e8b7318048b543eb91ea30a21b3c4ed0ae10c1637086df0dba1b5421a818907d60c1c18285b905a6343c666836718b516e636a8c93194a0d9c62843eb9a46333c67c8c5d193210340af82d312210dd636a8c7119c635f41b3c15f081a246a1a9c6db0dbe15b403a86d30daa3f546248c451862150c5a343058da61b4436a8ae315ba0f9c56c42d78432413a035c28700d504f62068bba8127435c039406b8d161a0c36886d500d60a341308199032e24a46a88d051a36356464f84ab0c0217346a787ad0b7604f45ae406ba0de01d437086df0da61b6c36e86d101260a3413082d706a601ac61e8d511ab2180469f811f060a14ec24f857107aa017c01f8041007a433463c828319e2318c12688f6860b01d461e83990da61b448e3836707aa017c01f803d219a31e44a9406b8d1e1a0c17b86d5060e01ac68591a3194501ae347868305ee01ac18282d323aa32aa07ac4f723a2))))) (q (q (q (ReplayFast.packedGroup 6 0x34a46918ce905a602a42d8821911e514ce37086df055a09c41fec18d20f10dd60d380670e3a0d4c04b873110aa1d1c07682d185a633e43008d14859f0f9c64e822f160109861f38b00845f0b4c68141a78096013464b40f582660d6403a8c43051a312c3008287186d01ae07a806b051e0a5c13040f581ea34fc07a82cf034d06ce2ff8c3c81eb06cc0d3806b0d1e1a0c1ba80f5023e041c178829705a2352a07ac1a706ea03d411743eb87ae170a1bac0f5034e01ac147829700ea30e43698c4b07fa1912168c5b91a8906ce03581a700ea0a3c61b811f1a31069e03580f5034e0a5c0d941a78db61b8407a836300d60a3c36a81a71a6a336c69083452355069e36d86e101ea0d8c03583750a660b440d3830707d6049c03580f50db61b841b183750a660b440d3830707d6168c1ba830707d60a3c37086df0cf61a2c34186dd0d1a017c1ec85a10c9e09f486a8187020212d2327c1d1040103de07b80c68b471b8414786dd05020c1c33d868b0b42168c8e986e10dba0a0436a8d3d19ca316450945a383a207fa0d3c6db0dc20d8c1478d171a52333c1a281a707aa44443278cce834f0a3c68b8ccf068a168c69380a7088e066483786d31a3e013c0d3464f8dc21b7c0c4873518b9168e369919a86a710ec2238d7e85a301ac07a86db0dc20d8c1ba828f0a66168c18383eb05a21b7c369805f09ba15c429d42d18e120b441838d3b19c60d141a94533852e01aa1f5c6df0da61b7436886d5007e00f48668c79086e247c49183e712350dd6147807518720a5c3274245a0b2339209ec3a90969047604b8733108e209429840f5851201ae03580f5197201d408f8c2e80d703d4658804d1986019c0358cbb196e047437086db0da21b541b18cad03260d14053813d04c2332c223821d2086091c32082450382413a09eccbb1962047409e83e90f2904f60538193043a01343688649052616ac8d040f581ea04f469f82cf80ea047c61e413d81ea01ac6a8813d036735643298d2e827b34bc66a8d0500ea30f40d98375027a0fac27a8cf103860b3c22185331a9d0b3e14982ce8a67063c02686d10c9216ac2558209193e1dec05988270e9603ba167cd1b014e063c0268063059e025a27ac04100bd0fae03a8c3d042a017c0208cf0859f1cc442a87770e5a218c3b180a7031e1b4c16784f486eb1b7c36986db0fb506ce66a818f0db61b841b180631aae111427b82931a5e029c02680970e6221543bb8d1b03660b3e02686d1054e44ca0d9cd1b1a5e013436986d10daa2c845bd822d043a410a07ac0f500d61b4c16781b31fa60dd41f590a700d603d416786d303663f4c29943fd9fa60ff21f5c3eb1a5916e636886d5060e16e21bac3751a9514ce1ba853307d513e627c8fc28a67047c1fec075213506ce16783fd00ea06ca1fec3fd059e01ac03a87030a663122381c68f0d0613dc3f487030bf9191603a8c371faa475a1fec2cf00d601d437086db06be0ff408f8c4287fb1b6c03586e106be0b3c07a80750e7e440c1ba83eb009a0ff408f80751faa1b4c4f2916120990ff622383eb0332018c08f80751faa312483180970e66211c412853687d701d408f8c3886eb01d482843538da61b4436a8b21164613dc3008d84859f1b6c370806b06c603d40cc806300ea1b4c1678c431a1634d46bc8cdb009a0d1405383751aee0fac034853b06a61da442387332226025a1f5ccdb0dc21b7c63581890e690dd666d819900c61b4c36a903b012e2dfc593872d0276218c3b181ae859f1b6c370806b06c603d403a86df0da60ff41ba82cf07d630c401e8cd30a7613642b8812700ea30c426c86830d1a33da1f5c19900c61b4c1a280a707d63454884853b06a61da44238733012e012c85f84ab192d0fae05383450332018c369804d07d6111c0d3c1a7012d13d61a9853a87d7013405383450332018c369853b06a61d9c3b48855108e1d1c399809708861c2c05989aa86a714f40da42cf8a56066403186e10dbe1b4c0c4853b0a7a0d4c6668ce522ee315c026809d012e0b3c3988c9310aa12ac3ef90b519b10d4e0cc8063068a029c1f58c5b02be21dc1a943eb8332018c026835302be31cc22382cf012e314439884f521c50d4e36986d106a50dd636d86e100d60d8c07a83eb0c8a1dcc1ba87511a251dce36d86e106c61a3c341877319c50dd601e86db0dc20d8c3c3819900c6029c0268447012e1cc442a87df0db61b841b187510f7e049c1ba47bf888e013485a8d6e8f0f361427b87948c8b01d43698c311faa46721f5c6db0dc20d8c36f818907d6191437086df03120fac67184f7236e1fa408c8c788c8b0d143a8873518e10dd636d86e106c61b7c2b683750c8a33921bac34506ea1d4432a8d7c86eb1b4c6bf83751b090fae03a8c3107d631221fec6db0dc20d8c03a86df0da630e467d8cd107fa34f43a88d3b0f0e00f429d84d90ae2049c341868d096a01d461c810d1a591e1e026819900c6318404d80970e6221543ef82cf193612ac85c47518d1e1a0c3b9473f80d603d414d473582be24da327c0750da21b546258c371862180418390e8836706cc62140f5852603d2093c3d500bd03d6035807501ea310c09381b3823e3512093cd21060e34d437086db06c6336c1a28126827b1a2c34186d107aa23d2093c6d5164d03d6035813d01ea06cc093884b0da6) (ReplayFast.packedGroup 6 0xc22280c6cd0a0113f636684fc861b1b3c186430b8d9e0c2a244c69d091108ce0328232828b018c0a242458d4209123b4c85d10a5073e42e81ce8ec321743d5475f90ba20d2327c86b0c9d1d46435878a8c2f215430b474f90aa203a3a4c8550ee11cf642a873c8e8f218c8d2461390c6184a3a1c8630fcd1cfe3e787cc8e6b1f3c3dc47338f9e1e92398c7cf0f251cbe3e787608e5b20c441747239062206a38ec831100d1c2e41887f08e1320c43af4705909a210a381c84d0fdd1c0642688368c3321d430c46ff90ea20fa37dc7c310511b663e188128d8f1f0c3fe46c58f861f62361c84710491b0642388108d7f211c3b4461590ca1852347c8650fa51a36432876e8cf721cc36c467790e21b62327c8690db1191643786d88c8721b436c4619909e19da0e7c76d039d005e38280168c2f1c0400b46158dfe005a309c6fb002d0cce18381990665184602690488bff02cc025909485cf063c17345fd8d3e44ba2dcc6b1205916d635086c68b531a847f045a78d423f8a2d2c6d10c250c6636a83188b471a8435f44958d4a1252287c6d30a1d168636886168a231b4c28845138da6144a286c6d30a1914ce35185a08a2b1a8c2d4449b8d46169224cc6a30b4d125e352849a89271a9424b43fd8d4a124a1f5c6a509310fa6368861486eb1b4430c43658da218421afc6a10d810d7635086c486b31a84361431f8daa0c7a18dc6d506350c5e36a831686a71b4c28a42e780c602c40ae813e85af163c01242d18df21bc2167c7a104c321343c74185814643ba0c1c1850dde060a122c4db1fd108be05383450551080e3cb8780835f18ec21741a78a7611dc2894111904e1f0207ac199060e412419c877710aa1ef2077c3650dce0d7204bc19d20cd01d6431874e80d701d46a2806b00ea34fa035c06b040601d4099868f0d060bc41ac8097051e0a5c088409780d604cc3478683040601d417883590db603d4370835f01de025c36990770dbe1b74346822f04c210d47e9864281df01d469f806b01ea01d429980ef02661a3c341820305e20d6436d86e106be091481885a304061a2c341801f0172084c095829707d6017a077c06b0b4601d410186df0da61b7436a8159017204ac02f83d9085d01d607a806b00ea03bc08f8c43187a025e033907902da056c83b820300ea1b4c61c8c2d20c630a4615804b033a00c40d3806f0e4621943978911012e31142228fd31891069e03a8247049644ac61b40ef80ea069c0778c3d024a35540358133228e335407a8d2f014e35440338075187a168c0c8804b20f2056c16b8d5300be0f541d783531a9a353c04b836d210903be07a806b00ea03bc6218d3519b6046405383450406328c64380af0096336c88d837481df03d40d3828f0db61b841b1806b059e0464092806b01ea1b6c3708363051e0b3c0d7819d0096168c36986d502b202b402f83af06a60b9c0778749108e1ccc3f082d107aa335c66c836d07350d4e14b835307aa41c2173c06b20f2056c07a86db0dc20d8c14782cf035e0674025806705ce029c1a2907a85cf01ac2d1805f009603d4147820302661a0c3468c81052e0b9c1ac82cd03661d2425a884707aa1ccc16841af80ce03d436d86e106c601ac1018c9319360d141f481af052e47321f4c28f0da222ac14b871c859f080c03a8c3921ee30b4618819d068a0b3c61580af00ea080c616804b06eb320c83c42cf80ea30dc61c86e10dba44946148281049628920d3c0f500d6080c0998075059e451c61e8d511a5e168c09290790d1a355466a8075187a06440d3868302b6017c16b83fd1aa50b5e05380671222151483f872c859f01ac101868f0d060bdc36d86e101ea0d8c03a86df0cf61a341678c431a1634d466d8ca302320b4c1a28c87024a12546ba8ce715d50b3e03580f504061a3c34182f70db61b841b182cf024a19ec1ba42d180ce1d0c04b8d37014e33720d7c2031926326c0c980a7068a025c39688630ec606bc0ad9078859f17f4099835907d2019c10181a700ea1b4c36a8c35187243dc6168c3105a606741a280970e5a1cc443188550ec61d1c0d98c2b017245240ab41b3815e03b207ac289050e01ac07a82030d1e1a0c17b807503661b4c36a8159015a006400f907920ee04cc1ac82030dbe19ec34586830dba0b3c299805f036e08bc14685b507aa168421b85c505ae08041688a8919ea35e463590ed049a282a2dac1a70dbe1b7421a82d11a4235e46518d7318d601940ce80ed0882027c850426184c217f2117c22f193914ce03a8c3a859f047c03a8c43186e18041468c4a81eb01ac07a8d51050e04cc101868f0d060bdc1ac8d1b0c020a346ac4245859e17f2088cd190c02352a07ac28700d6080c347868305ee03d42d1805f051a04cc1ac86e10d161b6c346824506c214cc0f0811107aa0f640958381017200922d1c03f0b69044610186e10dba0ab41419125022114ce36986d5225214ca122c0f50232049412285a30b6b1b8436f86d30daa45622d1c2030d061a3402f83fd87aa12d216bc5b51a3d0b462fe871d07ce0b44580424581ea046409983590f5e0b5c12243758d7e0c0216bc11904060442122c6e10dbe0ff2088c1a700d20914685911b1a4204446bc8cf50392019488985b105ad09160d380670e3a0d4c0ce85a30c02323c12280af06e9168e0ce8cf9199e)) (q (ReplayFast.packedGroup 6 0x34560d181649a270b1c688c73310c21af2687c0c91861342e27083fc9a131c043d04d0785620b1a682c6b50279315628f8c5499f7402c2fe4cf99fd617f2618c699097e19dc321871d186133de1f3860299eb0f9c27d4cf388da122a678c3e70c1133a624582c719cf1ccc4044ce588ea144a671c52b09f9338617f8cc499bb160434b470f8c8a1c3c32e4cdb8d9e193a388c6ab0e21336631386768e230b6c35e871110c1335e42f8fb099ab0acc80a4cd388ee144a668c02900aa44743b847b98d560ad416387b905b5333e29181b90311333635582b5065e4082662c6b106b130ce6198642997b31642444cbb8d6232e626f86f506b132de0b08e3e995f3a3477281611cc532b61e482250b36270212ad17d20ca03b20efc69f0f3a193c12a82ca83bb07740ef86969957021419580829953019c2228746994f102c20a8e64994b09940424ca388da13f2650c5770b3d327e81b8fb0993b0a8c7e6496592ca0e6a1bac3750c660ffa64dc4c90db21c7a64cc4f707d91ca6125806f0e5233b264bc60107dd32563aa872700e1324e2368fc899231cb433b4c8f814a10ec64247fd80721ff2646cffb1ffa322e31985a49913121c262473b878e121c02a873b01b1321e1b686150e2d321602590688f83065c3e08753027d320e0e2824d19d9080e154820319d9320622585af073931f61968229062d31ee80587c898f30cec15b831698ef14a403f818c98eb31cc4c785e3159131ce2f585df131531c627785230ad531be28f83fc98db02e40a84c67988a0ff2631c47507f931862718c5698bb0ddc1d64c5b85621ccc1624c598e3a19da62bc51908ea125262ac473099a1252628c06100ca308a303c62310ce1bfc3034c4b8d720bc2624c4730925311e32287050c113116348853298870fe449647b38f66402c8a14c41847e0c721b0c1bb06c130fe28d83f90a1930e628e8c38987b1c2433b4c3b8d7203ec26984b2987305342874c378e3a217c35e4c35902e30ce401848a9863216c24586670d7930be22b8627083530b62c38585004930ae0a68c2988ee143a613c3230de13096878834898470a8c12d4bfb81a605a25bdc7f30e6209725bcc7050c892dce11f85a496db19ec33186bc96bb219c15990fd06192d2e11f831696931c0c40c4b3785660c32571c06700c22b8a59ac06700ca2a22595d0370d792b8e22b841a95bb018c0308ad98356059a544c5770c11291e23685008ebb1c0c3ae4a1f80ce111c3a34a1b8dda1bbc2174a198a36144a50bc307067128560238200942728540cb8a12942b2854750819f1dd528560ce819903423a92509c19b03323ae2505c39d05aa015a0d9c0310096026c50581b320961c82505c16300dd278601780a3044e0f2402b49b98a4606324d5c02f076e0e744b2c2d500a9254e01e8082927302fc0a8456f8c7610da283c5071f6d15a62b786e50ad1213e037884f0361169e2d385b5037d24b623b85170a721432494c4a10261248e05c816d02a12136318884c923305440aa80c50a190b5e2c882d692230dec1bc869691ef011413a817a86b7416c104417b82fa05ec1abc35b06ae1bc20bdc17b0abe0ab403f84668fcf11cc1fe427584ea1f9a47ac46d09f523ce29e8468915710fc3a348a380520f0c20a889d80aa21de88e807090eb18cc2d04873a03e0d1a438d04b20f921be2c1853290db15640df486b860e01d43bf8869002208d2434c307033204fa432c4cf10c711cc389485d8a8a117242ac36b0735214e0d88071109f43ac3b2484d8b061682425c73d0e49211e7d2844d1f45210e03a8140907f0acc1844837882a01c241ac02900a520c638a882fa09609fa414c2c50f3a1f1c1a348278a8a06c2412d10b20d6083240dcfef002d204e13c82770de106060c0842b0105204687e8866901f1d1c83e41f58b3607d2403c55308d11ff624380d88feb40040fd47f1a21645b40a047bd8f7a016a3f7c6190f351fa614c83e88fcf10b4042427f832e02cc885427b84fe1bb413d47df8fea11723edcfef22151f6631986f08fa73fb42cf47cd80de1f3439247cf8dfa016a3e6c6fd00a51f0e31a82808f83428c88547bf8cf61cfc1a445ff80a641942ff47bd8e2a412c88547b98f4e1e6a3d7c6770e5a151a3d5c70b0ced1e9635c82f68f2f184417ac7791fde17fa176c2ed0d120bd23cad0c10739024e030809288e30134827446f88de11c2383c04f0e0d12c625884b281eb013407a479380ca40d23c7c0a523190fce03383f28f17018489c47878d423fa23c0c6a11fed1dee36a8ffe836706440d94777832246f23b9c19123011dc603092028edf1b3c87f40578092015a029c04900a50166024805880ab012402a405b8092016a303c6cb0c0d182636586088c0b1b2c30246038d96180a27fc6cd09fd13ee36684fa8b3f1a6c2cf413f80c604fa103c04d040d01ce030807280ef018403b423180ca08c20a0c0630281051e0318146873f013c1cf439d809e0e72037c06100dd0fbe03383ee8737013c1cd43a3809e0e8a1d0c04f0741050e0318142841b01341064209809a0822105c04d041503c602580f081e7012c07940ed809603b21f6c06707d901c603080708edb115c7d642c98d3e0b22163c69f058d0b2e34f82ca891f1a74247448d8d3a1232245c69d09150b1634f82c4846b019411a43098d9e) (q (ReplayFast.packedGroup 6 0x96c295887d0d3e186c031806700c21e2431a88b9111619144338703201e2b8c20e84ff11220e2c46284d9219622ea445c63500c6018403286cd0d9e2314453814d196609b4629478984b6236c457825b0a5621f434f861b00c6019c030878918a2224c445864510ce1c0c8078ae3083a13fc448838b111e223426690ca911718c430d86cd0d9e2214447814d11151e26295869f0c36018c03387890e620984807867b16f213fc44288c7115b0534454488580c6019c0328cc10c1a32ca3aec89b110a1d74464825b10fa1bac371861b00ce018445687f30e061cc446848ad95c6106c46588908ebb21f437586e30c36019c03088ad0eba232c20d475d8eba18c431a861b10f122b63ae86310c6a096c43e861b11222b8c43cc7f30e6222923aec25b10fa186c43c88ad213e2244571875d15b9427e43e86eb0dc6186c031806700c213642b3856b089e068c20d875d02cd23263758c2b10fa1a7c30d806700c223248688645213e433a868c6cd118d427e12d88910dd61b8c465c44f09b2159a464c25b10fa186c57187f30e061cc446486351195232634f88c50d9a1912442c89b04b621f430d88c911222b8c3f987311109232e30d88ca91a3186c5bc88d10c6a229a5bcc69f0d9e1912468c69f0c36191436788a70c62222a442c25b0c362214465c8db0c6222960308065112e225446a488b80c2019445288951115221612d86351172178c44248c98dd61b8c460c4d9037a15aa44ac1f104b9224e45c88930c62225245cc6390c6a2342448c87d0dd6186c033806100ca232c31a8631112223240f8825d0f1a1e243c8900b201e1c2c20e838b117223041f580c905952306031806708d611d428088c0966b053484f425b8c3621f412d8b79166a225c31c88d496f3186c36586078d3e2de212dc6cb0d3e019c032860700ce01840328fbd04b6195432290cf8e06106a43ec87d0c6e22d2440cfbd04b521f646a90cf10fa18ec2f18880a19f186c032806103e20974866c78d20161cc434f82c50cde19ea43ec5e310f90bbe15b82eea19711d463750c789ba12da862c48701b5430600f8019040125968698001001e259285fc1d1042542f634985c8a177160c318849886eb0dd42d250b98d2a0bca505c36b073d08be124822e8e0f282c38350b78392083285ac04701d142ce1c58ca0a0e318743138625178932de8388cb71d9142c628f8494a14f178485350af8bc2175c2f48c10a15b2eac3208baea15717542f589c2a153429c5d285eb1381429e2f685e913e12ea62e785e10bbe2ea25d1cba50baa2e8a3e6c0290f99429683580f2a143074c0ff509f88ea143a84dc09f0882024a84cc58d0049425e1b6840b07d91f3604c87cc9f6f05b47db50958d6a170a845c23f04f9421e1588fc2a10b16ec10450838a52063283fc16f010541f60b78152a0f711b4244503b806240ea648cc910a9941de28481528ac315742b0506f832241ba839c1fb093115862b086f0a0e3058c0ae8e36a0df029c642506d869a153439687caa0d30644831c0af221541760cf910aa0b70a8c1a6505984363322828c6250cf5413e28d8434a09b058c04d8070a09300c40b080d8a0870364820c73d0ea540ee0b18852a0731044038484b8062026c42550358a661a441f5502f88e60faa816c2d30ee501ce1278072a04314c437d874ca03f1ccc1655001a2161d3437d85349fff1a5434484b888e307242384ff787763e726f5c3b9076637aa7fac47318dd3fa630e8fea9a23053415b8318839b34448a141cb839a072c30c4fe38fc2430c7f790c90016442a7f0c58109313f6634886850969172e284853a8b8f172c34285c69faf149424b484b82c6212a7eac63b00fe10e27e5c37307d93eb60cb90409f4b21643ce82c49e2b07bc2fe484b80e2212c06c4a0b802a00145054d83864a360a77dc02f00aa3bae1c88eb98d1e1c5a752c71521120e6a17dc6b305f632e26dec6390de120a615888289b5f1e743e38d99854e0d324d5c36b1355342668482c49b0b1a3c1c74c77865631da6c1c51d029a061a6c0c79d058d35fe6d6821d1b5d35f610f82271df535e66cc821f1d0535de67391429aeb3c5410f8dbc9ae7086c10b8f1c8f1700bc1db878a9ae318e428a42e58e361f841dd82e49adf3f4435c89108e0f1c1c1044d6b832e066481041e18d221a540f04d6986d60ecc1cd4d67838608226b2c43b08160fb41c78d638faa1faa6b0c0b102c20502394c3070496358409f800300221ca26b0c7570eaa45a43938793000a01ba6aec3251f95356e23c837f0d2d35662848ffc9aaf06740764d55832e02cc0ae87f09aa7011c24c4d518e0a206263cc32118f1205640a81669a9f11cc6a6c6b90d2d352e37b8ff49a2f03ec35c8d171a9133a6333866919d115b6291856c9a9311dc2868c5d097104de14c8136890b19c4242859e9a8f1bb43758189030e010c0424d458b0621341b2c29306c9350e1fc84369a7f16042994d3d8b0608e42d24d3b8c8a1c0c20f476d8f561db269cc6410af2180a69bc32b0c7601fc1404d3583c633e634f8cf89a67371479b83b71e7134c67958f3b0c023d0a697c5811a5b0ea42e44d2983c6349634f8d249a4f03241644d258c86402c162435b86b6015a691c6ad0af23f0a68fcc910a91347626b8cc49a37117c2b84d19834604aa68bc4dd0965) (ReplayFast.packedGroup 6 0x2bc28f9d1e5062d025e16980a3012d47c635586a9162941ce011801d0b0a41ca547c45708b62a3a55cc6cd0d962ae2884c6992211260e2f485eb130547be2f48a94954b18bc55251eba3ca0c628f3c32523ca00940a4877aa3cb0af415f8024991f019c64750158d3e40528f1c6cb193947861518a5896db1b343658bfe90c321845b651df8cde19a487b51dd880e10da8edc0d920c206c28ecc867201e3eea8ebc4570f5d47560648d1ca3a745c487b4cb5996a13f28d5c61d235547468e886210c4628ea8e8ca590c5e2f4251cc61d1471473e274849685df1ae417749cb8562272c8e6c1eb0589472e89f8532a393149c8e3c4732325471631b8d3ea3871a8c31b8d5ca31308a48c451c183ae07ea1a5c32d03460d2a8dfc6cd180146f606481a3030d44f6064913ca37707ac89451b98d5643da8a7c6cd229d46de32791b58f8e0d328d9c1ab232a05aa8d7c2a30cb946b688f896ca35718a452c5179a2f2061a8d4c6950ef5469631b8498a347093c16551a18a32467e23a919d89a60ff251cc6270c5228e28cdc6ab162d347668e86630cde344a8ccc1ab0a91465e52d862d182d465634f875b0e5e402c33d866f058d464e26883fca32307c4890518f83e207bc4bc4d1d8d3234728c6c69916554626196831aa3071a4c18b5003a0061af28c0c5e711e145ee28c8c62a2f303246834d1da1ee190c3348d1ca2ef43dc3548968a2e31aa45e7516f81920faa8b6c2b7067e0c5a890c69f224145ae35086d5056e1acc34b51678d962f845dc8bed1736188435484c321ed45961be91649863034c618516589be12ba8b0c62b071632f26aec6d51ab9456e0d18568a2b3188c33b51578d5243da8a8c385097a453e2368cbc951308a4544514983de25ea8a3c6cb224d45060f78970a27f1a4c3bd513989be1e1a66ec6b919b932f634e8cbca0df02bc8374fa59f4a3ec233fc6d5064a053433f4d158e12345289bc6b901f612ca89ac2cb058e19d42cd848ca2671ad41d484aea25f12fc87b512d83e244a615882c4a24f0e2c310869d0cee190c659870b0ebe10741268b348fe7147419287f2a03f407c33d5125a23e3022891c1f1059528de30f8a369403188c3108a008cff143c33f86f0a243316c33d4bc586420adc19d831894a32944316862b14712946528862f178928de3118621146d09767de825ca23f12fc88dc0d3197544660228082a22f0ac4883511383561efa886c83910761ccc38e910d0591443e14e827c99d312fc65dcce91975443633a848ca2131b2c5548a6d0c42327a883c1e30589440e23f814f0a1d44060348284a1ff1e8c399871d0cf619b424650fb996a123287bc69f1655316662c848ea1eb0ddc20050f3826613fa7d2c2b11f49309e36a8c2695c3450c16382b115c143c634c869b159143be491856aa1db04cc59b50e981920b1a873c1a30691439635086f30de1438e8ab86bca1c304cc0d181889513187c54450d781f6431a869c69f19663062867c5e713f9432e35a85cc99ab1b3c43ec69f19a9198638e88388cbf21f432f86610c123544280487d90ce311c807887ca18b101c1bf85328fdf0ac43f78d06a16702fc0a9509f897e2caa65dc6bd10b21e744008cbaa12f19d4245508b83c6126282ac45f0acd41360d5816a9997332c245504998b2123281dd00b0595405e15388f09c67034c7195011804a0afc7eac47b0d2d3ede2368a472022122207bc69101ed38ce0d58d071acb31ec1a64d4f803a08026a2c6af0b89350e59b90170bf934f632c834c984b30947d84d3983f2126268ed00b058d345e34c869d1561342e339830c988f1b2c6234ccb99ce0b2a661c69b196533060d58164997f02e40744cb38d96187c6594cbb891632d633a82c696bb1b3c5ae4cb38aee311a658c6251829328625e84bf153531c63658ad0958f189430e8ac6909f026c4274c6980724312629c09b20750b9605282e498a30db46b24c2b88ee345a5bdc0a103612de626987e6966b187c8594ae38c6a422a468c0b1209101ce019807291971bb46a248c98a36350a462c6a51a9d230e0dc8c70906f027c41b47c181661f02451c09f114522ee28f8d0a90f3147443c48b98a322cd245bc43b212d22b6018904c914f14a47ea48a58c6a34f2449c61f1941224630e8d388ee31474615468381321dc2283c0630da21b4c0338cc31ff632fc0328cb5051e32c41498ccb0d161a0c283488f8de63472446c2ff19750606021818091170214442c01d08011c1e2dd870690fb19c42804879829a14423f9c14d0a1e1eae34a8ff88f13133c3f3475d80c6019459b45078b76173446b425b9136222c44d887d0c36019c03080650c6a18c412d86cd0eba223c461878903e20e2c12e850708391d7644d875d04b62214367863510fa102403380610a1222b40438c688f1318c431a861b00c2019444788c3116e07c45bd87888a0f1cc43f9425b91361a7c30d87ab0c361b8c375889b10fa1d74283806100ce096c57188910836113c0de87ac8f13019c030861b10fa106c227825b15c6224431a86eb0dc6018c03284cd0ae2125c637905508ea3edc719860d1c5d141e34f861b115e222c31a85070cf61cc462888968a0f186c43e8789111618d431886eb00c6019c03088850a0e21e420e88a50f221c2443d88d502d20e2c06483eb117d222e12d88da8f13)))) (q (q (ReplayFast.packedGroup 6 0x14ac2bf8c0f0f821a7c51c8325029a147433b870b17aa115c80d81a3031211dc034851307c6106a2bfc0cd0afe1dc4295915f0c260c940a68bc50d3e28e428e879f0cca12fc44286cb1a3e227e0d18d0f030d221625f8325029a2f1428e919b162e0ac489e8d128ccb1a7c5dc8bef0d96190c805845720362c240d191788c270c94066814d22be28e42bf8bc50d3e44fc60686cb0c86402c58881cb8562072a2bfc69f0afe1994309486185620d348de90148ccb457c06687710f821a8c19286d50a3a1be4378814d0a5647445ea84570cca406a3e0c6cb183d1eae192814d0ed30adc3bd4613981e15fe19280cd029a44fc28e915f0f3e1a8c36a857f0df21bc43b48a390f560cb43098a390d3e29145f791e316ed1eae192851d029a0c6434a851321ea22142338d4709ba486408983dc8ed3053434f8a4b1702303452786cb0546193c3e3834d0ccb068c6a3457f819a0c940a6913f22be15fc5df8a390c2712fc34f91df10c21ccc0e5457f8f3e459a066c0cd157a03342bf8ad28bb716043e0457fa2be03343cf8ac515a22acc25f857f056e44222bfc79f22be033468b8a0115662ae433b8723153d08ae35a8d2c819b457c2ed80cd0456300a2bec29721290e36158901487071da4651422b84561a7c5b691d10cee11b43918325183e484c0998a0d055e0adc5ea8fc90a562c6426e8d230f563072115c79f17e103368af80cd17ee08ac51c84bf0d3e46fc321900b070619a43548bfd0b02072a1c1d1bf21ed08ae3cf8bd8819b457c2ed80cd0cc9073e30987d107210336066857c83972ed4162413f8b02126a066c4bf08da1b3434f832502b60c0c4668a090cee219c32191b9229e280c38e8723071a0e0c24580cd146604cc0318a0d055e284444f8b171f9214ac297813f09ba1d4c3d5861723e2079c2bf822b0396073a519c46d1f762c5a504c6cd1411280e25f86cd23722c02466c4bf119a28e44e5c2b708da1b3434f86a30daa19dc8a7871d0e46122c0648a0d0266291c6518411081614ac64880fb09ba068c8638129075201746b780851cd9233651c82b70d9a1a7c33b8723141a04cc25f86cd1946474c29583a921ad1f061d490948f5744fc1d486b50b9212bc14787aa8afb303452586cd1406272c34f86cd0cee1c8c2368fbb00c6190c80588670f4e056c18187c1119a2c4415886ab05ba0b1480a81cb006e15f24e5c69f1496190c8058a3513962bea501c2b70d9a1a7c52586770e4630342368a0317852836192877a8ed315041a646658f3e28cc366869f0cca291458482b10c86402c16281eb13bd19963b4879f14661b3434f8325056e2fbc1f386770e46199425d8a0308d644dc3bd852b21e5280e1928a031f75199634f86cd0cee1c8c1f3866502662bf47dd4665856e1a7c7fc822921ee199462347698f3e2ee23aac79f17c115f63668fc90ed23eec0cd857d01621d522edd15f141a28043cf8a910bb62a545318aa715362ac455d8acf08da0f9c61b4a63941a457c3cf85db152a28045488ab91a2e29945318c9f14cd298e5008ab91a2e298c5358c9f14c129ae2368385186e41ec1f3871d19ae29aa550c46d243630da531ca01193e298a532ca0d22be1e7c2ed8a0115222ae468b90371f62299254aca9115422a545348ac315562adc55a4a0d8bb6457c5064fc5897a30de1c28453091210643818804976b078c24d4afd8cce43da504c61b14121aac57e4ab7870a1aac61b4a0d8f3e2adc5da8a0d23a2300c5ea8bb1097a485a506ca391f892826504862f0c42283257ec46d0d3e0ac435e88590f3a214416285732115282657e862314113f1625f91bf23722c3425f91b9229e2c041c28af8976b1e7c55b8a4b176930de61b907a976b48246074755827e1d5400b4ab797c228cc5f89201237e29068dc8b08946728cc3178621148128ce5da862314652a967e28ca28bb71e7c84f8a9122be485468b8a0115720adc36a86770e462a7c2ed8aba953f0c9490e8a0382661dea2edca9f15260e142ed8cbd24222ada500ca01154a280a90eca471552486e1f38ad0a42f0e148a752158f3e2aca84fd15f213e4852177c2f905dd48563cf8bf1056e0c9490a828f242e1dea90cc0850315485e15b83130f4b03ec3d25215a3a21a7c5b686770e460adc7fc81331806484e5238bd507ce307a177cc79051e0cec177520f88da3eea5f9c6cd0d962fca84fd15f0f3e427c30d920f22cd48462358cdca41f46fc34f867b0e66482425f8b2b0cce19a43548cbd058a078c24d858122e20e145d551678bd22e6a66ec6a319b9427e8af9167237e1a7c51c867b0e6614540f182c5177e19a484f51bf8d9646fa904cba117ee4824260914ea41b218439982c50cde19a45954bbf93d617bc5d04a4b949618843118a3494972efc3178a4aa2cf1e7c299858122ce2fba904cbc3070a2e82903c5330a2a161c0fd515f864a457c89f85290c6e12643fa807b008e062a8afc14d23f2457a902d1e70a65480e2f585d513d147e62948637003a01ec8ee515fa3f2479c8af51fda3fa2f84900c4c3173547fe1508258a2bf18dc192849922be07ec15e8316961f2c3c25e8af6a3fb12fc2608ba0a3f70ac435582d8a3cf161c2c291e6a3f30cf437c91c299430a7c1a34a9195222a6c56184bd15612a468fc8ca109862a428fcca9509822aaa8fbcb030982) (ReplayFast.packedGroup 6 0x6b460f81ad1466038c440488587520f6a440ca3d0d361f04433900f0cf61cc41928ad3171a300c0f8888117aa14a4442813311b2291a442ca3d1ff208a444289fe81c706b434d8325029a14740718ff9148a08a452c8cb307c6334a071c51d029a0c9434a86890a26038c20090f5003a48640428189022e280a522c1ad0f821a6c51e867b0e6205341928ff9045229145678b89110a27ea522c14d064a3fe411481ad147a28cc066814d15a607c4869870f07c62f5423b8a188ea31d443e34a3d8c5a187c52c4a33835a2fc2508c6932129281e2f18978940308a47d548d384c208a412c41ad91a606b40668c0891031b2c44048d3835a178c4f540e38a3a053419283f501c506b644681ac883707c420d47018266061a20dd149140d06b60668325140246fc0d68701170a2fe43aa8bc9182e2b2c34f86450e06219c807864f0f8e0f9c52a86b108ae0a8c20d84df0f3e01a45f485a3069a483c37290e0910b07c414f825891030f9c8934701819a06b450088810d361d548df8701147a296c1f3876d0716472452247018e02178c4fe47018d3646fc3aa86450e0222140f885e313a22cd48e48a50910b2aa41f3914723922aca440c0cd140206b434d8755237e28cc524486188ae32420d6c885019a14a451a8409140246fc5c28bf90f3e0c941818c1714aa2b2c5f482a30d3e0d7c32787230f8e06b465181331422218458941ad8d3e193c3e3835f0e461c7423682a311aa234c297852d149e0d340d6854122ba122c84690eb05ce22b452386011101293e32787c7054612742a1834c94231ac415b82fd142128de32190151006425a1aec4db06b922160668a01146e22142f1897a910b1e7c26f869b0d6214a451a91bf0546293c33d88670e621ccc8078a5114ae07c47d5825f225208a40348a630266291c46c8885162d23661f182a30d3619ec398825f00d23eac30088d90939298e1928ff903160abc6934a578bc62642528c5e313bd293e34d91bf14672af40f8867b18b628ca525c64f0f8e416a51bc5e3137d28d630e919694672c3435982fd0bc20d742788b9c9413457461088b694030c940a6851d14021ac423b851321ea100400e9219010a137c0c48a0381fe12d2500c51d029a0c9423b8a1907ea1dec071c0e323c9272e17e835890771cc441d40e381c601ec0c548818546220244fc89f069123662278430913f31ec1634891820604240c34805948e354430147f58a4e0534672441987ce10623b4c3e7071641ec7db880502661c145448ff88eab28dc528470f8d961a747f68b348c2714ec25940cd819a053450180cd0c260c940a6913f0a3a1fd21afc6cb22b106960998ce2819b03340d28abc819b298c06681a50f3e2acc1af8a39237e0694192869d10ce403c90e824502661b8c8e545f188f21a5a2bfd05f0fb90d7e531835e893b0a8c3874383a01e13f21afc35f034a2aa21afc1a50f3e2b1455e8ab3081228041c1835f15310e0e25e8aa086bf0f9c2368fc5153906962bf888d0349072e35782ff197106963098325034a0534501877b0d12472c3718d4706be048c2d141a5a37e1d5434f86130f3e06941c1849d238a28e433d873303962c34524912903d627920e5c581237e28e4504869f0cf61ccc0e583e70eda126c0f1912915f20e1458441cb8d3e19ec39981cb16010e0e0d291bf0eaa1a7c309879f0be228e4327886710921bfc1c18a35113e1a7c51c86770e4619ec399864f0f8e0c942368769179e295c5c38b15241e0a8c099913f14651da634f88670dfe224415887689123219c37f8d230ed3224458043838f3e0c943b48133107a0e0a44fcbbb17fa29245bf84570c8246ba41ec6b3113d0e0e1c18b9d0bae2ff21c1d1bf147219dc3918383241e2f3c2eb8b928be347e431b920687072fb42eb8b9a834b46fc3aa869f0c261aec3cf83250b2a0e0c2d58581093a471451c864f0cf619dc3e388490e661c8c4e583af17de2e2c52d88d917a6300458b82a308ae44a432e8a33069a07ac2f88133035a069441e8a1f148d272e51c91bf14951276309858122d60adc3578325188a1b8c1af85a3093a172414782e3062d16b631b853287071e7c8df869f0706298c51c864f10922fbc5c58a5b17a6306c6008b170546115c356846d0cba16b484343838f3e46fc34f832514c628e43b4864f0cee04cc3e38723149e2fbc5c58a5b17a6300415183831395298e31b91f92409293e5d785d71835292e5f78bd3175e454460047f58ef61a5434485130802007490c87f509321b8c6a384df022a0d6251acbb917b22fb4448c3e7112128467fc828f20551d56309888d064a1d5489f869f1422292c5c08c0d149e1b2c327867b0f8e1ccc1518a330ed22c42519c2b122520d3416381e30346032424c86eb030d28463aa8a02941b19046054a038c6e0c948e547558c2622340a68bf302661a7c3cf8755149619dc3918c0d14062f82504cd3f0dc60912501cbc3241e2fda44fc4db11091d560a68bf30d3e1d54606861d0c9e19ec33b88490e621c8c0a691f90a5218dc0998b81149e2fdc15191e7148e0f8c44f8601119b422c7d5489f8c5218dc32e844f086a126403481e304bd221617e835c8c2715fc56986130f3e0c94066814d22be15fc68b851d0ee214ac6388a391566227c6388ab30ccb12fc68f4613958a15fe8af80cd0ee2)) (q (ReplayFast.packedGroup 6 0x7660ec8212a057067c831500d889235a2801c43d1ad13fb6221837307353f8e058818f028122761e3841111393f562a0819516f53f1605f90769f6f10940438083003a011457184008e7700ac39d434f86aa0d3c3784fad86d60ecc7a7c487071d3c861ec855308c53b0e2128e6d810600741ff4e018b0616926e9c457203535366a687c69ae7028c02b4d6b8e3601526b2c58916e51db6313876c9aa30cbc69e4d4d8f6234f26a3c0d31a0d34f6159830a9a5b068c25f90029a4f13a48bd4d23856a0cbc16c4b4b86462d2a68dcb73047e460a5b9c63516e50b9621e82e4940f01fc5034a598a422962340c51d0d01345e31d8d3895c70c8c5714073813a01ca464c6331191230e37988c29777145c5dd47ab8a3a1eaa5f6c63917d9343e34f90f08d671acc37982fd06b134260c78d6a8867012c7f1443188661bac21847958b761e548424ce5878600bc02a4ce38ef21c6c02980050411335e0318fac997301048134cb383be32ca129cd652285077e36b825303be46d2659c64f0c861f1c80591a30699316634e8c58993f034c8a1435989de0d62638c4d90ad1316e11b831a987340348a14c3789ca42c25e8c61d0c4e2f4210bcda71d9a3ba47698ea3042e423a07ec0fd1fb1302e07d913718031a546254bff8d0e1a240634729813a1ca25fec6930d0a0bc25fbc4d91fb12fce19481bb13712b3e236848c8d6f1adc2e44a89959e2a225f6c58703ee12625e9c14b01ba062a577caef17192f3e012814923d51f366ef8f210f9a085c79f45f18d7217c25dfc22d04b12eee29c8c28976b1b3c3658b62975b1b343678b4e97131ad47ea4b5d8da62d725b6c5850a652d7615c8b348f57052c3d54b3588ee3532595c287051a169241bc035106d2c3e3498532960f3d246fc821b1ec11806300823095fb0df41ff4acfa3ee130c567470d8e1a0b1257dc69f1a2d2bde07d8a9b052a312a578cedf068a3b2250bc0b110d2458c50b4aef96ca0cbc58c4adf80ce111c8374acf95de2bc425f8af6958700ac02a4abb8c5e097a55cc9a5136a0cbc4df4ab783d6350a533ca671b7635cc7894aa183d617f2513ca29097e289a526c69923e22caa15cc2b9156d28be5178a4d097a290a4e5c4771395299e5508a66956f0aec0124ab19ece38047c98f4f1d86089c55844898cce1222558c0a3211d2a8611082151b892a7e35c847b05761a5a535d1fd14d52a6e35c902a953303ec17647cd9bbe1f347314a958d3e2d72544cb0f160d29ae5d88bf1097a303a533cf2f1ae6374a4b2c04f12c9298e29190e4817b02ec05e86968eab1d54797821f1ba5281e294856e93971474286438188f20e02440c2b305622b7a3d6cd3d0a951eae23f850e8ee303ec25a4755843a089c6e247238efe1d8a19dc5830c6a14ca0d2c6350da2148c6a540ef81de0cec3b840ef81de12ec3aa85df0ee203bc06681a5140e1ae425d86f31395069644080ef0ee228d435c84bb056e03345318a67171a1eac8df869b0cf61cfc33b872308da0adc0668325054617843d681a494c712ec37985a29103298c5f841a5868e0d3419681a3063206942b447718bbe28d44408a5d0f821a6c3b84a3d85861232440c0cd0de603bc25d87868fcf1ad42e24755819a148c3f34681829a144a077c79f01dd15b62f08a9a8677033437b81bb064a0cec8a244d589aa2212077c5df01dd0d9e3658bee86bf0e2c1b340ef81de1d5451e8681019a148c19286d506be18f4378856d17e2300c8a7876987162f522b6c0cd0d2a148c192814d1872144c2ad840103120074042435f819a0d7c5b68a3d056e1a0434d8523064a1b543b48c0308da453c33b83890e3a1c8c24580c90372061c841813309fa291c29583e30ada1b8c21787ad88be2ec22b6c5230de210b42b647718cf61ccc440476996da28f45218ab123222c1a3aac0cd09ae1bcc34485a2835b07c48a040ef8d36033407781ad06be1dc45b6876917a22ffc1c5907b10061d54321476981de06b43b880cd06be0c943b4477181de06b45f8435f8a721dc20d6c0cd0a460c9436a863d21c903be53180ef019a06b422f85e1176106b606686f70376148c3d640ef8f8228f434d80cd0a4603bc5f8835f17122ffc23686430c9e219c8a788030f8e403c1c4848b175a032426a845f14d647840d64a6b88da148c09984fd148e14ac1f1856902de10c21afcbf114ce11b41af4a6781de300a532c5230de6135c0dc857094c7033446cc6f30d62135c2d1476998061da45ea43838706219a1afca5d171a1f0451e869b019a148c15180ef18060d7c327871d0e461f1c24580c9035a04cc28088d903e22b4a3fbcc210fed13ae35784ea94b7068c8db44eb8de613ac2d14a598de613ac68d436787122e421a5c45f06cd06b619283190696061a071cd511f7503360d680cd181203340d68c170f3e038c0d680cd14b6296434c8acb14aa48340f589f294b7188c52a4a59897e2fa252bcc7d068d293e25f8ab294931b2c8ec4a458d6a1a5c519c58b21311ffe3ff848a9407342444941ad8f3e06b2071c79f01c503be19280ee835b177c071c1ad019a30640d680e314b903be0a6877a81c7038c0d68a3d0d361f0456981f10cf61cc439981b722522c6463c833b05f208a4077829d04b1038e0d68a5d035a28f434d87c10cf61ccc07182b711032b4c8968b1881c7) (q (ReplayFast.packedGroup 6 0x146c28745bd8b7a170434b49c388824322479c21b1ae50ef61448e0a800749140018e172492381c1de89c31c1e029c8bc8299052e0a4c7098e0b1c1a064c1a28ced0b66436c3bc86bf11e606d28bcce0f0ca638824e1ce1705120a3470585b30b8e33b44e1443388660e6a001d179075a000c70584f503870a3c144813f243a492a001d2491c0e000c70d926724d2070c02f5269875a16ac2558e0303224294709925d08e20a4470652678006386c9248e070956380c0c883ad0b5611047108ced2482429616990a5041533b610c8cec8007492470384ab1c0606441d685ab0006388414c8e1305a603cc149874b1c1a085682990b6800749247038e03032208540015265a47e380a92ec0a501524972931c3b110a949868be8e1486b7087c1ad525f814e028c92ece072492361a92dc0a3228140de1e780a5087e40da92cc43b24af0db41f75255887a1fe48618d68a4a70f548bc8fd0a4a3194470d51458ca6383a6b3c77d0fca282a412c3d51c351e5632d8e1a8d1b0f2470a400d833a012c169800d21924274882801104190036005800d10490bd6144828b1c16384c0e482d305ea0832175ce210882112c22684471c36385c70f8e1907560ea4346858905d60dd2346c3a91ff60bae29c846883e706440c98e0305d6384a001c795000616c46b340038eea1de486e868d1fde03cc88582d3000602cc70984f505223824706828b03e6383a6b3cd6719db13d470447db99da38523cac3af07aa385c70a836b089633b43ca87e100221f6a10ace030322385410a83d51c2e08748a242159c2a017c27a81c31c12385c10a914599da383c3f0828b1fde451470941c38082382410a8e0f247e380c708811f1c0e06440e1801d05160eb470985ab05a64294106524f80ca4322926c1091c21492e7068e091c1e09ec124822312e5492608f8e10a48f0db470a447180ca11c2922ce1d024a38426e1c5091ff50d6e2d8835b1b85490e70184ab1c3d490614c8e1286b70004006835aa11f423c7015083864a420a91fc10d1c214736329828b1c1d33b62dd836b08960e8a0f9c1c5049207cc67687b31a79331e66384b898f7328463d91cc9fef48fc7fb8deca47f0ec41db8dfaa47b07ac5654b87970e2d7c1978b14a4772c4c5c2832f16b548e65bb8b81097e2e32497c4bf150612fc069892ea46f2dd449a80d31515312e15c8c4aa46b1ae425952339fde005a640c36b190148c600e83aca30b1d1486e87929def447c4f34cd181323342741c04301d1370e10f91849b77109487a4dad990a10cc6d5c0130735363e6c7821f043236ea6c7cf13044a37126bfcd7f1b1e08746c54d7f843e089c7244d7d9afa35fa587cb0f03f910ae21584629b2f3bdc10f8daa986b089410c8dac89f711b461a84fa9af3365c6bc4db9818605426cbce83043a365a6dbcdc31e2236dc6e18f111b712e5e2cd8b96a45f2c245a2832f16ed370e11182250432370a6dbc21d1b6d48b63678b3294931884524522b835640a2914c4e91891489e30e8cb781a64052608ccb71821489669f86eb0f11311662288baa447147c2708496a36f1a648db4e83843e089c7414c9d8c523272788c21f044e089478852218d9e06ac8db521fa1863fb285ec68921794876704859b1c29486e0af81b0a433008423e81511431485e1919217047647ca90bc025029e47aa69cc6391a714856365861d231920ee316825f1076167a909c2990b49447688e8682a4230a3c3f3520d85121712904c4ab07b9481e4b181ef11e12b26564898f03da2812902c1ef11dd480633982c4a3fb44fc02a51f9814201528fbd089101547c62128464a3db43ac4564c53832a314a16ac2d500b1479e0ce906299cb029467251e3a1661dea7d9c95b01a62f7a33ec62b1a7519e635186a113ee19f433c83a91f653eb601c8fac866f044419b430d856608b418651e18b1216928efc0b920ed14163678fcc86fb0df42828406a3b708ec18e51d9808602228e9c6cd0c85472e31c8498a3930fe443c51c188ee2bf26cec197031e36728dec04901460c128dac02300360c948f942a9a282088415447718d721dc28d7c6a50da6146437851a3815e06448ed519b8a2e148c0a951978dd61bbc1404d6386da0fbc6b18390a32300f40425187808a021261dc47318753bae31b85148e0f112c3834057805e0db42088eeb0132015a691c6ad040a348a8c1d1830446086479751839e3a0874789465f8d96197a8bcc01d00bd304670e8e7902be39fa4fbc9ed182227c42e789f6a2cf27c44c781f112f1458e0f581ed159127b62f585df0baa27b28afc13b1549456602091c09823178c2ec8c10a28300b48a05151844e016a671c21b19c54526059814092330c4c48c514789e6054a154d18705513a860c98ea0a28b0b4c07951418442014a89fc71b0d82131289ec02900a9449e15a830aa21301940318e2e84070714124820286a306441a880ec8e571b1439550f7808208040fd90f38c7214ca878c32b0c6a298a413c0a9104d21761dc885c9c0318c470042dd8096013416e50e187f22862869c0fb025d0d76358835ca18f1a44289837f080142c634a86890965427e2988141211a208284cc3fb0a19425e2128466a027404c27e5087814602ac6d249cd8c3a189c4e65085848208dc066401786da00ec00b506f82e2054a81bc04923d9) (ReplayFast.packedGroup 6 0x1a5c2c485c08d1b011c022818a8b8730f481445bf8172054a2d9c043010504f626e813c8b630a341438374801b42bc00645af806a026c0af8c95028111c631a823f06460a0a1f9c69f1f990ef61de8d9707e6150c6ba43f39e32087c6e043bd986a089410c8dcd0a86372207ec0fd18590e7e1958186873b178c4f24041808e010409643618bd6279219cd0710f7d0cce22f8fde85eb1bdc194836085d73fdc1e18df484bb18bc036825c84af095c169c2cf058908be7f591ba842b18c4437420d81661fc2105c635047e1682104c3f910e9081e319863b019907ce34e8aa4838702e483740ed814e432202dc0a91155014e1b68c96801b2ea45d1400781da41948a040038a8614d2000c003001a00046c3925f0092016c1498e0d00ca001c86486fd040d001e02d80071c2e0a64709819d0342490a001c00d0386382c0008d870436497c00182151c260a4470681f31c42385401780530e2a42442d890da83e700340e18e0b24be00046c3821b000608549204003812a001c70b80011b0e00340e18e0b24be128c2558e1d1c3e113471083d105320ccc70987671c2204240018e06800f00046c382f5001a070c70580011b0e086c92f87071c420a4c2d98e0d21b61df484887e50e2a0e7c00388f283870a5c02dce210ca6003670783bd001a16c4175400d83860ef400082871c1a003486d90910e2a00046c3868d0002016c6c341c38002313c6c340018386385c0f98e0b0b66000471082091c1e087470a8293076a38346b390da8413000417541f3800231320e1c0011c420a3470792491c0e0a5c14982991c163834709821d0392070c2d58209220a1e641178e090cb6209427a41c3800238841468e0f24a61e52000c0010b5616bc70b925324a103d6918805e800303d470b844b1c2a0ed41b5839d0fc6414c0008e0b0386194c707923f1c060b4c1458e128387082c85b821d1c1a0a1c70740018002235c07a8e17089638541da836b073a1f9402792491c0e070c0f985c30e6d070e1478e0d051242fc707827b1c12088c1248974800303d431f80010b8e070c02081d1004a162c84a41c38c7e03d40e185c681eb000407a820d1c1e08741118e0b1c1201040e8802506f643da106c0f52492381c14382891c1a0a2c7058065039248fc709804d19da380c0c983d505a6386c106925d220a270a07ac0f51c16194c2df40f5a28a03d470f92491c0e065422682871c1a436c238877924ba1b0c70d83d5241611a207ad2491c0e03d40c991cd1c2503d68a282871c1a0a2c70980f505a6499207ad0db0ef245cc3ba8c21000203d419c8e050606056427985091c32111c92383f28eaf10f40c883b90eae003c6d647578772064421943338436497c3e742159c06067484742138b061262006cd870142381c9268e0324be383c1448e0b0516384c10f828d1c4216c404790a4800b065465440038a820d140da4001804203e470180011c2e0014702800d08961124221843d1c42387c70c8e1b0a120ffc7e985cb1c0e117c14b828d0532382c7078e13000640b46c3400d8426382c0008e1701f2380c10a83331c4216ec0068e1305160a447078e0d043a436c3be87e50fb508561098e0b0002385c07c8e03015a023c92f8e0f0eae0a3414380ed1c4238343a585bb04290cce1098e0b01f2380c05682990526384c706819d05a62c2a109c28f1c1a01941448e0f24be03e470182951c26067410942f5876e3852109c0ad1909001610980051c1d084e10982eb851a3882002d25f042638840028e0b01f204cc5ff8e03032e000470b80ad05320a4c7098e0d05a60c1c19982eb028e112421e84f31c3e386c29d847b2229084e8a280011c2e001470585bb01f2380c14382f51c1900162e1800519c6007c10982ea99c7000470b844b189b0a5c71045c3a4be16fe1448e0e85d703e47018063032e02b484e40058266000407c829717fe28442e18691018d00066268d87000216ac00280f91c0616fc70582d31c260bac047819f1c3e0a441458e0d1c1e072410d820921221c5402d849f1ae50bae07c8e03000a16fc70582d31c2631346c382eb000216ac14582911c1e383492f821b08e116fe00085bf051245e2626c0010752006402f42eb85d6313470942eb8002001407c8e0305a6382c2df828f05d53136000829105320baa3abc0f9189a380a000c0f91c0602b401083ad0eae386c1ea8d8700020254048910b20ca4982627c289043e382a000c00501f2380c0008e0f189b0a2c709828905a6382a000c021075a1d5c70d83d51b0e03e4701925f000206747098299239a38823abc6511c420a3432d8e0e800300841d683af01f2380c056910b190a3fbc0008d6a800b0064002875700be361a3abc7571c1e0084002847b075a03e470180ad1aae127c70f819f01da3fbc92f85ab01f2380c6278c4d19c6382c2de85bf01863884702844d19ad355e3ab8e0f24be38746ab8fef0e360f448a840059aae3fbc38d91691b0e001470582891c1e081e92f9260800b45a46c38d571fde1c6c3a59053075e0014103516987aa386c32d82078eae383a002c21b11e600141034d5781f2380c05680f08eaf03e470180ad051a0a2414582871c42382c7098e0d0b62355c83590b684270b3410943338eae04448b48753220a07241698793040e0a7c1994d7387a238722e0c4070802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f607e8b5c8bcb1794416889f0a72468426f832b15ae257a575c4770b1243846dc8b348bcb1794416889f065612ec29c852b2342189c19384df15c32f1c5e08945176e2dbc5538b91071230548cc45e5a342227c29c882d0c4e0cac4f385e515af11a480249e793162aa22f2c9410c3e17924a0cbe5159520b644f832b097614e429585492342189c19386ed09be250449589e7105a1604134482d905a17be47885ef127d20b64168aa396ee446c546482d95464664416885b0d7a1aa45d585ef13f12a8e562911b17c1279e19383230656468444f85390a562b4c4b789e716ca450c0698bf093cf1e8c3968c0f23322e32495cbd513ce24aa4a0c5490dd216144a08b3493cf14e429585330b0245c435e885f0e5a2f0c8cc894693172f0c4a3911f1771250634986ed0a65227e4a0889f0a9124ae5b58a7f223624aa4a0c54906560c8c37791a10c4e25024acc6e90dc216f417b43bd93160ef44f389f111d6447c4eb43bd877a301c4ac911b17b5262e55f83bd1315250623b850d185224e491a84df09762b5c1fc8625178e25045d9911b15452b5e26c895f8c4a18744af49b18bbe27ca4d6c9ad0c3e26c244fc6e906461bbc614832b1b722cd42c08c2a8a93227c25d91a106560c8c1938ae115d62b5c2a4832f122a48bc0698cbb09be2c622a4c89f09b21524575832b23422d4c5b8cbe1035625425a9c54915ae2bac191832b2342227c57084bb09e6137c5a980d3035632ec6074b53856625bc48a8cbb0e223ec46aa8cec8a930c8c19591a1113e2b8456b82b315d612ec23b86ef06921f1c3e5879d0f621cb41638d3d02662eec287852b0a922f84591c0d312b92bae1938aeb15192c0661c8c3c95d70c9c44f84df171a0c9c44f83230656468457084bb039a243c88d8aea839b1aac5ff81cc95c329ec25d84df168a2b84069892695c332ec5b24993924e2d1488f8b64913f4684313832b06460c9c57089931602354437386ef1c16084c30e889e963b18745a94b018dda2c7430e8e151645264e57083270c4e264c3768b710c3a38545c5499386460cac31391a10dde264c56b86ed15c20cbc5808d510a72187470a889e9aaf18744b64b01985204cc49c876f1fca422a56bcad715c12bb630e8ad095af187410a8ad0932729b419383230656189c8d08b010dce2bb456a8adb121a06ac88f8ae5048a2b5c25e845b1aae264a576c32706460cac31391a116022c24576891501a606ac12982a7134938562c183f917452c0658086ef0dce2c44705ce050a72159c22f8e0a95c34684313832b06460c9c5704b178876427244fcad1181a25b45b18b1717de0ac40d580d3065e227a6a8cbb9128e2aa459d8b0101a60ac419782c70f361e7487e87c71aa20d2409981ab17762f0a570c6250c3a2f245c2847717d2258c5ad8acb1626305c06990e115c204cc3cd90fd1aa1384e3128e118c3a305a179c5bd05e517962f28bae9c1f1bbc8cf4e0d8c4e18945e44e0b88ee30a449c84b085bf0b7c1a04e09a236245a60ad01d091d3016250893918512f965f4912512c5257e4af8ad1180a305488f8be494ef2eec29c90ee924329dc59f8b511242447c5ac4309a24e0c2413f906b21b535ce06f80e7004933860c78d7293871484670457b938615ea09ec6b502791c6601787188eaf02a43ab4e07832245d2702c3f524312efe3118bbe9c0701948de40ef8b2a03ba394c1990e5137d62218fca9be7102c92c432989d20ca22a7c43d24c510ae2a7842a9bd71b448784de9813244f26e6c15d1fc537260b685be9b8301848844bcf864a2f3a387c62b0e1d1276314849c9b7b0ddc8b24d978d3a43fa50bc199142d22563168894966b1b4c59a434b8a420d2a33fc51d0cfd361e810906283a707f410081d3232d35866b0904111a135d602390269ae7026c90d42e985c20ba44884d6b8a4215c4371842e9903142420343b5876a3202343c68721710bae1758ff7077e37aa175c2eb1ad60f1c1e08df29ad73e5c1e68de885d70bac7cc4d678a4218dc22f842e9abb45bc68e457b8af603326abc2a720d915ee31d8d5c839f15d42bd81ce99db21643d891268653039c24942f58dee0ca483a82f4870704ec1c1470181921c02671c3a90d6a11cc2574ce189da4152654c4e51fe9326631d8c26992f18a43214c958d4636f2175c2eb1f41313e31491fe989b11942b3448f81a6123a61ec0d302c930d6601813b12dd190660e8641183d30ce7808f63037221b25ffcb7701a624da498c62512612ea60368fbd04bd0b0635086b123821a5a060c0c105812e8e1b285a096170acc16442f1a1260bc2301cf2b060e3cd2071c3e701c6180a430c62710c12a9634e8c32947b1bd467049c38c663572428c6cf056a21424bac2a712f523ce400869f147a2142395c035071e1cac03848d796ea22ae17e84df198921be89c8300904b17842ef8bb08fe306440d842698d46345c5ae42138b06082431b821311920114134808080a7111c02947e3882a10447c4448989121af23edc4c510161d3c84487670736025404881b08f9f11242a0839b23ee13123ccc7dd0e2e0e6c04880548f2b0cbc5b44203814e0d141838202844b08942cd80591d720e4a3bec4450a8214c238cc3c71faa1c648fc4779904e41843fe477581621cea39bc44519311c1e0c48043030d170662e84a70956) (ReplayFast.packedGroup 6 0x136429e832b0dce03ac0cb81290b26151c09982471c7e30440d880a71cb6098c72c8793051639a22c9c197019204cc29e85931c7e30440d880a71cb6098c1378e59038a39122c9c0c901d604a419586e70a8f254c1a59110802f03c42c9827f21463fbc3b380170a8e04646c9826b04ee373c0e28dbe8a8f000413582771d12071474040178a8e164c0cb80b30096018c00b81191cfe17dc05381b0802f0cac6c98ec304ee37e46df80171bd917de03181330656304476182771d2e3a0400b8e948a8f133408c800104e63a2a266cd9304e637620afc5591952136429e80f106460c9c12384cd0a8e057c0c78ce1109e1d9c0188029214609fc2c9c593020604646cf45939cea04346cd4547975a156429588d90a8d15262a489368a8f136418080fb1d5609fc3a28fef211a43ac82f871b0a8e04646d986831bd210247858411076e3c3c7fe8f0c8a8f3aac0cb80b319be01a40998c111cfe050446880311e1611b403b841708223f1a266c547099915b635c90931895151e195824701f23c0c0af818f109e009c01880e91d19133675a827f21461d9c6708f028913026441a43bd9d923a8c7778edf15be3bd20b2c1650eb61d64805900f196909566bb8cf2824b034c8ca8c3c81e3049426c86e70dde0c8c092825506562eec49c81330a7224b419382f101e211dc3768e0b096648d47f284b721ea1ad40a8823916560064041853304f6078c1de84890ba22b345af8b870edd122691d8acb0ede2d6a12ac4cd14ee3152092c6ef08ee467409241a9819240ba092c32706460cac07882f1024a1a9c35a86b903522b144ae8b5717c222043678cb683530ef457d81a90d9e264c53d41a9835224dc5468c3116ed06a60d4890b225e25420d4c1ab149a1efc25f922e824b0bc41938323065603c423b86ef024a143c2958e0f077a2bec37681a9158a242c5468a7b156606ac3678664835306a44ae8b5704aa2f820d4c9930d9e06a46188b77168a488467c822313bd06a649389510d9e12fc8978cf922ae199c0f18969197a3f843254167818e28ca092c32b064631b4178812514f62d5c2b68992824b164c34c8323065604940a880ad0a1231b4295893902660bc419380f10d9e219c87e8167126e2a3469e81a90976134c55141a9915e2e0449b86990cee1c24327882b18ae2ddc91c8bff187a46e473a85471d2e064c0d48b1682cf03c42c9869906460cac367864f10560494636852b02ce2b144859199097612fc62b8ab282cf164c191832b1b7204cc07884770bee12ec26986cf22ae33e40f18a9504521a6443390fd1a7a0acc32188030c9e216419586e102ce15244a8896909123374325c59b17c917de36780f106460cac2c98cf903c61a6443390fd026634f41968a9504520acc6dc8c6d127211dc25a8c5702ce25742a48951097e25648bb41678d3219dc384832b196e2dc40b391b700d20a7413d459386560c8c0928c6d0a5604cc178832701e225bc6078ad3171a2d940d5869f0d9e347c33b84bb0e12315c61e8bf08adb134c62b412586560c8c49c84770966137409243bd92de2b4c5b28bf104ab1b3c12a42f3852209ea0e6c9ff054e2e32092c6ef06560c8c49c8d49039a11dc25c84b309760bc419386e90dc215b42de8cdd12b20bcc14581bf02a2134c092846921820ef46db85df13fd15b619583231b710bce37486e105e510e61979126839b11dc377850d06560c8c49c84b909660bc437486e11b72054434b8593187e073421c8d490b022b2c2ef856c8b2743d42c484dd18b910e61d483d30872164a0e6c47706460cac61f8bb5039a24e425982f101e2134c25d8a4117e1073634f86e90dc211dc191832b1b721a5c3778939096612ec09982f1064e03c40e684dd1a9216045ad8a3701a6177c49241cd89021a7c1598cb7039a15244088d3c8a930cbc48a41cd926a073448742f18dce44e2134c67520290956069887c81fb1a7434f898481e31b9c2a488ab113e14e419591a10c4e03c44f38bd481e31ba41938323065646842a4889f0a7209a441686ef1c0a189c23b84f30dc21bb4123881310da244466990e1084a257c28a853303c609bc0fc826701e2301425580fc81e31a4c32483af0d720b3417884dd096a30b47e780ad04aa0cb417185f71256192c6688d7f01e238ac3298e2481e303c43cb8fef1c9e392438d89e08c97192c6c58d7f0f2e3622325cd9d0c9637c42d78db4925724ac3258dd0925733447238e3b1ca61dcc71145f78c9224ac2fb8ed71d8a3b3c74f87731b4124ae76a8ecb1dc23a9c3b98da88bef17dc568876f16c50956325892b1b2a38e47158e411cd602840c78254925733446f88db51b52379c0c985ae922321b435c893918da36e426e81291ade12d2409c323065646842a4889f0a721ae423b86ed0872257c87083f9127236e4827826b07d20a6414b82f688731bbc37486e10dce1bb47758813087120b68e28aeb12bd17964b68c0d223e2fba134c89f0a720c8c19585490d72468423b86ef0dce179445580fb096a20b4669837712221a4c13485490d7211dc2f280fb096a0c9c191832b2342227c416852b0a721b9c45586270dda4384535892b1552262c5704269880209a44af491198ba1b9c45584770dd21b8459a8cdd0b12257a416c5390d721ba437085091b722cd448883ad0b0216242348a1b20e1)) (q (ReplayFast.packedGroup 6 0xd0426c86ef0ae2068c2b3852b02aa00cc5938ae714f62d9449382b1184a1aac68980c902bd00ce0d184d9006606141978c25186a3ba20c2c1a309b22c34536891502763ba47728165022a057e0698c55245d00ce26c8033022a3154079cb7f151a2ddc5ff825480673b947b4854902762dfa003c32301e20cac0aa84d9000e3b94079832301e20cac0aa8273000e09bc12381b301f600cc145815e806713647518e371d9a00cc29e8ec905160644427809b030a30420d9c32301e20cac0aa800709b203cc1398e3704de3b34019853d064e091c1a08ee902be3b240c9884f01363044081818582320a2410b415f800e136419180f10656055407982631dd209cc6e08e37064e21b408a8109023e3bcc73c8ea3096e3f945098da723ce012c10180992146061477740f3864603c4195815509b2001c0af80fb1d460b3476f853d064e091c77281b306a2369c05182a9077a067407983370e950ef67728ee905c63b4c10d89a70ede26021a8c11f02323b2473c80a7015e0d420d9c32301e20cac0aa84d9000e057c07d8ea3059a091c2668da7023e04647648af11cf206cc7748e371d860a641de44cd864603c4195815509b2001c0af80fb1d460b3476f83270146133477482e31da61dcc10d8ec920ce21b40cf8ef2899b0c8c078832b02aa1364003815f01f63a8c02586b9059a0c9c196819d15e203cc43690a31de612dc8588fe505ee080c1478eef1db61114927415f89b20c8c078832b02aa001c0af8ee4830b1114864415f864e1b9c4374131803a4772003c4d90dde1b9c003856b0262057c0848f5b0dce136437780070ad6057c084810701fe04cc1378273048e0a2465787cc82bf14d409886e709b21bbc003853d01e2091c25b8fe50406057c131827304de13340c283d50ade3132266c5931f1506160998a130a8e192c0e284cd04fe3b047148d9f01320612266c7450e9a437437d8793099a3e4229ac13109b2001c29e80f106460c9c2fb84b71fca080c145815f9eca3d840af8eb282631b9c26c86ef000e15ac29e80f106460c9c09885f7096e3f942e082031f463af40cd827f0e9a1bec14c88470a6917de07d83408b830a442a385f71d82066c22284cd0d86380c2e045f78522151c0cb827f0e9a3fbc37d84cd0bee380c6ff811f1efd17de22382991f4d151e7ac8eb102bf066c308413189b21bbc37380070ad614f4078832b048e04c4761826b04ee057c0cc85470b26192c2fb8f590c223ac2325cf291d5a184627b8445204209fa2fbc1c50f261e0c37e90a324b609fc2e0cd9f023e3ad22c9cf551e4e3af40e2918504fd151e08481071ef206646ef804901463dfc03184f7088a04720afcf911f163d4c0cd84f7088a14c441186c32146380c13f8de5020e3ada098c6e709b21bbc003856b0a7a03c40988f910336057c75b84b71fca09fc101874d1f161bec266c4f7088a14c20afc1091ed104c637384d90dde001c2b5813301e20cac1918327026202740af8c0b099a151c75a80ff1efe32bc27b8549123d151e66b84451efd133637384d902be1bbc003856b0266091c2a380ff020e3de42668ddf1ede32bc3c58f74899b13643738007026603c437486e1095a1334349837b1ffa270c2e0454789b2001c07884b71fca13367bc82038dce1bb42a3415f813a066414e86e709b21bbc003856b0a7a03c437681150212047c25b8fe502be080c0c284cd0a8f0ddc7fe8ffb138608e42d28647075913365838ebd1bf233247a442039d8237fc82c8f4c82bf02740cc828f052e32340af81851d363d640b08728830b018c27b8445023a335c0248d9e82bf3af44238cd6826339bc73181150212047c0008e291b2609fc0518fef19ae1c6c22681851ce20a5c728400789b2057c0038e6309b232a42ac800706561b9c2a3812f0262005e07c8e82800f057c2ac80631952136429e80f10656005c02484cd000e38fc73f8ec304d609dc1398e831e1e3bfc77c8f01015a3c2c0e2802d190e496a003c53d09b215640af8017099a063c0508203000e38a413f874b21463fbc82987670e3606d42c98e5b04de39148c582891ca1164e191832724b60d147228e6904ce0a541a08e591ca20b3410d8610800f156400b805109b2057c29e84cd040604a4050818f009232a4078832b06460c9c37382471d8609ac13b82730b663a0c1a580ad0bee164c3258341052a0b347888eeb000e3c6c75687971e2d001e0038cad1d75192e02480631d6e3e2c7a98f231f0609fc1b681c5005a206a2fbc0631ea23c7c7b08f5f1d660714919827e8b2702840c78345036a0aa43b38ead0443428c13f420386460c9c07d810306820004748826b04ee09cc7448e811d16088410144cd80a203c41958323064e0324058802b025203ec25583410b26057405084cd0ece1d9437e908d00aa0b9c2a48f87076e3e0a2c9c0631e1a3c1c0cc8e3f00920cac761826b04ee09cc7878eff1df23c04785836d088607140519080899b063c0ae8b7a802f057c2ac84d90a7a005c2fb85931fde09fc26645f78a7a13642ac815f002e02c419183270ece1d94851908d04fe17dc0ae864b01f604341a08d931bca09ac4348dce8c970cac3738d9f0a8e38a22c9c53d09b215640af80170b2613362fb818f02ba06c405384cd021a38a41398eb28bef36cc0868eaa8b271e14064815f0ab2) (q (ReplayFast.packedGroup 6 0x195c65b41659216405c1294131956605945ec405d8dce22ac00384bb01e20cac19186e90dc21b9c19c852b175a01740ed89b3169a29e434f8131019207845b0826716b207bc165873320a1078634f81e1167218841348fc883c30d2c2f68b3082630c8c0ed8a790d3e03c45a680fb000e0ce425d86ef0dce017429586ed18aa04a45a1846d04aa2d847e48b3906964444098805e83b703ec191800709761bbc373805d0ae21ba437081e10252076c137869317ee16046b7426f86461bb429981da84ab001c25d86ef0dce15c407d86b901e20cac376823904de2cac2d08ec304aa09ec1a584f484df03ec37486e10d262fdc2c48d6e83c30c8c003833900ba1b84374832b097614ac0f0826703b509ae2ef90a884cf160c7fa8a9f216a42ea0f0c0fb000e12ec37786e70d7203c419583230dd21b840ed8ff503c2083c13583ad0b022a7c133426b800e12ec19584b517ee11ec133d0b52395083e010801d01d1078634c84bb0ae2117c2fb41db936a179c5ad40f78d2603da02ec32706720cac43681a3064613ec0788bad0a56055402e86b901f6045408f8ca915f6076c3df867b065a1cfc1a6826305d2083c348869317ee0dec06381e0841f0a74196805d064603c45d6800709760cac37486e104d600742f882ed055e0b84107829b04ce36dc47289df196e25fa135c6e90dc22a7c19180f115f60ce429581e18bee14d40f082b90065098e19580fb064603c40aa86b9000e12ec376823904c609541fb826f0b4a00cc34a85bd198d083e1d5864883c31bbc37684350a6a09ac1398025041e0a6a0edc32b064e0ce46548afb01f621b4191852b00ba1ae407886ef0dda076c6638bf70d2a11ec23c803306ea101c2e082e30bee10d429a8277004a0a440f045c195f60c8c19c852b000e12ec07885ff05d90dd611c837480670a6401941db86460ce41958ca900ba047c08a80fb01e2055437684a50b821a4c1bd80c703b608e41378ffd07d20a6413141db95f60c9c195886d0a5603c419186e90dc2101c0ed85ff8a6a17de5a78b4516c6324c59d41db8d261ae40128c2d03ae076c4d682f7051636da2e0c339094a0cac19380fb10da1ae400384bb01e21bbc37486e10dda1a5c2de8ba3085e14cc83845bd8d7209541bb82b900fa3f7a29ac6ef0dda01f421a4339864603c402e86b909f6001c25d86ef0dd21b8437386ed0ace15ac29a90b11fca12dc1018ff5034617c45d18afb175a16f417b832d05320ce43f383ac8673117c29983388b7b084429989f685531ae4154405d8d72001c25d832b01f63fd457b8695057612d42c9821700ba04b22c9c0fb0256434c01f80e88adf0eb47ec456d8c3a40522a3c327151914d6084856a89f723641be44cd8276034c580437d864e0d6e5c685eb137d0d4661681f90a290cde09d846d066d08861108766866f404c893433395aa351c537416582760592176c0fb0d721ba43708bf7096a2a7c34a84790f4a083c01242e986fa3fec663426f8d221a4c5fb85890b22031c1d6802500fa0cca131c5a107d21a4c019c2970f49001e1958323064e1b9c12380331156001c1318fdd14de32a47048b1e84c70c9c19580f1000e32a407942559ffa2bf425a413591ae2a2c5be923704a9001e019813505da136437786e7000e15c408f8567064e0c8c078832b02aa32a410b80fb059a068c19b84a505d209bc1318291052613ec1988ab10ca60d6a137c4d9000e1bbc37385670ae2068c01988ab026a0c9c19180f1065632a410b82ed023e0cdc25282e915f62eb43768351053a09cc137828b051a1e94349834d191a169439f8fe70cf61264838435189b21bbc3738571023e055407d82cd099a0a6427d83310a6a151c1838e891d62373c7ab83511e59151e7518da71da6421c8bf45359dbe0c1c7a844fb9dd23e3c7488eb71eba37941a88f44899b1b9c37784d90ace15c408f88ab01f6068c14d832d06921f1c3e487b110b60d6c0e686bd0cd20d84185813b077b17ac478435b98663b7c7598f671bb23ccc2208197014a0f3c1ad4351814a00ac10d85fe85d31ba437082e105d216f41f083ac866f00cc07d86e711561ae426c86e90dc22fdc25a8a9f0d2a11e41a887a5041e084419b802486a300cc07d86b909b212d423c86e90dc22fdc54f86e711560a4414a829921960cdc01281e103ee27da19bc337239627da19bc1f913ed0bb637386ef09b2001c2b880331952085c07d86b9025a0174154c4b518020a54343405d808200741d2805e808303ec154804100ba00f41d6821105da0bce14582f2826b00cc37384d90dde001c2b881351fea085a154c2b90ad9085e08a832b042e0a2c148829515360aec74190b504f5085e08a80fb06561ba43708bfd15322a7c1478e83216a04e6144827a826b00cc37380f106461bbc26c80070ae20cac0aa8c55030a03ec73c8e751d3209fc7f782171b36047c746403389b21bbc37380070ae2159c295832301e20cac0aa8327068200cc44781150212047c62a81350272061473c8d9b1cea3a6413f8fef042f1c6c6728e948367297c48680d315b5061653d892701a62d1209cc13902be0cbc7748f8f1d6e379413f8fef0e3633947c1415f94da24540698b08827339e47488549065e04ec586413581e6055458f891714de2c840698e791b3639d474c84fb027204d464740338dce) (ReplayFast.packedGroup 6 0x24c067800d027204ec5eb85e713a500360e480c9001a061437791cf01a6024c0f98625160907ce0e480c9030a1bbc8e780d3012607cc31289d683e703c406480d1030a1bbc8e781c901a6024c0f9862517ad07ce07d800706561bb40f981ef128107ce26e81f308d604f42f385dd17c507ce2fe879b201e04ec6a1822909fa140429583e30bf63f942d085e4819f2f6c2f389d48127072406986ef019206148e78253030a034436780f10dde03248e7809319f2072434c80d3244204e409d822313a5024e0e480cf01a603c400386ef019206148e780d1001a091c0f981e30bfa1e6c3d1879d201e1c2439687c7042e094c0d59019069a0cc410c852b17b222f44ef813b0a5a137489b82a515b2024c23584130a01094e00389d5039e17745ee421983561eb210bc0d316062664101c1ab1b3107ce3768fe10392034c06481850dde473c85d861d13b617745f541c98192001c19586ef039212ec24b895d097e25420e4c32b03921af43548969039e46044b141cf8dda34fa0e4c0d110b21e742fe81e306561bb428a9206830b0cac0c280d30bdd061637780c9205e0cac4a880d1030a06ac078832b0dde032481785e903e50616003832b1646001c37780c9205e2f820afcd4d069104e6367922119f219ec54a829d03c61cbc114827b00d22b62068c0c90dde40bc1918a7b06460cac06880d30bd62392068c3230bd626a2006c6ef019240bc006832306560612065c52b0cb2152a019c0c9122e29bc069902f163d00363558699000e03c419583270d9e0ad40068033125e057c1d785df231a1af490a862710b2215c40087a702720b7406580d301a22a0444c8a8514fe11b483d91c510a20dc40e78a8682bf0c9c1958007001a00cc49786cf0d56463490a813901a617a453e413986560c9c47f893112663e942c181e3239500ce07883270656003406486ef006640bc07940338dde0c9c25d84970bd626da006c2b50d56091c197800d1f623094388885910ae41a43d887a70e8a3ebc16c90dd03924854118400d865e0ad436786ab01921aec34c8007064e1bbc12384bb092e00343ce87b10c9e3ebc8938033069233343e487c501d609fc3b0874505b243740e482310bf2186423584830272177410c9129152204f4557413981e204e409d89d282730cac4744033856a1aac197800d0d321b3c32786bb00660b6c3b087c9040500ce0d184bb059a032407583010255003619782b50d9e1aac34c87a90f8e454c16c82db068e175432b88110611001e078832b06460c9c123800709f6003446c815f042e094c37386ef09762eb40648c5515f6095413186ab065e0ad41a086ed0066255c09c895108da121c06a81551dce3424133857103460d2438687bf0f8e078c47985990ae612644b142678a7a113c22f89470c4e1efc4278d3a8067032462a8263065e0ad401980d30f521f1c8a989de84c70cbc25d86ef0dce242c55e8ab302760cdc893852b0f6215ac3e390e684ab032462a8ad317e2034c4b7425382be13ec10b832f056a2364078832b04a62b4c163879b21fa30d4893425382be13ec10b80f106462eb4195869904a60cbc4858abd0276449c39a87b10cf61f1c1014253865e0ad43dc82c70f361e743d390fd0f8e47ec8a985d50611085e19186ef11b22d9410b87890bd22cca10bc15f06460cac46c821716ca03c43768afb0d562eb45a78a7b124e2d141588d0708da32dc3cd86190b2e15cc2998b5a842f0c8c19580c918aa06120afc00d06460c9c19580f1000e057c57342038cae0d1a0afc6e70dde12ec586891514da04ec0af914304061e8c68a856a82bf032462a815e840714ac53682b3122a2c3409d91430f36403c87e84fd061611b47fa922e80670ad43ce87b1058e449c064813b18aa00ca0f9cb9b127e2a742668b9c801b001c25d8ff50019078615388ee801b1b9c455832b001a076e1de896e801b1b9c455800d02cb2b4c02ec5eb1321003600686e71156034c020403397b2034c55e400d864603c4195815501f61b9c455805d000e080c295800d08f60aec0638af7022a00cc0b2836118050596367813b02ca450c5698ab3098207cc3138a9d06962aa20b2c79b201e13f4098c46d00832fc42f589de80671b3c4b7890b02720acc80a834b0c4e251a006c007097603ec02e86cf0656010400681290066242c159901504aa355a019c6e7000e12ec07d8041001a080c09488ab0a562bec078805d04a6095401982b30d9e384c80a40338d9e2acc55e8ac722bd0036193832304061b9c455852b15f603c4195815500ba1b3c27d81a310da00340b280330262076c55e846d02760e0c73b864d1cf50036101832b01e213ec02e86e71156068c193886d0646001c25d80fb0d9e1ae43768695055e1a4c25a800d05be098c7fd81e1121615b44b641e195f6078209cc951098224fa006c0fb000e12ec006812c8083085c1958e83216a0bcc07d86b900820bdc147813880830cac00384bb00821b9c074803f216a22ac34982e1239627dc3f3828d1b6e26c44ff42538dda0d4429940418b260aec57b400d800e12ec07d86e711561bb457b82a90d2601041d283ab0a660032101c0f1065603ec37388ab00ba13ec00384bb0dde1bb42b584b71fca068c1018afb02ca07860ed86cf157a2e8c57685c283b71b3c15982c704a61e8c384902917b2)))) (q (q (ReplayFast.packedGroup 6 0x48b465d80c901a624fc1be8d8306aa1be20d3c313034d0ede5d886cd173a1b5c54e83b7173611d48ea8c36876f1b345ce922d19760324069893f0372360a1bac45706e9082628d83f904122464288435f97320d7c5d242a5854a42640124383987e31321bec8790cfe18343f9437b8a361f621bac38b1abd0dc631a86f086a31b347e343498c56474a19cc62119ed0cde6be81631afd0cce1928d10864f10f41cd430b89e60ffa0c1c1871956060a184c32b00fe18ec14242f7811e0152179c2431ff10bc611f8c4106361a4c14c8b72852f1a4c34485c9052e2842176c45b08ae2ca2174c6370a4a40d2171c1e31dd50b1e6cb82c70cde19d482442e189ce168c37186e518cd0b7e293849685bb00fc02f426b84d6429c85485e3138d003e6d6800f08650b6e1918316859b19042ea82cc85b30a9c15188de85ab0e2c33e42cd8bd627e215dcd7309250ad6243803907250aa63698697054b11fc23e802482cf1a440b3427792f20a8c4de4137826e01aa137d0b5093109a6022820084cf1b3c5b242638c6a164411e85a484ab09540cb8191033a3b1a12ac255031e066475442559d423a72129c323047e1f0a10cc69f01a6407a0a7c14f042f11fc06341f38a92249a0f6c321062d078626084bf1451073e20d899103da411a0d4c477096506161a091e50ef5057e7f8827e826b0edc09a41399336268c25f8998826b215401782d481e737d46778fec81e308fc70040d1a062008487c40cb80fe18ec8ee409381262f1c3178a52812718b43158a3a8067189c433400d8266057a003c2f106560034003809312ce00cc4b085d311dd00ce01982f106460cac0068007124a1b3c0688d35030900ce178832b001a001c06582f1000e00341958627128a18944b0861d12d6160c68b809312ce0c8c49280330dd21b840fb88cb11de0fdc01280f3153e244a065c6250c3a258485d896a800f001c00680f105e200cc068832301962d54377813516f22f7a09acbf50276034c64f87a30e1206a2065c00d01e20bc401980d1064606ac09a80cb027236bc4f140cb819604ec01981ab001a0bc419189b31b5e034419180cb0276003417889b3026a034c240800706560b2c0f181ef1242061637685148197034409a80d3090200cc0d5800d065603c4178869f064630f43ad87590e5e402c401900f21fa04e4366867b13262c2c0658b368273327c5a64135827200341788bf081e70cbc69187610f924532019c03301e20c9c5bf4033864e003401980f302722dd2079c033064e1bbc8e38b7680671b9c01984bb0f0e0df2019c327065603c41238323001a120437786e7006622ac09a8fdc806700cc24080f28067245c019833319ce33ca068c327151a1bbc191832b039e471c00380f1064e07cc37380d1115625f44c4898712fe06ac09d818481a31b9c45582a7042e03443e3834d068e06ac1978a6881a31ec40688ab514d204ec21c40d1835609140f080d1097a2aca0f0ca930276078210bca7514e606ac1228a71097a03420f9c323065623f40498905039e1b9c47082a7115623ec19788731a45078648081ab14e229f40c28a60839f00345694093801a0bc45698327001a0bc40498b8c8393134c43140938272024a065c46d19e6328c523848d097a14b42fd840f0b3a00ec6b140938126001c00680f105e2032c19186ed03922d545a68b430356073c3e3834d054e26ca0e7c46d0d9a1a7c3ce88010c9e0b2c246859d1a7e2d620e4d1430f461c240d4813b180506a66608c0e8127003417880cb01a6024c5f84185865e408c21c40cb81e20cac065800d05e22552065c6e706460cac00680cb030a1b340d48245124a073c4b08625240a33e20d4c32b001a06a449e85ed11dd06a637388ab01950616455890881a30a9c22d906c81971b9c195800d019644e448440cb8dce0c9c191832b001a032c37682f1124a244c197869f0d9a07847e688290c4a078c7f08960819744e449a400d8bd21bbc5bc80cb001a03440d491430f461c240c280f103e648ac0e441f3801a032c0c2832b19d2034415986cf202a18944a581cf129a177447441c999d22f620d4c327030a032c06882b30d9e00343779015035211cc3c484d30e26189c5b341a999d22dda0c2c185000e073c9014185800e302431280cb01a2003466a40d1830a0c8c00380d10dde1e242f48b2c830b032c191800701a203c45a386cd001a1bb459e8185163a189410a8b50830b1a64321900b10060b2c89a81e30a2a2d42068c185064604e400680cb01a212fc0d48b410bba26a20d4c32302720034065832b000e061406884bf0d76073c4d485e7124103461958323197624740d580d0830b04e419180cb001a0c9c6748b1e81a303441a690e30f8e19a46c040d18cae3472065c32314f6001c34c86ed0d9e032c06888670c4a2afc69f818481a303c4003832701a2032c5418139156a2aac236813b201e43f427e84390a5629a48f790d70752061656085dd131104e63778b78819703c455e8327001a034406581ab0a8d032e36786992052170c3ad872f0e12200c41987cb02722a341a4834d065e032c5598c3b14d904e625f8cf281a30cac48540cf949e2b12006c00d132200342f385dd1596073c56640938dde06a2006c0c90dde40bc006832b064e2ffa006c0d101921a6400380f10dde06148e781c901a6) (ReplayFast.packedGroup 6 0x1bac3c4856c827315b40678865042215b406785df0bd641c44f7899d0d960e34064813d0dbe473a067c13906ce04e4067436795a217ac108840d12f904e61f58139238a12c209cc3eb0bd601742b68211139a04e41b384bb110904e64e686bb0d32266c4cb89a111c604e44cc84570d961ebc296852b08d617da1b3c367237112c62f585df09610ba64cf89f50d960ba214bc5e50431017614b84e30b5a161c775863700ba165c29285468b2f0a5c2b684e308be17c2271c05d14720a5c2b684e31a4e17548df856d0b2e0ba42be8acc8b2f17542b682110afa2c52174c6990cf646e4158873309760ba416244e3852e15b4271857d0a91138e2f585d500ba28e414b856d0d3215f427185970cf61ccc4b48d4713b1138e2b682970afa17541088b14881b1aac90a43678d960d9c8d68c0c852f177c565829700ba177c2b684cf09c628d41088b13081a0e3214bc6bb18ea01742ef8a3509c617ac1088297162512d6064922280bb15b425a85f90c72311422f82110baa17ac4e6858b00ba15f44ec88ed0ba6267a25ac5f91952177c2f584e30ada17e422f907104221aec63a84b513ae174c4ce45f98ada17e431c857d09d20faa2fcc56d0bf217ee43284668bf31aec2f585df18ea12c62588ef7096917de26e91328be347141f545c3820212da2bec3a90b0215f42e145ef88da33d22f4d0f507bd151e2a381fa829f0afc0a745c38d6a34ba14bc2b1202a23ac06989d6827b1a9423983a9065204f414b80f91489138e36590cf09c515b62e1856c8bcf03e429a45d3856232da0b4c13302d1170e2e185810ba6260c2f481a72396078c10886990bd626544e28fe92251174e2f48a9d0b8617a42e98211034e1a64321900b0bba2be22f2c1e3027d177688b813e8ba718743148a2c8b871aec135458d808a011c0c645498bd6163223dc5d50b310fae2f5854885d3078c23d40e18a4e18dc1748eeb01c20faa10bc0dd042d170629186f7201116f631c8d4a8b3318743138bca8b2f1b2c60d42118bd608422c9c45f1ace08547fd83da8adf17544ec42118ade08442f489c88b1b17544c6447b89361454348847a897f17ac2ea84bf13d1162e36589fc8a9317542a489e88adf17544fc456d8bd242aa2a5c58121e5151e00c851507d72db435185330d221a2c34283ea89d313a42a34549931a23b488f89d885730ae4462454796da14cc3488587057514d62c2856e8a5b034c55244bf897e27620ffc023003a07fa27ec4cf19c513ee202807d23b912562c686910b1635cc24a426984fa09a414043eb9aea0faa273c62f1751139631391d2842f052c10b4211875203ec26e8fd904221ada271c6cb182d13062f5861d13dd12d62f588ea896317ac4eb44938646346a23dc6eb07f911d623c8a44886b0cac03f8529031110ce5d385e713910bd60dd82f4882720945d3440f881e2ba420787951635103e599832f15f110360648c48877b205428043b7876e0ef4206840b1cb90ef67b584151cbd0ede7308f7708223db2109c32b04250e0e07284e505bd0dee321900b2252341c0f180c9061231dc14e8a5a86eb0b5c5b942f1868e08a414e8d36842718ec03f828284130c8c17841ed8c1e3fe20d3c6cb175e1b345ce922d034e082423a851906ea18c42c1837d06f6084c91686cd173a1b2c5d781a7041211d428c83750c62160c1be81ed07060fec28491e504820c7a1c1c24110990dee192814d0fea0fec8f541ed972608243668b9d08ea14641ba86cb175e18c42c1837d034e48b4881850d11720a941fd893f057a090c1bd81ed146202245b4806d05460ab462f437d9aa60faa1bdcd39242d0dd65d386cd173a08248bd84d1104908261de8209174e0dd491686cb175e1b345ce837b0b12173c5d5437b87f20dea104c6cd173a14e41de86cd173a1b2c5d7922d174e08241fc8c3f0d220dee120887484132e6c3658baf0d9a2e74916866b17260e2c41286f306f60df41908323127e2da45188a9d054601b40f8883a834f1b345ce81a70a3211d48c983b6834f08241c186cb175e1b345ce922d0d92103c28d83f9034e104a207c6cb175e10cc2c1838317420edc3668b9d1726118422b84770d620a5420782991a8910ce1c186cb175e1b345ce922d06ea146c1fc84130626334a209c63307f21fa2104c3b70d9a2e7410484d122f508261c1922d0d9a2e743658baf04120ef41ba440f93922eac350922d0d9245ac0ec8af9040a34321dec6cb042a2eba104cc3f23921a441044375974e2e6c5d08b9308c20dd21c1c6cd173a14e43668b9d0a2e0edc37986cb175e0ef423a84e307050ef63668b9d076e48b41bd830f17750dee5cd922d0d9a2e7437986cb175e0df449f85170d421b24872837b0c6218d45c98ba714620e2c036808718c90ede3668b9d076e12ec20783bd0d9a14e45ce43bd876e12ec3668b9d077a103e8bd8a6a877b0edc25d86cd173a145c1de8c6317350ef63668b9d076e12ec3658baf245a11dc6218bbb125a2e4c18983fb09620a642328e010ad22e9c084838b1a810ede5d883b717422a741de852b081e104c5cd441b83c642ea209c6cd173a146423a8bb10dae3572207c6cd173a48b43318cbb0192034c49f8d2d1b050ef61db8ba10d962ebc3668b9d077a2e6c23a8c3f1726118422b84d31af50ef654e83b717621b2c5d786cd173a)) (q (ReplayFast.packedGroup 6 0x1ad445b482589563aba40dc81b08b9206640c872490371fe440cd0c30a9d2056844854e90270f0479b481182c621c483446558caa3cf2400cf3d1e720ec479b47f7878e3cda3faccd10fe7092c3f7c2931e551fa62e58ed08fcf127c7a0433389423aba12cc325056e05341998ff9065a08a412c478d977e33ec3c647a3831608a4876432f865e00323cec2930b8901ee03d84368d7b1abc2d1464d985a472a065c33b09620c2403f8529065607dc5e980ca8c9711a445345e7993e1e6c80790fd148e193459b45dd88da034c2f344e383561cfc397834d0bba4132178c69f0d9e189c01987bf0cf643f40d184e2801b003406491430f361e7487e87c705e220fa006c52900fe0cac63b818b03460032163c69d058d138e39986bc85930b2488687a30b3e1c7427145018452192c28047e383d6313a09ec839019204f210dcf4b1ec6086c6fd47df8d8213223b0c50907fd031e3488693018d16ee34d8760874321541d08f710b763cda3ecc48718a11f4e3e991668b1b16340fd47d38fa6458c8c78a048fa727c48b18a528f4b177c8c78ac886b31bcc1ac467189be19c21a3c2a1068d1e4e64e8c7d1f7d0d1e0f58bbf059e2a820fcc79313760a8451041f783f207dc0124029805201520f9c347069a17940d581f28183075406042278f4a087610e8227043e3cc210ecdd5043a371a3e6c04f00ce110c86447c98fc6329c733468187f21a04348836481c715dc30e8fbb01c620643818651083112e62c18637174503c6191858301e208fc68b84b9053247ca3e2c1e306951f0e34f901e895312a425281d68f731ebc3fb88b684f30114655918704f2155a3d8c4df0f011ebe21d840b0f1d1eb68259089089236ac82e428384720a0a12cc29f04b11ea610e8dd88f4f356c1ff47a5866e07ca3cbc6e30a291e5679c84491e811e4e15382a312e51e2e14f84e68a9b06ac2a6478781463bea3becbed004a07e477545f78d46099c2fb87c1056e160c59a47738c5218744bb47618d3a1a7c55647518bc623ba396c2b716951ca65ea838b17e114d632385c482d7117c2908633085e17541f1806906a214d40b547138c8e322a11dc23b23690dc636883708e2305247fc47018472084a152c51d0f560a9206ec14901ba061a374c6e11ae90aae15582528d030fe434046e18046353a35ed1430e0234f235bcbcf048647ca35ac7430fbd1aae31f822919151aa63238d648d4f16cc483448d8716123234cc4f31ff9163e4a983dc8973163c25c468b8c4e475a2f3c69f0fdd13ee00e84fa85ab1a7416a43c98b02179a016c3c9005916be0c785ae8d0f0a8427346858cce0a5a341c5df0bd625ca33fc97b13e644b44c8467d8dee23022a3c32b0a8d09be23984d3057502f605e826e8c2711cc26986b901f6184a338c0fb025519ae30e8627128519a636789b4891344742444667a176017232bc19f1b0d09de32b8276855330b41544657854e195a12cc2590ea23282332c5e314a5198e2f189ce8cbf178c4fd465993ba178c5f340cf808a033a32bc2a114451936114864b87c62132317c9b30bc62d620b3c69302cd186623383da8c23085402e460f8c52189c51d40cb8a52032a306c61d1961177614e910086bf17741af45ff8d361f4a2fcc3e70cbd17de3668c028be318a43128a528bcb2d5c5c0832f162117762ee85e517cd0d96319836510e912be1d284ae8bcb0e141c48bc68bbb0e1c1c48bb68adb3ea42b645d588be18cc7ef45d38c4e18945e345998da21f6225cc3f710e912be25c8105095d165e0368aba8b0f160c3188ba28ae31b442c48474866f0cdc6bc4475971211d4012456f87fa1bac24c456d9722115c5cf43bb9b8a3ce41dd8f3c8a930b5c2d2436385120a541b1424d9e26392c1268f2a805300ac01480008a8f1b4c28e8c94857330b415c45358a56456a296cd07019213b62698c4889c719c424644e1a222371220ec3e7083913565c48a4486130c241438212898702a48d1440d81321032260c5810a69000e21f800286cf02a41b344b18b0a16b2241c69f19b511ee34f8cb2844b1b54808402d805a0892206c03511390fae0cd909e81c7188407143ab832a1df202dc19500b5000e0ca800286cf10f442e434b8d9e33e20f0c1e1145d0ba63588dbc83c3289c0f084c3147d0b8e1d585cc80bb08442ea85eb00ba267c2b6857d00ba17ac2ef82111339017602e82978bd626c202ec56d0afa17542f582e300ba08444fa86cb0a920ba414b42e38c3a27d48e289cc80bb15b42be805d0a4617ac2ea856d13ea1b2c17187890add0b8e2a482b10d561a648dc867b071a1ccc24191291f86078c2b9849a852f1aac25f82971f4a0b8c23d4297897e463213ec6e30dce09f209ec70b17e601a420f40cf84e2021202ec13d0a9215b4067805d09a906f627681bc827b033c2f5856d027a162c2ef805d04220a5c4ce84c1096a0e3214bc51f09c2311491186e307c2044c2b8413d827a17ac2b785eb0baa084447689f5133e0ac43659226827b04f48e286990bd6273414b858b0cf61ccc2ee4297827a47142f589cd0422238c4cc89a10d960a5a0dec6f7227504f610885eb0bbe275c4f788eb133a130406986cb071904e637b81bd0695033e09c85490ada033c9128c730273033c2f585d50ada084409c813d10ca1664174413d93da04e609c80cf1a7e) (q (ReplayFast.packedGroup 6 0x15e082805380a63abc02b886f00e33b44001853d078e37a438d86bf19c210c202bc0531d5e056c001853d19fe340c0b681731dfa015c79c83b300e2102420a84111e7a3cec0808dc50e3237a47a087150e36155c28490890d7e100c0d8860b012a0e82038c035049621ba02bc16d1dfa014c757803502b6000c29e8057081201c439386bf0362065409a405782da3bf401a815b000614f402b80710e421c9c3a186bf036202540ca81931e823cd46ac829105323cec698925680af10542088f3d01223cea029c003006a056c02b87e10e4e014c41b80711e723cf420484111e763ff427980911da2065c106409182b635640b68f411dfa1c6442e846480af056c001853d1fde1afc13f87f11da205b477e405386d60ecc01a853d200640341cd8f3d1e82025422585591e863bf4427828d0fe63cba001c0b5075e000c79b805300ae056c0728409084a392c01a824b1b8a0f540808f391d5e024403887250e42428c3d6827f0fd23d02048c0b500060ebc02b815b01ca102402984251c963cdc01a824b1b8a0f5479c811b1e7e04047578091013635a477e87e102da3fbc42b424b9bd2026443b40e588ce000a02bc0530006015c21285b280af015c6e280b500060f5408d8101007e33fc681846706ba3f642d689f7217a3ed426a4073889635a202bce4b00ae02e476880b5075e37a438a904b016e0f6a02bc003016a039485a83af1c9637a438b90eb1e26119c2048cd100e609341438f2e80a7015c0298105820a3cfa029c0531c96039402b801700ae040425d80b507be014c7258dc51e6e056c0bc8efd0e3204d62558f4080a7015c08080b51b8a3cdc79d836d075e37a404c84110e2a334477d8743048e16542cd8f13008e4284795824b00a620cc79740579d5e3cec79b80b5075e04d479f840d008600fc0238e4b1b8a3c4c6c7859b00ad04d679b8003016a0ebc08d83d31b8a3ce422188471fda04d472587e10eaa363c7f783c922a910367578f3b1e6e000c05a83af081a0f5479c8fed0fba1f848758fef04fe3b4426e815b02da05c477e8e4b006a026c81c44dd816a0ebc00183d51e723fb43f08fef04fe3b4479b84dd081210444a98e4a89bb02d41d780f309e616fa206ceaf1e763cdc05a83af01ca3714017840d09161c54825827f0ead122e6e280591bd21d546c791551c95103679b802f016a0ebc0ad840d1c9605e40b88efd1da220c48fc43c982e2215a1c9d08920960e6c009910a80073cdc1e48f3f1e7a02d41d7848b1e8214fc21f84dd1dfa000c75781011b8a339438c871f02b61b1c0f0878e800710fc29f800301521b0c37d87fb0ed611741c987f089bb3cf42458f41087e0f2479f853f01fe3abc26e819f1da2372427985310226208c6e286fd19c9137679e80ff1d5e09fc7f7871b19ca12fe0898dc48917122c77e8113016a0f242458efd097e3abc79e8dc519ca1c5482587431056215a245c3c9016a122c75784bf82024822245cf3d07923cfc2a280a9016a0ebc24581e1097e3b4405c90770d6a054a25fcf3d016a0f2479f8545075e039413f815f0e9a3ce436c83a9097e1322245c1911e7a0f2479f815b104e1d9487588371c9605c41108ed088a3014409743c989ba02d21c9c15b03c1057e0af854e83c3102420a85b31c9502d60f084df01690b760ad81711da2018c0c7811b015237140248ce50e2a1c6c35f81b108a21d1a08bc79510a902d679b81e10236371401781171dfa02840828eaf0976032416e80550e2a1c5c825868f1c0e1ddc00980b504d6165477d83930812122c230871d1e7a217c7d8856c85bb078479b886910250786274826b01ca13a479f8a91019203942748f3f1a0221c416e862903c10b76123861b05ba165479b8f3f1b8a0f1c28a862719a2392c1e4827103ee3cbc1b4878687930f242994871a02a0e341578a9b151113a627486bb1e7e3cdc66286f508d23cf41e082dd1b8a339438a871b2112412c360854f09923ce42a284ab1dfa3abc13f81bf02da3b42274c6bb0d6213a442dc2dd1b8913a67a08f3f09d214fc409c4691e7913a679f8f411e6e00bc1e388131dfa132407f880b1d5e06a482584e89027150464d91f88eaf32fc76842e5a15a19247a140e581ca371442d8f3d09a63cfc1728eaf1026120479b917b19ca1c5482588710a8a1d5a438d13f19c9039607282dc90df04046e242e5820237142698f3f10b63cf41e682e51e7212042558f410a7e131407f880b1dfa207c00147579dfa13a613f8dc91da10b962698f3f10b63cf41dc843d05ca3abc3ab8efd02263714052896519ae06747688f3502da31b419e81be85cb134c79f885b1e7a0b942a2843181fe3bf2172c4d31e7e216c79e83b90902131408086c105ca37121edc27f1d5d03961d784d31e7e216c79e848101ca21943c085b31c960f6c1d28d7308621b0438d8de91b8a044c8bd87891dfa1bac2a284e910dd10c667f8d03098a131c29f868509523d020d7c431035e4352437c9531ffa0edc5e085df177921a61e1811b1b89218e672840b06da361438b485d87aa371242dc1c908cd21668fb84c690a30404428485784fe3b42428cdc5109b0efc423c37308863a946f4483b82263bf241cc54f1e71205640a87d0906b1104419c28d1e851cae20a872a905b02cc757482b9b9213cc28488b71e751ad679d84f30876) (ReplayFast.packedGroup 6 0x17a01dced100060f6479084631e82157401d8e4b007a060c04140b580063a140ae80b11e7e1ff479b407380063a142048425115a392a02fc0031d0a1d4c173805f1e5e0a1c145860280bf000c74280b1031e1d4c0a084f301663d0c053805303623cd4148805f1e7e01cc79c837707a63fec6468589075901ce0c78063009e112c076405f9e6e000c74280b100be1ff42a087391e82422425580731e7102ce14682991e5e014c79a40918eea3cda02fc1a3000612ec0954057905e1ce2029c0a7135d00fe05790008077000c74280610892013c29e819b02c200ec79f85631dfa026c407403b80063a14058802f9e6e40342bf87fc802f40ac757400599ca46c43d74003800600ec79b803f1d5e02dc0028f3d03c232a40808dc50122017a002c003000a32a401f8eaf016e3cdc0298f3f020237141e380b2800b005c79c803f1d5e02dc79b80531e7e000c29e8cff1a061c6c3608005005e3fcc25381011b8a0f1c264805d1aea177c10a8d8f138100be00b8f3900a600ec001837918de083a002c7170d1e005c79c8f3700a600ec00183af07aa117c6e285b30b6a00bc725800506d20ddc1d38f3b08222f341c84005802e3ce402980030b6a0f5401f8eaf016e3cdc67f8d03000a1a5434486931aea3c4c6c7849b0d0a166c4f84005802e3ce41ea8dc50076000c22f85b31c960264024871b0d7e1bf438a803f1d5e14f407f8efd19c23b4485984ab1e82015c002850b1e75015e01f8eaf000602dc8cd803b127242cc02980171e7203fc77e83d51b8a117c2d98e4b013201840248f410ad614340ca86e70bd24324120844d062e010e14c8f42807f3cdc01d803f01723b4402180571b8a00bc418848a80af00fc05a80570006014c01d81131dfa010c05c8ed11e7e14f45dd827f01ca1d3472586d90b6613242c9829680af005c79c8003007602e405d80210032007c67f8057075a392c2b88bbb0b663fec29081ae816b000c01f80430176008400c801f002e3ce467f8d0307aa3f4444784750b02104a021cf3700a60f1479f403f9e6e014c79f803f075e0f1c42d403f81d600ec0018043016a371401f8ca901d102d602984508087010c76880531e7e000c29e827f0e9a3fbc36c871b098a120425f80b3807637a402fce831c95010e025805f1e82067c059803b1246014c6e4917b0226371418184f301d2000c29e8043008e392c78980611bd2026438a811d0efe113464187ef1e8502ce02f805301d6005c79c80030ad204bc01f812680bf03ac02580171e723cdc029803b20ee16fc79d84f300ce02cc77e812f032200fc02f83d51e7a10ec0548a0881673cdc001853d0ab2044c79e87b91b8901c601791f8802f000c654803b00e2392c05980171d5d02ce02980eb016a00ec0388e4b207a18ec1cc8f37000633fc68184b70a72001c0e185571da2057c79e407180a60e6401d80030a7a02cc79e80711d5e12dc29c85590b7e3bf40728ed080e302d400180b31e7a117c034852100a63cfc79b83b3020201c46e28f3b086e02642218633135616ac17240b580a63cfc01d85b31c9602d479d80f310a23aba079c0b51e76110c01d85b31c963cdc20880531e7e0ecc42a80f30fc213cc7f7827f0b7e3b4205ac03b0b66392c0598f3d0732000c29e80711d5e02d43ca85591dfa03948ef8ed081cb0884670407180a63cfc79b83b3007604046e28de90e2a42248068f411f8a01c205ac03b00a63cfc79b83b3000614f442a87e11fde1b0413f84c91da21a1405c90b48167014c79f8f37076600ec001853d087a078404f925508b902460298f3f079a37a438f86c70132000c29e845d08823d0c3fa88351e5d015e05b8eaf01723b440cb80ad00a63cfc001853d2216428c7f787670e36338477e81131b8a0f446f4405389b2000a01dc0030a7a056c0298e4b02f205c477e8ed1031e3cdc01d8f3d015206c43b386fd19ca371402b811b1e7d015e00180531c96024479b803b1e7a05e477e81711da2063c29e815b015206c43b3876b0d8e430c3b183c100ae20e40598ffd08ba102c79d40579e6e00ec79e80531c9605e477e81711da2063c001853d02b602a40d887670dfa33946e28765211a13cc8a480568167110421d8f431e760a6414990f51e6a3cac2f9886a81233cdc01d8f3d00a6392c0bc8efd02e23b440c780030a7a056c05481b10ed61b1c3b2908d0ec610240488f3f1ad60f041b3845d1e7211047a1829905263cd4795886b060e17cc0a184f31ff5024679b803b1e7a014c725817905ba3bf201dcf3700a6392c0bc8efd02e23b440c7817f0006056c29e8cff1a0600ec6e2802f014206c43b386fd00aa0ebc1e38f3f08ca10b42b0403b80a6392c0b88ed102fe056c001803b07aa04047578465016614f467f8d03084a10b479d85571e8213dc22283ea8077046c0298e4b02fe000c67f8d031e7200ec21685570b8500ee79b836b02363cfc02780531c9605e477e81711da2063c031817f0086056c0018cff1a060214048827504e232942ab8f131e563d0401d81c5201a1f7430a810110590246123853d19fe340c79780a703621d9c8618749201a3d0413c85571e2609b401d8f2b230607140fa405380a63cda02bc1011d5d014e0298099013620ec6e240538006014c79f80571d5e046c0ad853d1b8a228c79e85631dfa1fc43b386fd22f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40ae904305cd00662f980031d0a3cfc0188e4b1e6e121c01c8303002a3b4405882411e56006406c87390efe21ac04f82331e6a07040e2824705323c4c7009024803300c4725815b1cda000c74280150062392c0ad82411e563cfc79b84871fae0fdc00c869323ca16c401e807d008a3cbc7898a67049225c200cc241063e31047fc829905160cf486f86e71c023cbc78981f9198a1e9200ac0311c96016c7a08509002a056c83b8155003e006401080c3010602046408b4b085208dc1918299051622941344015807e3cf479f80311c96016c7a085091e6e0f040018e85090e00e40468eaf015e1ff439c87410efe422436290031e723ff46e18409071e005404f815502de3bf42a284c2813f17cc1818241046a3caa046c05b1e8200c472580031f8a05bc49480311c96016c7a08fc502de3bf40ba8509208a02fc79b803f1e7a3cfc01e808d081210a404f8c8104821adc14c8548813f0f040018e85090e00e41b48377071e3ce43ea87f906cd02360188e4b1e7e00fc79e805b1e823f140b78efd0a8a142479b83c100063a1424383ff1ab20da43ed8f3880b700fc79e80311c963cfc046809f02de3bf479b80a90a7e06540d887670e7a1d8c0018e850ffa0024005805a813f02340188e4b07c600fc79e805f1e7e14fc29580031d0a254c2138f371fae121c4a485670de602464a785eb11d102360188e4b07c600fc79e805f1e7e14fc21f80031d0a056c4a984091e6e00e424383c1011a11743fc87d50e9e0e5c2ef84ca811b00fc79e8f3f0062392c0ad83e300be254c79b83c100063a1401c840921aa14fc21f8133011a022c05480ab1dfa3cbc083826522aa3abc7958f13038a195c23783bc80bf371405280ec807f00c472583e319fe340c212803f1e82017c281809102b6254c04180871b8a03b400e80a3014210047978efd0c6a0d5c139855f037d024602f85030006315c68180311c96109479f8e850122020c04391190032007479b868502a21004243894f064618d487284668123017c6818cff0062392c01f8f41084a3cfc1f1816f0f563bf40ca80910802027c6e280a101d9027e2f9803d2322009412382390382098c79582310e4602ca048c54100063a141b483771e6e3ce424383b30fb5017e6818cff0062392c01f8f41084a3cfc0018e851d863ff41ff816f1e6e3ce41b48efd090e0ecc3e7403f884a14243b090571d8600740ba80850c6a155c29d40319e7e000c7428069006200fc77e809b02c6044c0098f4100be3b4479b848701223abc8d1853d0b9502462848fc501ca411419289b908cd017e01f8efd00063a140b1801300ae1cf405a40578ece017a01fc3e3007e04147a08dc51e7e000c02b8ed10122004c0ad8fc5025902462ac85ca80af02640018e8502c2024201fcf3f00063a1467f803f06ee3cdc243809f07aa3f4423280ff020e3abc0628ed100ae2342062cffb0b120314389824102b1027e01f806900063a1467f8f3d0026056c0b08ed1020e3abc08d809f1e8235646e185090baa14ea04fc09f087e03a208dc3771fe6031483b81a902a503161bb8ff318ba007c00c80c5018612cc2b88dc2807f3cdc79c8f3f0236041c75780031d0a0ecc08b803f024f3f6c7a0411b9e7e0ebc01f844f1e6e046c08ec1071d5d046e79c836b00063a1424381a319fa340408b811b1ad2282c04a90630e8a1d3434786d9056a1744263411b890e00c43ee87e10d1e1b041c784c5082e406a08bd02b1fe2403201fcf391e7e000c7428f3d0026027c0ad81611da2041c75781170b963d0429f803e822f10f40018e8519fe14f401f8f410a12156c83b855102aa008400783ff080e06742cc830f1e6900fe21e819f007d044e1f1810500063a140188f3f013606540b1854110a6004c0d884090ece3cdc861900d1e720f5423240ff80063a1479f84651e6e121c20483771fe60f8c07f8f41035211a429e8105020e314c77e41059b8a026407640ff89e6000c74284ab0a123abc76881971ac103ce79f80031d0a10946dd8ffd18ae47c41ea8f37042a371424380a31e5e033c7898d8f0b36275a076cf3f1e76000c7428dc5005603b479e83cd0a7e015438d86c119123cda076cf3f1b8a03b423380031d0a00ac67f8d030812109421084231c963cdc1e3805504961c540ad816302c21eec8258efd1da240ac0df8eaf06860d3c49c8f350606068419a40ed9b8a14f479f80031d0a00ac79b83c7090e47f2075c49f002e3d02009cf3d1e6e004c1d883c11e7203ac79f40139e7a3cdc0018e8500263cfc07680eb1e7103b640c8836802720dc392873d013e121c3fe80130e5503ae24f8f41002e1d1487588371e6d005e0018e850946005a074c06100063a14057819f190903968599083208902ee75780031d0a41a43a290eb115a104479b405180063a1421280731c961c9487580610136428c02884a3017101460018e8500a2128405cd0691d5d014679c804f1e821e540ca915c807700ec6e283d908c900ee01d8f3900063a1402880a101721c5438d90890d7e02ec0ad81631c963b0c2848f371a66045a05dc4670a7a154c0d881951e8102e605080031d0a00ac02a83af08c900ee79c81a300063a1401d8dc50056028405c87670dfa34cc02a40b983463ce401d8dc50142000c742802b1da2063c0ae81b10a7a118c1d780550dfa) (ReplayFast.packedGroup 6 0x6479a8193001e3cec03380031d0a00246e2802b01420042004c0091e86010c01d8f41009e3ce402588248087029c021403b80123d0c00c8f350326005479f800f1e76019c0018e8521921d1c3ea87630092392c01e803b02b6020c204828d1e5e0d140da853d0a8a3cf47e78f391f5a3cda01dc193001e3cec03387470ec6012472590c90faa014c797803b1e6d01260c980031d0a058c0298043851a3cba004c0091e6d0046024903f23f1002600c8f350326005479f800f1e76019c0018e85090e00c46e28011009600240278eaf1e72010c725803f00a2102420589531e7a0b7c1ea88b080a3003c79d836d00063a1401c838f0fa21f5c3a1845507da0364279815b02ba42cc76840438822212a008c00f1e76019c00a8f3f00323cd40c980311b8a000c7428011007e392c04d841123da457201fc3af222100460078f3b00ce005479f80191e6a064c0188dc500063a142438f41002202a404d80a71e7a392c797803d04ea00ec3e89089076a3ce41ea84f508563c4c28a8497172d00ee0078f3b06da000c742848700720ad41c7859b0812033c7894011801e3cec0338193006237141b680031d0a121c01c90c922ba287c39e87d521ba1d8c1c784090822392c01e89532322056c12380530ffa3cbc0088ca50c023caa018c049078e028481f807080330064021402f81623b4200cc28b0ca63cba00acf41093e006400a802f002600a41dd402f9e8200644034029a222392a00ac0151e81004e0018e8502c6004a00ec09b014213847254015893e3ce40078f3b000600547424019893e3ce40078f3b00063a141d7801589423fb401f8eae801f0054007801d0fcd003e0078e4b00323bf40018e8502c6004c00a80510075007600c8efd032a003c72580031d0a058c009809b002a0f4c25180171d5e1d1440890eb0a7a01cc231400f80323bf40078f41032a00a42128f3d00323bf40078f410a8600bc0548429084e3cdc00a8cff1a0600c40ad81b50686007438a8ce51b8a435426c800709be0b42007c00f1e72127c00a403180323bf40548f41005e150c0d8400f806200a42128f3d1e6e0ec421e80191dfa02a400a84a11d5e064400740318052109479e8f37076210f400c8efd015210247a08543103500a60148f3d00323bf479b801500063a14018849f09423ce4757843d0762215401fcff120d100c600c8efd00523cf40548f371e8206542a1802f0362056c4a98dc519ca007438a402f803a1d8a014c0191dfa005401d83d323e1006600a80191c9600a4212856308cd00a679e8f37002a007438a8ce50242371200ecf37002a4224825854f01d63ce200cc015024201a479b80151b8a026400c849f1e82005c7f7871b22f900666e28f37002a000c7428f391a6600a438a90892096215404a879520c60cca00acf37007e056c017837700ae005476880191e82066c0018e85016200c47258f3f0ffa1ce482580752056050475784f307fe109479e8779003900fe0188e4b00ae00f400c8f41002a3b4479f80031d0a020c2128f3d1e6e0f0429f8487098a000c74280b1101a202c82f904b0ffa40ac0ae803e805f00c47258057007a3cfc0018e851e7200bc0418409084a3cf402d8f36805f00647a08f3f1e72000c74280151da202c40ad802e80af00647a080311c963cfc1f18dc501da017c0518f3d1e5e109407980cf1e720efc0018e850d0a3cdc2438859201900fe757801d820e3bf200cc01d0062392c01f807f00063a1479f8f37090e00e42128f3d078210a42048019002a3b4405880571e2602043fe87410d8a166c1cb408180063a140ae8efd1e263cfc79b84871fae14542d3859b17ce2cfc02e813b200a2f5a02bc01d0062392c01f807f084a3cf48aa865b1e5d00fe0018e851e7e00c4725801d1e6e121c01c84251e7a0f047eb8409002a3b44058803f0102056c3fe87410d8a0e5c2ca81fd000600c4725801d1fae3cdc74280151da202c420484251e7a00fc040815b00ae3bf479f87fd08aa1c6c6728dc500720f0424387410d8a0e3c1b783970e7201d429583e319fa3c4c2ce83510282041c0cb8eae807f000c7428f3f090e00e41e0803d008a37147898ce50e2e1a3c82f8397035a31a200ec0031d0a005476880b10062392c79f8f37007e021c042919102b600746e287fd0eea0ffc39c808f09e6210a01fc0031d0a3cdc01c80151da202c403180311c963cfc123803f003a00f402284011b8a3c4c2f98049078e08e479581c504621e0c37e861719ca01541b58f3d01e63ce201fcf370032000c74280151da202c40188e4b1e7e020c0ad87fd0e7201d402b8efd02fa00fc20184f30282023c0cb873b1d5e01f60838dc480af000c7428f3f002a3b4405887fd0e7a063c3bc80571e7900fe31a85f30656056c768800319fe0e7c1b882391e5621ac79a829906aa16942a480f70681006679f80031d0a00fc00c84871e6d00fe0018e8500723cda00cc30300063a1400a8ed1007e3bf403e87530dfa1cf479b801900063a1400a8ed1016200c47258f3f0ffa056c0468dc519ca3cf4212855908cd023601e90d512a608dc1fa91e5063901f600c84f30606000c74280151da202c40188e4b028e05140cc815b1e6a0a641458f431e5e3edc32a40198062392c79f80031d0a3cdc00c8ffb20ae100c79c8f3d0812016e40a8fac807f)) (q (ReplayFast.packedGroup 6 0x1b6c26d878105fa076400484a903c612ac1d288d90dca1bd41d784f3001e046408f83d522b232e487b80c7029e085412385cb02960d0480389530026004455c40138c92004c7c086511f09004e3e48017002600047338e651cd200e43ec4013806a00540b18012802f19ac481834b1235005678286511e11004e7438e731d1e39f4749804d0322426a007c2450dca129435186b107521b6c26d878105fa076400484a909560e9437386e305c21bd446c83e109e61a8c1d78533042a1a4c00781fb0552091c056821710da04a465f81850ef6431c50c82550812425c00a8ab9002638f47138d9101421ef2009c4890026378200ac0150022371c6688e4c802b087c0088de11b22004e6d885af1b4500462ec8b86801f011c022812910da119c34685cb086d00263cb8244800b0a3490640039e6e001479f8013075e000c74280151b8a00ac0048efd001e3cec67f8d0306da121c4318f3d005a3c4c00887171bd201642458e4b11ee1d52008c0031d0a001479f8487002a37140078f3b06da004c01583af005a3c4c0048efd0d1e417c1c784090822392c88c815b02de00bc3fe400580260ebc0018e85002a37140158011001e3cec03383d31e7a3cdc0528ce5000a102c1b68efb0e2a1d0c45b85e3093e3d042979036802700546e280091dfa3cdc00983c70786007479f401380323d0479b80151b8a00440048efd0026005c7f7871b19ca00768f48f3c80273cdc00a801100123bf40078f3b00063a1479f8c49090e04b4256801d0812104472580130816118c79e401388120d640dc8013173100760018e851e6e3cfc2438015025a03e40078f3b00323d04222836d1b8a00ac0048efd071e1f4436287430e3e0fb439b8de909e63b4483e8e4a8033005400880030956127c096401580323cfc00a8f3d001e3cec0018e851e6e00e41b683c10816121c1c787d10fae1d0c3608df30be6017426340198012048477e401580123bf409080091dfa047479f8f3700220f5427a8f130052000c74280af0096003c79d836d0072002477e8067003218543a280148033003c79d836d0822000c7428487007200741ca80af00123bf40f480db00321ce200ec0031d0a002477e87d10033412c00ad02b024d00460048efd0022041c0048efd00223ce46e28015077e042c79f401580063a140158019002a056c0078f3b1e720dcc02780091dfa019c67f8d03108e3fb43cc8e4b0fca417c0b7871f1da2016456180b10146185406b8f2f03ca05ec789804504e9006640080091dfa3cf40088019014a01f200cc00f1e763ce47f687e50e3e002477e801100063a14561807c802b002477e8011001e3cec79c837300063a140838dc5021600ac79f884d077e392c7f687990fc21a3c79b86c11f5a121c20484c700274464342401180263abc79c80111e82002477e80031d0a048479f81171e6d004679c800f1e760dcc2218eaf002200641d180150e8a30841f785f322623ce40078f3b06e6110c757801100320e8c00a874518420fbc2bc8df50e9604447f683af0026000c74280af009e019c67e8d011e8634c42db85f509ea3c4c01b8615038e007427c8ed0803b013c0078f3b00ce000c74280af06e600dc30a80091dfa30846fa84f305223cd40ce801d006206fc43685551e7a0ee479f403180063a1401b905f21d6002477e815b02de035c72581e700ed00761a183350606452a00ac00f1e763ce4757801100323fb41d783730886004c0018e85015e013c03391e71e6a13d47898037002a0fbc3f58617038a0a4479540158532003c00a401980063a140078f3b06e6110c3ee87e118423fbc1f791e71e6a0a6400ac2911a61004e7578f39001e3cec0018e851b8a00ac69980131fd900460018e851d5e003c79d8f390886102479b84111c9600446e28d3300722154009c7e10fca3fbc38f82f720c500460018e85015e003c79d844300123bf401e895320fe04840ad8ed11e7e065c1d987fd07261ce2004cf37002a00440098e4b00123cf42a1800f1e76001427040158012004479e85430152003c79d844500063a141d780151e723cdc01c836d0816001422e8dc50ff20f5c3ea8f4f1e7d00561d78f37001e3cec1b9800900223cf42a180a9088a102c22e87f921860c9a008c009032a003c79d80031d0a3cdc01c8011002a0ebc1ec83d31b8a3ce405080550dfa1f3200ac0111e6e00240078f3b00063a1400a8e4b082222b439290eb214600c400b8f38802b00440048195001e3cec0018e8500323ce400e87cd0076428c00a8d32803300440078f3b001211140ca80670946005c7578fef00960064182403b801206540078f3b003a487c3e64031801e3cec0048445032a019c027801d22b9006605084e080233cfc79b800f1e76000c7428487001200647688031002200ec27990b305be0f140048f3f0a82003c5ca888f173201742c384328063003c79d80671e6e00242228195006237140018e85090e0db41d783d50f9e3ce201dcf3700123cfc0018e85090e150401d880b007e0ebc262403f9e7e003c79d80091e6e11141b683ab104230846b683ec8077003c79d8009103e0eaa00cc0b102ba13dc3fe90411b99005608780b880133d0400a800f1e7600242218f39095600460018d1880133cdc00a8f3f00121fdc6e28f41001e3cec1d98f39007e392c25580ba8013) (q (ReplayFast.packedGroup 6 0x22d4031806108ae119c71a4001919e02d4000850900c2019c032806b0472395a000c4770d62052c369806b06561a840ad806113960fec02d8239197235d400084df001502fe45488c7117e291c40e873501671d7444d406b80fe01ac051c06300ce02cc467406b80d6147446780a300fe02fc22b88b4817f018c0328ed904ca0a4c76e86531de1028e84b8cd280d701ac37180a3017e233c0a580c7029a01fc05a40c780f20b5c5d140c5985e22d2060c2d7041502fe467807f00c6019c059c061116a1e7c46388bf185e2d2452340a380fe172c05980bf00d6172c36d807900fe028c3d582a505ae075416040a380d6172c03f80a30db6172c8228ffd0d421ac47ff87a6814701fc051807902920ba401240bf80d61b8c05f80c1018701e40a48ae305ae2caa060c0bf018200841fd8158818301ac05f85cb00f201fc11c827d01820a941ff40c1851a098a05fc5cb00fe02ce46788b5016605341748404816b22d4059c8db00ce018461787ed0dfe43f4313806300ca182468588a880d705dc19586a100fa01ac12d86f08117022c1958deb016601ae03380610da6141c03580b518d501ae369807f017e0a44201806a817f141c0338065017d022e03380650116141c89580bf81a23482045c0ad017d002e045800b00c201946c68e590e76395205fc89b01660c9444b806300c20194454875d1a861ed40f5826100aa21fa05dc06100ca02e602a86291f7902d61f890308167096c53140b1a0f2141a056c88d11b902863d9875c811f023c5624083928a2dbc0d58bc08007133c432800708e61e7c19487892452349c37580b10806000c041826f17da1a9c88c81d281071bac00383a501421b8414281810b1d000e05983a9074a133c0018a3d04de2fb44fb400388e60ca4432879f01061e2437580a7000e0a2405a80b3075248a469380b10806037c05686a500ba000c35880090dd21a9a001c301183a0edc4e7800315fd02d665485fa816721940598ca908cd02ce239832910ca1e7c04184cf2452349c05884030f121b941ee81190b7201741db8bd48147008c05140b19a4e133c43284730162028c15d40b19952133c43283a50c31028e31a8591047a028a057c02523ca476a056c6df0f1102ae36f83fc8153471c37288aa814f32a400380a701521bac5bc40a9a35e184a053c6e516f1029607384ec81470ffc2d040a18b0a0e0204fc23b019902763068bd1019646aa04cc1ef0c560e2c16440958542165a047d14316ad02362ef8c1c810f19ec2ff8733240102062f189c880fb0cac1b8407b83d60d2a03bc629002501d6371890680e71b342ee401586560052038c52900f5017e17e867080b718d41414059864a037202bc621083101563148c2280a70bfc17a4051849e09448d9404f94023802026c3e30ed9012e165804983c6138a023c6291461011634f8c9703d640ea021c579067100fe19f872c807b1884678403b8d3e0dea01cc0390c5a07c4151825f0d3e3fac1658163149500e60f8862d219900de0f885770c460acc11685fd1a86280c3d0879b0072098438290fd112a2efc3028609107e02740b08411088e066486c403589621df2018c51f238d00be2908c98805b06cc165402b81a60b1a014c13b0bcd009e0e789f3247a295200ec6a30b7900661908237067a0c6a001c2050005005e294832b00fe1e8c109401580f20a02009c69f045d00460088d0f04220c0434182ad0bbe07e469585df042217ac4ce86290cf61ccc33f4011802219944bc4011855a09dc0fe87d31e3a0c0467585f118ea343c33d8fbf0696004439f87310e6608a43178c9d20b6097c16582b7065a058c18b83250ea22582008c9bd0bc62e0a007c0090cce04fc60e90bb00ba17644ff40098012136c12286e3001e3f64299400f89b61e04086800909b60f7a004c4db0f02091437386e50db61b8c35882e10dea236435d86a3075e0e941d48009001e06a461484770a1a20f40ec81090206043428a83e3017e1a8c0f181f703ae0ab458781fb0b1a14cc10a8027008a24e42b984010812004c3b980fd0b16004419680151f9a0b6488989d504322622009cd79066e35fc6be88ad04961c943a780130f52372a009c4c70992121c2a08dee80230ab418b8229002208746bc83371afe35f404d88ad0496064c39388530d7e014c6ed85411bb100462c580fd002a19ec62387311f5625da007c009048a1b8c26d80130022003c12286e307520e9436d86b10d46129c822883d03b2005c34980c10931005e12286f509b62ae4358832d0db61e04351869701f21b9c37286db0dea1a8c0848c2d0e0e1e5c0818cb903ee0114156822680273f94299401189b60914371821500120e9437388d90f2e14cc3498fe523c603e40fb80cc801f00241d483a5048a136c008800f107a1b8c37a87810f2e14cc85f8fe501f204340fb82ad0439004600482450dce1b9437184db0f0200442998fe5208a2242008c2450dea136c37183a9042a3fec00488d90d620b84009800f0022078c28a400f848a1bd400740118d7620f407e8bad0c920ebc4fe80111e4a3e4c7c690bf00ce11147a3861d009a03f433d873f002a1efc0f980a7032a15043ef8304802b239c4c08219136d004e07e8bad0c92003c7ca89fd002318748fa8a0d222626fa007c83d0681002646c853b0d46129435883a9048a) (ReplayFast.packedGroup 6 0x372018c0950061020e04a8082832f025460e4193812a1f4a0c8c0950e51063e04a85f6830702542b64181812a183a0bfc0950ba505f604a826682f7025413b4179812a0732049c095012505de04a8aee82eb025491b4173812a1f020b8c09523a105b604a860c82c702545924161812a2eda0afc09515fd057604a8a3a82b302545534155812a2dba0a9c0951289054604a895a829f025447c414d812a2a2a0a3c09513fd051604a8a42828702545ea4141812a2d9209fc095181d04f604a8b388273025450e4137812a2b9209ac095168504be04a8a0e825b0254492412b812a26ca094c0951409049e04a897882430254484411d812a263a08dc0951379046604a89a2822f190c433900b21fa005a077c09501de470c60c4113812a307a05accd90e160cac099818b073e01a40d18c2f09ee02d204ec0950139044604a8b18821f025452e402da25217f4016410d8c6a162411c8b2b0c8e0a6a07cc32b058a078c03a40958c220a5a02ec50d00c9014e1c28046803b0a5c1af400b803a002c029826a803b002c0dd8523003a032c23284d90ac9002e37b805301f2148c02e800b0c7200742a390c5026e15f4320400b80a6148c0de8139070603e402e800b013a113c63a86591832197c33189ff03de025409e88928017002c32c87691831042e0dc843480a3014423d91b280a3077c826875b0e12402c3e582cb00a20d32083cd8300c903060a4823f01820fa41468014820b1a7c4334061820a018460c41058d962fc434e80cb12de1874569867b0e660bbc6a38b1881ff0bac1ee8046802f17f48a181e3002d031619180fc80fb1b2c062406b80d601f207ec06b06e103e603581a481ef01ac2e040f380d615ea076c06b044903ae0358a9e81d301ac0ee40e780d6075a072c06b0de1037656982b316c9036e28d806481b3175c02340d783d60a7c34f8792818f0e2402340c58c3a02c2017c06b005d02fe17c8af6811b47842c4921080d719e403540818b9e0232035c6a30d4209aa033c22b04d501862f189fe808f011c46c80c6808f031c02382fd0f62031a023c0c7111a2da454e8067174201ac49f8047017e2be4158806700c2069c6948fe0808f18943138047174e032c5c9406b95f20ac434f834300c2069c0d58063146201ac312861d0c4e2e9c5d78b931fc203c40f1840f0e1901ae34f81a70c9e1f1c10189c8809301243e14067975617644e44061953a01845b486eb0dda1b740408ba70dc6325451880c500d61bac37686dd01022e9c3718c9514620a8c31b8b930c622ebc34f81a70f1a139c8948b33127e402c03384e501a30534032406b8dd61bb436e8081174e1b8c64a8a31054618dc5c98631175e1a7c30d81a715f227240f580d70d0e0adc49f806b04b219d40328fc114921f0c50b8c9c80d70a7c376861b18f60b1419687a111a60c5a030c0610c7202fa030c9c900d6034430d81a700c2178c5d3863115ea004c516406180d62b44318806080d727242f189c900d60c0c2f986ed0dd61b8c36e8ba7192a035a035c9c901b6176459780d900d618e403040d98c6e0182035ca2b01a22bcc54b91bb0f4209842f980c7147a2e3c03580d91275036e0e580c681b3135c06640d7975e2a7459983471461034617d80c6819f2a3c56240c7939217ac5d840c583d6272205fc081174d02f631387c5217502ee15e82f28173034c3ff40b58c4e374a059c3250d6d01ee314807a8163405433a8aa4815b11e41bb877081471a8c05e40a185da2d5a04cd1a712ea289204ac38b03de18ac04c86730cea167c330848c806f189c22b8036811743f4807813b0a022cda027c4570c52127432290bb0c7e09840f1804e80cf0ac415188292312019a035c1eb0129019e1698faa80cb0d846018065173a0e740048bf880cb17b44f240638c5206ac52540618bc62e9a01bc34b09062124111865c8003000401b40178192005a02ac69d0cf500c6553890900da2812005c63920660072000c0010bbe17ac3088882800302b4457800b0002225a005c889001607ac44d400b91361a7c151806100ca095c33780ba8003002c000806300ce0184463887b006222fc523881d0e5e022a018c8dd00aa00c44674055800221ec056800b00c6019c03088c7115e226c56e81ab0eb60ef4805846d117e029c29688a08017226c05088dd015a22bc00586f3119e2b740d587090f963664444400b801622a419180ad115e028446e86a100aa233c56e806b04b61d6c45f8c272016200c069851b21f622d41c282451165015600588a90646237400080b100a90286000887a80d7096c8d7400b800221ec46e806b0142233c63080c9001502860318061117e02cc3db870901172fec44d406b80d62b743ac90fd016501ae05688ae80b71a6c82840558a2e096c872400191ba02b40458001115e0154868806100ca225c44d869f0171015602d8001019a1a0445788cf112e019c030806500aa1e4438580c480b7000444b88a900c6019444d8ab71111000602d800100c6019c3cf80be80b701ac02d832b0a52028421a818b00c6018408a8e308143016c0508313051634da050c23b0002016c50380cb0a52081c84282131a6e0804146849309f5016e051800180d6018c03080650002053411b8e2e8017028444d40018002032c03588c900ce019446a8cc311b5000603588cf0002)))) (q (q (ReplayFast.packedGroup 6 0x6cc0ec8c3a803f2de437288ab014e004402c801f003611cc5bc86df014e149429380890d72039c0748093033206cc63c81570062010a02cc0a700b207fc137405996f2149c0d98059228e0084137405996f21494053852700b2476427640438a4e029c292804280b32de429280a70126149c0cc805900870484021814e80b3029c018c1930061010e0a981f103661b34021403196f2149405380930a4e06640d986cd0a3e1bbc018812902ba010e3e180870192010a018c0931a1e1b340188059056e0c645e28ff9065a08a412e808280b31b34036813d1c860be4095878b02c500c6049813b1c5a0d2c0184043a452068201fc12d01a604d201ec8f509fe04ec048401980a60062007c1b50dd6004c29481410286059400781990352402c78a8146801f14a40a186270a46149c0da86eb0026037429481430d9a06740f1800f008229ac029914e8027051c02c803f02220054103803d0d9a004c0b2403f80b218a401f80410d3a00f436682b7064a010c18c832d00b200545e28ff90452019c0bd8fcc80cf1b34314864504c2019a021c08d029204cc01f8041007a00742b985810b0630b4089809d059a010c40283e300e1030610a801c811b14cc00e4067829a1f8c08d4043802a1b5406680f7022600f401f804108da1a7402c8325149205540218158807f059401f805903d6051a01fc0590c520074070801d002a1b5403380f7007e00f436a80f7019a160c0a4852708e60df483980d680cf00f43668059064a05941ad869f224219ec08882b705461cfc39880e4803b007400a80c1019a27dc0db832500ce02343718362811b191c0464067802a030406689f70b12019a060c165033201640f880e3010218b400a863d01821b3404387c3034a12d40c840e594ae3eaa071c6d501ee007206bc02504860c2c2d040c1864a03443bd832501a202ec291802f002a0afc012870703760042057c7c3010b121c04340818dc6005431980ee80c30c6418b813301a208a42fc4059802a043a021c2b70d9a18a406b8146807b034436a8325036a039401f804323520c940da802f017601942ad803c809b1a4434981ed03a9010e0da8043035a0752021c03f0daa0c940da80e5002a010c032855b03121c1c0268ff923ca071c042404d864a222c0e3829123d5010e19291a8807f00540668325210a3fe418d8693242500f63838059004900be0e081cb03a9007600a80108033077c8a74015803a052401782910032044c31a828b0532005200cc01d003200bc14880d10266085c0cc828b1a6e32a4071402f803232a4017823705b500be00e80d10262085c00e80d1026606640178817007a044c31a80c107c6291c020403d8d36187c8e9402f842e059400e8315055e034409981990d36402c0178113058a29240f18213028500be8058165055e00748838635018611c200ec0190a46085c0cc8325009a007418d8319045208fc0b282af022615dc085803d1082402c0dc90e9073d007600c801d007e00bc2ad8434807f006401f821703320824089857702da0134021819b02ca08a401e86ff0d9a041201fc523064a01e4346803f0ef5010e10b820902da0a640268325015e1dec3448693052a059417180430225007600c8ca9003900fe188828b04f5007600c810b003206e400c8523064a06241cf80c9003a00fc030846518e100fe034821702fe01340cc82b7007e0c7408982290aee00f4420884510061c2c567841d02c100f601e8142803b085c00e833f00c30064291839f064a1c1c030800b0ef6061434484ae80c311e400c83250a46333c03c80af03723ee2026c019064a148c030804d23520752030c32518b5013610b804d03320c941048401053243d41bf877b052a1a242e68080809b084400cc061028604fc10b81990d3603cc10e81b500321be40358173035a1e7c0ea8191009900660798018843b018409f86cd043a044c0a183e7042e066436681430d361db43cf8190843b03cc10b819900c2050c31583250c6a08fc620831b055e0cb419e819d02ca0d6c0f1910f07e503ce10e86a901a204cc03082170332044c3cf80e3828601040c880e280c303cc10f86f90f3e01840894015802a0dd210fc07f01e60aac37c421d842e27da021c197059a050c36586070085015e02988f51692015a105c20b032d085e105854b032d07ee22b813e830711840c181fb1eed0846068810a841f02c43368cca841b05f41ad81771939082e2ec814683f307e40a142078c52043a036c13900da04f2101c20302c9081616785968407034c0ed4201838619f20fdcf7d09ee3b8a0fcc06d021d021e34d808683ef06640f7816483eb07341b240e388da038a023c3cf008d07ce1e3804683d30f2c02341e788b6011a0f2c3b3008d07861e8804683bf12f402341dd8bda011a0ecc4f30a75055e279815680cb143c03241d78a2201920eac51300c9074e1a98064839b0fe403241cb87f601920e3c3f500c9070e29c8064838311f403241bd88fe01920dac51d00c906ce28c8064835f145c03241ad88ee01920d4c69b069101c631b807083370c940cd41a799a614ea0d2c5e1008d06861c3804680e71ab4039413785660ac409b419f88a6011a0cecd2502c9066e15f87108107020c3df81548297052c03240518356014204ac0951f65066604a8c1880c3025403040dd812a) (ReplayFast.packedGroup 6 0x3c7a00cc035003223c201ac00b0dca0914009899101a61bbc375801f13d626fc0ef803313a2036c3668cf300a220244bd8733009500ce0ef8053033e123c80e854c8033007c4f58529036a27440198627003100ce00586e5048900c600c89d0803f00d44f9803313a200dc36681af0cd2264400f8030806f002c01b803313a200d44f9862b0de62644018852300d6009c01c81a1010d00e60058035007227ca01bc00b006a27cc01b803989d6173c4fc4037806a27cc01989d1132200c401b879f13bd00de005803513e600cc4e88991006227f453288c3089e14ac02b81c2806b002c0048035001500ce0058033006b1bcc27786bd01b227e2019c00b09d627e401986370b9e27ca019c00b006600244f940338016148427589f910ca277c22f8a59132218942ba86b30372269421788f1056201cc0e6858b196d00c64788029005718ac1c5802a805b004c4df859503fa25ec0e78099055a33ac01c40298006277a012c1dd13d500865288be913be0076005800903b90056447800a80272234005401180863692007cf9b09ee3bb2006c3250c6a08fc23880c30635002e0018165001a003c005803f00250036181800b0062004a005c011002a05040a38011001a002c34f8021069607dc0658041027e050c0fd8037017a18fc089820b0bb601ba009c02102fa003480a82af017e04da008c01d021e051c03d8140801b00440098165001a05d40108cd50049004e0b2800d002205d40108cd50051004600681650d3e0084016801100ca05f433d873300b1004600881fd005a01040b28013001a008431881db021e086415186cd00e202340a14011802642ec008402d83c600b4008841b002500b600681db02ca0084032817d0026010401680d30d3e19dc38e867b0e6632dc64f8675027a1234036402d82ca1a7c010806502fa19ec399804101a619dc38e872f002618d465b80b121f600b433a84bb21760664063816b08be0112016c73301a601940068083000e138a014c06502c5004e010800d0082003c0b2869d02261b2c33d873303b6327c0a0400f80ca0072006c021001a004c1ad804102861a74007810f0052044c0b98c9d065a00b40a08325056e0182016c00f005900a600980210082050c007810f018205040b2807b028d003e0bc80650282059466a80c90696078c1ad832b001e0bc4198817d00aa1cfc34e8033201e0d340d1818d030e01a403c8133152a07140148113241e052c02e864d033100a6032817d048e003c0ad85f300d60cec11886f903321e1429e82d50d7e11640d8401382ca00d40148583002600841a581e3234900a60088afb00260084014403595f6004c0108035005300a40b24035802600b60a3810f02260d1c0b2401380260502014c6cf022d004e0408012801b003400a801c801b0594006869f041a043a006c35b02ee05040b2800f005200b4006815e805b0cac00782f080530cac19782f10285009600e81628043186c31281990c3a044c0148207011e2fb404681650196160c68b80f101161b44010802501d6469425c81e307c600b43cd900f028200f42a08041099a076a010c021006902362c1808c8117189c0a186250332187408985830c36022c046c1cd1745022e31281990c3a044c10380f10282010431281990c3a044c1038165019611b40ed808b017101662fe803f059500a601482070c4a066431380cb028500a630e81130c4a06643148059030205140b2814f0b06007409c802903e901660b2861d022618940cc861b00b2023c020808d02a22d5c044c0890052036a047c62702850236020852103b618940cc861d0226016430d81410113160c68b8c9f00521e6c0e690fd0b4208a411e8b37026600bc0ea81bd0049020e04a808e80df1b3c43390fd0c86200c32287030032077c02988610d163164247876d083e32f40ca809b0a5603541f183e50a6e11ac41081d321d604cc186806e80e319bc10282c480cf09a40e8827c80cb01640cc805d8bc6051a02cc165000600540ed833b02e6010402c821903c635c202cc33b0c3a044a02bc3e700ad007600e8164803f06b40e180d100c9007600f80c1019a1a7c089801d002618dc37586e30d96000c26c81b90082050c2b580330a56070c80785ee808b036c0e6842e803f0164087801f02ca000c008818f028e00c4022405985de007e0878165003e000c31481db00b204fc0188111232a0e343668173035a06bc0e1805d039a01940fc816880b3076c088835b00820a8c719401f803e059434f80670c52190c80580591a0e0442033c067024d01b685d819880cf007c02c8165008a043a00fc20b0d9a007c36b805902ca043c0018041028e07ac2f1820f033215f45354059800600c61018040803f06bc10040038062007c001826a803f13b45bc801f0a4e040c05b84910a4a06cc28f80030062040423080ff228e1a642558182803f000c24884c10dd614ca001cca9000613f40ec81b30f11000e018819724520324001801f0f1206cc033869f00b20b2c683812f03d60462033c5d9023901663668031000621940c08fea808737dc27b8dfc8063471c37284d10d6216e40d9851f08e613b408181d90965007e05480a509da037c23984d30156134c018801f01f61304239818f0192072405382b916f202b42b786eb1746078c0b887c302c900c623988bb0f12)) (q (ReplayFast.packedGroup 5 0x1c01980390dce1b8c0098281051e04243ce86911a0a001c01980390dce1b8c0098285002e0a04147801f03c6047c01a864b08d241c411b8048803f00cc2c485348027001c08f801307520f7a009c033007200d42348007023e00b4009801f03d207846eb401f9bb2011c7b14017807a001a008c6e70dc60a3c00840078082001a00ac5e31825001e00a802508d2001a008c28900cd001e0f38006801f003c00881f3002d006e011801b003d01260188043819e0d2c0504031806201347ce8f810086077c024404d806201347c781f31bc5013602180c70089003e0078f9e80171af4005401380260262025c0131571012600985e4808b004c91d4043802648ba020c35d001500fe00981be807b0bf400540398b46002a01ac6f3001500ce357800a8063004c1a0402f80262a32016c013055900ae0098b84805313c4005401f8166027a00cc32501a20c6a00bcf8f1ec63d2c6fd8ebf0436025a004c8d90015001e005835d0016137c00585a91ef6001c6ee81f31ed9001e07a8f731ef607947b640018052004c4df8991003e27ac00080d30356005c003800913e61894015812519aa46544e88133136a413431d80690032162c024805a80333104129869316550026009800b002e264400080d3003e27ac4df80090c72077c019807d13a227f407880891369005e00580130d62264400080d302b6120434f89bf003e27ac4bd802d01320ab403189f30d92162c63f86310b06028a000c013001623c400c89910d3e26fc01780010dce001c192897b193a22ac55c400180160064478802f003e264434f8887002e27f430e8643201600c400489f3006a25ec0669123000226d201ac00b002e27f400f89eb13220064478802f0c3a00c400489f30d3e190c805803513a2115c1c5870f05aa0b1c161806901f244e201ac013001626fc4c8803b107a2692018c00b002626fc00f89eb003223c401789910d3e005c4fe861d0cf61cd40ef81e700fa324406481a3030e017c09989a5087244844da81e301a203341848030802f0064478802f006a0cec4c8869f13e61894321875f0072078c3e18485015e005a01cc01901fa007c4f5870113a2115c16a806900e900d600589910d3e25ec31486432016137c01c89f3004e00d404291228073004c00589bf13221a7c00f89eb0c5219ec39880090c62160c02781e7119a2744355849c805f002c35886cd0cd2162c19280d1009a00bc05d80ed04121a3485d8037802607f40138099055a33aa00bc00b13e6189465e9161018e27442788035002626fc4c8869f0cf61cd4321900b0076005c19589a5136a08dc8b64035802607f40138099055a) (q (ReplayFast.packedGroup 4 0xdc36586cf0d9a000401a81af0bc62d6c0628c16800b000c01b86cb0d9e1b340088001054e004c2f18c0916b6305c719823f000e258c14c80188007000c000800f000a178c5f440058002178c00580010012003c00e8015000a004403b8017181200ac52a82a710524484719832d008a38344b1801b18ee285400f400b80020024007801d002a0014008869f002e078c01381ef181200ac1538e3312c6007c7068bc910ce0fcc1c681dd201e0cb402280c90052002c00681070dca305c05a920e803f003c015801100761c04708401d8bb20002009c0030041004600b80010bc62c4c007c01d0001001e1318635064608fc249828b04d100160038123006600e401a803f000e004c01980390dce0454084811f002e1b94007829d05160a241438005051a043434984950b02171c16d8011026605bc03a81e3003e012c2f18044803f0b6c2dd801f158e29ec282802e803f00cc01c80350ede0ea4234864b014200c2008c18b00f2059a007c0330072004c371800f1a7e0042007c007022a004c01980390212008c0b7807902ce01fc372811f006a007c2e285c921ea0a640d38467006600e437386e302ce17243ce831b04fa078c87a8d3f006600e437281d7006a41c41f08043001d008e01980390dca1b9c00986e305020a3c3ce8581092a) (ReplayFast.packedGroup 0 0x10006003c2f18aca8007003c0008003000a178c01540038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36202 : (runProg 6 (evenMask 217) (s36202,get4 s36202 0) p36202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h98 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5197 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5834 u63 63) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2735,Z6880,Z2735,Z2735⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4147 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1126,(R Z5344 u90 90),Z1126,Z1126⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z7091,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4940 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5463 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z6411 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,Z7440,Z3321,Z3321⟩⟩,⟨⟨Z696,(R (R Z5075 u84 84) u90 90),Z696,Z696⟩,⟨(R Z1706 u98 98),(R (R Z5637 u63 63) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2535 121),Z6692,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7771 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5241,Z982,Z982⟩,⟨Z1952,Z5878,Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z6900,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4367 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1195 56),(R Z5366 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2222 107),Z6208,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7179,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4973,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1530 126),Z5513,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6472,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z7527 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z5098 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),(R (R Z5692 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2607 u98 98) u116 116),Z6767,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,⟨Z3568,Z7823,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1064 87),Z5273,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u7 Z1987 7),Z6004,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2826 56),Z6945,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R Z5398 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6271,Z2256,Z2256⟩,⟨(R Z3119 u116 116),Z7287,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z621,Z5006,Z621,Z621⟩,⟨(R (R Z1602 u79 79) u127 127),Z5546,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2461,(R (R Z6539 u28 28) u98 98),Z2461,Z2461⟩,⟨Z3420,(R Z7594 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨Z1829,Z5736,Z1829,Z1829⟩,⟨Z2659,Z6803,Z2659,Z2659⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5315 u90 90),Z1103,Z1103⟩,⟨(R (R Z2077 u103 103) u120 120),Z6060,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2936 57),(R Z6996 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,(R (R Z4905 u84 84) u90 90),Z473,Z473⟩,⟨Z1369,Z5425,Z1369,Z1369⟩,⟨Z2279,Z6336,Z2279,Z2279⟩,⟨(R u126 Z3199 126),Z7352,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨Z1655,Z5582,Z1655,Z1655⟩,⟨Z2497,(R Z6612 u98 98),Z2497,Z2497⟩,⟨Z3458,Z7719,Z3458,Z3458⟩⟩,⟨⟨Z859,(R Z5168 u84 84),Z859,Z859⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z5773 u63 63) u127 127),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6848 u98 98),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u23 23),Z5211,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1924,(R (R Z5842 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2744,Z6887,Z2744,Z2744⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5348 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2157 u46 46),Z6152,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2957 121),Z7114,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4950 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1469 u30 30),(R (R Z5472 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z6424,Z2336,Z2336⟩,⟨Z3328,Z7460,Z3328,Z3328⟩⟩,⟨⟨Z702,(R (R Z5081 u84 84) u90 90),Z702,Z702⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6714,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,Z7782,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6913,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4419 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u23 23),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u107 Z2232 107),Z6224,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4979,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),Z5521,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z6492,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z7561,Z3378,Z3378⟩⟩,⟨⟨Z773,(R Z5105 u84 84),Z773,Z773⟩,⟨(R u107 Z1799 107),Z5700,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2612 u98 98) u116 116),Z6778,(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5291 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6960,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4651,Z440,Z440⟩,⟨(R Z1312 u28 28),(R Z5406 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6284,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3124,Z7303,Z3124,Z3124⟩⟩,⟨⟨Z631,Z5014,Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5561,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6560 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3427,Z7619,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),(R (R Z5742 u63 63) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2663 u116 116),Z6813,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1108,(R Z5320 u90 90),Z1108,Z1108⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6079,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2941 57),Z7005,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4911 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨(R u76 Z2283 76),Z6356,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3206 126),Z7366,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5050 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5597 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2502,Z6632,Z2502,Z2502⟩,⟨Z3472,(R Z7737 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z873,(R Z5173 u84 84),Z873,Z873⟩,⟨Z1885,(R (R Z5778 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6856 u98 98),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z961 87),(R (R Z5221 u63 63) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2766,(R Z6891 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z306 7),Z4227,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5353 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2175,Z6172,Z2175,Z2175⟩,⟨(R u121 Z2961 121),Z7141,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4955,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1484,(R (R Z5493 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨Z3339,Z7490,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u121 Z2551 121),Z6722,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,Z7791,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u23 23),(R (R Z5257 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1972 u98 98),Z5972,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u126 Z2803 126),(R Z6922 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4473,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5380 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2237 107),Z6244,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7234,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4985,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1556,Z5530,Z1556,Z1556⟩,⟨(R Z2423 u43 43),(R Z6504 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),(R Z5111 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,(R (R Z5707 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u52 Z2620 52),Z6784,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1089,Z5299,Z1089,Z1089⟩,⟨(R u56 Z2038 56),Z6036,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6967,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z458,Z4679,Z458,Z458⟩,⟨Z1353,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2271 107),Z6308,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5020 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1637,Z5566,Z1637,Z1637⟩,⟨Z2484,Z6580,Z2484,Z2484⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1838 52),Z5748,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2668 52),Z6828,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3632⟩⟩,⟨⟨⟨Z269,Z3878,Z269,Z269⟩,⟨Z1114,(R Z5328 u90 90),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6092,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z7033,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R u76 Z2288 76),Z6368,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3210 126),Z7391,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z683,(R Z5063 u84 84),Z683,Z683⟩,⟨(R u1 Z1669 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2506,Z6652,Z2506,Z2506⟩,⟨Z3491,(R (R Z7747 u28 28) u98 98),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨Z1895,(R (R Z5788 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u52 Z2690 52),(R Z6862 u98 98),(R u52 Z2690 52),(R u52 Z2690 52)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z974 52),Z5227,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1945 u46 46),(R (R Z5862 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z335 7),(R Z4263 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5359 u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2187 u98 98),Z6188,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7163,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4967,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1496,(R (R Z5508 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u126 Z2380 126),(R Z6456 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,Z7498,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z5092 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u52 Z2573 52),Z6737,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3547,(R Z7799 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1053 87),Z5264,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z1976 u98 98),Z5988,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z2816 126),Z6931,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4563,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5393 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),(R Z6256 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7262,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z606,Z4994,Z606,Z606⟩,⟨(R (R Z1579 u23 23) u63 63),Z5540,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u107 Z2428 107),Z6520,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3412,(R Z7590 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z797 76),(R Z5119 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1823,(R (R Z5716 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2631,Z6795,Z2631,Z2631⟩,Z3596⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3859,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1098 u30 30),Z5308,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2046 56),Z6048,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2894 56),Z6978,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4717 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z5420,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6324,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7338,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5036,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1649,Z5575,Z1649,Z1649⟩,⟨Z2489,Z6600,Z2489,Z2489⟩,⟨Z3451,Z7682,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R Z5152 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1862,(R (R Z5767 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6835,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3641⟩⟩,⟨⟨⟨Z290,Z4107,Z290,Z290⟩,⟨Z1121,(R Z5338 u90 90),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6112,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2949 121),Z7064,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4935,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u76 Z1426 76),(R (R Z5453 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨(R (R Z3315 u120 120) u127 127),Z7407,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z689,(R Z5071 u84 84),Z689,Z689⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z7755 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z909,(R (R (R Z5186 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1905,(R (R Z5827 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2726,Z6870,Z2726,Z2726⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5204 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5837 u63 63) u127 127),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2740,Z6884,Z2740,Z2740⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4167 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1127,(R Z5345 u90 90),Z1127,Z1127⟩,⟨Z2140,(R Z6132 u28 28),Z2140,Z2140⟩,⟨(R u121 Z2954 121),Z7096,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4941 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,Z5466,Z1447,Z1447⟩,⟨Z2330,(R Z6412 u28 28),Z2330,Z2330⟩,⟨Z3322,(R Z7449 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z699,(R (R Z5076 u84 84) u90 90),Z699,Z699⟩,⟨Z1717,Z5641,Z1717,Z1717⟩,⟨(R u121 Z2538 121),Z6700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7772 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z983 52),Z5245,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1953,Z5886,Z1953,Z1953⟩,⟨(R u62 Z2781 62),Z6905,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4369,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R Z5367 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2224 107),Z6212,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7184,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4975,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1535 126),Z5517,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),Z6476,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z5100 u84 84),Z758,Z758⟩,⟨(R Z1791 u43 43),Z5693,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2608 u116 116),Z6770,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3569,Z7837,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,Z5275,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2828 56),(R Z6949 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5401 u90 90),Z1296,Z1296⟩,⟨Z2259,Z6272,Z2259,Z2259⟩,⟨Z3120,Z7289,Z3120,Z3120⟩⟩,⟨⟨Z623,Z5008,Z623,Z623⟩,⟨Z1606,Z5549,Z1606,Z1606⟩,⟨Z2463,(R Z6544 u28 28),Z2463,Z2463⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z5133 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5737 u63 63) u127 127),Z1831,Z1831⟩,⟨(R Z2660 u116 116),Z6807,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z5316 u90 90),Z1104,Z1104⟩,⟨(R (R Z2078 u72 72) u103 103),Z6068,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z2938 57),(R Z6997 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4906 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨Z2280,Z6340,Z2280,Z2280⟩,⟨(R u126 Z3201 126),(R Z7357 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R (R Z5046 u63 63) u127 127),Z663,Z663⟩,⟨Z1656,(R (R Z5583 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2498,(R Z6616 u98 98),Z2498,Z2498⟩,⟨Z3469,Z7723,Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6851,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u23 23),Z5217,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1925,(R (R Z5846 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2748,Z6888,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5350 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2159 u46 46),Z6156,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2958 121),Z7124,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1470 u30 30),Z5484,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨Z3331,(R Z7464 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z703,(R (R Z5082 u84 84) u90 90),Z703,Z703⟩,⟨Z1729,(R (R Z5649 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6718,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7783,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5253,Z1030,Z1030⟩,⟨Z1965,Z5960,Z1965,Z1965⟩,⟨(R u62 Z2789 62),Z6916,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4453,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u87 Z1210 87),(R Z5375 u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 Z2233 107),Z6232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3022 57),Z7198,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4980,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),Z5524,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6495 u28 28),Z2401,Z2401⟩,⟨Z3380,(R Z7568 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z5107 u84 84),Z774,Z774⟩,⟨(R u107 Z1805 107),(R (R Z5701 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,Z6779,Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5294,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z6961 u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨Z447,Z4659,Z447,Z447⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2268 u12 12),Z6292,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7306,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R (R Z1630 u30 30) u64 64),Z5562,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6568 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3428,Z7623,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),(R Z5141 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1835 52),Z5743,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2664 u116 116),Z6814,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3618⟩⟩,⟨⟨⟨Z259,Z3875,Z259,Z259⟩,⟨Z1110,(R Z5323 u90 90),Z1110,Z1110⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R Z7015 u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z493,(R Z4915 u84 84),Z493,Z493⟩,⟨Z1384,Z5433,Z1384,Z1384⟩,⟨Z2285,Z6359,Z2285,Z2285⟩,⟨(R u126 Z3207 126),Z7367,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5052,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,Z6636,Z2503,Z2503⟩,⟨Z3475,(R (R Z7742 u28 28) u98 98),Z3475,Z3475⟩⟩,⟨⟨Z875,(R (R (R Z5177 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1888,Z5779,Z1888,Z1888⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6858 u98 98),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5222,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1934,(R (R Z5856 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2767,Z6892,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z308 7),Z4231,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5355 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2183 u98 98),Z6176,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2962 121),Z7144,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4964,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1487,(R (R Z5498 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2346,Z6440,Z2346,Z2346⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),(R Z5088 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R (R Z5662 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2556,Z6727,Z2556,Z2556⟩,⟨Z3534,Z7793,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u23 23),Z5258,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1973 u98 98),Z5976,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u126 Z2806 126),Z6926,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4511 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2238 107),Z6247,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3048 121),Z7244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4987,Z599,Z599⟩,⟨(R Z1574 u23 23),(R (R Z5531 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2425 u63 63),Z6508,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,Z7584,Z3386,Z3386⟩⟩,⟨⟨Z782,(R Z5113 u84 84),Z782,Z782⟩,⟨Z1820,Z5711,Z1820,Z1820⟩,⟨(R u52 Z2623 52),Z6789,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3593⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1092,Z5301,Z1092,Z1092⟩,⟨Z2041,Z6039,Z2041,Z2041⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6971,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z459,(R (R Z4689 u63 63) u127 127),Z459,Z459⟩,⟨Z1358,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6312 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7328,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5032,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1638,Z5568,Z1638,Z1638⟩,⟨Z2485,Z6584,Z2485,Z2485⟩,⟨Z3445,Z7656,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R Z5149 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R (R Z5749 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u52 Z2670 52),(R Z6829 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3633⟩⟩,⟨⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1116,(R Z5330 u90 90),Z1116,Z1116⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6100,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2946 57),Z7044,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4923,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z7392,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z684,(R Z5067 u84 84),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6656,Z2507,Z2507⟩,⟨Z3498,(R Z7749 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z885,(R (R (R Z5182 u63 63) u84 84) u127 127),Z885,Z885⟩,⟨Z1897,Z5819,Z1897,Z1897⟩,⟨Z2719,Z6864,Z2719,Z2719⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5231,Z976,Z976⟩,⟨(R Z1948 u46 46),(R (R Z5865 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2772,Z6896,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1177 87),(R Z5361 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2188 u98 98),Z6192,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7167,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4968,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1497,Z5509,Z1497,Z1497⟩,⟨(R u126 Z2382 126),Z6460,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z7508,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z5095 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R (R Z5671 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2576 52),Z6744,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3563,(R Z7803 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z5266,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5992 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z6934,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4575,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5395 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨Z3071,(R Z7268 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z609,Z4997,Z609,Z609⟩,⟨Z1580,(R (R Z5541 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6524,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3413,(R Z7591 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z800,(R Z5121 u84 84),Z800,Z800⟩,⟨Z1825,(R (R Z5731 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2632,(R Z6796 u28 28),Z2632,Z2632⟩,Z3606⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3860,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1100 u30 30),(R (R Z5309 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2047 56),Z6052,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6988,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4719 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1364 u28 28),Z5421,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2276 107),Z6328,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3195 126),Z7339,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨Z1652,(R (R Z5576 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2490,(R Z6604 u98 98),Z2490,Z2490⟩,⟨Z3454,(R Z7693 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R Z5153 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5768,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u52 Z2674 52),Z6836,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3642⟩⟩,⟨⟨⟨Z291,(R (R Z4119 u63 63) u127 127),Z291,Z291⟩,⟨Z1123,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6120,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2950 121),Z7067,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4937 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1427,Z5457,Z1427,Z1427⟩,⟨(R Z2316 u46 46),Z6408,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,Z7412,Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R (R Z5072 u63 63) u84 84) u127 127),Z692,Z692⟩,⟨(R u65 Z1701 65),Z5628,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6675,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z7759 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5188 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,Z5828,Z1914,Z1914⟩,⟨Z2729,Z6874,Z2729,Z2729⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z5206 u90 90),Z926,Z926⟩,⟨(R Z1922 u69 69),Z5839,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2741,Z6885,Z2741,Z2741⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4175 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1128,(R Z5346 u90 90),Z1128,Z1128⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4947 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1459,Z5467,Z1459,Z1459⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3323,Z7456,Z3323,Z3323⟩⟩,⟨⟨Z700,(R (R Z5078 u84 84) u90 90),Z700,Z700⟩,⟨Z1723,(R (R Z5642 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7775 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3754,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u52 Z986 52),(R (R Z5246 u63 63) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1954,Z5930,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6906,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4399,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1199,(R Z5369 u90 90),Z1199,Z1199⟩,⟨(R u107 Z2226 107),Z6216,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7185,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4977,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1536 126),Z5519,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),Z6480,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z7538,Z3375,Z3375⟩⟩,⟨⟨Z768,(R (R (R Z5101 u63 63) u84 84) u127 127),Z768,Z768⟩,⟨(R u107 Z1793 107),Z5696,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2610 u98 98) u116 116),Z6774,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,⟨Z3570,Z7839,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),(R (R Z5276 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),Z6012,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4635,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6276,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R Z3121 u116 116),Z7295,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z624,Z5010,Z624,Z624⟩,⟨Z1614,(R (R Z5550 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2472,(R Z6548 u28 28),Z2472,Z2472⟩,⟨Z3424,Z7601,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R Z5134 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1832 52),Z5739,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2661 u116 116),(R Z6808 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5317 u90 90),Z1105,Z1105⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6071 u98 98),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2939 57),Z7003,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4907 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨(R u76 Z2281 76),Z6348,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3202 126),(R Z7358 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5047,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1657,(R (R Z5586 u63 63) u127 127),Z1657,Z1657⟩,⟨Z2500,(R Z6620 u98 98),Z2500,Z2500⟩,⟨Z3470,Z7727,Z3470,Z3470⟩⟩,⟨⟨Z866,(R (R (R Z5171 u63 63) u84 84) u127 127),Z866,Z866⟩,⟨Z1874,Z5775,Z1874,Z1874⟩,⟨(R u52 Z2680 52),Z6852,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u23 23),Z5218,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1928,(R (R Z5849 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2755,Z6889,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z303 7),Z4215,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2161 u46 46),Z6160,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2959 121),(R Z7133 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4952,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1472 u30 30),(R (R Z5487 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2342,Z6431,Z2342,Z2342⟩,⟨Z3333,Z7470,Z3333,Z3333⟩⟩,⟨⟨Z704,(R (R Z5083 u84 84) u90 90),Z704,Z704⟩,⟨Z1730,(R (R Z5652 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u121 Z2548 121),Z6719,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7786,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5254,Z1032,Z1032⟩,⟨Z1966,Z5964,Z1966,Z1966⟩,⟨(R u62 Z2790 62),Z6918,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,Z4455,Z387,Z387⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5376 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2235 107),Z6236,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z3033 57),Z7211,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4983,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨Z2403,(R Z6496 u28 28),Z2403,Z2403⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩,⟨⟨Z778,(R Z5109 u84 84),Z778,Z778⟩,⟨(R (R Z1814 u67 67) u103 103),Z5703,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2614 52),Z6780,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2881 56),Z6962,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z450,(R (R Z4669 u63 63) u127 127),Z450,Z450⟩,⟨Z1341,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R u107 Z2269 107),Z6300,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7316,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z635,Z5016,Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6572 u98 98),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z827 1),(R Z5144 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨Z2665,Z6815,Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1112,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6084,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2943 57),Z7027,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4916 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,(R (R Z5442 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u76 Z2286 76),Z6360,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3208 126),(R Z7372 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z679,(R (R Z5053 u63 63) u127 127),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,Z6640,Z2504,Z2504⟩,⟨Z3481,(R (R Z7743 u28 28) u98 98),Z3481,Z3481⟩⟩,⟨⟨Z877,(R Z5178 u84 84),Z877,Z877⟩,⟨Z1893,(R (R Z5782 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z6859 u98 98),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,Z5223,Z971,Z971⟩,⟨Z1937,Z5858,Z1937,Z1937⟩,⟨Z2769,(R Z6893 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z315 7),Z4239,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5356 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2185,Z6180,Z2185,Z2185⟩,⟨(R u121 Z2963 121),(R Z7148 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4965 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1490,(R (R Z5502 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R Z5090 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1737,Z5665,Z1737,Z1737⟩,⟨Z2560,Z6730,Z2560,Z2560⟩,⟨Z3545,Z7795,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u23 23),Z5261,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R u126 Z2807 126),Z6927,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4551 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5390 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2239 107),Z6248,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7253 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z603,Z4989,Z603,Z603⟩,⟨(R (R Z1577 u23 23) u63 63),Z5534,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6512,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1821 52),Z5713,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2626,Z6792,Z2626,Z2626⟩,Z3594⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1095,(R (R Z5302 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u56 Z2042 56),Z6040,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2888 56),(R Z6974 u98 98),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z460,(R (R Z4691 u63 63) u127 127),Z460,Z460⟩,⟨Z1359,Z5418,Z1359,Z1359⟩,⟨(R u107 Z2273 107),Z6316,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7331,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5034,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1642,Z5570,Z1642,Z1642⟩,⟨Z2487,Z6588,Z2487,Z2487⟩,⟨Z3446,Z7674,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R Z5150 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,(R (R Z5752 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6830,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3635⟩⟩,⟨⟨⟨Z271,Z3881,Z271,Z271⟩,⟨Z1118,(R Z5333 u90 90),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6104,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z7049,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4925,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨Z2308,Z6380,Z2308,Z2308⟩,⟨(R u126 Z3303 126),Z7394,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z686,(R Z5068 u84 84),Z686,Z686⟩,⟨(R u1 Z1674 1),Z5615,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6660,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7750 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z887,(R Z5183 u84 84),Z887,Z887⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,⟨Z2722,Z6865,Z2722,Z2722⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z977 52),Z5233,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1949 u46 46),(R (R Z5868 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6897,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4313,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1182,Z1182⟩,⟨(R u107 Z2217 107),(R Z6196 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7173,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4969,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1498,Z5510,Z1498,Z1498⟩,⟨(R u126 Z2384 126),(R Z6464 u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R Z5096 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z5686 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2579,Z6749,Z2579,Z2579⟩,⟨Z3564,(R Z7808 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,(R (R Z5267 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5996,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2821 u120 120),Z6937,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4585 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6264 u98 98),Z2253,Z2253⟩,⟨(R (R Z3094 u28 28) u64 64),Z7279,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z615,Z5000,Z615,Z615⟩,⟨(R u87 Z1581 87),Z5544,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨Z3415,(R Z7592 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z803 76),(R Z5125 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u52 Z1826 52),Z5732,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2655,Z6801,Z2655,Z2655⟩,Z3609⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3861,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1101 u30 30),(R (R Z5312 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6993 u28 28) u98 98),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4731 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1365 u28 28),Z5423,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6332,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u126 Z3197 126),Z7348,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z653,(R (R Z5041 u63 63) u127 127),Z653,Z653⟩,⟨Z1653,Z5577,Z1653,Z1653⟩,⟨Z2491,(R Z6608 u98 98),Z2491,Z2491⟩,⟨Z3455,Z7701,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z854 65),(R Z5155 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u98 98),Z5769,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u52 Z2675 52),(R Z6843 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3644⟩⟩,⟨⟨⟨Z292,(R Z4123 u84 84),Z292,Z292⟩,⟨Z1124,(R Z5340 u90 90),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z6124,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7073,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4938 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u76 Z1430 76),Z5460,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2318 u46 46),(R Z6409 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R Z5073 u84 84) u90 90),Z693,Z693⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6680,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3506,(R Z7760 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1918 u103 103),(R (R Z5831 u63 63) u127 127),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨Z2731,Z6875,Z2731,Z2731⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u23 23),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5841,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2743,Z6886,Z2743,Z2743⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5347 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z7098,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4948 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,Z5471,Z1461,Z1461⟩,⟨Z2334,(R Z6420 u98 98),Z2334,Z2334⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨Z701,(R (R Z5080 u84 84) u90 90),Z701,Z701⟩,⟨Z1724,(R (R Z5646 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7778,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u52 Z989 52),Z5248,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1959,Z5942,Z1959,Z1959⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6908,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4407,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1200 56),(R Z5371 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2230 107),Z6220,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3018,Z7187,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4978 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,Z7553,Z3376,Z3376⟩⟩,⟨⟨Z772,(R Z5102 u84 84),Z772,Z772⟩,⟨Z1794,(R (R Z5697 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2611 u98 98),Z6775,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3572,Z7850,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6016,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u87 Z2864 87),Z6959,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨Z436,(R (R Z4647 u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5404 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6280,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R Z3123 u116 116),Z7298,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z625,(R (R Z5011 u63 63) u127 127),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5559,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6552 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3425,Z7604,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z819 1),(R Z5136 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨(R Z2662 u116 116),Z6809,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5319 u90 90),Z1107,Z1107⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6076,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2940 57),Z7004,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4908 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,(R (R Z5430 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2282,Z6352,Z2282,Z2282⟩,⟨(R u126 Z3203 126),(R Z7362 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5049,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨Z2501,(R Z6628 u98 98),Z2501,Z2501⟩,⟨Z3471,Z7729,Z3471,Z3471⟩⟩,⟨⟨Z869,(R Z5172 u84 84),Z869,Z869⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨(R u52 Z2681 52),Z6855,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z954 87),Z5220,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1930,(R (R Z5852 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5352 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2162 u46 46),Z6168,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2960 121),Z7140,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4953,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1476,Z5492,Z1476,Z1476⟩,⟨Z2344,Z6432,Z2344,Z2344⟩,⟨Z3335,Z7475,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5086 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨(R u121 Z2550 121),Z6720,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7787,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u23 23),Z5256,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1971 u98 98),Z5968,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5377 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2236 107),Z6240,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3046 121),(R Z7217 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4984,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1554,Z5527,Z1554,Z1554⟩,⟨Z2405,Z6500,Z2405,Z2405⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),(R Z5110 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,(R (R Z5704 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u52 Z2619 52),Z6782,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5297 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨(R u56 Z2882 56),(R Z6963 u98 98),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z457,(R (R Z4671 u63 63) u127 127),Z457,Z457⟩,⟨Z1352,(R Z5413 u90 90),Z1352,Z1352⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7320,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨Z1635,(R (R Z5565 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2482,Z6576,Z2482,Z2482⟩,⟨Z3441,Z7629,Z3441,Z3441⟩⟩,⟨⟨Z833,(R Z5146 u84 84),Z833,Z833⟩,⟨(R u52 Z1837 52),(R (R Z5746 u63 63) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6825,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3620⟩⟩,⟨⟨⟨Z268,Z3877,Z268,Z268⟩,⟨Z1113,(R Z5327 u90 90),Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z6088,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2944 57),Z7031,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4919 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1389,Z5444,Z1389,Z1389⟩,⟨(R u76 Z2287 76),(R Z6364 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3209 126),Z7384,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z680,(R (R Z5056 u63 63) u127 127),Z680,Z680⟩,⟨(R u1 Z1668 1),Z5606,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2505,Z6644,Z2505,Z2505⟩,⟨Z3489,(R (R Z7744 u28 28) u98 98),Z3489,Z3489⟩⟩,⟨⟨Z879,(R Z5179 u84 84),Z879,Z879⟩,⟨Z1894,(R (R Z5785 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u52 Z2686 52),(R Z6860 u98 98),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5224,Z973,Z973⟩,⟨Z1943,(R (R Z5859 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2770,Z6894,Z2770,Z2770⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4251 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5358 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2186 u98 98),Z6184,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2964 121),Z7159,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4966,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1495,(R (R Z5505 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u126 Z2377 126),Z6452,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R Z5091 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨(R u52 Z2561 52),Z6735,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3546,(R Z7798 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1051 87),Z5262,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z1975 u98 98),Z5984,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z2815 126),Z6928,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5392 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2240 107),Z6252,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z3059 121),Z7261,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,(R (R Z4990 u63 63) u127 127),Z605,Z605⟩,⟨(R (R Z1578 u23 23) u63 63),Z5537,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6516,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3390,(R (R Z7589 u28 28) u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z796 76),(R Z5117 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨Z2630,Z6793,Z2630,Z2630⟩,Z3595⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨(R Z1097 u30 30),(R (R Z5306 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2044 56),Z6044,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6976,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4707 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1360,Z5419,Z1360,Z1360⟩,⟨(R u107 Z2274 107),(R Z6320 u98 98),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 Z3181 62),Z7332,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5035 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1646,(R (R Z5571 u63 63) u127 127),Z1646,Z1646⟩,⟨Z2488,Z6592,Z2488,Z2488⟩,⟨Z3447,Z7678,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R Z5151 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z5762,Z1853,Z1853⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6834,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3637⟩⟩,⟨⟨⟨Z272,Z4069,Z272,Z272⟩,⟨Z1119,(R Z5334 u90 90),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6108,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2948 57),Z7063,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4933,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z7398,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z687,(R Z5069 u84 84),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6664,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z897,(R Z5185 u84 84),Z897,Z897⟩,⟨Z1903,(R (R Z5822 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2723,Z6869,Z2723,Z2723⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z980 52),(R (R Z5234 u63 63) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1950 u46 46),(R (R Z5871 u63 63) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4365 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z5365 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2220 107),Z6200,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7176,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4971,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1499,Z5511,Z1499,Z1499⟩,⟨(R u126 Z2386 126),Z6468,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R Z5097 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),Z5691,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2585,Z6760,Z2585,Z2585⟩,⟨Z3566,(R Z7809 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z5270,Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R Z6000 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6942,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4587 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5397 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6268,Z2254,Z2254⟩,⟨(R Z3118 u116 116),Z7283,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z620,(R (R Z5001 u63 63) u127 127),Z620,Z620⟩,⟨(R u87 Z1590 87),Z5545,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2459,(R Z6536 u28 28),Z2459,Z2459⟩,⟨Z3417,(R Z7593 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1827,Z5734,Z1827,Z1827⟩,⟨Z2658,Z6802,Z2658,Z2658⟩,Z3610⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3863,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1102 u30 30),(R Z5313 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2067,Z6059,Z2067,Z2067⟩,⟨(R u57 Z2935 57),(R Z6995 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4904 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6333,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u126 Z3198 126),Z7349,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z654,Z5043,Z654,Z654⟩,⟨Z1654,(R (R Z5580 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2495,(R Z6611 u98 98),Z2495,Z2495⟩,⟨Z3456,(R Z7708 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5772,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6844 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3645⟩⟩,⟨⟨⟨Z293,(R Z4139 u84 84),Z293,Z293⟩,⟨Z1125,(R Z5341 u90 90),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6127,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7078,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4939 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),Z5462,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2319 u46 46),(R Z6410 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z5074 u84 84) u90 90),Z695,Z695⟩,⟨(R u65 Z1704 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z6688,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,(R Z7763 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5833,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2732,Z6878,Z2732,Z2732⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36202 ok36202)
