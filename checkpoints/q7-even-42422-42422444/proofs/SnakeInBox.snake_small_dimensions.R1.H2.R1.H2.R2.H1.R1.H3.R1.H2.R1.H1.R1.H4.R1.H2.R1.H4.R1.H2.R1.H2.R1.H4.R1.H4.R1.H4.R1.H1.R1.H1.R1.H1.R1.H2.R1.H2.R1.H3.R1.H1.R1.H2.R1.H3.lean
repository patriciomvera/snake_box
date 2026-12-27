import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328361479) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 123153758814236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 1053952272424058952) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207851638955) (lf 8560036935707285307424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1400971) (lf 116557561364532) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 116561923440716) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 127555697705048) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 100064014286900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1818778) (lf 134705074077790) (lf 1818778) (lf 1818778)) (lf 3244315)) (node (node (lf 6375858207) (lf 100059182432284) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 1008906380545622070) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041039229124) (lf 6272559594774731063308) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293511))) (node (node (node (lf 1335443) (lf 100064886702108) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 123156845821996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128106595147913) (lf 8412724220483030745172) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 7231916400593078714404) (lf 7449960495) (lf 7449960495))) (node (node (lf 647185) (lf 900825483422728199) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 136354475212896) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1103478676466827296) (lf 5436448841) (lf 5436448841)) (lf 2007229)) (node (node (lf 12282175635) (lf 7084387477402337886232) (lf 12282175635) (lf 12282175635)) (node (lf 12953559227) (lf 1026930672914726964) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1103496271471706186) (lf 15101321423) (lf 15101321423)) (lf 3260711)) (node (node (lf 53330676293657) (lf 1008906378532012060) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 8486457139288823463994) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 828750301761896460) (lf 131407277777095) (lf 131407277777095)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 1138740) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 16643981364) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1053968765098475622) (lf 13758980291) (lf 13758980291)) (node (lf 1076488969238724782) (lf 882806693175001126) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 927837191354318986) (lf 1117015860944044043) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 837769598262853778) (lf 1116987273641361452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1522262859110170642) (lf 1103509463061299236) (lf 1522262859110170642) (lf 1522262859110170642)) (lf 3260675)) (node (node (lf 12416458905) (lf 8634031073187070640152) (lf 12416458905) (lf 12416458905)) (node (lf 96114251527134608588390430) (lf 1117015860944044084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 6493920521460625080328) (lf 123710025113761) (lf 123710025113761)) (lf 3391797)) (node (node (lf 1008911880453030032) (lf 918839882200645660) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907571875973) (lf 8634031095177303195712) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 1044936278015803404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 9740205143286557491204) (lf 15704342539) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 134699301928968) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 891813893100847152) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (node (lf 12282388647) (lf 7527172396562072010796) (lf 12282388647) (lf 12282388647)) (node (lf 53332287332425) (lf 134701583630378) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 18143888236565) (lf 13690830876) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 8412616117599299239990) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 101164197281800) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 55528894275619) (lf 954875276826345500) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 8486457146985404858440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108541542600) (lf 828759098391920660) (lf 128108541542600) (lf 128108541542600)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 83572212269080) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 1053968763756265500) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120437257) (lf 8634031101774372962380) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062978719843958954) (lf 1044936279357980704) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 80999653353768227677749252) (lf 900819985864507399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 128656551526476) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1103489670777962516) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264484952) (lf 891820484265033796) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 1035911484024455192) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834533905444192282) (lf 1008908577555300404) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794709) (lf 134702925807678) (lf 794709) (lf 794709)) (lf 3522845)) (node (node (lf 14966595743) (lf 112155286732828) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1035927978309894198) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 7231790286609372577804) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244363))) (node (node (node (lf 1089541) (lf 109955994845195) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 128107132035209) (lf 8486529211176512684116) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735119) (lf 8560081973902582349860) (lf 8523735119) (lf 8523735119))) (node (node (lf 647199) (lf 918844280247222279) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 136354743648356) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 134700912541728) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640414)) (node (node (lf 1499283) (lf 7822284261949826400280) (lf 1499283) (lf 1499283)) (node (lf 1564735) (lf 954875276826345524) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1103503968455868496) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 87046201075363972919820304) (lf 100064014286876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115941660810297348) (lf 8634085135074296856634) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 7305649320498383061004) (lf 131407143526599) (lf 131407143526599)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 13690830855) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 112162400469046) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15772246211) (lf 1103463281693196296) (lf 15772246211) (lf 15772246211)) (node (lf 7047094321) (lf 101166210547750) (lf 7047094321) (lf 7047094321))) (node (node (lf 3288473613) (lf 128651317035019) (lf 3288473613) (lf 3288473613)) (node (lf 169328347742228) (lf 7379517379178834346028) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385285) (lf 134702523793446) (lf 5973385285) (lf 5973385285)) (lf 3449251)) (node (node (lf 101715094446217) (lf 9150593950447406153752) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372719) (lf 7084387493895012302902) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668512) (lf 828753600028393480) (lf 140752589668512) (lf 140752589668512)) (lf 3359031)) (node (node (lf 2886000675) (lf 1035933474257109020) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 9150593972437638709312) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 7453178241490100633620) (lf 8121032807) (lf 8121032807)) (lf 3539307))) (node (node (node (lf 83572548509828) (lf 1032203) (lf 83572548509828) (lf 83572548509828)) (node (lf 8707709976289488437388) (lf 125357211287616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 1103463281961631756) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 1071957878195994672) (lf 2040053) (lf 2040053))) (node (node (lf 14027071633) (lf 105563317338136) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 1103490772168654896) (lf 48933972287513) (lf 48933972287513)) (lf 3211535)) (node (node (lf 1946378261) (lf 15435874332) (lf 1946378261) (lf 1946378261)) (node (lf 106115691323553) (lf 900819989488533558) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 125905692565667) (lf 1117004865827602460) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 8412724213885960978504) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 1044916484390453268) (lf 1925227) (lf 1925227)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 229383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 136347898544156) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852041) (lf 8634085144969901506636) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 828753601907441700) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552868493) (lf 1026920777309929483) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 134700107235348) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315284712) (lf 1044943972181147718) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108257235091) (lf 7084369463003828371480) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 954868679756480564) (lf 105015911276699) (lf 105015911276699)) (node (lf 696349) (lf 134703328460868) (lf 696349) (lf 696349)) (lf 3277089)) (node (node (lf 1564831) (lf 126450682724380) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 8265006138411358617658) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 666609716570521612) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 116557561364508) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 12885426228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044945627757707400) (lf 9150621005030519259220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110621361574202983892762670) (lf 1044936279626416164) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 1008918473160097803) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 15436071014) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 1103475378200330276) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081)) (node (node (lf 18143619751945) (lf 8412616101106624823320) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211743) (lf 112158642372660) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 134705744511064) (lf 6510338081) (lf 6510338081)) (lf 3391789)) (node (node (lf 123705863905425) (lf 954865381221548060) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 1116994970625966138) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 8560036924712169029644) (lf 135805726941351) (lf 135805726941351)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 128655075131446) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 8560145025396877279270) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 864774695634042904) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362289702) (lf 819749698637578284) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16376307908) (lf 1103492970520854566) (lf 16376307908) (lf 16376307908)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 8634112137980363456536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 9150422830154240180278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 7010555456314998652936) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 15235063971) (lf 918844280247222300) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1116998269160849472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 6272631656766815633428) (lf 66527500738633) (lf 66527500738633)) (lf 3375473))) (node (node (node (lf 109961364504713) (lf 1026915279751708679) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027648652) (lf 134702523580428) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523817079) (lf 1044942878038360132) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184537) (lf 9150593961442522431532) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769369) (lf 1103509463866605616) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 1946329101) (lf 94561490010140) (lf 1946329101) (lf 1946329101)) (node (lf 106115288670369) (lf 8633995060882726027318) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727339044) (lf 8560181037701221892104) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178821)) (node (node (lf 1026915284114751620) (lf 1035944469373550620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 7453223280784909303834) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3489890311) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8634103159368411021388) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 7674611236765148987428) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 918836587893719098) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 14228111444) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 134702523695130) (lf 16040714439) (lf 16040714439)) (lf 2105589)) (node (node (lf 116558434312338) (lf 8264961083723387158552) (lf 116558434312338) (lf 116558434312338)) (node (lf 855787295844221082) (lf 105561572507700) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932668928030) (lf 134703462678598) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309861)) (node (node (lf 35736342749213) (lf 864791188308672540) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 9150485882748046737466) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 6272586616372495335436) (lf 131407277777123) (lf 131407277777123)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 9329164316) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 15033172020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 1117015861346893920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344877742) (lf 7305703377987562766374) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695883) (lf 1053958868151468043) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 837764092583641132) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1103490771363348516) (lf 941365585509941392) (lf 941365585509941392)) (lf 3187075)) (node (node (lf 10805780629) (lf 8412634115505134338072) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672799) (lf 1053958868151468084) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288929) (lf 5460866824533992112136) (lf 6510288929) (lf 6510288929)) (lf 3211569)) (node (node (lf 1008894837821472912) (lf 1053944574500093980) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 9150485886046581620800) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 7010555458514021908492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301))) (node (node (node (lf 1122313) (lf 15301640203) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 116560715481146) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1103489669972656136) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 101166478983210) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 1035911484024258584) (lf 9731940489) (lf 9731940489)) (node (lf 12819308727) (lf 837764097147093036) (lf 12819308727) (lf 12819308727)) (node (lf 1827015) (lf 1103512761730449446) (lf 1827015) (lf 1827015)) (lf 3293449)) (node (node (lf 10671579283) (lf 12214255644) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 8560081958509419560968) (lf 15504023779) (lf 15504023779)) (lf 3162431)) (node (node (lf 12013887651) (lf 1035937872303685660) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 8633995070778330677320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835915977) (lf 6494001592850987663380) (lf 136904835915977) (lf 136904835915977)) (lf 3482023))) (node (node (node (lf 352267) (lf 102258474123275) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 134699570364428) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 1071965575314260038) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 10201579544) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 900819985864507444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691900407449987383320) (lf 134703463465030) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077)) (node (node (lf 4228128799) (lf 1008900880973791260) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 8634031089679745056822) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474425509) (lf 5682263784414951669772) (lf 128108474425509) (lf 128108474425509)) (lf 3162439)) (node (node (lf 1368103) (lf 1026943867054456860) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8634112164368642523208) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900137643) (lf 855785094605422618) (lf 130307900137643) (lf 130307900137643)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 83572212072472) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 1035953265466703900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 1117002667207360584) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690250) (lf 7010528447911373914144) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1663115) (lf 125351036878859) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 123158993305676) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103478675661520916) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 1044957171689521246) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 774702707247513624) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 864793387331960884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14899822746) (lf 134705745166440) (lf 14899822746) (lf 14899822746)) (lf 3277083)) (node (node (lf 10805829787) (lf 102258474123292) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 8634103147273783115830) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342663))) (node (node (node (lf 1597587) (lf 102258473926663) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 125355869110316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 8634085149367948017748) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735143) (lf 7305703376888051138596) (lf 8523735143) (lf 8523735143))) (node (node (lf 385035) (lf 918839882200645643) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 15033417824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 134702523744288) (lf 6510223433) (lf 6510223433)) (lf 1941693)) (node (node (lf 1253523) (lf 8264979098121896673304) (lf 1253523) (lf 1253523)) (node (lf 12685107373) (lf 1035937872303685684) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 1103509465611436106) (lf 15101321375) (lf 15101321375)) (lf 3309863)) (node (node (lf 53330676293649) (lf 1026920777309929500) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 8634031091878768312378) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 7010483400919983849484) (lf 131407277777063) (lf 131407277777063)) (lf 3162463))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1032244) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 1117019159881777254) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449944145) (lf 891813892429758502) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187857) (lf 123153758814219) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 94566456131628) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1103512761596231716) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 12416393353) (lf 9150539907251877609496) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405495) (lf 123153758814260) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345375905) (lf 6272631650169745866760) (lf 141302345375905) (lf 141302345375905)) (lf 3424565)) (node (node (lf 1335331) (lf 954868679756480540) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 954868682575216704) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 8560145011103226118156) (lf 1908841) (lf 1908841)) (lf 3391851))) (node (node (node (lf 9740205143287027277830) (lf 15704612970) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 112163071557696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1103503963624030216) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 936849889374634032) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 10200973336) (lf 11879456905) (lf 11879456905)) (node (lf 12819292327) (lf 7822320301741961707564) (lf 12819292327) (lf 12819292327)) (node (lf 66526963769429) (lf 1103509463463952426) (lf 66526963769429) (lf 66526963769429)) (lf 3260685)) (node (node (lf 18143888236557) (lf 14227767324) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 8486403093894271664182) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007363) (lf 1044936277747367944) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 29140078338053) (lf 1008918473160097820) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512067) (lf 8634031099575349706824) (lf 13490512067) (lf 13490512067)) (node (lf 1117020816129425608) (lf 101165002588180) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 864774695634010119) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1117019159478976540) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 8560145022098342395936) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000833945388945089052676) (lf 900819985864507403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 1103490770289606676) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161192) (lf 936856480538820676) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 1116976278525083672) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559979) (lf 1035930175722176564) (lf 105016045559979) (lf 105016045559979)) (node (lf 794701) (lf 1103509464806129726) (lf 794701) (lf 794701)) (lf 3178785)) (node (node (lf 1302683) (lf 116553870114844) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 1053942376819408950) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (lf 3293515))) (node (node (node (lf 872488965) (lf 112155286536203) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 11543756844) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044949476249747652) (lf 9150611997831264501844) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735087) (lf 855785095276511268) (lf 8523735087) (lf 8523735087))) (node (node (lf 647215) (lf 954873077803057159) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 15301853284) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 1103503965234642976) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563640382)) (node (node (lf 1499295) (lf 864774699795087384) (lf 1499295) (lf 1499295)) (node (lf 35738356244535) (lf 1008918473160097844) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 1103509466014089296) (lf 1826975) (lf 1826975)) (lf 3244331)) (node (node (lf 87046201075363972919787536) (lf 864793387331960860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115943860034904068) (lf 9150593969139103825978) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 7674584201973245181964) (lf 131407143526567) (lf 131407143526567)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1103466580228128776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317522337872) (lf 999900283486847014) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5435957261) (lf 10200776728) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 5973385237) (lf 1103486373450989606) (lf 5973385237) (lf 5973385237)) (lf 3482023)) (node (node (lf 101715631349897) (lf 1008889887871205400) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911309487) (lf 7379535399074901999670) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564843680) (lf 8560036922513145774088) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567)) (node (node (lf 11208532131) (lf 1053947873035026460) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 1008911878103760960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274569) (lf 828750302298767380) (lf 7047274569) (lf 7047274569)) (lf 3162479))) (node (node (node (lf 900803498022609028) (lf 94561490010123) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1103472078054785036) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 8560145030894435418160) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 112160387203096) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719513) (lf 8486457131592242069548) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426865689) (lf 1103492971191943216) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 18143888187405) (lf 15704342556) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 7822338321638029361206) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 882780299661443080) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 125905692565637) (lf 112158642372636) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8486511190180933402696) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1071938082557329428) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 229387) (lf 1138821) (lf 1138821)) (node (lf 126456052375714) (lf 11543150636) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874249) (lf 9150593979034708475980) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 828755800930730020) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 1053942375476805643) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1103503964429336596) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284664) (lf 1044949469739286608) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235077) (lf 7379517368183718068248) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1008911876090232884) (lf 105015911211163) (lf 105015911211163)) (node (lf 630813) (lf 1103509465208782916) (lf 630813) (lf 630813)) (lf 3326241)) (node (node (lf 1826975) (lf 136347495333916) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 128649974218763) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 13422362676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747592) (lf 1035944470984310868) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411994831) (lf 828755801064947750) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 1053954470104891403) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 136355146301546) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 1103478676735262756) (lf 123709085524113) (lf 123709085524113)) (lf 17249018049)) (node (node (lf 48930482233365) (lf 9150485864056349065240) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956087) (lf 1008922871206674484) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 134706147213400) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 123708011454617) (lf 1008908577555300380) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 7822320312737077985344) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7305676342096147333132) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 12214845494) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1103478674856214536) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1044926379995103270) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 900803493189877784) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 16376307860) (lf 1103496269055787046) (lf 16376307860) (lf 16376307860)) (lf 3211529)) (node (node (lf 10404098780955983101962) (lf 1035911485635477528) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144299262110) (lf 837769594705231926) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181475939) (lf 7231916385199915925512) (lf 7181475939) (lf 7181475939)) (lf 3440955)) (node (node (lf 11476983971) (lf 954873077803057180) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 7822338331533634011208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032777) (lf 6493992585651732906004) (lf 8121032777) (lf 8121032777)) (lf 3408241))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1103490769752735756) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 936857586492899398) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897432) (lf 1008900882987483180) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426767385) (lf 1103512762401538096) (lf 66526426767385) (lf 66526426767385)) (lf 3178773)) (node (node (lf 10477894764999764770828) (lf 819749693805658140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 8265096208204882935862) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134550210374361710628) (lf 936823495189987336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3195205)) (node (node (lf 125355399856260) (lf 1053958868151468060) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 8634103157169387765832) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 828753601236353050) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 3489890315) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 9150611993433217990732) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 765702102512386084) (lf 7449960551) (lf 7449960551))) (node (node (lf 918828891648401546) (lf 954865381221548043) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477613) (lf 125359358771296) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 1103509462390210586) (lf 16040845519) (lf 16040845519)) (lf 2105581)) (node (node (lf 954846693886673028) (lf 8412535036313332006936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844155546) (lf 918844280247222324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913288357932668928030) (lf 1103503967784779846) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162407)) (node (node (lf 35736342732825) (lf 900819985864507420) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8265060181606887161914) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 828747003226963980) (lf 128108608643271) (lf 128108608643271)) (lf 3211609))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 15301640244) (lf 1417261) (lf 1417261)) (node (lf 12175328513094859710474) (lf 9150621013826612281444) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1076488969238724782) (lf 7674638259462424887334) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 864785690750517292) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 1103492970386636836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195139)) (node (node (lf 10268876937) (lf 8265096191712208519192) (lf 10268876937) (lf 10268876937)) (node (lf 96111964126363120197550110) (lf 1117009263874179124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510223393) (lf 6051162634893771505672) (lf 6510223393) (lf 6510223393)) (lf 3244337)) (node (node (lf 1008911880453079192) (lf 1116994970222805020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 8781695141208057757862) (lf 7305703363693911605260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079))) (node (node (node (lf 9739988966106397196292) (lf 15301959780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1103490769484300296) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1044936280029069354) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 1053925882802176024) (lf 10805715085) (lf 10805715085)) (node (lf 12416639143) (lf 7822284272944942678060) (lf 12416639143) (lf 12416639143)) (node (lf 2023647) (lf 1103478677137915946) (lf 2023647) (lf 2023647)) (lf 3326217)) (node (node (lf 12550660251) (lf 12482723868) (lf 12550660251) (lf 12550660251)) (node (lf 35738356162593) (lf 864791192469504054) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 855785093397463048) (lf 15772459235) (lf 15772459235)) (lf 3211583)) (node (node (lf 15235113123) (lf 1053952271081603100) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 828753600833699860) (lf 136904835899593) (lf 136904835899593)) (lf 3359091))) (node (node (node (lf 614411) (lf 105557411659787) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 1103509461450686476) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 1044946176573243466) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 7379472332187444281368) (lf 1269907) (lf 1269907)) (node (lf 136352328261784) (lf 918834384642424884) (lf 136352328261784) (lf 136352328261784)) (node (lf 103972048137830297449857048) (lf 134703731900490) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326229)) (node (node (lf 6375612447) (lf 1035922479140667420) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 954863185017077814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 5903624713299868942348) (lf 125909316706469) (lf 125909316706469)) (lf 3211591)) (node (node (lf 56628540203047) (lf 1035951066443415580) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 9150620998433449492552) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962059) (lf 1044936278955327514) (lf 131407411962059) (lf 131407411962059)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 10200743947) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1053967664244621340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458690218) (lf 8560081971703559094304) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155085) (lf 8456142859) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 1071984267011932264) (lf 2023607) (lf 2023607))) (node (node (lf 29139004497941) (lf 819738698689445912) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814563866) (lf 900822184887795764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1654938) (lf 134706147819630) (lf 1654938) (lf 1654938)) (lf 3293467)) (node (node (lf 1319071) (lf 105557411659804) (lf 1319071) (lf 1319071)) (node (lf 1597507) (lf 1026920779055136822) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 828743704692031500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162443))) (node (node (node (lf 1597603) (lf 102258473926667) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 126455380754476) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 7674638258362913259556) (lf 7449927759) (lf 7449927759))) (node (node (lf 385031) (lf 1008911876090232839) (lf 385031) (lf 385031)) (node (lf 105564995961004) (lf 126459138850916) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 1103490771094913056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140753864851644)) (node (node (lf 1302681) (lf 837753102030815256) (lf 1302681) (lf 1302681)) (node (lf 12953559213) (lf 1117002666804314164) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 1103512764146368586) (lf 15101321423) (lf 15101321423)) (lf 3326247)) (node (node (lf 87045020344130017658339344) (lf 1053942375476805660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 954865384040333370) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 6272631652368769122316) (lf 135805324288199) (lf 135805324288199)) (lf 3244383))) (node (node (node (lf 13221568645) (lf 12482723851) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 102266795671606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772262603) (lf 1117021358905032810) (lf 15772262603) (lf 15772262603)) (node (lf 7449944113) (lf 909828290939273254) (lf 7449944113) (lf 7449944113))) (node (node (lf 1140957193) (lf 1053967664244621323) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 6863008545114027376684) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933445) (lf 1103475378334548006) (lf 5704933445) (lf 5704933445)) (lf 3326211)) (node (node (lf 88520954912905) (lf 954846692342661144) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405487) (lf 1035953265466703924) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668560) (lf 6493992579054663139336) (lf 140752589668560) (lf 140752589668560)) (lf 3473717)) (node (node (lf 2617548835) (lf 1008911876090232860) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8412724209487914467392) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274597) (lf 828747003763834900) (lf 7047274597) (lf 7047274597)) (lf 3441003))) (node (node (node (lf 84122371432581) (lf 16643981323) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1103509461182251016) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 101166881636400) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 16577454263) (lf 8265042159511796252716) (lf 16577454263) (lf 16577454263)) (node (lf 53332287332377) (lf 134702523875376) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 2214830107) (lf 15033171996) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 8633977046484216512566) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 8560145008904202862600) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 55528894341157) (lf 1026932871938015260) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 9150539933640156676168) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 1044936278552674324) (lf 136355080093896) (lf 136355080093896)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 918817891967762443) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 126452293746716) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 954875279644983372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 1044923081460219936) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000834017446539126980612) (lf 900819990360948790) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 13691240524) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1103492969312894996) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 936857580050448454) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980732527781374738436) (lf 83571339853848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 102263037575220) (lf 103916399583387) (lf 103916399583387)) (node (lf 794653) (lf 1103490773510832196) (lf 794653) (lf 794653)) (lf 3211553)) (node (node (lf 12819095707) (lf 123151745187868) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1116992771602710582) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 116553869918215) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 12214255668) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 1026937271729553492) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 909828290805055524) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 1008916274136809483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1103509462792863776) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563509310)) (node (node (lf 100066162573458) (lf 7822320290746845429784) (lf 100066162573458) (lf 100066162573458)) (node (lf 35738356244511) (lf 1026932871938015284) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 1103512764549021776) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 123708011454623) (lf 900822184887795740) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1008908579568877626) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 738667310608580620) (lf 127008828350631) (lf 127008828350631)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 14227767303) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1103469878763061256) (lf 1679437) (lf 1679437)) (node (lf 202317522337840) (lf 1044936279760633894) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 2214731785) (lf 819738698689249304) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 1103489671985922086) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 828750302635262088) (lf 8486529178191163850776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7084410014100092207262) (lf 7822257256844736544822) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589553824) (lf 6494019600652427411464) (lf 140752589553824) (lf 140752589553824)) (lf 3522871)) (node (node (lf 11476967587) (lf 1116998268757737500) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 8634103152771341254720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032805) (lf 7010483405318030360596) (lf 8121032805) (lf 8121032805)) (lf 3285391))) (node (node (node (lf 109960827576452) (lf 819749693805658123) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697804) (lf 1103475376589717516) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 1044931877553242160) (lf 2007253) (lf 2007253))) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 1103496269726875696) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 2214830101) (lf 16643981340) (lf 2214830101) (lf 2214830101)) (node (lf 106115557171377) (lf 8265060179407863906358) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 7674737322161552801800) (lf 57731139018789) (lf 57731139018789)) (lf 3522881)) (node (node (lf 94569074278532) (lf 1008922871206674460) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 8634085142770878251080) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098570) (lf 828750302701420570) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1138716) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 100067101294636) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745161) (lf 1008918475173527628) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 7305676355290286866468) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 100064014286859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 128657088397396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1103509461987557396) (lf 16040714443) (lf 16040714443)) (lf 1121531563521933496)) (node (node (lf 83572884127876) (lf 7527091320773662916632) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 1026926274868150324) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1103512763743715396) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 14966841503) (lf 8456142876) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 7822320309438543102010) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 8559955859918876213260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 136347495137291) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 13690830900) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1663051) (lf 1053958869493825620) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 828759099599880230) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1117004865827602443) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 15704506474) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 134702523777060) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17248821441)) (node (node (lf 48929945329673) (lf 900803496814116888) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956063) (lf 1026937269984591924) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 1103509466953613406) (lf 53332690018337) (lf 53332690018337)) (lf 3457325)) (node (node (lf 123708011454609) (lf 1026922976333217820) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 8412616123096857378880) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 765688908372852748) (lf 135805189808295) (lf 135805189808295)) (lf 3424613))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 105565599039546) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 134702523547656) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7305703380186586021930) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1008889885857382424) (lf 5436088337) (lf 5436088337)) (node (lf 12416639155) (lf 7822257251347178405932) (lf 12416639155) (lf 12416639155)) (node (lf 134154714382484) (lf 134701315194918) (lf 134154714382484) (lf 134154714382484)) (lf 3227913)) (node (node (lf 10404224882845128286218) (lf 11543085084) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 864796144030826654) (lf 7822284278442500816950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806307) (lf 7305703361494888349704) (lf 6778806307) (lf 6778806307)) (lf 3473723)) (node (node (lf 12013854883) (lf 1008916274136809500) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 8265060189303468556360) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835916005) (lf 828752501322055700) (lf 136904835916005) (lf 136904835916005)) (lf 3441009))) (node (node (node (lf 106507) (lf 1053936877918584843) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1103492968776024076) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 108863999901766) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 128653061865496) (lf 1220755) (lf 1220755)) (node (lf 136352328261814) (lf 837769590141796404) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210304249880) (lf 134702926594110) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195157)) (node (node (lf 1302559) (lf 864785690750451740) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 8412670160794827784246) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603338648727093284) (lf 8560226073697495678984) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 1117009263874179100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9150611991234194735176) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407546245323) (lf 828755800259641370) (lf 131407546245323) (lf 131407546245323)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 9328558108) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 9150621000632472748108) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735147) (lf 828759099465662500) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891447050372) (lf 1026922976333217803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 126458870415456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8781650092566125297862) (lf 1103472079396962336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105533)) (node (node (lf 116558232961156) (lf 8633895965198249279512) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 954873077803057204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576329145188204574) (lf 1103509465343000646) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3211559)) (node (node (lf 53328528777241) (lf 918834384642424860) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 8412634134196832010298) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 7010456379322219577356) (lf 128108608643239) (lf 128108608643239)) (lf 3227993))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 15435874356) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 1053967665586847844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407344681134) (lf 8560081975002093977638) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695903) (lf 116556688949259) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 900814488306352172) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 1103496268921569316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227907)) (node (node (lf 12416393365) (lf 8412670144302153367576) (lf 12416393365) (lf 12416393365)) (node (lf 96114251527134608856891438) (lf 116556688949300) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 53332287299617) (lf 6272523563778688778248) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 1008911880453079184) (lf 102263037575196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 792710506137124876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615))) (node (node (node (lf 79791760533807327459983364) (lf 15435874315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 125356808634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 8781559999676346351658) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1116976278524887064) (lf 11879456909) (lf 11879456909)) (node (lf 16577405111) (lf 8486367059599694495788) (lf 16577405111) (lf 16577405111)) (node (lf 2023623) (lf 1103489672254357546) (lf 2023623) (lf 2023623)) (lf 3178765)) (node (node (lf 12550627475) (lf 12885426204) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 7527172402059630149686) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 891813890416492552) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 8338730055520019054755) (lf 1117002666804314140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 8265096218100487585864) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 6494019607249497178132) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391859))) (node (node (node (lf 1155211) (lf 112155286732811) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 1103512759985618956) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 114361558040656) (lf 2040055) (lf 2040055))) (node (node (lf 1466515) (lf 7822194189957278826520) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 954863182198259764) (lf 1531963) (lf 1531963)) (node (lf 14966939803) (lf 134704134553680) (lf 14966939803) (lf 14966939803)) (lf 3162395)) (node (node (lf 4228112411) (lf 1116987273641295900) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 8412724203990356328502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749)) (lf 3227975)) (node (node (lf 10846928735012479320070) (lf 1053965465221333020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 1035937873914544200) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962027) (lf 6493992592248802672672) (lf 131407411962027) (lf 131407411962027)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 10201686040) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 125352782102556) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852101) (lf 8412670172889455689804) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458493610) (lf 855785095008075808) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 42334217805837) (lf 837769590141796363) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1103486372243030036) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7674737355146901635140) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 1026904284635496472) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414162721943142426) (lf 954865381221548084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14899822746) (lf 1103490773108179006) (lf 14899822746) (lf 14899822746)) (lf 3326235)) (node (node (lf 12819112095) (lf 109955995041820) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 8634112154473037873206) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195211))) (node (node (node (lf 873787397950750852) (lf 105557411463179) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102815948431523) (lf 128654404042796) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595131529) (lf 1008922873220038740) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 792723700276658212) (lf 7449927727) (lf 7449927727))) (node (node (lf 385055) (lf 1008911876090232843) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 128658162139236) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 1103496268653133856) (lf 114912858317001) (lf 114912858317001)) (lf 69826438225983)) (node (node (lf 1499289) (lf 7527136356769936703512) (lf 1499289) (lf 1499289)) (node (lf 105565801365676) (lf 109959619084340) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321375) (lf 134704133767248) (lf 15101321375) (lf 15101321375)) (lf 3162411)) (node (node (lf 87046200935750735069642768) (lf 1116992771199516700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 8412724206189379584058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 7010501415318493364236) (lf 128108608413863) (lf 128108608413863)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 105565330604086) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15772278987) (lf 1103458883646619656) (lf 15772278987) (lf 15772278987)) (node (lf 7449747505) (lf 936849888703545382) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731789) (lf 125352782102539) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 7084369473998944649260) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933397) (lf 1103478676869480486) (lf 5704933397) (lf 5704933397)) (lf 3350935)) (node (node (lf 101715631349909) (lf 8412724187497681911832) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 125352782102580) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709957996704) (lf 6494001586253917896712) (lf 123709957996704) (lf 123709957996704)) (lf 3522869)) (node (node (lf 2885984291) (lf 1026926274868150300) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8634085138372831739968) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 7010456383720266088468) (lf 66527500755045) (lf 66527500755045)) (lf 3457387))) (node (node (node (lf 110511187435657) (lf 16644137080) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 135256306630834) (lf 1044936280431722544) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 11879587985) (lf 102264782405656) (lf 11879587985) (lf 11879587985)) (node (lf 16577388711) (lf 8633977040986658373676) (lf 16577388711) (lf 16577388711)) (node (lf 66526426865737) (lf 1103489672657010736) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 15944730714125) (lf 15301640220) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 9150485880549023481910) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 7305793433487435923464) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 10773348923200854310916) (lf 1053954470104891420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181639) (lf 954873080621727816) (lf 13893181639) (lf 13893181639)) (node (lf 136355080077512) (lf 7674755343157132083220) (lf 136355080077512) (lf 136355080077512)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 954846693215076376) (lf 548899) (lf 548899)) (node (lf 100067236438178) (lf 128651317035036) (lf 100067236438178) (lf 100067236438178)) (node (lf 57730333810761) (lf 8412724216084984234060) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726093) (lf 6494001601647080685604) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017453136398098442) (lf 918834384642424843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1103496267847827476) (lf 16040730831) (lf 16040730831)) (node (lf 206716307046488) (lf 8560226107782356140102) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83418980840614172431630340) (lf 6863008534118911098904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 900825483422728244) (lf 105015911276715) (lf 105015911276715)) (node (lf 696397) (lf 1103496271069052996) (lf 696397) (lf 696397)) (lf 3244321)) (node (node (lf 14966579355) (lf 125351036878876) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7822284280641524072506) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 116553869918219) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 12482723892) (lf 129205167022243) (lf 129205167022243)) (node (lf 8560226109437932765320) (lf 8634112170965712289876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438324303) (lf 101166076330020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 954875276826345483) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 1103473179177041956) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 8265042148516679974936) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1035940071326974004) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338137) (lf 134705073340504) (lf 6510338137) (lf 6510338137)) (lf 3326251)) (node (node (lf 106113677861009) (lf 918836583665713180) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907571876035) (lf 1035930177333149754) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 828753600296828940) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 125356540198966) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317119488048) (lf 1071957877524906022) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 3288473609) (lf 837753097467166744) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092722) (lf 8633895976193365557292) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 5704818709) (lf 1103490771497566246) (lf 5704818709) (lf 5704818709)) (lf 3383707)) (node (node (lf 1269787) (lf 9150611964845915668504) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 8264979114614571089974) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 828759097586614280) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 12013838499) (lf 105561572507676) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8634112159970596012096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 8560009907512451268628) (lf 7047258185) (lf 7047258185)) (lf 3309935))) (node (node (node (lf 109961364447364) (lf 954857684640038923) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719399) (lf 12885934144) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 1103478675124649996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 936853188446388286) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 954857687458938924) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 134701986283568) (lf 53332287234073) (lf 53332287234073)) (lf 3293455)) (node (node (lf 2214830093) (lf 1032220) (lf 2214830093) (lf 2214830093)) (node (lf 106115557105825) (lf 8412634131997808754742) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603338648727339076) (lf 891787498916200456) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3547567)) (node (node (lf 125355869642914) (lf 1026937269984591900) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278210) (lf 9150593976835685220424) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1630363545429098538) (lf 7010483408616565243930) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 94560953008139) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 102266124582956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614661) (lf 8486529206778466173004) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 7453250307880231714852) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 864793387331960843) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1103512760522489876) (lf 14966972615) (lf 14966972615)) (lf 1153058410180968632)) (node (node (lf 954846693886673028) (lf 7822239225953552613400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844221098) (lf 1035933474257109044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312652513787934) (lf 1103496271203270726) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3227941)) (node (node (lf 1318945) (lf 837769590141796380) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8265042167208377647162) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 8455946251) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 14227767348) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175202411205714526218) (lf 9150621011627589025888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407344877774) (lf 7231916401692590342182) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433739) (lf 112158642372619) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 819749693805723692) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 1103489671851704356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303889002688)) (node (node (lf 48930482233353) (lf 8265060162915189489688) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 1035944469373550644) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1103512766159634536) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 864779649745617040) (lf 1035930175722176540) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 8633977051981774651456) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 828759097855049740) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103486371437723656) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 792726998811541546) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1026904284635299864) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8633913990591875072044) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1103509463195516966) (lf 16577716423) (lf 16577716423)) (lf 3260681)) (node (node (lf 10404224882845061103626) (lf 426012) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 860289795624386718) (lf 8265006136212335362102) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 7674638242969750470664) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 15235080355) (lf 1026930672914726940) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 8412634141893413404744) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 8560027921910960783380) (lf 128108608659657) (lf 128108608659657)) (lf 3457393))) (node (node (node (lf 221195) (lf 100059182432267) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1103496267310956556) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 1044943977549987910) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 864791188308672564) (lf 136351858475160) (lf 136351858475160)) (node (lf 12691900403601361141784) (lf 134703329247300) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227925)) (node (node (lf 2214846491) (lf 900814488306286620) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 8486457137089800208438) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425541) (lf 1044909887320686600) (lf 128108474425541) (lf 128108474425541)) (lf 3342661)) (node (node (lf 125355869642884) (lf 116556688949276) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1026930674659786824) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900334251) (lf 7453250302382673575962) (lf 130307900334251) (lf 130307900334251)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 100059182235655) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 1117004866230616140) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 7010555471708161441828) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 102263037575179) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1103473178908606496) (lf 1712209) (lf 1712209)) (lf 2007277)) (node (node (lf 116558434312324) (lf 819738703521300504) (lf 116558434312324) (lf 116558434312324)) (node (lf 855786745484361882) (lf 1008916274136809524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 1103512763877933126) (lf 1843423) (lf 1843423)) (lf 3227943)) (node (node (lf 53330676293661) (lf 954863182198259740) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8265096210403906191418) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 693631314334793740) (lf 135805726957799) (lf 135805726957799)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 425995) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 15704342580) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 9150639029324633423974) (lf 13893214411) (lf 13893214411)) (node (lf 131407076245678) (lf 855785095410728998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 1053965465221333003) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 918828887084269612) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 134701180977188) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3252619)) (node (node (lf 10805780617) (lf 8486457120597125791768) (lf 10805780617) (lf 10805780617)) (node (lf 96114251527134608856825886) (lf 1026943867054456884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738332016672) (lf 6493884492663606050824) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375413)) (node (node (lf 8265006124671624741008) (lf 900825483422728220) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853765) (lf 8412670166292385923136) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 855785093665898508) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 15436177510) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 12483280954) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 1103496267042521096) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 882806693846089776) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 83571339657240) (lf 14026940557) (lf 14026940557)) (node (lf 12819292339) (lf 864785694911365164) (lf 12819292339) (lf 12819292339)) (node (lf 16510599366) (lf 1103490771766001706) (lf 16510599366) (lf 16510599366)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 13422362652) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 7822320307239519846454) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 1351717) (lf 109959619084316) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8412670170690432434248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080093924) (lf 7453250299084138692628) (lf 136355080093924) (lf 136355080093924)) (lf 3252619))) (node (node (node (lf 1269899) (lf 116553870114827) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 13422805064) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1044949475108126800) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 8264916047727113371672) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1035927976698888244) (lf 34638576050203) (lf 34638576050203)) (node (lf 1818826) (lf 16443179096) (lf 1818826) (lf 1818826)) (lf 3195163)) (node (node (lf 6375596059) (lf 94566456066076) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 9150593966940080570422) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 6124985642184786214924) (lf 130307497435301) (lf 130307497435301)) (lf 3260743)) (node (node (lf 10847144907794593103878) (lf 1117015860944044060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9150639012831959007304) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 828753601639006240) (lf 131407411765419) (lf 131407411765419)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p31471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40560a18070a027126426f5011825a00547c3500f827601a2806c03f1f01402e14382a88df31f3437c500986b606923bec38d1e911bae05686eb0fbe1df47ed50078ef21b42361c05300f61b0c7ee500585263e12801c76f0eda0d82800c2cb1fcd3ffe22684b89ffb19c47b94ffb871a3f327adcf5b01593cbe13a8f2e9ff303ac7fa4ff78ef61e1e3f887869feb020414080c08dcf014c05686e70fde1b4402f80031e613fce07381b89fe312340604fef815a1b9c37587ef0fbe1b443be805d000a0f627f6c0ad0dce1bac3f787df0da21df41ec800500bd3fae14180c09fd310242524f7b80c63dec0d54fe7825e04b27f2c02b01193f8e05a82a89fc31b543954fc9819e11f47e44fdd88ea014c1c68fdc9fbf014c7eec3ff07b53f567ea80ac9fb7014c1ff83de9e6f3cdc0564fd9852618f27ebc28d0c793f5637586d500bd1bc637880ac8a3b1a9c28e4fd381ea04727e8c0b11f9f02ec1534fcd8bd610f27e5c6d50f253f2620286bf80a61afa7e3c6e701593cc679881fe8fbb1fcc3ee86589f8b0cbc5224fc180a63f027e1c6d50e753f06017805a9eb73d6c10143418d4e0d023afc7cd0ebd3d0e0568f4303553efe05880bb05511cb63d4872c8eeb1f7c3ba4fbd839a09927ddc0f51f051e0e3b187828e471c8c0564fb9809209447dbc1cd03d91ba637480ac9f6b0b5c1bf4fb380a60314044805d1f631b54370421d85fe08727d7c28506a53eb603c821c8e831fcc3a04fab865e0d727d4c7f90ea31fcc3a84fa781ce0aa27d2c7950ec61b927d1c28305513d0603e80dd04ae3d027d0c1b30a993e7e3f287689f3b1fb47834f9b8506083a7ccc2831e493c1e338868a8e9f3c1c3a747e58fce1f92377c6ef01593e5e15882c69f2b0ac4181476586ba1d943a74f9385620b127c8c18d06ad3e3e2e38ea69f1b0ad419b83029e57036c7954f8b891e18f23fac7f70fea3c6a37ac6f50fe21b4a7c4c2b106061d3c3fb87e10d153e1e070813f00d13e1624780c08e37036438d4f8383220b640964f47843e02b47a387288e4f1fbc3934f8181b201a27bfc03f1d411c7e3ef871e9efb050c0344f7b8e1e1b563ef86d49ef31fdc3a74f77817a0d5a7bac2c51ee73c6434547418e820b1236fc7f10dbd3dc674e87b09ec701e402a81c91ec6087c7b7c71d1edb1fc43944f5b9eb61c7a7abc0551ec53d560bb8163015a022c391c6e70fde1b7238dc07d1ea91b1e30e8a0c8d871e0c05686c70de11ae638d87230d721b0c36887811ead3dae37580ac8d7f02b437386eb0d721afc368877d1eaf3d5c02f4f69870e02b41ed86eb1ecf1f7c3be4f658e461ea43c04f63839207fa765c0431d953d86044829d0dbe1ce63f887389ebf01040344f5d810612240604f5b8fbe1baa7acc41f0b6d1cf6361873c9eaf00141ed4f2b80fa3caa7aac03f01293d4e02d8f2d815a3cb43684f51851e0b5c10747038f9a1c0a7a7c28f05c60d5a79ecf3d0e353d362eb81f29e971fbc38d46ff8fe21bfa3bcc7ef0ef13d2605686eb0d7e1df41ec4f478fe21ba27a2c70b034d3cde79b86ee9e873cb43854f418092025279fc0f502593cf63f786d09e771fc437a4f39883e137a0fbc08103ed3cde0fe8f358d861c8a357c6af0bda3cce3fc87c38fe61f0a798c723015a1b0c37741f7851608d20f7c1ef002e07da797c1c903f91cde14e80ad0e6e3cb63f786e69e57011c04a4f29816202cc1ab4f27851e3c960e5820e8faf072c10846cb8d961f5a791c6710d563c8674f86889e3f006401281ec9d6301147584ea181b201b21a8c6711d410d3e1a880bb069d1d3633683b709a11b36366874c9e073c0c3a74f1d8cda1a4a0ebc1d503ae199a2ecc6690bb21a42367c6cf0fe93c6e33886ac9dff3bfc3a74f198fc63c5e3f987408d931f94364876906b91b3e36787e10d193c5614b835c9e2704041634f118cfe19a435982ed0d253c3e338868c9e1b3b6401347658d9e1d92785c6790d593c260d0835e9e0f1b3c3b2835e8e931fdc3a447438e860d7c36487689e0b1fd4781c7f70e7d3c0615782c69dff1fdc3f04efd8d921d2c1674efb8fce1d0a77cc1db051a08ca77bc28b04613bd61448232897f183c2228468896b12d405a84be9de719e419982cc9de3005401183cc9ddf0c6418e8081039a0a2c1194eed81c601a2775c1391dd303d408a4c17982e306e2e285cd1839305e60d85c9182d3b9e7738d7307fa35ba34bc6b10d2d3b9e6b88d75080235b2772c32306393b8e33e86948eb31fbc3ac4ee1864a1a9276fc0b5017a06e26b8c40f07f635c276ec68107dd3b6e1f785a58b3616943334ed9839e07443334ed78cfa1a4276ac0e1030a04fc0db4ed389360302768c6b30d2d3b3e0708185027e06e2766c0e1029601a23d1c7ef0f45070609c80f5022d06ee0e080b103753b2e214806c9d931504763c48d09793b1605d81bc9d87038c0364ec1884e01b275fc0e71d7b0dc41544ebb894a1de43f7878e9d730a1c31f4eb78a861a9275ac48b082e3ace1c783ee9d57122c7554eb181ca10940364eaf8916107c1f74ead81ca10940354eab883e12f2754c1d304613a9e34585711d4b1f8c3d9c7f30f653a8e30b86a4895712ac25980c09d431a2c3558e9f8fc23a763fb87f49d3719d43464e998536193a74bc2b506560c0274ac1d30512085a122c29b0489) (ReplayFast.packedGroup 6 0xc1e1588306a1f7073411945f380f601e42f950f98fca1f122f9c5530be50c2615a833706113e4614583131f2143de02a87811ece3cd47b5800903fd43d603e80db018143ce00a81eca1e3012c04b50ef809a07ca876c6df0ef543ae1c6840521d30f6c873d00700bd3fc60c480e91fe143960b58088a1c709c41ad833aa1c319ac0f950df8062033c206805ea1bb158430143818dde0e0419d50db8192114c01b808ca1b300c41fc83db21af401c02e50d5807e025a821c0fb208514a629484fea1a7062c07d815ea1a3185c23750cf816a02cc82e85610c7941f6044907d034d433676886970379432e0718ec1808a3b02864c13d0259431e26983d2a18b147c27f50c3829a04b2860c0f7217f060c0af50bd819600dc22a808ca0f3183483c4f3780ee015413d817d1e6d42ee07582a6a17300bc02f50458ad2411285bc5a90b5e199a85ac78307b142ce79e81fea1630a141b290aa88cb0ddc1b786a486d3122c1f7425d84ba1192151c28501ce0da415150af838a3f04856cf3d03f93d967b28200a15703ac15450a988320fba853c4790f5d42960c880c0a14715040df436d86da1a92850c05d213f3ec4045509d809a3d8a835c18520d5426e0c9812ca0d70dc483550998c1e182284bc55b0b01425614382a2a1270a1c153509186d2423e1428fa6a11b09e47b54347868e0302845c285032a4062844c1951da53d7e0e3821f1ebe079a843c63f0c7a42162b08608a10714f42525081870e0f62802c191200941fe0d3808b20fb1b7c38643d19f8e0f4283dc49b20b93b4e1498ed2a0f3156c3044f659eca0f7a83bc6f70dc115e62bc8666a0eb0ac4180507388aa022a838c2c51e2e1d9c1ae506f8a7a069a836c48b096d41ae0a081b6a0d300941e750678822018a832c00507b1418e38a844d074d41860ff905f8e4a1e0c1ee4f458f5e3d1282ec2930c7d416e266810c8df30afc08a46c18df21b0282cc05f1e7a3cba82bc6d500bd3ace24c8eb2a0ab010c0345053870e0f6a828c36705e51196232809884c71264060425f84c61a8c12f5035871e10641e84ffb8c1e1a927f4c2fd06b20d327f2c0df08c602627f0c38f07a13f7e396821e9f9b18441324fc99fc2017a7e3c3930ccd3ece14983549f131d2439f4f5f8e2e1caa0a2c0e1028a3d7a773c0c9006a090c7734f7b8842409a7b1c0f51ec304f408a4f5b847640427aacf6507b53cc60298f7a9dcf01d47b0472380ea1c8a771c0551e613b5e02a8f5a9ae319d47c447f7818e3d523f9c07b1f911b0e23e86c28d73015c35c421d80f208723f8c0d11fd11fbe03d8fcc8fcf01ec7fd451d890e14723efc0751f651f6e3348ee28fb3170c77347cf88ee3f7a3e6c0751fc91f2e13a8f628f8f10446b8405f80a6017a02dc05300b50186029806080bb014c02e406380a6018a0fec05503f9023603a808c843f01e410f415380ee054a0abc07702ad0f7602b83dc87b7015c1ed408980ea022221cc07b08710f6602b83d887c3015c1f043df80ae0f7a0aac07702a9080602a8200840b015410241ff80aa07fa101c055040510de03d8436887701ec21d408b80ea022a047c075011d088e03c8222887b01ec21e422180f208823e0c6691dad1efe0a090348f7b1f9c3de474b8fce1d2a3dac7e70f691cc63f987308d7b1f7c35e479d8fbe1e7238bc7df0e2d1bde3ef86f68f5f1fbc7e347858fde1f2a3b7c7ef0f091db63b7876c8eaf1dbc3ab47478ede1d1a384c76f0e111eb63d787ac8f771f643e347b78fb21efa3d5c7d90f6d19663fb86588f531fdc3e047638fee1eea260c76309811e9e3b187aa8f431d8c3d047958ec61e523bbc7630eed1e7e3d487ce8e331ea438c47978f9a1e9a3b9c7cd0f3d1c463e687108d771fc435d47158fe21dca362c7f10e2919663ed865889831e5c26040118d8a0042360c6c100211af635e80108d771aec0084f2f80aa3cba0a8c17702a1176633d85d89e3b19f478e4ef981023be277ac0811de93bde0408ef68d2f19a434b4ed18cd23b42827c0511d813aae0728eaa9d9303a4764409d80fa027204cc07d0131160e33585828897020c2254239810208e2118c081046108ce0408232846b020411a4ea981023aa211bc081046d1a46334869089a719b4269409780fa025a04ac07d0129026e03e809a8b0319ac2c045898cd616222c2c66b0b09161e335858689a319b426844d58cda135234ac6690d291a4e334869282bf01fc0af4fbb827a3eea761c0431d853b2e0728ecaa09b184c352504b826e069a824c185028204b2823c18502723cfa0a8c07701e205840a84f7b8a7a10447bd50458ace009a39ac7d90e69410e0c2813f0259410630b8260a02309c4069835b05391ce60c2813f20211ca639c87289d471ad41928ea28ec302cc31f43818f521d821bcc3810d3a0de23c6c7630f193bb60218eeca01f010480746fd8fde1bf281fc0750192090c01a8088a07b099c81dc0dd055140e601183d2a06f03dc0135035830a0b6c0965033807e3e1a818c185018140be01283d2a05b072c0f946ed839607c2056c0ad0dda40ae3e687a70a2d3ab60228eaca0530a343205027808601b2812c4970b813e0601f8f80a04700fc76650218dda02b27c0c1431f01407e0218ecca03b1084036501b81d6122c060501981d63fc2391c7230119405e4cb83331355)) (q (ReplayFast.packedGroup 6 0x3ec7c1527b8c1e159c2218602a4f325544b381e512ad432607a82d5219149de34085b6a4eb06441aa46398396085a31bc637017e18e2939c22b04c149c6362871ca4df012c04a526d880e115401b80cb08ee0e1c901877b1ece1c543c983a509ca1292935c38708ee42f437092699ece0f62933c045084e01aa932c1b91dc206da8eac6730aa247543455237a46e1a2a8ffc59323fd496e0b5925a8e2f1b8438b81e68d9f1b3c354524f8066493a905c1c52415498e08084d2a4c31b2434751999f5a1cb48cc525f88ae497626983cca4b7090c044525985360d8292bc40d1a19494e0b59252a4ab01e40e486baa4a7031c04552518066059c086524f82d641fa83bc033018e41da1b9c24301190db61b9836ca49b1e9c28b524b838a07f22cac6230b294926311833323153c663458f19058d39ce2088e729d27100c1ff84051d25491e0e48ee2a48b079416487450ae93d5e13a8f56a4873c1c33886291d3e1aa2920d1791e0d48fe7b98f00a47b0fc42f3523b8fc648e678b8f009d1f3a3c20884131d213a3e74684151d1d48de32c87e0a46b15642c152338bce17942ac85868fef01dc3fb46618aa215ba2dfcf17059116ee2df86610b7548c62018e76a0ef05ac83b522f8ce21aa2916c4450c0548ae1978f1aa4530e3421b52278e821f8a912c1e50ae941de04590770219488e007800321d148861d387150da5487e368877907b143b6876808aa0e30abc83850d9870e436290ec7450589486e31186a8a4330ccc785835d242f1db43ff52159dc6484e00783e0a42315642de520f80d2005c107520d8dae1dfc1ff83d9000a0172871c17921c5482e1378ee2a4131ae40ff5207847208cc15b920586460c62901c38707ea0f62900c1c523ff09f40ff51fd89a2046a8fdc3db015607fa82bc4a520ae1e4a8fcc03f01b201aa8fbc475089e47d621b83a523e71dd43c451f189320fba8f7c6330ac216da8f6c289049e0a9a8f5c0b5016619028f4c0f102ce054a8f3c27301923daa8f2c1d7041d0e661cc8666a3c709d410251e1809e10cc1e7443f887e14a28efc3c9009a161a8eec4ab0a89476e24a85fb0732112a8a0c321228147668ec91db11ae04244f751db820a042c49e51d9920e263c0838b34a3af084400e80c0a3ab1f8c3d9856ea3a70c8435251d18d0a199a770c6b51dc1473e2a9856ea39b061c8b051cb8ce21a228e4c44508dd46e62ac91b8a38f1a1426f43d58c3a154c1ea85eca38b186c2ab85eca3870ebc1e08026a073005481c51c186660d7a842c083010242128dfc2970c991ed63da87d4a37b15648ddc3e90b7942ce859805e9cb7396c6e0823f1ccd46e62eb8580a36f12843254503810601fc28151b5895a15326e5ce9d0d5537166e58dc502c636128d9c2c70e8e1fb434651b18cd6185435247458f561d126dcc2af020a0b1a6d3c33706a12206120823d1b7120c68438606903b1f8c78b8f92901f369c11f8e1e9013154c2b8480390062074404810b101d207608381051101200e401881d021220c28d7c02b00b546b6154825e8b33166433350eb8f761d5277ec265016e02bc1544e0788fa43aa6fcc5590ccd37360098dbf803a07ca6d1cdbf1bf136766ce8e071b9a059c6d14def9dfa1fea6cecd9d1bdd46ae16786cd0fd946a6041807f0a09469e015805d1f621f327c4c675056a0b1c7c482cea34b19f43494dc78cfa1acc3494d9d9b8e05ac6ce4e0782c2058c6c34dbf9b7e058c70351a38512074c10851a185061f5a8cfca9115020e7c539519d8d32466e0ec81db0ccd466603c826d0ddd42a61c790a8a32f12041c6859307c146562c983dea32701ec23f87aea32309ec0c08f6aa31f03741268098a31b0634189815ea31719dc355518981ce461e0c380c0a30b039c8c1c1890181460614082a6a2ff122c25c517d839a08c28bdc0e120a945e63fa87e0a2ef17342ba8ea59d4a1a2a8b7c451089e362217cd16f05f145d632691738d961fa28b7c67d030e45ba8b8d0d707b145be0df86b105e61a4a8b6c0e901b6363a8b5c47707fe439e87383dea2d300ac228808aa2cf013408d51658bd610e28b1cfb10111416e01d905aa2c3020414580c0a2bf183c302515d851e083a8adc40b099a13d237ac40b099a1bd402e5159850a0d5237ac6f50219455e3b3835ea2ab01442be81f2a2a701440135151838e09047d6514f816a02cc31e514d85420c9430b809104c91ca6136829d0e523eb28a5c26d038e08f410f5149890a16341ed5147817e02d4108801700d91f1624887c4a28b0c4c77b42ab81ba0262152c2ab01660a928a1cefb0ed145061a182b7062d44fe52085cd147544f61428356a277126c75c51398aa215c289bc6b30d49047e07b815e8233047c00a8118a26b18743555133876e1352898c6b10f8144be3dd85f0a25b0a2c1aa512b81be12ea3e2c39507dd0f562b787b50f890f2e1e5801907a944a606f8098a24f012c22e83910799449632a856ea2470cbc182512180ea01e4123511f8786135288ec6b50a89446e1578333059d44662228504a22f0f0c2c35115888a4312889c7531df63e5a2f8c61d0be144462ad8602a21f111427f510d87361342885c7e30d194136335904ca2130e6c2b751078abe1574013510586461a92881cf9f06bd091e14d8246a2030ef426850ff8456181287ec22b062d) (ReplayFast.packedGroup 6 0xc5a9c8c6710cea19cc5c4538fa5ae199a519c5d314654e362e98b1ea7170c6418d8081270d4e2603f808106354e1e15e82bf004d42be13d90aea70b0a6c1ae5383850208ca77cc3171df2199a9c0c39108954dfe33891b2a6fb18749174f218c3a13cc2e98f20a6f719ac15e855f0ccd4de63a684bc9e271a1495746578cae3c4a9bbd1751e0d4b8e08092e2a6eb188c2e4864aa607184c9814f139e2613529b9c6190c994a2e01382bd25153bd68a083431de94dc60f285cd26d719c49b54c119822143428589e6a6df19c433a8b8aa6db0f0c268536b9e0e4da675387e30caa1d0290ec65324393046608851313f94d9e0f28a208e8704140cd8742a6cb1a0c2b28666a6c707945145361878a11c22dfc1010b7d4d7e3328316a6bb0adc963535b89a20e6c752535989a2134c9abc39126ab013c1e74bc982023c024e6cbc90a1a2732609c2b706960c5a4f4cc1313d2142c4ff4c138a261434609535381a6482a297c33325d614e4297835f242e3c2a975c3331d364bac3f085311d3a3c2a9a6d34d0a1614344f253518a1614344e0534f8a2625929a6cc0f0a2627e29a5c683251530569a58c150a2628029a5c50b0a1a27aa595d34b1656144c4c6534b8a1614344c45349965a144c4c7534780a2013426a534583ca2a42364c6c90d1541c619990709d4b3a948e74f338aae3ccc9a24a1983ca28629a2c62d0cee1aa2885c2af0fba442a486c10712194d0e32d865d0b6d483e071920ea6830abc93c82c4a67f08648a0533d802e3e6a3b1c7630fc13e3e2a886731f1d3c561948f149bf31a146fc5227a44e3a6a77acef5255d4cee34083e909bd4ca63399328a673186498553378366152299ac1e5180b0abc16245578aae18b42f649e386420adc1a1831893c3278c60289e10a1627b2602c50d0a2630124f1c50f0a1214444f153338092025a5ddcbbb0a26270a998c29704c14cbe24485448e870ccc3a1532d893e1512995c15d0a014ca62e3868aa64f0e54248844aa44f0abc913532581260992991c6810ccd4c8622b84d0a63f122425e45bf8b7e1a325f4d31f17d213cc4a3531f89da13c4498531d817a0d5281bc08309a2134c1c89036a6370c9489b5319a1821522975c33325d54c5e9198588a62b06341a95313895e0302988c109058d4c3e33486b10d494c3617d8cb4a61719e419986aaa6131a0426f53078d02170291bc5570ce648da77fc32f1e0e3bfc83a4ffd9ffa3e5a982c5c92436324e64987fa9e0b3c143555303877246e2980c6230b923c8a3a1c7431e014bfe2e6864ca5fb1f0c3e9864aa43719dc90d4c2f8c4630ba97dc10b0212237a2dfc5bf0fc51f6601382bf0ccd1f1e3ec87c6a5f30ca492052f78ba2490297ac01903e544de33491369e070c1c7818f92a5e7186c6195179a2f21a32978ce9d23154bbe3a382c6a47748ec74d52ed8be218743dd87fd0d554bae8818e9aa5d30f1c973c1eb0b0d324e3f28f06990f324c64386a7192d462e311918aa5cb060c06052e383be0b22970c5911e414b7e2e689dca5bb138427189dca5b70e848bb52d985020aa296bc6810bc943e687c85f0a5ab19f435b52d3883a17042ef52d1830606f2967c4870e4534be7d486aa995734bc299853d19554b363118da6a59719c433a8b009a5f32a429b8d2ea4b713842718b24a0af034482b507d818e41f2861c19321853cc60688f30821f00ec08751d58b8e4752927c0d324b54836063924e8b2b19dc2ca51f781a24832440c38923ed203e440880ea3cf01d48f3519180aa4642825c0cd209545ae068916a8d8703443614ed380fa3b4a939c61124e54946078925086e700d41b9525580aa4952907c283241d4b260bf8156a58f19b48e85195890a4652839c0cb20e545fe075917ea3130a148c450e58066439210ec27704391fbe24087ee8fcf11f43f3451d830214723efc02b0fbd0b4e0ea82d2a50f11d494352538066494a75fc2871d7d3d3e0c88f4ea273171489c52c586663c2a961c1951f65097606f825ca0d7039c835501d81c640723e6c0c50f9944463069110a5831ac48d24ef98bfa3be2754c2891d514afe225839109a94af62c99208a57701dc03c8306a57302cc05a8233004a112a95bc49b256b0a3406052b38fca1a2a958c5d50d214abe15b82e890fb21f4289881aa55b471c82352ab85060852087c4cd021d45c6010801503e53fbe7f78001001645c2169c2d304254aa60e58212a54f002c1ec52a5a4460802951c55b0c1a160a950c64f22e61a3a94fc0cf24110be61b382f8a53b0e1c1ee529b81be026a94cc23d20214a5e24a828d0bfe18ea904d2232411478e0e491e2a527013408e4eef81d6039c2a34c3b8b9e4a4a5fec5cf0b96174c61d4bf997f22ff430d8c0097f3188c30e8bf89d1f1a0c2ac85b694f3172453c47d99d1e1f626bbc0e3055135d618e824b1ddd1f1e7478d750f8e35da749cb2117be042c4eb4e8f9d263a3a94aca772527174c554529187460e845384bf58b8a173c2e68bfa97e32fd42e48bf0a4ff00ac93f4ed381b23b4a750c03f08523a8286ac0d921a9045e02080f50276045a947c1cd03e14a360c7811ea517199c7e392898aca009a790c6711e421aa2943c389089e10da942c35706aa0c8418e52838b4247c2940c0e5085201aa77ac1d31de949fe062916300b53e4616c8f90a4fb))) (q (q (ReplayFast.packedGroup 6 0x4ff408a50ef9db243baa4cc26f03fd3d8607a804f1ec1525e07a804f022952568cd8230a927074c2d18210a92308fc136829c9f873f0c14e548f8e2206aaa46c6d70ee613d2a45c38d08fa0f6aa44c02b00b94e062449380a90f057ca40c01529010c0e15a8302a90b063c0af4d9980f201dc6cc546d8af651b2a41c1c7047a1ca2a40c023079d500e0128023280551fe0e281fea8fb1ddc372547b808607cc0f686150b0141be06a906ea8f3074c144820ea8ef3c940219475816601a2a39c0e31f453ba60208ee8801743dc1ed800b001e3b8aa38c2871fc63ae2841c3fb210551be1c893aea8a31834a28536980aa0b42997c29104294876290932f09fd40be8178651243940be9b4868a83eb014481781f4a8db01440fa4ae9841607b247fc56307d616f247ecae911fe138c47e4af195da2bc4272890095d313c42758ae8a8d7188c2e48da6873f12841cf87b58c961ed42b752e986a24ddc19492e88703060423c83808e6f11e40c08736a88b112427f47ab8aa61eac3dd94450ae1506630e941906fe0a5c9bb52fda5fa17b2a34c0511b7944ae22d912aa8cf1ac4348538ba716519607d8026a53f09bc94f4def8cf237bc78554639fe2122c26f54618c2e0a927eac0531fa9517e040807d04be20f2a2ec6970979509e01680f102c203340a9942700b9516e2419202a8b3020414480c0a8af11f41c683d8a14303c40bb8152846b102c22990a083b708d411881db0c051bd629a817b20950dae01686f486c70dac1b186a4a8ab0e1c1fa84cd0749514e2ff8fd6a8a3156c3024f959f2a1d9a9bfc0cf00bd48e63ba83a68fd7158487f47ada4721fe229fc2b126fd068e3f6876d0fd61eb40d1853f01ae0d82a27c485038a3d52a26c5ff08953e563a88f94a897042c78054498bd218ea970c59325c145ce8b9868aa88f3c5c15886570cb10b3615a832b059951169e281df0432098287ec32321f94ba614b837aa56343fc115935ea1ff184487f5207851a466c903524f8066493a8fbc47723ed49ce30b92e8a22f184c88b4ed3832a3b4a8e4c32324e50dce0648372a2ff183c8e450e5883a45fa5e8c0c721c91a4e30a8bd08cff19fc35886928cf719ec9585443807210041c3856d288313341d44f558b263d548ff543f881200c402e543d8e421b5ca1dc05b000607faa1cc2a1053e0302a1bc04100d550d60858f96a86703a47c25103a2061a2aa18c28723094f0e9e1940ea85f0114037542da8360a9aa15c07d010611baa14c0d9013115762ae83b50b01509e37f86d2a84b16c433354218c5a2cda487c32f121d0d4e0ca8352a73f4e7c284850f17a92f462af81e90b052e365c68bd09e0b0cbc7828f92a827147c2804e578562508270dc07f01020c726dec083282536d60ca83189b5b36b472b8dbd0482389a6d6cdad047a090c6da4dad9b5a08fc70d542386660cbc5625421865e0c0aa0fc2e9024e0beaa0ed39723a1506e14082870c0950661948350a813156c2c19409282f01442c05073806e41caa0ac18b01f604b2879c02121e5504e1c88026a82317ac10f511b851e0842320c2930c812ec633c911a971b2ec41958b8ca81f0cbc1af540d888211a2a05d3af0a093f16017916a96a31a0c9cb866692672d444994a6f805a017252fca5314be0cac5374a5594aa3f145234e599cca38bc11e8e58a813156c3048fb70b054e5e15c93969fcb012c7f253978576009a25bc48d096d2956199833714a92e4e148821096b32d6449684f117b92d6627584e3125d1b3e33886ce92672e4c19b8b5889df4e5c49984ef1849501e8e194058d0a0aec3334d2f8a2a324a182c32f1a5e0c12492c32b1249500e1608fc69fdf015c7f75401809e046a9ffcb8f066e2d525a8c333065e2d429fec0f90ccd207640e8f06a45f0cbc8c54c93992648ba1a3c345068d4fee3088ee0a7f33a7489a53f78ce213229f9c5cd27e54fd630e93f386660d429f8c7f90f66473a264c4c91d4923ee9f884e709d623ea9f8cae309e623f29f7c6810b714fb684d84dea7d7090c93f53e9816602c41aa53e78b9e2c929f2c5530bd94f8e1f48430a6d707949b553e18d0616e29efc33306b94f7630e917523954f6e0f28a1ea65b145499644a9896212a406053d98762134290ed21d0ae14f5e34086672513158c94453d5876213529e9c5cd19264df28bcc67122f11cde13880d70e6d4f4614d8e990a760d829e7c61d0bdd4f363988766a73b17349ce53cb81ae1ca29e4c66524ed46663b786dca21709b48cc4dcb8cea442a3e8cdcb0fa14c461579310a78f079451553c58aa617ba349c2ef0d253c2678493c3a2860b1a989c4a726254f060708070a77f0a448f244ef89de2f929dec29b14c94eee30e9376a77310d41cd8468a76f470c2c053b58c3a4c2a896c31d225a0c629d9c29b0c994ec61e085848d53187433c86a8a75f124c22553ad8fd21edc2cb51bb8d0246ea9d5c291041d4ea61f48432a70707349c153a78ab216129d2c3e924ed3c4e1a18f12a747187432553a1802e00941e64df98cd637e29cfcbd30a162f729cec29b0d914e5e9cb8932a737138c27384eb125d4e6633c86aaa72f13942748beea72b309c2788944a4b718741a84949855e19d416644e192922c945a084e1167525264a4925b09da2c724a4cb1f09ce2cca499c949126613844a15393a70e) (ReplayFast.packedGroup 6 0x4fc62a802d29c6340c09781bd19fa034402e86d10dae1de43b984e10736133427a85331a021e6426c842c8f3319ac33485e309b2162c94e8cf889c30b444018141027e3154097802d037a33f4068805d0da21de4a718bdc837b0b4440194e30282340c3cc81bd099a13842118cf6837b200c16881bd035e050409f8c55005a04bc335866d2352518c67d81ef196a4d1451b4cfb84d60d6411d829f19ca033c7e1805c993319ac334923c97bb340c33586691932179a0dec2d11006050409f8c55005a538c68181850f3204bc3358669037a030c06d80e918e233f4208805d0da21b4c36b87791e761dcc5ee84cd09c23266a7c8cf908ee0f7c2c585de97bb0b444018141027e3154208812f24a213d464c85331a0213f426c8cfb28ae33e23ccc2d1100604bca71866b0cd214b40a0813f1a0631540168bdd099a102c27a87990ee61de436b805d014203449018cfd25ba33e278dc6751ee63012653c45d21e12f7668195190a3e544259cd00707bd2c1e9b38a9a85a3132c16843198caa0b12168c80305a2049c3368a4a85a3538c653865d0cb6197c35086690cda1a7c16582d11676137c33a85150d161f8474e8bdd167a3c6c19b8c93160e186418c831709fa51e4301930728422ce25eec66d0cd22cec194924116790b4616886690cda2a5a168c2af100604045ee82cb0cd2053417a94e323ba329ca8a86750d161fa43f086cb0e920b44167832926e54d169a2866d143d4dce34c86a106fe0a5c0fc865d0cb65234a7093730b81538633586690bbd4d16335866d2689523629c8cac994f4774a71866d09b22a3c3358669194e523496e8caca91b329c33586690a6a34d496ec41d0bcd4b4e1bf82f4a3bb1a642a4852d0cd619a426c91dd0bce2f74401812f29c632b46328d1d005a0334201948d00b94776401810117ba049c8d48669029a0bd434c854909b2153424681930a5a04bca7183f129c253a427a87730dae47746568c65005a033402e51dd8cd6197435086990cd2177c8ee837f1fd60a1c98351dd8cd6197432d866923ba0a3c9694bdd9006538ca7688032a121334a8c8427028633da270c6690cda138408592dd13fe139c5ee5509900654240a18ca2aa135424a8a880329c614f40a18d0319fa10a4a8cc66b0cd2179aa8bc66b008607cc0e681ef0d421a7c7bf8ec304c9544e3bc8798aa131a642a6880329c619ac33495090bce53b2a84c80329c610a4a76c1431a05200ea7186a10d3219a4a898133026a53b427584f11006328c6568c4d05f60bdc16c837f01c601c4a8a84290a99200ea8994e329da13ac27888030d421a7ca8b900d22f6038403895092a2a0614a7781b7017e5464a1c8268aa3319ac3369279020a28daa8ac66d151d542607080712a125452a8bd4e32a2604d463294ed09d613cc278865b0d3219b4a8b84df2a36041459995191639546e34c866d13da274ca8cc41d0a89545e33695170a3e2ccaa8bc66d020a258aa8ac06922f6011465b5509a01a45ec6358cc10852108465e926d197153b6a8494ecaa2719b426588ecaa23196c34c84df29f61512a87d00728ad543622d80df091212e2a85c22b228113061c5801189820042a77c69929de03028eec69921120a4c8ee55098cd213ac08481071325541e689805129e5541613e826f19e5540e0e294989a531b7c9294bdd97ba042c4ea4caba00e0182653ccab1a52329aa80c7790ee13aee23b8ebb28ad34a629a853d1a5153fe22e83d2a9cf10c421994e729fb118c87854fb882e107468950ed8196515c22890eca9f3340c20c8cf6a9ef0344a1f45278a4e1522881c6752205518e0c2865b28c60302a7ac0451fc153ce335866d1fc153c62e68bdea9df14948ee54e98d3215242a685270955253633594e909d617342e4894c929f242c0f2894ea9db19a43368b3b128604144fa54eb93ea04244c948038cda200aa74c66b0cda17242e68c28a9c753a4a71866b0cd253ac085913ea9d719ac2e68966a9d319a4a718a41021625b2a73c0df01b210caa72c66b0cd22a92a71c66b0cd219b454885cd152d538634c84b303621532a2ac03b28a94fbe9f7930729bf0fa42f354dd8c22536e2b086049df30c5477c533186563a5c1ae821926611eae14b87aaa9b30a3c8f254d78a0a4a3427f54d583ca40baa69c2271dc941a600b9068a9a3011c04e54cf87d216daa66c6150b05532e07081b8a863126ca1854c98936124c86e4db5831e36d256ecadf23162b72a63c5370351531602980cf04da4082773c35b04e23b9aa61cfc31f8153062e68a02a3e70e2421c91f3074d50a601f94289ec3134c7b084d0a97f19c475254bd89a652ee02784d0a9670cdc15a83009fb31844115831b062e199427e86089b37126c7ec4aafa9662abc6cd54b98a260dcaa5bc6130b1144a622d8047225152d607b8500a86702041469432a96705ac6cd54b184f6080a95ec48525794886018838908a64884a57c0c500bd52b60bc80d50de152ae14682388ecb3a5c1958764a42f485c8e054a98a8a03a42a454a7803201b26d0cd891afe362c24281c5070e0fd47aa4d9b9b4205846cd54a5839212147aa54a387ea13344e94aaf82ce37b2552caa515521714557536395524d8c5205173a2e6193a552c5cd0b922a9238bc03504861c5c1b954a1a1e60452a4fc021022952760158088a937)) (q (ReplayFast.packedGroup 6 0x34e407295932b3f55d46c746c5838e077c2d98d8b0b4636542c580c3016a00bc202805f1c0e1b443698d8d0e4e567c3628d83047a452c0f385e929f219241c88d8f08ae112aacfc0eb1b1e567c23b847b1b1616cc6cb559f81d6363c017858b2b3e45ac6c5559f81ce35ec061805300f216cc6cb82790f5e05ec8595569838e09d40ff54c3a166362a79ecf3d00bd2496634847708f2362c4928d929fd309b411e94c31fd23eb2821c17f02f635e46bd90432ad234e2acec3f10186363c8b680e51af634e46c8959b826e018aaccc5e904714976022925cab2f10846b955958842169c8a383eeab27038c060559182f209c43d7558f9af20bf40af558d80f209dc7b5558b82823612ac4cf3d04053fe613782751b063fe46c0558783fa3cf403151539f8e454aac2c6491b2934f6ab580d5071a015c23a807b2b0a360ca498d3d0f123dac0bc817b02ee361c6c98d7900fe11d43238d972112453c2f4843cab0b432c8b780d508ea36448418d3d0f25524e135826d04de09cc6c08d7f2926365aac1c3db0b223652ab4d56b1b06035c017805f0da21de4a398d97092a515c6c654738c8e360a75ec02f2ae507560e981cb04be363c23b80570476365475e8d7b01aa51cc19282670d360754aa3c3651b0907560e98d8100f207540e180211b0e0c5c1be956904ee057c37495471af151ce0e981cb28e6097aac0cd811afa360c12f823d14453b36abd8d970522168c10880171d9955ee30c957aaaff191c6c7557b81c204fcabd8d8f2afb10a4038557b9b2e038409f9267030a0f5c8358d831dda3e1c6c88d7d002655dc05f8fa72af30dc46c255779fd63682abac6491b0555ce068805e9d7b3614ab9828701c23af2ab9c6431b2d55b62e180e107ae127cab6842b2ae301c4ab7c14b1b0955b60228ecd9d9a3612ab5c3fb1b2155a60bc817d1af635e416d9042aacf0b6c6c25565890a0f7a99ed33d00d9558e7928d7caac351e416b8d84aabf106ca91524780f2491aaaec0fb2319556e76595598c8a3652a9ec593090a3d9c38f83db29b3003c8ff54a581ae09f49cdc3ff25794e0622b93808003163c000953ca4fb06040be939b1b2542ce26c8d92801349f46c2400180020024859542382ee4e6e27e8d78a5030be46c250d78322433c09680151b220fec20184011b1e34e49408d94a19f36147c8c1431d1734e41b3c4031b210be67c88d7b2092050407d8e8b1af2360c0bf817d1b26361c1b382f9258645b4835c6471b2d3e460ba817702f605e46bc8d931b0e136c6348f9129b235fa7c8c4d91f2236046c59415028634e46c88403025e136c03f8c6920d6365c149908906ae0c448678666a0d752948ca800521ad3a2ea0a8d7902ee37168358d7a9ae701c46b5c1431b092e362c98387090a0f822ccc59f0b312d6620c9282927724ec6b583ff1d1524ee1f983f91ae513be2778b59273613cc276893a95b313ac2788c20955f2abc6e2492b92562b1c569833715bd24aea118ad106562b62492c4d703ad247e48789251255243e487891e926724cc5c655579d362e12578c8fd15e1555648689449bcf55546f384531b1d555622a844f1b19554e1c39148aaa33164a7f8c5caa9f403ca9bd53719fd5536335902caa9700641f75549997e06f463f55479eda08728d3c0c5234d31c633482fb18e14c36334930caa8b011c08e54ff809619ac33694feaa8704bc17d5541809e0472a7fc39129fd54fe8b3953aaa7b09f4373553b8cd20bec642553991c623b408588caaa6f06f46425535837a34c2a67c65d0cb6533aa99cc61037a3122a98d1a32342099aa95c66905f63152a79c45b264d4bee33482f51a05244602594f291b323644f881091321243e4878910921b4bec486899491d354ac474552f83be47225a7c32f06662d3aa96c5090a1a258aa95d52b034206744ae552b94ce066c4b248e991de23a40cf88caaa5303fc0af543781ca50da496c4cd07ea24b2a93c56d17bd54965bd8ba506562f0a50cca31143229a2571cae30a2225daa91c04500d954860718070aa3f105c2c0551b8c26546aa8ec86323ba216aa8dc3c328555456a0981b8a42f485c962551180fa020434d869d04cd5426120823f1ba5386e1908e1aaa0f184484253c385624f0a69fc66b0c2a3b8269ecf6728ad34ee69e95071a7608f469f5507847e09046a254f99afa15b46c454ed82c6069aa74c58b07c1538e7b383daa91b1e0ca564d4d810201fc6a1431b810201fc191831a9a870c8418d4d3d9a7a350c1218d4ca5df184c2c04b9fa39e3a943dc865325dd26ce5cf89b30a1226c25cfc50d0a222e7aa31c02328431414a4284fe9393273c8c589c8a6c30244191861704ce09a411380eb26c2009a4e1cbbd0a1a270a9eec323049a0a1418e818d01814dce30e85cd0ce21a249ee87ab0fd14d9e4fa850913fd4d16286850913dd0f5621a83d4a5cf0c8c9c58227272548f6285851313653b9611582bf02ba3b928eec081010641e27e1c61507924b9a7cac22b064647247b9c26701ba025a1cfc3150ccd0ace2e7839e82070acc08182c69a030cbc7ca940e99f71a642a6479998ca1e646954c999f621f32401c3ff0812200a5eec515221d200ea838d1c8f330ffc68e47418f661d0432a857289c303440678cec85a3071410041bd85a2200ca7181411a06326440182d10282) (ReplayFast.packedGroup 6 0x31a490385fd0b6a36022fec17d01de0bfc0ab45b58b6a17f499152078c7e2e32383cb8d232e03ec6bc817d061635fc02a807701fa028c011801b2b861b5c8108473018249346c9920708ee1c1a903c02301fa2e3436b80fb1af205f403b80a3061635fc02a91972042006cae1847301821c841948021240e362c23e8d8d0c7e162c7ab8d810bfe16d2903cc69240d493663484790906362c903d0b72b3a47c28cbc01b2b86030cadf80c1091e363a5c6c30b1afe006cae18d97171a030cadf80c11b1e122c24684891b16364c8cb8d8ca40b17a42da8d80a32f465cada851c971b365c07d8d7902fa0c2c6bf805500ee028c6ba90211ed61e5c7b381231ff2362c5c691951b120fc4a178e8a9ff313647a7c51d1b2535d6243848529851c1e26c8d8a8b6b08e490282328617559c185434d8b5a16d433340ab887a0bf4acc40a598d202946cb84850b1601dc34086670b3a365420292810d7d028e051834d2b420aec0558c6904fe09dc6cb8d810bfa47421a6c0a304d60c2e010820e8157028c1358021041e028c0558d9705cf09fcad040ab8042028c13580ab042e31a407d82e705c6361c90395da8157028c0118015003631a40559387014902ae051826b004208e46c082771e9e361a052c5ab2849028e1358d7f04fa365c051863d1afe09d46c080a50046006c00a827d1b2e008463485fd0156364c26d87d8815735fc13a8d8104f6361c05283131af20bf41378d830036028c8c48d7b1ff2363c05580a701de14dc964924d0e0d02966bf826f1b06570c00d826b014609ec6c380c104ea360413e8d97004231a411c8ef70bfa0a84a02834c814735fc13a8d8104f6361c13e8d9704d60084ae18c6901460d5c11c82bb0bfa0b9433340a384fa365c24a8d8d0932362c1c6849b1b263fe46c782751b0209bc6c1827b1b0e02ac05280a301de008c00a801b05fa4e1c189830b1af24b2438087071ece1e3421e92870bd236246ba8d7d038a1af40178d39219655acac14ff984fa365cae1848f1ff141460978d91026e36146bd82d920a1529e0c082f905b2361aa1fc53308f21e9c3248d95083236240048516a0bb1f1469c853308f256fc82e8d83294e365420c8d89287e0024aebc6d12b9f1e8c28b54a78922190cae7505d892241746c490a92b0941763e28d3900a611e4adf943f20ba1b546c380090c8e5634a538d9680130fc429995bf02fe05ec0c08d791af6361c03f8009287e1b6c3ca95d7092246246c183e920b900260978008a0bb1244323905d1b2d5776029853308f256fc05641d798d213740eb55db84ee3602aecc47b04fe3daaae6c0551b0201e436887af1b0a37166c381791b89495636887790da60fc4858841d0846361c6c58d8904f60e1cadb8d810392495407795cd050e365c242859307b55736adb8d812162361c36887272b8642ec11d8fad043a563aadbc2812b9940ae29b817b1b1611dc8158d910c4656da815c53702f6362c1c3847707e20f6c815877ea9c736246c5838708ee015c04183f12b7e570c24995d91b2e576c6bd95dd01c6564c7f58ff5050a35fc6c08d870b2605e4a71958cabbb127c21655db893e3b3421655d98926127cae182872b2610b2aebd5bf093e36346f384750949574e24c95c3050e46a4ac94d739afe07146c591ff0e4a1e0c242859307be35ccab58d8ea11f10a46b94f85850e3e127edc0cd026e0172375c6eb030205ec6c38d7b2a8e423a375c3ff2b7e121402b827900f21ebc3688fdb0dd6164c6bf91a12ba51bae03c8279090a015cadf86ea9fb7015cadf86f10f063f6a7b4d5bf00ae3b348658d7b1b1205ec1f98f68abab0a0c153849305da36347ee877b0f0e57543f38d80abab124c6c68fdd0f061b6c1ff95bf0496574e85c8d7caa6336040e1941184f25042176c58b2ba635fc14192ab05520a9c19295310c2a177c1768d84aba7162c2c9913b1b2d35ce0728d72ab7f034406a95bea1030fcc84055d18906362c243847f1b2e36341ca9282ab9f3ae46cb55cd849642eaae5c27d0001572622b84b8ab8f08e4ae2c2fd02ad570eae181931b25570e28a818b0a01570606980cf2b7f35ec7668d38ab7b033c7e055bb9b0235f46c1825f047a285a6b5cd6b00d156e61538d82ab6f516c28d95b58f2e1dfaad9c24b054d56be8d480c1050a55ba655c58d080a32ac1ef55ad81a23f52ab0d1a92b5a361cad795611b0156c6ab39478ab5b09c413f95acab5f09b413c95ad9b06365c075848f1fd54a96202859125493f6e2c58fdaab57039c81855a988ea0e2421c55a78522126431d55a588423652901c4770f263d9c90154a7a52e3602766cecd2ace1ce2757c41f294e3abaab8c6431b1d55be3228d82a0c31c943c1929c9d9b3b346ca80e120c2365cab88d832ade3bb403880691afa01146c886431b4255ee20f8d8eaae33b34aac50619afe3b346ca80e12ae2360c8308d8b2ade01c420f956d8c92363a830d56f1d9a36546c8956d1b1e3ac46c4838708021644137917b1afa07148305571850e0384abc82a89d9b55c46c5957b1b2e56946c88ecd090611dc6c98d8f08523b22766c0e11d8236247668d7f2926480c3c08f350e7204fc165917b249635f2ab8c4212ae156966c28ebf1b0555c607095709437097c11e8a1aab4705e4ad0c2e31b0d1b162d18d95016a02c405980af0d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc2d1863e8e0f36446ca8d850c7a360c3838d3905ba35ecae0848f026e2ebc03186d70e222e3424795c31ad746a40604b8dab820a4c6c3817906b61df629c81aa8e0f10a480a43d18522168c8eb42dd9b2203a4ae0848f0efa0b746c086d10e4e2e346bf82910e0d0b767668d39091e002c6348baf00be00a4018802f209236246be82dd05aa108c2be84d307a12ebe20584031b12362c2d090a8971b002c7a58f2f059641223bed5c328651c1eae185a328b21f5c31d8d811afa17a48a546e7871e2d6231ecd95091e31a407582870c7a1b9c25c87059b0a03ac855836d0c2e0a9a373c5a31afe423c69c858b07e2108c6c88d890062361475f90b11af6361c7ed827b0da249547a5947f1af918f62478eb88c730b2c17190ab0683361c1ac834080b303346bd958b235257046c195bf1b1e570c02c85fb2036406400591c7025917f6abc8d7a8bf734e4ae08d83050e0a0c1408d971afe36042c78f570e4a1e0c2fd8d8b080a46522fdd5c11b060a0c6bf82871b2e163c14085b59b023d5c3908797050a3fe46c3457980a63a5431c8d811afa01e413b802f1ea5029614780a51b0215e46c581d78b4e075c10840a58902468c3bc858b0b4e02946c54579851e0e343bc8727090217ac2bc914b1afa53a43eb457989020e343bc8d8329d20b8c9554507880a452221ec17b23250d5e29a835b03550c2e2418d8b083a57420f8c0eb1f09055e2c5943c815717fca5540a5871a0f8204fc09f00bd028e9bf809f800607f2005c0fb0016362c26c85008017002c0528d97052235fc055828d1b0207240518015050e360c0ff85911b2a015407d8d790526361c17f95c101fa0c7c04f807701de008463495bb02ae1c14381872d20420874241823b1b2607c426d85788157002c0528d9701f635e41498d87051a360417f809f01de02ac38e40a5801602946c18281050636046bf830b0e3a0d5c2c58f5686af0c2c38e800b014a360c1418d7f050236040e4835723fe362a1abc00b014a360c1418d7f00aa027c07d8d7900ee028c1858d750dd256fc6c782851b0e0a046c082ff01fa0c7c05f802307de136420e8d931b2a1a9c2c78bae861703ec6bc800b014a360c1428d870502360417f809f01de02ae37f8156814b03f40108c69015635fc0528d8b069a04a410940a5815635fcae0830b1a72361407d8d7901fa028c01082db014a084a185c00b016600546b540abab82027c00580bf01f635e403b80230156364c243830b1a720d5c6c5843d0b16163cad283ee887b0d5c6c595c10166482c6be86452b4a409a1abd5c10b26482c6be86472ab6363a185c09f00aa03ec6bc807701463dac7b386ef1e6a0c2c6c58593242647fa185c09f01f635e403b80a3001602fc07e802318d208e41f88edb1b2a10546c842398dce3f54ae5858b006236548548d88815735d40fc95c1001602fc07e802318d202ac69c86450c8e36546c78ecb085235f476d8d728157027c02a80fb1af201dc0518f6b09b2362c1b3953c813f002c05980fb1af2028c00d809f02fe05dc0be8d931af6361c8448ecd051e365c69c8d7f09b2362c1b392bc8017006cae180ab018208e46bd916d0016365cad594728473002c6cb8d7501f635e40bb82390016365c00d95c301560304061830b1afe015403b80a301de008481086ef0e061e7c1ab92470c6236042f495c6847308e46c5800b1b2e02ac1858d7f01f635e403b80a30046162c2c783ef1b2a136420e84211b22364c6c795dd1a710d5e07d8d7902ee002c6cb8623061635fc02a80fb1af201dc051801b2b8602ac06080c320421c0c2da8d8701de3b5c16595c506ad08e60058d970036570c05580c101860c2c6bf80fb1af201dc0518593090a08e46bd817721ee485211cc0c31d9a45b4ab592bd1a71002e055863f18d2570c07d80fd0b6a361c21e82391b1a162c85b800b1b1508e62fd85ff0472199a21ec0ab0c79002e00d95c30156030406185b51b0e0c2c6bf80fb1af2028c23e800b02ee35ec766916d2ad6482469c400b80ee3b5c00582cb21ad0b9616c8d8484730b9494240ab81f602ac6c584970922141a055c5fd1b1e0c2c6bf823901563604239805501f635e403b80a3087a365c24d84951b2636340bf956b0ef910f60e4847301f635e405191ff0b261c94923878302fe10f46c9838d092636322fec2390156360423980b50b6a361c1858d7f01f635e4051801b091640142468d8b1b2e364c2c9817f248d08e607d95bf1b1e12342448506815716d46c380ab1b0a0b6417c40ab88e60c2c6bf805501f635e403b80a320421bbc7b586f10e063cd47b3878d0156365c11c84910912362c6c7859329b210f6239956b07b508e607d8d7900ee028c239830b1afe015481087030de21e340558d971ed63d9c05a85b51b0e03bc00a80211b1a10f411c82fd2592364c24b848d1b16363c2c9838d1fba0f6c69c83f121ae0484035443d9b1a11cc03b80a300aa1bc43c68f6b0daa17a488884730046005421e843b071a0e242268d8b1b120f3c1f8841b1a72414403140ab88e603bc0108499093612546c58d931b1a4b241c680aa8b6b0c2c6bf805501f635e403b80fd014603bc010832902fa2e348cb87070e0616d42398499093612543788d8b1b2636343c692c9071a0bfc902843c8b6b1c1c3818b8d01f635e419480fd0042) (ReplayFast.packedGroup 6 0x56fc0ea8d3900a601e413a81c92a8e361c0c086370dde17a47ef401f80b2098c6bf829f07fa363c11d858b1b2a075469c85e10ad6007c6c5859307fe365c2838d7d04963ae431b849520f1141e0e2802f2ae6079c38c86d8803f01646ca858b0bc2570c3e2801f092e141c24c8d968a0f364c30c91112a8e361c353861b1569007e00f80c087fb162c6ca95c30406365c2c98d8b0916406c20e801f803e0fba131c58b0af1016602c858b0bf601648d495c30b1e16446cb8d8b050e098a168c2d1068300bc79e405987fa365c8d485c32b86146c1a08d7f0b7601647fa85b501810d0628d83fd1b2e46a42e181d51a72002cae18feb08e60fb46c593c9080a16c46c78489091a55846c68d93071a141c3c186db06823e646be802f1fce01821a0c1d51a720e34283877f0ebe01ec202828305962e3435f80cd1af60b8c1a08fa68b63075469c84052352002c63495bf0b6235f47cc81cb0d06454c6c48d7300621e0c36d95728a37146c2fdc5791afd16c60ea8d39080a00bc23990e68a370ff46cb91a903aa34e4ae1827d00b23fd40608d810bf60a147ab8d870e421e5c7fc8d8b090a146a02cc27d2352075469c95c3017e11cc02c851b1b16406cab8451b880a482202cc1d500b234e21fed1a903aa34e4ae181f1050e363c06095bf082611cc24c84951b1636347ee87810f063cd436d851b1c0e00bc6be91a107fa35fa28dd5c3235207c46c781d51a7212546c684991b163f743c186db0f023cd423984132b7e0ff46bf85b12ae6075469c800b18d200c40178d891afa3e640e582e122a50ff60ea8d390016570c952900100c507560ea858b1d5e146c1fe8d828a373abc0ea858b16b2362c4568d970a3636548d495c31b42363c2478eb101823624148828d07ee0e1c6bf8d8120be3d5a6d0c51b2b09075628d8d951b422d646c5851b1b2a07546bf8591115a365c8d495c307fa360c3248d8f091e3ac40608d89051a0fdc6c090611ead0ff65ac8d8b115a365c28d8d9523523b346bd95c303e20a1c7a482a91b1e03046c683592b7e11dc1fe849b071a364c1ed817b0a6e1dfc7b387110f2606ac252812f22de3afe022806883ab2d646c588ad1b2e146c6ca91a92b860a445c98eaf0182123c6c781d50c9256e2757c51b1b2a368607180e52b3d2d6628d8d95115a365cae98d8316b20394ab64b59915a365cae98d830932146c6ca91a91d9a35ecae180c104d60a4414682931afe36046c381c916b2162c0ff871f0e764a646be86492af6409a5acc8ad1b2e574c6c1851b1b2a2d64ab648ad8a363654456858b0b1a362c5ac95709a7b01b48a3954a96b3039475748ad915a2d646c78eb11b2234f475f8da11af93afe5ac8d8f115a362c242851b1b2a3ac46c483f7070e0f6c3c08f351a7a35fc072955b1b063a547ab8d809d2b0a04ad94d3d9d2a21744568d8b090a146c6ca8b591b1e3ac46c483f7070e0f6c3c180e500ae3b346bd91a31b0209e475f95a30de257046c182832342084469e8693054d3afe8d18d8125564aa46c1825f1afa08f45124e95915a146c30c91a9001616ec74a80430396009c2b192769d2b186428d88ad0b762d646c78eb1274e56c469e4d7584e63daa69ec51b1b2a2d646c78eb129f235f44568d8b090a36241fb838707b61dec7b680e52352570c6c09581038e3fac14184891b1a0a9c11d9410915b22b42458d8f16b3146c5ac48ada352570c4568d7f1a7a360c0718fea9a7b146caac48ad8a363654ab791a92b86038c7fa85b52b25146e28d908f1b1d146e7668d7b0a3605ec6c984d91b1634f4a118d8c8a37570c6ba8d832196038c8d488ad1e92146c6cb8d93092613646c894e32aee3b0c6be48ad9d9a35ec6c68d3d1d7e362a28dc5151aea360c8658d891d9a46a474a849f2b863d246cb851b084236442a3840714e9146e23c85151aea360c8658d891d2a127c7668d7b1b160fcc1c383d90efe1e5c28d902b0c4618ac7b4854711593d2624a82872b253afe6ba8d8301c6565a6bac00b2b8631a46ba8d8b1b0a10840a19015025a01bc05a82d500323b6a6bacd751b1201142138d85028601ba74acecd1af614f46c84d75870e0fcc23b94932b7e361402b8ecd1af6002cae18143025a3e0c1658d8707b21dfc7b3875f1ed6438c03b958e9ae711dc1f99052813f362c6bf826f00ae56fc23986471b2e125424d8d8d1b2601ec1c6956b1e92002cae1817b1af63b3469c94570f021e0c79a86db00c6400404f4baf852e365c24a8d8d0936364cab5838d00f6015cadf84730396074c6be8d8104da3d248218b8d830256825acc6431b2924962058d908af3559c95542d7a186364a10bc0b30fae35f436c873d0da21c9c00582d71b0e0b6c3df821702f235ea10bc0c3016615e410b8e95124a36048b692991af50b5e05987d71afa030cae182d7042e3a540e18fe91b011df601780c300bd028e13795c10016570c36a871f00c640040514761871e19246ca864716b2365a383c6db0f8a50fc859463d8806102c6c58d89091642a2185c55b0b0d0b7601795c100be1b4439395c304e6452c95e8d8128b235fa101c7611b2236542d08d8b0b161c1c0728d390c7a360c2478d8505ba2e346bf826f1af6570409b8baf00c650f494f86d10e2202a41858f4b0efa364c101835906b60b2c9618d868ec31c1c2478760971b)) (q (ReplayFast.packedGroup 6 0x529404f8d97014a360404092b4814b01646bf81c900f211dc0ea8d3907fe002413795c100a63fb423b81d51a720ffc00480591afe09bc05281fd0e4a3d2c368937f000a42d2052c0092b820ff202cc00900b20a446cb957f00b2002405283f10522365cae081d51a7219146ca841d0846362c6c48485070e00c490f805e83cf01e4029802f047a071c02f86d10db21c9c39e914b1f5a0a74196861f0f5d029602c82911b2e0024aac8059051236041488d97001231a40f38d8b0b4e0da43e283971b1a182c2f580a5255247441698d84814b360414b80a483cf01641448d8100f20a3c6c382911b2e09ac00495c103aa34e4029848503ce08746c693810722115c2f49451079e49f402886ef1afa1cb48a5421d80b20a246c082911b2e17ac0f380bf0012075469c821d1afa0f4416e421d839645520f3c1d51a7236241fc81e700b20a246c08009052e559c9548a1b1af9079e02c82911b2e121414480bf001257040ea8d390b16167410481e71b1a16ec6c48031070e0fe487441e79b2e360414b81d51a7210d42f5860b14f60fe46c49155014b35f412f823d144d0166ae180591b1e3d746c681e7014a362a0f3c0591b1e570c2458d6a814b01646c795c3014a364c2468d6a814b075469c836708fa01ec02c8d8f001257040ea8d3903ce36541018d9704e6029435f8fd50b1600bc3eb8d7c814b075469c800b2b862e340c08d87014a04b4368812f00c5079e00495c103aa34e4ae191a90182123c6cb858d04e61fcc0ebd4a71b090166004829700b255d46ca4059801201642d1906a80b3075c6c58009052e570ca398211175e475a004cd8300b236540f380091afe169c2bc4009843a363cadf8d8303ce0024ae18d8504aa3fd41118473092e124424c8d7d1b2636346cb81c500f609f4a538ee284ab361410e8d8f2b7e360c0f3800900b236540ea8d3900a6570c6c0807904ea3d5c38f8f3504b209540608473092e1bbca538d9284ab3604041885f04aa363212ccd8100f256fc0ea8d3900a60a1c1428d971b0e3714aec42558b3616843058d970bd6218a111ce951b0508766c195c300b236540f3848b04b235fc1118ff51b02072420e84bd0406365c872800905520a94a3082850476361c12a871d0e423db43cb9411043a36346bc8d9709fa3d3a12ac2a52ad2478c6be82cb04aa361498782f484b30a0c2d391d6844701646ca81e709161074634849d0406365cae18ff51b0209e4872844d00120724153828504b2361c22c84611b1a362424085eb071210e43c4878b0e3e1cb43cf91e304460cdc31841e7801201646ca8c691b16079c17382031b2e0f8417684b90a361c14226848503aa34e41408d8104b211642308d8d1b1217ac1fc84391fee0f6a28dc38d070e36342dd8d8885db108c6c4838703aa34e42118d89006236441f8848507b61e0c36d82ec893b12e475184bc87c30f8402c8d9505ce079c6c581d51a72146c6c685bb1b120fe46c580591b2a079c173851b1b1a16ec6c48387040612746cb45bb8846572228dcd8b00b20b9c1018d97090a00241c683d107b61dec7b682a9054a0a0411d8d810392504224ec4851eaa513c0e48d7d2b6e36021e8c1d51d150b9e0f395c305ce3fd46c042e79b1600240ea8d391b1e0b9c6c68fdd0f023cd4adf83d11afe09d48f186c307fb0b2c94043d19b1600240ea8d391b1e0b9c6c68fdd0ef61e1c0f380591b2a570c1e887e71b2d0f867d18d7e85cf363c0f395c301063fac6bf8d8b05ce365c14380c085cf09f40ea8d392b7e4e6a131d4791f32099a12ccc6905cd079e0048d8b03aa34e463481e71b1e098c849900b092a36347ee87830db6007c0178d7d04b20b9a131c4731b16075469c800903ce363cadf83ff0d72488c05f8c691b2e47fc6bf82631b1a124c6c986eb1b0247b415482e786da3612131c4731b1600240ea8d3903ce363c1ff95bf24461ae46cb91ff1afe01646ca84352baa12720f3c059001211cc05f80b91b2a075469c95c3040642ac80c84891b2e0a9c6c98d8d064a079c018802f1b1235f4211857d04b244dc2f341e7847642ac1318d7f03ce35f4adb8d810bd61f2a0f3d20124e2079a131c38d07c21dec3bf8f6d0ebe098c7cd94792a61098e5c682e70c71079e1c6823b24020714a27871d03ce0fc47b6856b0bce504498d824f1b01007e1ff95728013098c6bf858b00b2365400f900b1b2e164c6c580090f8a0ff46c790e51d6a434415243fd803e4b6402c8d95003e402c6cb82631afe164c6c5858b00121f146c681d51a7236041fe8d89215202fc15443fd8bd6127c24080310812379c8f9856b0bc100261318d7f00b2365400f900b1b2e09f4ae1841d1b1e0ff47fa84d91b02364c03c800887fb125c2488d931b1a01ec004401f84c635fc2c580591b2a075469c801f21260a9c6cb80bf04d60a1414085931b1642a46c4803107fa17843e290790a36363c872861308dd146e0ea8d3908122fe21fec0591b2a075469c83f1083a363c6c895bf08f65734176cfdb0bf9007e1318d7f00b2365414f83fd1b1e007c1768d8b0a36360403c82752166002620c8d891b22075469c80092bb9146eae183e71fe90bb600f83f100b2098c6bf829f07fa363cadf823b0b1636540ea8d390b2611dc1768d970a36360494b824b1b1a35f42dac02f0b63543c02f451b9b26) (ReplayFast.packedGroup 6 0x278a1e8c3c509a90e5e2ac85d727610da62b183eb0b6d0d9e011801902290d5e041849323050cb6256847085f30c841be41838306532a176cb930c090b9e49d84091add0b962b391d085bb17142a887b485af1b7436887cd094252ba16ac61928a10b4e30894dd04c218648df42958c2208ac3044259a2fe0ec412ac0270ad208bc11cc445213108769b385110a1a309210bc66d0d49080e23c81810f5d07f6149918683f7034c6ba41d7921e247c1998337124107560b58ee682af035485340a587124592051cbf517e1027e31b863f092a182202cc0dd049a4602005c60f21b90026059820e800300040ea8d390012039c6bd800b026e3642005c0a31afe002c09382cb013e3d2c000800901ce35ec0758d8f0186075469c805300b2201479786d51b020b946c38179296209ecaec858b0f5e365c8f584750bfe3632051d567001700240058d7f0af21a04051400b800200240738d7b0016362c26c80eb1b1e364429e81d51a72104477780a5153a0fa453a40a5800200240738d7b01d6363c0058d8b1b2214f426c8eef1b26027c06181d51a72014c2c5905d1b1a10f40fd8a4c8017027c3bc80010012039c6bd80eb1b1e030c0ea8d3900160ffc23b919528ae0f7c6cb8d8d0b164a5c6c082751fde05ec17c82d6814700040598c6923c9027e3688059800200240738d7b01d6363c06181d51a723644208959a801336446c180091afe09bc0ea8d390002030c02c8411082a363c8b68d95013e35ec31e8711026e055a02cc0591b1613646c98d9103aa34e46c180091afe000406180a30e1e1e4c04f8d8f08f214cc25287610c9245bc3238d891b2a36346cb80030b421c1a04fc0591b1613646c98d911b06075469c8001018603a46bd813702f614d40d58d8506b20d6c6c382d927d101666c180091afe09bc02c86d10ef23d2c1e8809f043a07fc00783dc813f0164368877907a2360c0048d7f04de07540008f4b0016363c076847707b2003c0fe82cb2092361202cc1d51a720004061800b2b860164096812f219e018a02cc1d51a72000406180af001631a43428d9108061df402f80631afa00c41698ed922a63622004c00b2b860024ab3812c801300040598c69024e00246c584dd23c90026093812f0002030c05981d51a7200243688fc12ac50026093812f1b06000406180b303aa34e400587791b0a1efc7c88f2501da515c6be8d8d1f82085c2c583df253a12146c48d9727021b142ff8d8080030024ae0809f1b16080c000849703ae364a000c0011b1e075469c800900b235fcae095c30472361c8b08d81014a162c7ab8f4b0da236448289066814b08e46c380011b1e029404f8d8b00b235fc00495c103aa34e426c8d911b264144208853320ba028c6c68793094a1d848b742398406027c16a8d8a8407080c6c080810002363c00495c304720304146906a8473002404f8d8b0002363c24c906a840700046c780a5013e362c00480591afe09bc0ea8d392b82014c03c92471ed6162c36a80031b120e3c10191f120d5080e0ea8d39001201646bf83f10145000e01884092ae50006052809f1b16002402c8d7f04de075469c95c100a6570c2458001040646a4060828d1b0201e40018f6b248e1b542c590df1d6a3622001c001013e362c24595c32352030414982948003027c6c5848b03aa34e400480591afe5704ae18003052a45846c082390b163ad46c4803100021e2436a871f00b60954797400184b2027c6c5848b0472162c1f78385000236346cb95c300060a548b08d810bd602947ff8438847300046c68d97013e362c24595c304b2000c14a91611b0217ac02c8d7f014a3d5c38e87870972113421d40038002363403d8003001201646bf826f2b8200046c6807b03aa34e40528d97013e362c245823905ba36542c5863d1b21000e052800900b235fc13781d51a725704029800b2b863b8c76b800305963f9c7a942dd9b2e1914004429585aa361a12ccd97013e362c004841d2ab100066cb80a5013e362c00480591afe09bc0ea8d392b8209646c382950f8a0fc420e8d9500020b5626c81811b250a5604f8d8b07d20164ae1809f1b163d7400482971b2e096414a8d87072a020c24580a51afe09bc0ea8d392b82002c6348edd09b2466c6c88d93004e060401482d51b2a105400042d584b2361c04f8d8b014a0024ae080591afe09bc26c8d930d4e06041ca848b03aa34e40298c691db60b4c4348f5285a7002cae1812f025a0b546c24259813e362c24581d51a72002402c8d7f2b864584ad78d811b2a10743e2858b0b763d5c6c48f4b00621b44492937e814b027c6c581d51a72002402c8d7f0016570c63480a5025a0b2c26c8d911b2611e4243847f1b1e365c6c6820323520e547ae8415051a36047978f4b0da24dfc86f80291b124e5c9a58eb4814b02a404f8d8b03aa34e400480591afe570409784d91b22364c23c84871b1e365c10191a9082a40140518d870e1e36140a083571af5027e05280591afe027c6c7821d001209bc0ea8d392b820d9c90442558596002cae18fe6844712242dd421d8b260872052c47d014a363210ec5910406365a052c09f1b1e075469c95c31eba0d9c04f8d8f001201646bf826f03aa34e4ae092bd1b2e080c14685911b023d5c3928f4b0f061b441ee800526fd027e1eb800900b235fc0ea8d392b86))) (q (q (ReplayFast.packedGroup 6 0x2eac6f78ef716fd068e28281a106460b9c2808515153e13442698101065e27a422e81a30a1a264c1588def1e12269c09388dc83472d044ff93c302ca05bc6cf41a185ce08720aac32502aa270c0d08155064a0c8c0d1850d1355068e93181a102aa0c940d184ed0a1a4d443a689be834706840aa83250a7e14344c241a1864a055419189c5154606842888bbc83432e44280851509a6040477b8b1305622d5c16383370fea1cfa0aacaa30a021454192832302aa068458487fb0d5e1f945958b330e9a4e3478341a182aa0c8c0d086af165614344c5874d130e13b429841a18a1a260a0aacaa30a02145428282e7064a0c8c491850d0a16142437589b1104620944d784450e9a26e44d684ed0d8a1b3c9759179034609fc3178997066a408409387030376233c0aa81a105f637b2491caa30a021454491922b065e0ac45e28ecd0ff21ffc78b876d058e0d7c08084cb02c2134c4f649239546140428a8323136648f45cd874d172e248c5a792f726da2e9a491c3231546140428a8505247a2e6c2228ba913661d345cb81271e42248a5e2d22b1f52395a5d1ca110a1a30e2551c32321a52a7e5d5850d1375299e195830294c317349f349fb865e0cac4d442e786463cc4173869d1e1a2782173c67d0d3a0b9c34846af8a2214244c645d99316143459942e7864a0c8c2ec82e70baa434c88c8ee321a6141421a8f310a2a1aba4e5c50d13291abe2e189f10d5e272c4fd855314c22a7c53349fb978a14344e349cb978e14344e546af8b8627c435789670a1a2a6a357c9fb12d6154c357855312be2a7e30e84a325f927ee4fd89fd8a1a2a7a4fdc5530a1a1abe52d832f0c3a1aba4f8caa312dd10fe5e5850d139d0b9e34e8f310bb210fc744867d07de3c3426f851521a6141488c82e713850bbe286899085cf10d48698b5913f60b9c5d18f3317410b9e21a89f11bde0cbc1738f330a1a308a173d1a517c22ddc17782d9023206ec1738d9c93e327cc79989f093f7144428489fd1e6627ea5accb5913ee14346134b598a2214245004aa38a1a2a8a2ecc69d1e7a3d5421a85d90a2a3b8a2ecc5d90e9a2d647ba8f85952a14444b54f759e662a4c7b4c51112d13d56869850496b32d644b74f5392ae3d3e2888a369e9326545a1c50d1685270e4e185110a1227127a3c66505764eda79ed0d322310b9e8fc845b224e0b9a79ac9670a222a424fcc9f90a2230826f7c32b056a37ba798c51f1dc53c367b08f1c9def134c0938eef81ea309213bc27b04ee38ca774ce8d09a53b9e878825e9dc7434c2804ed782c2503a766c32f22f12c265848b1324562d0a75ec511140d3abea09851f26313a5694690bf0a8d3a360888113004d30fe0bb8c3e83fb03a40fe46b982ee1ae2745c66d26453a2622094629d0f0324a484de786463f626e2c0792989368606780629b3306248514d9788fa48a26cac44f2b51364e2098ebc9b2303ac3df4d8f8d6a4cda6c6c47721010da634083689b1716ccad34d8981c64cf26c3c0831e91361607590949b0704ec77441d183a251b26c0c0c5291135fe01594ae91ff1a0447f4d7d891244aa6bdc49528a535e60b090a09aeb183484b4d6f80ea36626b6c0df29f935ae1f9926a9ad3033c7034d67826e3cc269cc2b926c9340606d90f098d3105c8364c4581b6025a621c04d1e1930fe06394ec984b0454a5d811897fb0524a1b42e5847e5272145c081039a03d4026802705163bdc0c890fb061e0b9479f4bf580960e4422e83ce97e31224ae44baf80fe062c2554b8d851a17fc87d493b87ee554a173c2e71276100c1fd83f51ad10b9e1738b8d0816101c6b64b8d9d0e10446b342e785ce3a225accb590a22134454c4b598a26144454683b715310e4e1c98f1c956b15ac2ef4a7b866e4c0250dc617062a4c949c3477d8c461df249fc27d040924960cf92169243044c1df84d4923f082c0ee490f8f66153c2b74909a2ea1a2a46cc559222d22b6311835090c7185c88241fd891e07f2396c72d09a50b9e1738e8c90bf52a425c85448fe747541cd93290fc6511c3f047e78c3a188c61f47d19886186c62247bf891e12f23dac71d0dbe52e481f479f829601c23cbc0fd05811e2e30486030f030a3431f477d8fa2192a16ec62305b91d8603c8f468ebf46a433684d30a3e504c86294bd01ee4e042a3904721a64ab415b934b0f891cb68238548837f039c0df472181ea4fb238cc22f03b91c1e97887b08727134c268804f079e008c1c9838f09be064c09e812d21924b1a185c60d06151bbe01b83a528fa022a18cc1e50f663c5c18c85708a630cbc78791790fda14c4377470589a6040429c93c28dd70cbc33886eb0d5a45e43ff85390ddf1db4a0746eb8a2a14c4280814f1a011b162768f0e85df0bbc8d246c38b9e173460146bf826641ba35cc131284d1aa622294d709a919062d1932e8c7b171c3398f74814b1204052439d8c7a2a148cf863d073a29da31ed291233d18e646c8639020e042c4844639927e041459b460ba7e21aa22fec6b523a517ee30e93c48b77120c29a83d92a2613d22cec77b0da60f64050805c86d703c41b54593803e11dc90f45798bde43ac180451ba052190418b449d81b611fe023809681472ff4051443d8c1e48b211bc025046208dc146927a887715a411c43fd808601ba1f0c61104560c8c13343d781f6) (ReplayFast.packedGroup 6 0x560d08b6916c222347ec899b13aa2be478393710fd2144c5648b5d06461d3c30b8b050f560054049825916c92c16446874f06a24f6419492e693ab266c2888b5e8e9f1864311861d16c61fac5b246799e022c3a0d0c67913aa300c5cc89dd0a1a2fbc3a786b503411d3e5b38bb906061cfc15a874f02da0b1c5924303866e3a747bc8f0b0a2a2c14181474fa42e1d3c28a8b05829e14024eac8dd0cf22c145a582b513aa298633a8a61164d2d2e5828b6915f2498c7fe4b0596962c145edc675172b0abc530d2631e31275619b82b50cea46ac80b49ada22a1d7a33cc9ad17322d9c60183370cf22f945ed875717c126b64d689d517ce2d7c4e994f1163a0cdc6b881691ff927564d68b951fbe40a419b89d514c24b7c0858f8894f7042c78c49d5935a2e5481489d514f52f6e3ff86ab231644d4287861917f62ffc5898bda97c33e340a7850928262fba4eac3370ce227543ab87ff0d56462c89a8feb0a2218644ec8b1313b527562718f8d029e1444a0989d494f726b480d867123961f8c3f087511d3a3c8c5af8337296629ec89a821917c22f8c5bf856104722f4a791d029066e3c8c30c91cb0fc23a743388a7b226a14444ec89db16263faa814c5111335406e5f38b958a22277a4d6cb950a2226b25fbc61d0f55244e5af84eb12251b0e3618bf6a02f1a2c783867516d1405614d93dea01718cc31a80c0a00318cc8f7849121b918f6157863c8fe7154433987f29d8b0a5c8e44bd5a96a30924e8c9d10a2614345ea49d193aa142c4e84b1f81663b12572cb1f29aa2b927fcd35909fd3fde81e82609fdf179c46e8d309fdb06d42a64feb8a22143c4e84fe98a2214244ea4fe7843218127efc51113ad1eae36587ab0c993f662e68b669f9b0ec41e282549f8308ac9af829484b309641e2917e9f5b3eb418991189f5b183c22282390c0e158483d4fa9a88a009a12ac3cf2232057412a4fa3a08a199a16ac21905a93e7e30886a49f3701f4aa293d9004d3e6624e874d02313e4610593e09eeb0e1c1d24f55855e040478c4f4d8a2a4be2799cf4b0da24dfa54fc2af153d3c960bd81a69e4315449d64f0d8aa217142b74f098cca198c2de93bf27913b363018609051a52522f6c5ed0c953abe335937b0fb13a7e33693fd1885157e2af81cb0b05386622887cc960f2c1c51c4ded80fe4b926d5c6990a89367e46e8d029b3b37040b58e08977b1ad42a448dd91ba30ec53e4a6d88aa00dc1f983871ae654041d34009808604840e58009024e0ff23ebc323062d16b62f58d948ac711d422884a51f4a0232108c29b12a904862b181cb0b5a1f5c53681cb00864aa4108812103e602dc883947a97573a3426a47d78fae4aa409385ac8753133401d83a8972700ec1c394408faf010c3eb4a6d808607cc2ac947a8faf072c7a645ad808601a405987d70ac6072c2d685a30b5651ea2d6ca6d175616b2536d477008601a405987d703962ef40f945ad808601a405987d70ac6072c2d6947a8ac7109c2b146ed94520a6c53645638086072c0f985630dda010c05780690522049c79246ed875e158c1488f2503962e4c2d580432a9a2d422b1c0432a9a072c3768563042202dc0f9857b280d1bb60e592a90836010c0f9857b24ed158e3418d9f0836010c7478d9d0b6e1bb430b8563218d367e02181cb201e02bc07a91c303e536766ce804320593676747841b23710cd635892c10a3e0cd22f7c68b0fc61f0c484823d0bdd34f614a849521fd30e602481f298470a5ca974bd78a164d3a0d8c1b101d909d60e48275043d2f2e3088569045218125e3c05f1afe00b40004bc5864608ac7e64bbd8bae3a3a5d6c49528992eae21095950b4e009469e80b304212ea604092b68623063418895288a730ffc94f45318a7214c44de4ba79c3236ac11f8e24974b159c2b48e8c8bdb113c2f64ba386420c5a5cdce9b1d3e4c2a004c00900d92e5e33e85de97234f1c5214b7f8a26143c4e94b5997ae144c4eb4b57808a0f4a5a7c13f169d2886510850b14392d3e0a780e1030e54525a1d50900012d061a7938722592cee01680cd0262016a3f3c07904da3daa3e8c7e70fa12cce1159450962f11b49378468962711140054b09a5460ee42f2474f86561d3c5334aa3a83642aa54fc6751e3128061c784d093ff4e5c0138569258d27ee2eb923493db0cbc4d749cd87720c2a0ddc1bb1329149629285488f5b1eb496249c58c8a3c1a4e1cb75137714444d149b9949614444ac49af86be3e7c78349a78c8a3eaa4c9c96d0a222a5a486c90d2aaa27dc0828b3c8037006c08a492384325372485c8ed0a22232a46ec5cd2529233e01180190239208e0728068866b15240a083348feb18d486e47058d264eda375c41d2a3d1b1690d8b168c5f2c344de810b174914fe028857d206914e680b853193f6273c19b8998887f03148d74335830a06dea5481b70a910b9e072957c843b061493241bb8a222cf20d1c1a329d6041c0828b3a8347250c46e810b121505561918f3102a9068675784d282cb2c0c7c68af682ab05545ac832505ce05545d184d302023bdc21f832302ca28044ca89bd13523e5c4fd82b10cea3c5c8d9853922ad05965a183230a1a2eb45c08f9706561cfc78b8f790ece0c0c0b2835e82ab2a8c28082e7064a0c8c0aa81a1139a068c0dd850d13761c144c941bb8a2a)) (q (ReplayFast.packedGroup 6 0x2a76803948a927303d40a648d791ae144c49c4a79831a3eca4eac65f1e11246653c89d48d8724642758b728c0f1b0c3038c0e93df4c9c9c0843092a730cc275895293ab27544f7499d933a489c595494795b2251a549c68107d21c84269499d933a14342898b6c93d72a4c4fb850f13d52a4e2888513181927065dd85110a1e2702543c9170a22233253fcbd7150614344b04a798a22143c4f24523835a148a4d0c04d004d26764ce850b1341267e53c8b6b0a26267a53cc5110a1e2672539c681237927e69a289f892d32a24289896a8e871d0ca968a8e870325a42898a8683db0e040f648ff8a3e1cb21cbc8ff04c10056343801487030e041cb8a718ebe13424e8d37d0be2222628a8888872f174c2e1838102421a1c00a839713a12986a6b84d293bf257c2898a70842f185c10b49d98ab21a04a5e84d1076a3aba1cbc559072d222e33693d68bb339d42028d6087030e042e98a728abb0ccc89a43818bb2174c2ac91a90b863fa41c092ef0aba0f1c28f86811d5e3b8a414c11900011efe3408eae8e871444284896482b3056428247058cea0abc08484eb23651abe27984e71279176634388dc8abb0ecc9774091812211b21d7c6af0bb10e5e1e192ee841743149938828824304843a1866b23524404a5e81ed09a215641da941c82431d0c10587bf0576049c4ef84eb021204842ad8637072e04646f54397872e222a090c743024229e21cbc61d0ab90aee2e48a928243082c0f681210e8646a42e1866505720aec7a391c30d36183430986150b0a3c7c862921d0895082e3a185c30d0615641cb83af0e0a18342bf812704164f8a382c3af072e1d0c2ac91a90b862764094870493b346e402889d8875f174c4eb43978e8646a42e193a714c20e5c1d793971bf129e633591d094d729ac540851312c529ae288850f12c129863a185c3246a184c2e983808f7f172451e41218e8604840f691010f7d277e2e488f2930f1724535488b8b922ab23dfc1210b9216e654e8509152515762e48ab086d302cc05f84ba83db174c53c41218e8607b409083688417010c0348009229e16e2090c5590d0646a42e183e92422082c090812923850486090858486d3222c3a185c30ab253340f586150d2646a41b4855d0252009a1b4c88b0e86170c2ac94cd03d618542c0866b23521efc1b4488b8e861564341866b2352261c8798f1f13be298433591a91115277e4c38f1f0e86156433591a913be29860288b5093bf1d0c2ac85c325de277a4c3c7432352170c9d38a61076a261a530c7430ab2170c2c1861313bf174c9cf49878ab20f244c341ed8e8615648d485c314c207b430a8a7f26061c1437584bb1d1e277c8a74a7f8b861564a6681eb0c2a160433591a9096a1efe1d9941c83db170c3a18a6103da4c0c3df860d0976453c1f48e8e94c3122c2478e8e8f7f07b42ac86830b8648d42c086eb07822ba490841ed8b8612d430992350ab24bbc028845703da50247c8914f0f7d152e288896e8a47148c2a54a1b825204524efc66b0ab65012176d1a305d9276634181ed0abe46f24ebc95f0a2229ca47fd33304c916ae9cb92c686d319ac1e688ff0b560da23ebc4d30fae13424a3c94709c624f24eac513180d26fe280849329ad181e2878c2083b7076c30349af89aa521c280499b8cda199a4c3c66d16a125de02084d482430484217434b85d20d2c8524949a97a40da498c4d309a20ec474648a984c230e413245d18ba22aaa2d5c5ab05c24742445cc4309a9222621a84fe8e8717343a1488189563fb406045bf83be16fa3a1c687154a1a1c46e83e90e8620a628f91c685f30d0c17c47d7875a3a323a7cf9322863eaa3a1ca9b0d0e2374284850b15221d3454246c38a16142460346338c8a0d722fdc2190fad0ce619192b08343266c2898b5c802b237419c86c314fe405c3f187e90f661f0c36580150c6614443a18ae726d628fa00aca7f06721b0c00a81a10e9e19b431985130a1a2b942fe860f0bf64dac58d474f8c661444571936b163918ce4c3937112ed17ee4bb851315c10e067f58b7f17a50ce653f90170fc23a743f486cb0fc61f0c3d9823b0d86068400a832106b20bf41c085fb0672185c5fb89db0a2214345f18bed0d6a085a19cc33917b2144c4ed45fb8fd21b2c30888290bf618cc3a789d90bfa14345f545fb8c22274435a8ee111021d3a19cc6710c3a4f4c75288090bf644d49f292ff0c9611e40e3833901ae113c454910a8c6708ac8a6861106421faca8386190c6618d484392ff068e110c14b8ba31436350a440c22b06421fac169861925fe0d4414b8329178a0dfc0248c4490531fa436587e30f66188c89c8c2325fd1d3e11583210cbe197418b8d3d21fe0d1431f47438ce2187475288090c964f9401e888087030bf4444888b0e9e4bfc1a88c930c9609c406b83808d87237453f8b2116c20abc3388f190202134c74940158342005436188290b9a46a433a89d7176a2c843a18333126214445ef8b5909a61344080811307623c0412a873f27f22fca414cf070fc63c5c41489bf161e512c7809263176520a678387ed0eda1f843a48e9d0fc63c5c33a833326164b149249135135e0d7430c848713aa05ec78d8f01129205b441493528d87277c3618b27055e14445308be693ab275480a8abc93ab2c8c3f58a3e911b3c5c3d5cbc909a5) (q (ReplayFast.packedGroup 6 0x20403e82668d8319d434587e10e921b044c5468983be3c6a2f9c1ed002304bc00886750d161f8c78b84d309a204041cd8f011d4a2cfc286898e80230ebc4fc80f30021133e26081ed099e1a242f946798e9a26b426845f38cea17cc34587e31e2e1b0c57e86790a224cd44c244cf898207b42678689a6da19d434587e31e2e1d7a267c4c103da185c0aa86750d161f8c3f48f170be619e4752868909921444267923b16c51a263448bbe898306843d584c111be2f2459148df8cea07b434587e311be3c5c3d984d109a60e6c08091cf1e024d2246fc12f03da24644c480f31199236e1578a7a898313044e048d3a64e4c22260c7ab09a6040426881ed16e613023d5c9e10cea07b434587e31e2e1eac59548d1a76a27da310c1df2661187e34385e4866319d434587e10e920abc9b487ed0eda1fa436587e30e62448492c93b305363a6406a86210c3e0cc436448cd83da00445878ebd161e30b240cc6750d161fb43b687e90d9625c440c925927660a6c5f18e9886570cac533816122051d7e4ae8a3128962992361cabb12ea512c56d468997ee2f0a33ccb15138e512c5df44c18cea1a2c3f18f1726b613022aec613246652da1c5d40b0a01068634481a10716247427984eb16ca2de42688a9322020e6c5c391d517050e2e0d0838b0aba250428888da8717068434481ed09d60e2c5e089f30336440c1998c3487171a2427981a10cea07b41c5868b0fda1db433c89db137e300233cc4d1073619d40f6868b0fda1db4549910112a2475450289bf18790e2e0d08bb7152613445e7910107360e2a2aec1a10aaf19d40f684d31eaa28fa1c5d1d5179906861c581a1150e0e2c0d0855726da245428988cc8aaf0e2c0d081ed1236134c268855d120906861c5868903da13cc27581a10d86244c28f8b7b2676155c5bb41a18d1213cc1c5867926da44040d046798d1213cc1c581ed09a20e6c33c8b61297e2da233cc4d107361d3454993911d4a2b622abcf070fc61f0c2ab8435218918b67528b9f0ce22c022aec10107362e7a1c5c1ed0cea18b433c875f0d161f8474e838b0a22157446f475f8cf2234431689288cf307b4344862d128a1a242758a650c5b1a24316867911a64db488084d10ebe3054081852f11ab144c49b48d38cf218b4468936d0a26249a33cc62d0cea07b434587e30f663c5c26984d102020e6c78089068c5b19d434481ed09e618b433c868b0fc61f8478b8e9d09a60404780910114a119e6316868909e619d40f684d32202040434587e31e2e19e2316c67503da234c34587e11d3a1f8c78b87b30d1213cc26884d3073604048e78f0116422d1c549930b0c5a2d12469c1ed0be719d434587e31e2e1ecc26884d3073604048e784c19e022c52081c8d509da234a079c6750d161f8c78b8f011e3600e43f08749055e4da43e185530be63a940f080f30a221f7408184c0928b13ac33a868b0fda1db44a2898b0336470459e494589d619d434587e10e921f8c78b8db90d832ec44fb438b8aba2512079c0390d161f8c3e185530be63a940f087dd01e60e2c360905a920f473c4834a51a76a2c9a344cb1114a22c4434488f497bf01349474689962228fc0f686750d121f8c78b8b1126222f7c54a4be58c260ecca064b1196222f944dc89590a264db45244be583da1a3c3f187b313722f4c5ecca4d0a1a25625ebd25902da3c02588cb1103da19d434487e317ae238a494c51112512c460f68bd90cea1a243f18f1716223d4a5f1c35d01aa188430f833186623d125f0c3b509a12f665ec8b0f14862f7e33a81ed17bd2f660f686750d121f8c78b8bd897bf1a24446c88d0fc52f663d58a3097af3c5c4468b111196512c4764b119b724c444b140118cea1a243f187b31012473c3e187e10e923c5c588801097a713441cd91cf15b21d344d64bc989a22dce880875e8e6f1cdc3254951941225444df8c4096233a6c3f08675055e131257ecbbf15b64cd45884011807a17cc2a98675055e3c040f08dcb26d20e2c079801095972bf45ba94d5159508d6062823485cb0314172480387e2200a5b7c0d516e529ce06a8b6e8baf175c5394bc5a3521f5a5ddc3231f812ee60748d98976b0c4c77c4bb3815e4d821c9c67d07252e8e2428caa83cf09b40f34b9b80fa4f7211ac0370469164e1ff859286d704d41b54b9981a656420abc17b02ad09668d482589007104c4014b7f8c223e525b9c47721052dbe0bd94c696db4e249c54b6b8c1a502218dc31b25cd2d9e9c4939296c72614587899496bf184c2c149bf8336470208fd4d7089602f408f89be96bb013c1e94b599e0e2fdc3f449af817a26ba32cc4e709e62512262c5531d4a131432c4b4b80460fac9f64b2985363eaa592c9a50a222de2591c1ed133e279c4e093f513d52c76565851112e52c6e19b9134961f18745cd42ab8d361a74130425784ae0aaa582d28913352be6268874d243a29841d6844a95cf4ef450f42bb8b9253020f6c2bb03da1d342e6910115c10aee57382bb0b923da2573c1ed15ce4c0c5354ae98d6a3e82573c5cd1e692b9628f933a922f1ad40d991b48d871b0c27184f1122d2b8e880874d26992626571898b0a1e2622571c5110a262ca24f3cae313e6143c4f34ae38a22144c6044ae192ce144c5424ad996de144c4d14ac98d6a23fa55ec0f718492ab65be850d1345) (ReplayFast.packedGroup 6 0x246c2678381221a475255fcabf12e1246e6c78ae9091a06cc35a83211a9a0dfc48d80eb1fa23fd418b82bd0fad2afe2898abe91af3c1c3f18f1715b2235c9a48db9268129865158aab266a290a0d8c4b300ce06c22b1c0cb0ac51486290844709fd26de4c88e57136d286e3118a0e8aaf04a41e483b50aad047e53084d309a20e4408f491f878e135215cc2b9123d048e0918a6b1436049c0914a1b89a652f450d4b0983660bac1bc4207840e027a4a2cb0d1616492458148db8cea236a091c12314d5245635a8687283218740d982f725d11b1e28989588c0b0a5c3274123824629fa2f2c8eb0a26232a1e3c367023d048e5648122878328d41d9c51312ad048e34380110766048c0aa866b222a1adc7fd41d7993210fa091c3b30476004430692a306164774335856b0d0e24dc1a783c702aa2c2417a86050bca1064211842707821b1c4a58945045213ac8e1812303ad179649b93a11de20b0448a85e496130ecc0aa801106161834951855b23ba1a1c7e183b5129608a401383bd161d0f1e008830b076624dc951855b0cd61a1c1e38b0927423bc4160938e96130ecc0aa868700220f1c185860d2546156c8ee866b1f860ed44a582291612009a587c66b0ab62c2626992d727f924de5bf804b07c10f1e11d92a3061615ac1f88423084e0bd43028e2f1c9239f42838d6087670044185860d2546156c335893716120ecc1e38445087a167c766855b23ba3aba584ca6b002224dc8ee8a7f15fb276479847d98d021f62565ca8d0a2625ba49bc0110c1a156c4fb893714d527de222843d0f1625e42478b16926f0044951830b0d0e27da49ac4e3126d1b1e6ad8e3f1cde38ac36385068cb319645f384eb12692aee289895c950f1ad435244cf899e0c0c56c4a838b864a8c0f644e5954223dc2728a9694f74c4c2384a67810201f405780b7235928a679782759ede09d2043c96d1516021c51445878d36161a2aec3b30ab9095e024825694a312ac2a649f996120c2a4fbc3bd0bc927d62e18d7503d927ce254846c93c30f1c2c3435385260d4a4edca0b0a2630724c6c98d290250824e3caed1816021c4fa49bf8452252a4dccb7f008e0f8200fc02f003d26d65a18dd09367153c8844353a62a0d4c28049af8a9e08c24d6c49b0f150cc6325849f066126965338355829e446218ed35914c1063618b8355062e063418e499f8f8a3acc301498f88e24c7c237498da8de26bc95f498b817e4c724a8c9510c3a30ba11bc567046e110a4bcc0b3016a18fa4a8d2f31869252e7b98260928b54949ff832f06662d32118c60f213208c430141db87de47c43e280bf03b52506011844928411df633b877c8887110c84c493789d6252a494c4470a51249e9c8868a923b14ac771491392260fba1f5c3eb13a9246e2a6854901d6123425c49158ac24c8a47dc5611d1513a647d8aed09d22402489c0bd1e7d241e25184a11505241600a8a7c83fb0e0c0fe837a8ebf1d7c74048df8c1e11ba302d4790c8251422c8c6051a91163e46f858f0b2239e246fce430b1a393a469ce7f1ce211546e046059c860ffc723409f813e1812118c28d046123460638f42919b38446d782411c6520e605980bb03712066067826f053a1cec36a871f28751efe12593828f573f3c0dc4763819a06aa3afd2311ac51b1e3638d5f07f63572363c4031ce51b0607280708c5b185c93246218c361b1a2f9c0bf1eed16ae89884d30cfa134420c87208aaf441c2d5452f8ec61a2a105c20b0e9a29c2267cb9d0a2626d2198c7b30f86473c9dc93e48023133c0088331134a2c94289936d16e1142672b8ed71f2d133e008833117064dbc5c581ed147e3c1c3f187b3164a132626984d102020e6c263d1251e310cc600883311371130628f88d321890cc62608bc9066113165bd851113511306198801103da13045c28f070fc61ecc5e989c2898307b400884c1098a131c5658511130253544b944c78c2e0554263851113524fdc9b944c796b22dea262c1ed0022267c260c4d309a204041cd862c875f546c88f91170222044c883433180222f620d0c08100fa3bf2008c011147e0abc33a81ed1e32155c4b5810b152903ce0b48a6680230684267801101e613049b683af025e14b433a81ed0d161f8474e87e30e6213149da851112fe0cc48908818898b19d40f6868b0fda1db43f08e9d0fc63c5c9da88d115de2f5c59e43af898203cc26783af0022068426781ed025e14242888979066226321d7d36d0cea07b434587e11d3a4ed42978c2681e7068426084cf03da17cc33c84c50cea07b434587e11d3a4ed446880f316790046260801126da185c0aa8675099e07b434587ed0eda1f8474e87e30ea213241d793b50a22265431089bc875f07b4267801109824db41d786750d161f8474e84c90fc63c5c9da8511132a20e41578f010996131c8628dcb246e11042a78a0d24e61efa264c6750d161f8474e93b515310ebe9b6861702aa132433a868b0fda1db43f18751075e18844d944c98cd61a1c35b88628023004426781ed098b19d434587e11d3a144426293b5140d131633a868b0fc2131426482af16c50046260861702aa19d426781ed0d161fa40d080110cf21b040798b3517ee2cf2079c67503da1a2c3f6876d0fc63c5c0978f01119a05b407991c1185918863108f1a8a5f14bc28689f68d87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a439b456f8ade1ab40b494d515e614344bf46ad8ade05a47a4456f8d5a15bc0b494d517b62b422b7c7190d5a19b451f860f0bfa1c64965868b0fc61ecc22286a928420e6c01089af0add236e0b48217278e3c6a356c169037653542f7cad115de236c4bf41bb82d206ea10bd4d515a105a678381690bde0c943f487190c2e2fda0b4c1690d5a27f40b486ad0bde0c9438c86b50a22085c54a46ad82d225aa2f7c1691e0e1fa436587e30f861ecc1ac86ad05fa17bc2a988090c3a4eec9e7864b01ae520a2f7c5ef02d2289a2f7c1690bdd1ab678387e11d3a1f8c33885ef0d5a154c752839b122a2c6c58e9447156d245678387e30f6620242a987e90d961f0c55c861d27764f3c0f093cb0c951ab656b8303159d17be78387e30f664dac51f8553101219c430e85ee8777024c1dd917e8acf18640054339888a24545dd41698e323c1c3f08e9d0fc61ecc33884450ace05a427f890f0a2a153c3568c930652186419c91090d5105a60b487428acf1c642b385b98ac2243a2b3c719088a05a43078f070fc23a743f187b30ce227dc2a785670ad2443c28a86ad065216e42b7839b0d52237c26a8321008e2db2491cf070fc23a7448d94d524362b322dccf070fc23a7490d85b882d31c6430781691dc21974487416982d2158448cc719121f10f488786191a5d1fce78387e30ea2369ca5986190432457a0b4cf070fc61c6435a87511e2e246448785110fe6248c78094d5020205a47c684d315a9248e78387e112460c0c58549239e0e1f8474e87e90d9625a23f9cf070fc23a7438c891b29aa2b3458e87f31589246e57f8bdd2435246630785fd0cba27da487c9190ad6246ca6a890e923726449668982923325cc9b88980921f25cc4b892791e3520b611587eb0c6a063238cc5cd0e32263457d867501e6077c8bb839b09a2262238cc0f303be40ba079c12301e64d3407981231232181c09180f312320aec59689e50d0e1c6426894bd218a147c4168391079e4cec60b47198202042c2698c068acb0af42b244c98fc61fb478b87510eda142215dc0f302464d3426487190576181e093851f0c0d0aee2698101024620b428990c50a3e4d6499d82ba905b03cc0918a9f15b11c6609180f3269117b654f8b7c899303cc48d414f8cda34e45e240f3829e2a3407981210ce229ac0a784c91469082e87e8f152391053e079814f056e04842898a6b0e32535488691d50bda082c0908a0f14123c1c34187e3121e266a2f6c2b70bda25ec341856113351c662898121132a3c1c3f187b3221a47542b787190a9e1a0c4cd414f829e03cc0908381105a4434491820b9d4a19c41058c149247082c608482d82422704289850f13ce27ac4d8832f24b5053e0a780f3024226e481781e114ae08ec2f485130a1e20b449187f30cda144c07981212352250426994bd02023ff4506856116a1248e289895a905b27ac4d8882d105e19c477f832f13da1b24136821f24820d440698f6d090e05ec374414f94ae26e40798121140a144c4ca8f07065e1f8c3f487ed24820d443a886cb0eda145430c8fab0a02191c0a79375136e248c8914a5781e6295c09094d514c1295e4dc8a05148619c4197939d157d2816289898293730e0455d40f38b9a263452486750702298c4b080110d161f8c78b8751146a535491f944b143a2a042f680f314ad26362e683b314d6144c5ed895892d34dd4996921a89933c1c3f187b309911c665978513132115962b487188573159415c45238d6a148a221c56708850c361868bb4923f011c7cd42d780560b5a281c5031f5124567d6910e8a7311dc29c48d781ee3a520f3c0cf03cd212e06e8b9a8c0f2f5426943c7855e0ac45224381878e173409183c7070207b409085c30d0e2a9446e88d70c0d0e061e385cd07020f1c0f68a2112350f1e1e38aca9093144454c473794a625bc46d8a988c0b040426a45ed926e26e426a43c794fe0e0409186b50c0a17b4535866d27f62be41e3898d123d17b61c0823b06b2048c535866d27f624542f68f070fc23a743f486cb0ce22a244258849226a4eec9e9861d0e6d17b678387e90d961f8c3e1867112d2154c2f68ea4922b19b49fd8f070fc23a743f187c3064a281448a8c18940b19b49fd83251e0e1f8474e87e30f86144c5028915922a4cfc4e846058d6a3c1c3f486cb07020c940d98d8f15d2145424f9241065218141bf4ab1a5964d6a17cc2eb05f1288633693fa8bdb18742f643c1843227421c0c38114420f04558812129aa28aa558c3c1161e2cc21e0ca2107020f04090936b143a4dac530c51312a928860918ae09237048c48c44cf8c4646da1c0c1230702246c26749d58b9a2aaa48dc5cd0d0e170c0f688dd1232235e1f489d511f51d162e68a22899f133c0918a20899f048c26788d71561133e3a28ab10ce23c1c48d84d10fc61f841cd87b309a6133c08085750ade49e432a85131e3228d23a2cb15153228ac5558a8d14a6290c1d18a610e8a489258ac919162a4dac4c44b15943a2c462878a1e961f144c4ca491b9b1e3d3448d438182461a1c552812307022886558934d14424dac5954ab194562aaca6a8a428c7b52341ec438182460e045558ab114a6290c9e3863c870329ac091838111af3c1c3f18f1711ae2c3c18c83c0961f23844aa8a131b7228521c0cf070fc2363c28a92410652) (ReplayFast.packedGroup 6 0xf5c19d81791f4652f42788e0c87af0b2c1eb433d856a0e040908321228208bc15b815b0e920d0c1658d0b19ae09ec19e83d78eba1c7c925433d82420d0c685865d05fa0d64165890f06790ad60ad950b1e220ad43358aa50bbe0be60f7936319810ad61909141045e0adc0ad874907ae049c7898e1b2a163c448e8855b208a17dc55285df03de1a942fe8375297a30940d18dd71b9e067446d415b8ac21a0c8a0822d056e386ca8589e306863c444cd815b05f211146bd84fd088e03046fc866703de1a6407982b50346046463f8c8717222aa217cc9e302b61a0c15b8561133645041168e1b2a160d0c1908f1109fe37e4333869f0d3207bc86e94c920160ad408c82f906fe016480c846d01e6068c6468c8f0002114454542f982321a7ca1990f508da03cc0d1808700010ad60d782f885630ac415a8a2c8abb1a1c2ae812287d70fac99149378ab608ac1858239126d244e26884d3076a244c390499782424daa4c8cb5f024526360f693ba8fbb1f7453445098eda1d1c3ab8508931707ac18d498383d607a40134797a83a04b20e7c1cf0f2d2606066806292ff09bc925497d88aa25ee1f986e10eea3d9c1c38d73074e162c55a497781ea3f1c62149758d3611c24b9c1c50f6a52620ced279033a2c1a4b8c427285d25a603e808308d911a6234921a92bf1ad48264945928a13c24a7c1ed0d1513c64a784f109d62a3a4a7c8ed09c623ba4a2c51f1779250626d8ed889af135c76c42ed81921f9a103d1a3040e0bb249ac50d12bd24ae23a844f0fe1248e52a8a5e923702fc7f141bf837e02ec7d34919891e18fa48ac3c3296d238688f812291b7253c480484b89364092410ce430906392a40fc12106a11fce035926712ed1f7614d8a228e93468c88d83168e6f1d345e2801708873b642214719891e1e2a31ccbe11dd1172e08c8de91d22394c48692e10c71155e2ab84d0899f172c26743af875e048a383c2411ca91b162ad843c8d5b281c5a3810b18591aa655285df1c51195e15288dd0bce38a2317caa10a1a25b2314caed021625f22f7c74d13d115be51f81e5144d159e0008b43048637721ddc3bb11c114c634d86a3070513263838f0c898b04a44ff44699ee23c32221d19b12950eee0f288e2866354047ba432b81ca11c2181c61d06610b4e1a192ae84b3158480593a4842f26b4301420b9f6235fa0ddc935272905b693d915f045e009a0b4c5e71a61059601292f482b307bc1c040f9a35219b4190860f0e9a443c88c8a8702b2057476380df04b102462e6809100221c6407c816502d253540b68f1b153e077c08081d909a617ba0b6c7190122004407c816502d219d4048868b29aa1fb43b687e31e2e004438c8f1b153e077c08081d90376512c0b691c109a62b6a0ecc323045647241f0844300fa024c9c38b671316212a0ddd4d50cea1a2c3f087490ade25d20b4c67502d22c640dd8339158506ee34587e90d961f8c3d9860f27663a6430c8445093e10f44d9846882d319d434587e11d3a05a45ee92c482d3111427f890f0a2a1584362416581f20244008871902ca53540b4833915a105a638c809101f20594a6a81690376004478387e30fda3c5c3b681d9041640bc0b681df1d8a0d82105c2c705920ab40ef820a83b3024400887191232111427f85610a2a248a0ddc01106722b1a0b4c09129aa004438c899912e626a4410822b1e0e40bc22187ed03be1db40dd41658122004438c92cb16021a2c3f08e9d121e158448d40f9812205a40b280f90cea2a7c34581010fc61fb43a8876d03b2085c19582cf09a618ba167c16d2381085e33a868b0fc63c5ca2587e10e922a7c0808217059e134c5e142cf855e19d419b82ce842f134c5c741d9812219d434587ed0eda1f843a487e30ea23c6c0ef87190022183c29881d9042e05549984217976226f20ecc6750d161f8474e89cf13560eec4e440f982ca05a411d80910022085c3e987e31e0e4ca44d48b890a2205548178b7b03be23ec26982d303b203e416042178122004438c8445042e3c1ca6b84d30989085e78b82170fda1db4181856709923e5ca1a810109a62dea2b3c7b30122004438c8b530a222d342a9c6a91366243a181c7511e2e085c04880110bd214c44cb89a9103e0d7c1ae924106a241d47c980d3053205ec31481e10ec1085e0488b5b169226647fe81010216134c5aa41658122004438c92cb0d161f8c3f087511d3a085c0b28445134a2c349f98567128905960088b1906aa059210bc09125961a2c3f08e9d00221c6457b8b0115ea2f7491541698122004438c81690d161f8c3f087ed1e2e1d4474e87490eda085ca6a892b06062a7c2a9835f02da15be5d8897e8aa72b7c5698add077715843f9430395a225cc56385091589085e04881690d161fb43b687e30fc2004438c82170ea20c0c4d28ab9202a2c32181cb1906062c0a10bcaf716022bd45948ab683770f841058093270d0636115818c82d319c433a8217259505667e684be812317340b4400b8ac2183c19c83bb088a3a243fa800b047208a4013815920164c4c048416982d21cdc0dd867511b506ee39b81bb02d215bc35685531d4a0e6c34587e31e2e195c3ee82af11b72e0428689a88e6f1c640dd866d1d46236c356c1bb156215be0b481bb0ade28fc5c5936f172915be0b4856f037628844f841bb8376)) (q (ReplayFast.packedGroup 6 0x15e40618cc904a612943248647089a393472783991c661f9c0028f6707b10e665d692970b3e0e62002c0db1bfe03646a48579000a0e3a1ecc5790152391c23c83d884a7036c6ff80570152391c23c85790f261e3c7b38253254e055a129c0dd1c6a03646a480a91c8e02d4139826d1c9e38cc2ff85a908964ae4012838504a602ac3e7858b0a3516a606c8d49015216a4723428b851618a22d4c45d0e910a2e14586e10daa180471a80e701c616a46a4428b9c961bac1458e45072a02bc2fc8d4901c6038471a8dff04e609b47278e33175a11341b992531c22376ca5a81cd134117e63008e3501ce029c0548e4708f2575c2d445f782c637ca2d4cdff005615e41c7428b8152391c23c85790bf21e4c3c886d50f0e1b7c1458e3501ba039c0718daf1bfe3524015838f9fb63922145c5790152391c664827104e609b471f8e4f1c660a2c6d7845106e638440e692871c8201446bf8d4901c20e3c2fb8dfe871f02d4057838f0836009c1f78edd0b524ff2145ce330af202a47238cc901b2036c6a48dff0eb639346d08d93167604bc7088ddb04a20a2a3adce4f0152391c3738749800639022fcc5790152391c06184a508a2113c6d78e4101ba38d413985f88dd702b4314cdaf01ba38d4300c0a91c8e191c3248e4f1c9a16844bc40ad8152391c72584790af202d405980af015a37fc07095ab1a9238d4015905708aa390432385f98c92393c3738e4c8b03352401580a91c8e11e42bc845120ad02b6725817b00ea02a47238479018602b40cb80a90a8e214a2bcc0a91c8e3924208840707f6103c6a48e411c86393407186e7095f38d4240c6471c9d10fe2c08e44879f02a43238e46861f191c71a419987222eb422583cf1c6617a42be914b1c2102a606f80e51b5e3524187843f0332393c0728d49015239240a8c40b082a100c7208e4d0dce390a054c6d30dbe1b443bc872701ca352406f8daf005603a46ff80eb1c6a030c6648151014e02a40bd817902ee392c71f8df321a6557407d84fd05fa38cc3a48e4522a2114c7088e410c5205be26c8e4282a31b5c38886d30dbe1b4437e830f01ca35240748dff01be36bc0758e35018602cc0b78ddb02d6493c5e881a505ca384411d835b1c6645f40e68e3f05fa45140a88df282df392436986df0da21de418781991c9e03946a480df1b5e00ac0748dff01d638d406185790902390c258844d02de17e42118e4128b6392c2c08089207e0b9411d84ae8bf31b4c36f86d51a92014c4f785ff1c661f9c17288210b03058c259c4fd1be505be0758e3501be36bc0728d490332393c18786d30dbe15e42588e490dae1c440748dff089a12d4296816f209512c68d38373047608fc257ce11171a38ca240c1991c9e03a405a80af19920e5425787c525063b743ed85a91c9a4ff453e8481024212c44828c43024512be1ca86d90e7a1b4c36f86d10e4e066472780e51a9203a46ff80df1b5e03ac71a80b1083a12cc25789ef175a17a4719826d05ca08fc743816304420d644748df305fa24e40af45798da61b7c0728d4901be36bc0758e351c8a543c7218579082e390422990db24420dcc11d823f0ad638445ef8e328af33914a878e43218a03a4240ce491bfe29d426c85351c950c3e0728d4901d237fc11ac1371c91066672485791c8203ac71a827301ca352402980df1b5e00ac03a80e91bfe030c2058fdb0da20664725848702f61eba0ccc0c301d6039406f8daf01d237fc2bc8e411a9200ac2058fdb03321b5c38886d30dbe1b5409b80531c6a02d40598cc9090237cc0b18177046a0b9404481a506d6479c7228e3304760d6c6ed848522fa43ec71f804d1c860c3c30085f9251e0e543758edb0b01120636986df0da215e472080eb1c6a03946a4805301be36bc015807501d237fc0618481173238fc07d874908a61a123a4c08d047e4634719448189021a1627e8e4483331b6439e86d30dbe1b5471a82731a92014c7088373207e090c2298163053a39146f9819923ce13f42438e4a8af303ac71a827301ca352402980df1b5e00ac03a80e91bfe030c66485791c86121472484031fb61b4436986d90ef22e643d786df0e7a38fc0bd81771c9637cc3148e11207e090c0cc829c8c5303ec07280e9015e18a4861868505be25048a9462981f602bc26d83d9070a310a2fbd2531bb515e626c80e51a9203a46ff8e4901d638d4139805301be36bc03a80c31c9614d4243817b015904c66ff8d4902623cfc6ed455f8abe4eaa180cc950d49086e10d861d060215e43ab86510ffe44d22e5c1df1505159e4b18a37020a23b2278ca0b13b614342888c370cf230c21cbc9791d720e5a236c5df154a3a121ebd1d90122068a1bad08520150db6070879e867b4664045433b8ce63c8499442d38ace26d215ac017293d067603c908c82b718a456040f981f2156c342866b056e199a07cc2b502420c848a0822f056e056c3a4950b1e22177c0f78381033a33047188ffb05d60dd488780f90a2a13644a285ca833b1a144f182b52a1607bc1c0860f1e22056c2ef833d0bfa0c847fd844d0242450411782b70e92386c1a182fd06b20b2c16982eb06da0dd419d8e511c7a3804871875d0eb61b5436f83731b6240340ce8d4a86770484165833b1cd6382c4bf87b51e96370c368900d1aca06760ce95bc867703ec09082cb04f6) (ReplayFast.packedGroup 6 0x391c00f8e4b015603f46ff80e1035236bc00f8e4b0442029c05685811c86055c72242218152391c2bc801f1c9611e40d48daf01fa37fc0708d490a2e1e940d8c6d51afd03f60548e47003e392c23c8005018602c429b81b101fa38fa0d8c01f1c9602a472381a91b5e06bc539835b1c6a038c6a486f51c9106be00f8e4b02f602a4723853700ea11e42bc80c30e161c4c3d187950a32129435384511c9e453c72285ff04ee02b43d780571c8506a60548e47003e392c23c8005018602c406e80db1c6a37fc29b817b01fa38fc1ad8a732b9e1c2a07ec0fd02f60b7c0968517025e1e9c38981a6803f06a40b7801f1c8203646d780370152391c22a8d8d0ef61e1c36f83988353007c72080a91c8e352426c8e4300620e1c2c9401f8152391c00f847702dd007e724801f000a06bc6a481a9026e04d46ff82df208e376a0d7c0e11bfe03646d78045000a198c2bc80a91c8e02bc16f80fd09b24fb4721813b1bb605ac01990ed1c8a0e449c38f288353007c00285790152391c6a481a91bfe14f416f80fd09b2430c721804f23ee1dcc27a84c3023906a600282df01fa426c0d793e8803f00142bc80b5016602bc71f801f1b5e06a46ff80e1230a352471a82711c9206c40be8df309b2390c1108d810da21de4a2b8684844304bc09a94151bb60adc86041b19a9200ac03a857901863f520d4ce3f032e06a46a480e3008a0de472481a91a92038c71a835b04e205e400f8daf00ea00142bc80a91c8e02c4057853d036204bc0998ddb09b23cfc721939700ae0e1431e41b180ea234445288a10362202a0d4c179003e36bc03a80050af202a472380c300a600ac724853d026e3f6c36886d70f5e1c4413b8c3f1be60c54869401f8152391c06c80dd01b6352471a8dff06b605e46b38e48800b15e40548e47018639240d48d49003e36bc06e80db1c6a37fc29e8137044200147ed8e3f0dae0d6c0bc948e800b007c6d780a91c8e037471a80051992191c3248e4f1c9a166483d4221844239040d48d49000a02bc664802d005e376c70884db12ed088672481a91a92007c6d780db1bfe04dc06e8e350c020bb200fce49000a02a4723801f1c820884936816e8443007c7208221015e02d400280b3053237fc8c28e35035235242bc80a91c8e36048d386d10476090c11f876f1c2238cc32390fb1c9e17a42ff8d951c89007e11080af016a001405982991bfe461471a81a91a9215e400f91a70476090c11f8e111c660144947857d04a10b5e23a8e44803f088405780b5000a02cc14c8dff230a06a46a48e490152391c66481351bb603d426d84d91f8e310c00f8e42844302bc05a800501660a646ff91851c6a02a47238481089a00140548e4708a2391422a8e4109fa37cca3785e9015e02d405982991bfe461471a81a91a920f642fa8e3304da08fc1a982210e4e0b5a1a9ccc905fa0bfc71f836306a50a660d48d490056392400285790152391c29e8fdb026e1b4c36b86db0dbe1c443ca8c3f1be60a642288684853315e40548e470186022c2528475087d06a60d48e4309b200120d4c0d91b5e01d40708dff01c638d472480050152391c06180af1992146c72080450b5211342288e4528de13f46f9816302ee06a40a980ef09b63e8a0d4c47700ae14f438186fd20421c2c14c81a88b5302a4723847701c237fc72480050af22dbc3c987911ece1e1c36f9065073303646d780e1073237fa28dc0e11bfe03646d780a91c8e11549018b6e803f38d4708801f1f620dca1e7c6851be50e66061808b1b2e10fa176c0d91a92390c2bc80c30062017436880a91c8e0a2e3bc8d8c800b02a47238e4b01560012128c0a91c8e06663248e4c815714cc72440059c960a2c72180051b5e02ac6ff80e102ae1604722415781c2352401582510152391c23c857920ae039c71a80e11a9201d402b80a91c8e11e42bc80c3016a02c40578cc9089a11541ec91db1c8238cc1c8826d089617a40ab872b1eda1b543748d81003e05fc09780511be603ec3cb4157847e09b402b821f2296070c0078e1128d249a4176817f01f637ca055c25100ea015c0548e4708f215e406180b502f602ac0ab8f6b0dd21e3c1c78f6d094a3524226845108aa038c7228e411c6a01143248e4d084e0662055c2510152391c23c8579079e35240718e3504e209b471f8e3307321e4c3c88f670dbe02aca2b8e44815702a472380c3016617fc1ec83731c22073487d80ab04760c4c2fb808e87b3113422a8bad072239021ccc5790152391c0618cc9094a192422684511c9a0e6472243cf82f602a47238479071e1e9428b438f805615e436a838e84a3393c1e78e3501c6039c02b8251079e38d40738dff02f602a472384790c4e18ac1ec87a50a310f662bc82539ece5592128cd49005637fc03a80a91c8e15e40ab86d1071d00161458e431c96001472280d91a9202a47238e4b0af2094c1288e4084a711e4018844f20ad0946722838d01b637fc0bd80dd1c6a015c0548e4708f215e406182511c6649a43f342518096391406c80a91c8e02cc129801f04a243ec947857d16d5007e6a4801f1c21094e1c680a91c8e11e42bc921e800b036c6ff817b01ba38d402b80a91c8e11e42bc80c3000a1b4436d86d50ef21e543f383d9094a191c7198385089a2eb4727400581b637fc0bd80dd1c6a015c0548e4708f2))) (q (q (ReplayFast.packedGroup 6 0x352423f8e4d0d2e00c46d781b7070a0e541f28e4508a6306c1d341b78266390c20e8e4d235200dc34b84ad01ea05d47208cc9036e198c3328c431c221614079856d155106de0998e43000a00dc256847f1b5e46a436b87110daa14b405381b71bfe30fc6f984d9006e2ebc13590d3000a04cc721841d235206dc6ff841f1a9212b423f8daf018a01d40298e4b0a9213fc0bd869d0d6a27bc7b5822d090e304c18b8a791c9d06de24581852062411c09c85410a8606dc26e834905d107060538d81036355146d7415780623f6a099c13302ea1342099c133036236ba099c133006e093c72384ad02ea02147248e4107ea029c08b81c11a92391423780c508fa183c86c858b02ad04ce72480a7000a11fc6d782511c8a045c0994251800a11fc6d781c19c9205d472083f5014e045c6a48d810da21de4a2d8e4b09fa0702127ce4902ea39041fa80370a5a11dc0c180cb240612920bac24f1c8e05d47218e491d623524201824f1c8e3ac46a48d6d1b5e013c0538d810dae1dcc12884c31fa5094672480370a5a029c27a424f82ea127c01b851f046b4ab42a34175809e00140ba8d49083604ec035417581ea00dc11a8e47082e4b04aa0824f26da05d2127c4170916001425c4235846a36bc07a804f006e036c22684511c8a020c2488dbd049e393c3218e4d083242a4aa08afd20d1093e24f80050dce39343248e35050e03042918fbe81b7029c72484111b021b6c3ca86d70e221b4c36f80c5006e14b4252847908f611d47258e4f1c8a13f404184b11be638d461f80db1bfd08d672480a71ada391c1288d4901a2104411a824e84a3013c002841b00d9093e6b68e47000a11fc72480370a5a03442088220846b1e4c36a806284673ac46a44221889a117416b84a4835f03140538d81035e1b5c72587111e49087671982e51c69080e7238d49082239220e0d413006d06fe6c080c5213d06c607a9544835f03540538d810da61b5c36f871122d230fc1e74183800a113422a847f1b5d05d62f388dd1c9900de01b874282af2fe431b8e4e806f00dc72481571c8e00140ba840f082239346a4813b0fe505d672481571c8e00dc0ba8e4309b2392c29980a7125e04ec6a48e4902ae391c20881751c8600dc26180a709b2392c299892f09ea04e43b98dff0dae26020bace4902ae391c00281af1c92055c72383fb006e130c053892f09ea04ec3b991f71a9100de0ab81750306390c3a683f11c92391c26180a7000a11fc6d780371c82109c6a491f70ee613d40d7c53d0a6637fc7258189027206e201bcd8d006e11541984183883213420bac3f11c92055c72384c3014e00148d481750e9a11fc6d7818307c63a340d787730dae36046a4841b09a106be0538cc909ea13dc29980f309ae392a0c1c13b086505d60ab84d1077a05d49d487db154a39320bac17509a1055e2688157000a060c24484ba8307060c2128d4907e2055c0028c691c8639242618e45035e392c24684ba835f0e3405385bb015237fc24e8dae8353544c27b4183896a055e00281571c86122c9bc415789a23924053846308ae36bc722813302763ab2099cd490153100c1c6847d243e3602053c0a71a92392409a8ddb025e3bba053c0a71c8e02a46ff81570a82392c724812f1d5a39040998429083e3934721945b0ef61c540a2917b1bb6510c708415781523b3c6ff40d9a1aa18b438d40a781b204bc80680d9015237fc0ab8ddb008e352405384d10381029e06c80a91bfe00146648183014e376a0c1c12f093a3cac233821c82eb001475f415f850e12548184157814e352206ec44d0795036606c8e41000a04bc75f80dd1a9104c611d856281bb392409a94971bb50366097800501b20fc420480711a9103666d784550736127c0548dff01b203740ab80b7212204c47d34157815237fc06d8d4900a611540658075025e33248488e3f02ae08ec85e86e50dbe1e543f8852d037e0ddc1b78ff302ea1ba413b824f0d49055e09780a91bfe424471f80db1a92014c22a80cb00ea00140ab87910f1e1e1c153826b05020a1c3d782031c66393c0be8e4b0b5a0f3a0abc7f10a5a1eaa098ce3f00fe02040418d4d1be638cc23582ff1131037606c8d491c6a36bc06e84550dc21e243e683730c8e08ec11f8e111c9e38cc0e68b8d051a08cc72285e92b5103760d88d4881b336bc22a803701b2004c02180411c22376c06e8e4d0ada04c471a83730e2e1b8400792388263115401b80a91bfe036c0988775075613347244133825e02aa098c455019602a46ff812f0dc21e4c83984a502ce14b40c18df281fb0a2c3b840dd825e001403884211c9249b472140d9825e036206dc47b08f2393ca188e4a81b3001403440ad88aa1bba054c0a91bb604cc72440ab800a01c2054c2351a92001480740a7826a392200fcfb12179001600f85010152391c00f8e4b08f2001405880ff0622057c71f8315056e060471980a71b5e036406e80db1a9238d46ff8dc50a6e0d6c3888763025e04c2053c005062238fc07f80b102be0c54719801f1c9606040548e4708f2030c0538e3501ce038c6ff8d4900a60e3cac640a7800a029c07f80b102be0c547198079062238fc13b801f1c9606040548e47018602ac6a480e11bfe14dc0d7835b02d606ac6ed812f00821be2055c0a91c8e007c72584790af200acad640a78152) (ReplayFast.packedGroup 6 0x25400a8ddb1c92133401d8407014e00fc0248d491c2253dc36987151e760eac9ed810e813701ac6d78005013600546ed81171c8200ec0558df301e201dc0358daf1c92029c002823b02be006401f8049275e352470885e900a6102c35c8dff06ae09ac1128e33038e087c39586d50d7a53dc02e83871c8e04c4721415f80d636bc0028096822f01ac0e08dae81fb03f4a2a40ab822e02aa0a9c7750f262dba08bc06b1b5e10d408b8e47026600fc724853308f2020c00a8ddb014e001486a844d08ba390401d84cd080e054c25287931ece1dd43ce945b074a0eac27d8e43070a024424890d309ba4e5c1a54153822e391c21a813301aa06746ff41339a92034402d411780d636bc21a80051992122422d84fd1c96435404b929b1a92016c00c80cf019a112c71a8dff0c22119412d8eb725a101ae0358dff02be392c259806b1bfe00546ed816b001a03c40bb81750dee045c38686ff02a502ae27e8e4a80d710d4035818b1c96352472484b3018a00546ed816706d6060c0d88e4080d701ac099841f015504ce00a8ddb001a059c0ce8df280d7390c09980459c9200546ed80a7000a04fc03580451c82135449641339c86392400a8ddb014e0fc40d381330852390472684cd027e06bc725945b0ef61dfc79d877324a213dc6f98121282906be09f8bb91da213544a1812103da02446ba893c834f00546ed81710019067627e8ed5223a3b3a055c13f0155057e21a818b002a376c0198e49014e0014063817b02d614d483f800d034e1134099870f1c823d9ca2d8e43083e057a0c5cd49018a016a0afc491097104c672480151bb6116ca7984d32a1a105c20e841f1c8239346ba8d49099a033c71a82571c2215b4548405b9c92391400a8ddb1a9200b4053805b1c8e104402e86d70ee614cc00a8ddb014e132c27a405b9c923524002848900b612ec24480151bb600b405380051992113422d845708b236bc720840b00ba06fc36886d302d6059c3ac86df1bfe37cc6f692d104d60d64232836321a638d471f82fd0962060419f86a71c9d016e2968e49002a376c6a4802d014e016c36886d70f461dcc098915b1c8104c62968d490a2a020c00a8ddb005a029c002822317e2393420b8e4310422e8c28b8e4f0302401471f410daa1e0172045c23b1c22090c71a8085119a0a0400282a6801b029c116800d00a204c46a4808b1c6a49fc11d8250811704c41018131021a08ec6a4822d001a014400a8ddb011603c46f9807f000e03bc72380cb0066029c00281bf1b02114436a8e451b7a13f40e68e4b1c6611e40d78dff02be0a8c7278e3f03020672098c22d001a014400a8ddb011603c46f9818b1c8e00cc002904f1c9a01b47c383f11bfe392429e86430c92393c71a8d87050e391409882a6801b02140028e11001a08ec4668243230238d2006ce47019600546ed803301121b847b381f51c9a08b40db8045011603c46f9807f001a029c002806d1f0e0fc420d8dff1c92390c29e907d08ee0f6c0bc817b0b1e38fc8448e4a83eb06dc11680051d8106de0db810d9a92029c10187de811708b400a8ddb0066029c12783910362022c6a481bf1b021f7c22686d304763cec08684c3043a06dc02881f5079a15f4219421d802a376c01980a7045a093c0d8808b1a9236043698f3b021a130c3ef823b037e113499381b700a207d42bd821d1c6a094611f8fb71c6508763068005285906de11d8085000a08748c088cc811708b4002955f1c8e08b4724824f036200546ed8033014e022c08686f30df61bf43d081b71c9614cc27a41b7802a376c27e8df31af247a46ff817d169e38fa045ce47049e08b41c8808b089a011426183cd084e39345ab86430c92393c71a84951b0e112c95181251dd9022e7238e4308ee08b4724824f0362032c00a8ddb0066029c002808b0dc21b947b386f70f2a04342528b6f098614cc6ff8e4b07be0d5c0db84271c9a19242c782871c69093e724822d1c8e00546ed8033014e00147228451049e352412883f12a45094611680a7002a376c0198e471c923914228824f1a920014876955f1c85093e20881be845b391c720822d080e3922116ce471c82029c00a8ddb1c9202b683986e10dee032c266905b001a02b20c1c083014e360427e81831be508766a48e11014e4fac71a41c1800a329a0d7c0151bb605ac29b81ae836f449c6d783911c8600546ed8005008a01ac1e6844d1c9204fc6ff92531f4a2dba0d8c3f1072200140d881b717e2391a0dbc49f07e2005492e820283630fc400284572a46080a0c1c0151bb6059c07886d10da61bf436f8153002a376c0b3800502fe05f47258e3f092647348c4821c822f00546ed816101e2029c724811720b635240998e4082eb00546ed80f102ee1c040a9413387220114212925e822f00546ed86f51c96136472184030d71036e0699008806f53dc7e5892a802b05d472080f5002a391c0c184d1022e352406d81b0802b05d400a84d101ea05d47208e49022e352420581c0802b04cc721848b02ea390472480370a5a029c36b8773036e08b426881171a92102c27c80151c9a04840f680911aea29da00ac1751c82392401b81331c86134408b8d49081613641f780f50b364a4c08c8139024e15242c38014845b05d426888ce836f1b4c38a81331c8605d47208037000a0fc420f84ad083a)) (q (ReplayFast.packedGroup 6 0x5417d8e64802b1f7401980370076286415280150bce39b200ac3f1025e1a3c3f6876d06c249840bc87e90d961f8c39892a10c9a14ec23d827f007e448442b80d5002900fe06a887110e6005600a86f080771f740f782a51c4d00de01988dd02420bd415285cd0fba17340f78e1d03de03cc93c85110e9a2a42019c2a50dda07bc9b186a90cae387417d82f512da14440a78a96802b3d143ca85130949001e24c848f08550016002804909b213fa002ce43000e37fc0248e45002a376c05380371c8e00147678d490b2200b4068810c800b00dc72380071bfe061472180491c8a0014664852d006604fc06c8daf0196114475d83f1008900ce01b8e4700923914721847d1a9216440194037806e01248624037800e37fc0248e451c860e3400a8ddb014e00147678d49005a392405484031b5e515c2ce8d6d0efe1c54720877328aa133422684f726660aea019c0071bfe012472280151bb6029c01680d1006e017472086db0f2a129422684511a0236ba006c541096d001e0038515009213fa003ce4b00923914003847d02dd001e725800d000e01ac7234007800e393c724800d02a235240198eb11c8100ce724800d1c960fd40b7400d800e393c0258e3f02f2392472580491c8a01ec00a8ddb000a00346a4802d019a00fc044400d800e393c0258e3f1c960014019803b001a00fe13b8193175100ee725805702dd00ce72580d5018e034c7238daf1c6a01f40c981f0801b392c0038e4f0936012c71f81791c920124722807b002a376c05380051ed61ba43d787750dbe1c2c0068daf00fa00fc0198161012e37cc226818f01820a1c71a835b035614b429e806d1c8e3aac2128e4328aa3902019c1790092391403d86e90dbe1ebc385800d1b5e3dac3ba80a71e8a036c837852d1c6a391c6c88ea1084a393404c8e40801b05e400a8ddb014e05ac0068bd101b6069411d8e3506b23612003c04b1c7e05e472480491c8a01ec00a8ddb04fe001c720803b1b5e00cc063800d00b608cc044c0530129016e7248e4b00b602246a4405b807636bc00680151bb6031c0258e3f04fe05e47248e4b0092391403d84d91c86015c20086e91c9a1b7c765808b17a100ee0038e411c9600ec035805a812b3cb47ed403b800e39040258e3f04fe392472584d91c86015c01d805b9ada391a01dc0491c8a01ec00280d50a7a52b43ca822121e1001e0258e3f04fe05e472480491c8a01ec00a8ddb014e0e6c266805b1a92025400380571c8602946d7809b0076113c72384d5083e22aa01dc0491c8a0e2400a8ddb007647d2052c45320ed02560248e4500f639240258e3f02f209fc02d8d49002a376c04a809b1b5e031c2298d290dd1026e1f88f7e812b0124722807b1c92012c71f817904fe016c6a480151bb613341cd809501aa031c0698e471b5e38d401f8ea104ba393404c87710ef224ec721841f1d8638442c484d52a4d02660248e45071200546ed84cd00760ea41d2856d089a095c70840958092391403d817904fe016c6a48389002a376c266803b1ed61dd41d2844d08a643546d7405b80a6102c0668f2d02ad012e7248e4b0092391400a8ddb000a0654025848d22c238cc02d8e41007613341c480951a92102c0ab86d10da61dbc38a83a508a636bc03e90890fde393a04ac0151bb6392402d8e41099a392c0248e45014e001404a8e4f1da642246d7807f08a641dc0788df2812b00546ed805b1c8200ec7258195000a012c24691611c66065c0248e4504f20254845807f00fa37cc5578daf1002114c3fb40958092391471985eb1c82001471a809508523b2c708914b0e5e1e347ff80a4812b38d43228e4c80b7012c1198e4b1c92016c044c40302dd016e06680151bb600b47258195000a012c24691611c6639247ed86d30dbe35b46d7816b01120b9411d8e35050a42ea025ce491c96012472280151bb6029c0028e47001a035429e8daf00fa4224727805b1a9200b401b84111fb6390436886db0c8e012c39387951c6a088404c918f04ae08ec7198e11038e504202dc00d1b5e39247238e4b0092391400a8ddb012a390c02d8e41089e054c04d405b9c8e0014725800d1b5e01f48448e4f0c863934213805a8137113ca2a405b801a016a04ac00500fa42247278195092e0304142830e80d739241fd816e80b73dfc6d7400d802a376c0b5800c809301ac6d7805b007e012472580ab1be6392400a8ddb014e001404b845b08ba391c72084070a66133427a80151bb603c4053879b1e76416c0b0809480b70124725806b1b5e392421a8d4900b604cc0678e471c6a116c09882571c86100c00a8ddb014e35b40798e41099a06a4a2d4049802a376c0358daf1c92029c04d844d08b611747238e4100923524a7b86d30e2a51540b74049813601ac6d7845d1c82116c723844d1c9200546ed804901fa390a04ad0331bfd012604d806b1b5e012404980151bb6392422e8e41099a00ec22d8e47080e135422f844d015637cc07880a7072a0254708810f20b6274c37d84210eee39342b683aa821f391c00a8ddb02c237fc0c4810f0842407494184ae821f00546ed81611bfe38447248e41099a13540028e4d0b1243342b68c2b097e07b204ac09b00d636bc22d8e47000a3d047bd81991c69012600a806b1b5e026c22e84d51c8200146ed80ab1be603c4226845b1c8e) (ReplayFast.packedGroup 6 0x384298818f13f60172086c0370012483c110822328f2403412f8381021a02ec8ae837b0d6a139202ec3d700ba37846f18dd504862bc2109cc850d4906e63408b4a821b378c72c810c817702ec096c213042a005ca3a40bb8176005c0108069016204b205dc3250e361a8c111920f0442002401b84d3041e457405980bb06f201c475f81b913f60cb41eb838126c63752111c221241e05141bc82b522b9088601b82f6843f25f485e41af839630e201bcdc705e206bc788821f09a6505401b421f823213441e28f62843b14b453f41af8d6619f43488dc705e208742ed8a6b0cfa19a426881af09a5087653f8dc705e23c4410e85ab14d50876359839314d5086e3a68a7e840b280c2888c28800f001c3c04203a01a415413441f5a2e2459a0f8cf9714b507ae17b83d71bc907a605c92891095079651f81ed1011078e32981c782421a2a0e0c6751df61f9460285cb0d1506fe0ef80fc823f1d3408f41b1866e4e62083c567020e04244ab41af809e0d9c08a93550aee4ff2098c8f9037e23d448581af11e206c409884d1030614141cd85cf07a906fe2f2890b026244620dbc8f7035e23c40db88f3037e47520dbc8f7035e23c40db88f503da23e43388ea5037f0e6c268890a836f23e447b81af11e2173447b88e3035e23c481781df01e616e447b41b19196144c3a688ea835f06bc403890b22024db426894bd030623ac47c83b5094206c447b867d2262170c2ea857711e63abc3be88e7066e155c47241b189a20ed447c936d11d644040c184d3100e048c2e9857b1e0e1fa474f86cb0d02133c47941af8e8623bc9b6850b11d506ae0ef810111c106a68ee8048834f19042af41a58bd226320d1c5cd0c9506763368ee0833303e477a41578816055a006c0e90019063e35a8880831b50ac53d418b87e213a2052c5590cd6185434980a50fb24c8c15b83ea8307277c49a818314e905d633a90710666077c0ba41838cf2275a0bbc02f1e6625fa0baca830d9105be987874282d7048478341678aa2188c3fc87fb0ffa1ecc3de86cb1e1a16541f9864a82c30d3c191818c82bf1a2c3f187e90e621b2c12282d52765054e19b821a8093012449b4151845e0ae20a7d1f900e250bc195414da33a099a099c6230b924dda098cabd09a5045e6328d1d07f2344a087c0c522c62f1a086c9011582042457640fda22e048a06dc44d057503661de89f481ab500c9aa40ab81f20242054d4791e4e0982053c04d29410296a0b8582813728b450a81e5149d02665c88aaa812f4d8c65a4095877623c2045d279160e067c50c40898d4a197c18b407d864609a41558093044e009a035c5611fcd01760d1882880b71a1c4fc81228097273409140498ab60a540f481eb1dca112401340458ce614bc2cb403f819e452c0178fc8806f504c3a14015865e207a007c2a503de00cc01b800f007600fca6a80451c3a0bec15281ef007600fc0198037001e535402286a9002a01248bb4015a9aa011400a85551d4e01263388a42802b04bc70e82f5059638a402486510ae21ecc3e992ff002a193a024c12f1c3a0bd41658e29121245cc00ac01502863512022c29b146100fe0198037001e00ec8178a12807707bc0198a1900760a6c152945f001e00dc02287e30f6600fc0488049143e4f64025839b078a47548e79397144a23ec2b7404b943200ec14d804909a2287a024c51124f100fe5098a1d007e2c42022cf07172100fe3f187b309a2134c5c8839b020219c4263403b806600dc007803b14322e4478387ed2006065c24f853b160e147c2a3403ba2e619c45c840158b1611ec06890d929ee388c36885a71e9624fc707400f806600dc0f782a50fba005401d85df0bce162c007803f009201140a08dfc808b00cc01b8015001e1f7450c83610ece1da43f28f070d16194c02580450996134c54840459e2e0112025cf17009501263ee81ef054a387450c83610ece1da478b87e51e0e1a2c32980490097040402240499bc207bc07991330d5900fe0f782fb1c3a286447883610ece1da478b87e51e0e1a2c329803f1a9e04d4022c2c7168d00fe1f8842705ce108401f400f8076179c00a87dd00660a9400782fb11e213ac09b8a911a9e109c268400f8076179c1f885df0b1600543ee8037006607bc15280450092012c17a805b1a8a01747ed86d10da61de47a5871505b604f416c8e0f1ba6387c13d8205001e0ea47108423083238943e78e2280bb00b409e8dd280b7016c51181e31475016e1f8804b0b16016c16d82d900ba03347ed82d10da61b6c6ec87150f2a01ac71d8423083a38dc5c98e3880d7065c1f881ef093e01f202ec19707e207bc6a08d471aa2071413d82050e3a1c9438a879500ba01ac6ab807d8a7a2c1c2a380f30a2a113489986ad24861292035c3f1084610746a98b931aa901766a080d51aae108c26a8d53099a2a4202dc3f1027a012e2c581ef1c3a353c01780cd1fb60b4436880050ef2168c2d38e692aca3982024c19705960bd40a68101153e28ea022c03b0bce0fc42ef858b0fba07bc1528427085210840a1803f9c3a397c7318e61007a29b46b983871b6e1dec831942880771f7401b82a51cce0bec17a803f1cce07bc714803b0286356201dc12f1cce033401d403f854a00dc3ee8e6705f60504702403b85960b6c16c8e3d215e39aa00ac7dd054a)))) (q (q (q (ReplayFast.packedGroup 6 0x22140d88879067221f2024c25504121f8c11987e31e2e043402488931066144460281bf117101263f1824f00e60122127c75125763c5c0868887104a301428881df01fa226a124c2090fc608cc3a88249049d095610487e30466156c43042499a7e0922127c07700f228fc43b888516660c2443c42498fc61d4495d82490a1a20cc5998824849322fc5998a5a84670c9408680910f8601ec03c85f1118e46c435a88c30a1a20da104c7e304121f0c03c807b0be221a2113c5111049089603a80790491082608680910fc63c5c398807500f2082444988c510ea28fc78082490202077c0918221223e22e2110c511106508260868091041221cc436855b044203f4111c86f0a22205a110c7e31e2e077c602886a841320fc08680910fc61d44398807500f24aec12481df0412111442c884500b619ac2ad89910d8a41e42cf830d0a090826398807900ea09240ef819f81e604320cdc95f0e8505be0b7884682e70464336949a82df057441f87e302de03e4430416f8ea24aec422415d90d2043403d807921f205aa086c10d044a211a086c15d021a20ea0aec81302ba089c0cb819f10aa210c409816f0a22213a0b7c2550d62152428a883f09a604043d6886882bb204c12a807500f20a6c12387350ed614341b0819b10aa19fc402410d82de043412a850d11861ac40ae810d113e05bc12a866910c6144c45b416f821a20da0aec10d106e04340ae84d30202088a0aec10d0a2222f2086c22502de05740b7850d02de04340b98339044105ce0b7882504661d5c3ff82550cfa0434334922f0a16217441585612232199c48e952882df0954112833510a90436086807b00f205bc2868833041208ca0b7c10d02e605ba119c22500ee01e44129123104d05ce03d80790be21f243ab80770466448c0b9882484670894119417380f601e42f887bb0ffa1f243ab870904aa01dc03a9123276a296c443867f10f204c40cd817282df089412a8335117d0436086816f0442093c41985131165093e03d80790be21f243dd87090ffa4ed412785131025093e12a807700ea20ac458888f0cfe20340cd883f02e704140b9416f821a0894451822504aa142c19a88a682bb1434413410d82de04341918225057e05746da8129225904360b782550cd2218c1918617261e0894039807b00f21d0c9ec8257021a0c6c27e83131b364b5472e825b049e21720b7c32304aa185c987932b09fe1104039816f0cde19dc42e874304b7095c9c38b0482df13fc99582550646185c987816f1066143445f416f888209541918617261e01ec03c92ed06520c6c12b82550646185c0b742578126185c3a69347078a2ecc4c74255906a14342888513118222ec33c88b484a301e43988246849f188c30d88c8844f01d403c8226848b01dc03c82d91be9088e11188848467225c95d887a845b448c4424227848e4f3492c4225806e2192111d11325750886286850b105508268978754822b1a1c08a41eb9d2e1f2c16641e5812204840f281eb29aa26520f2c20903ca0e0411d856b03dd0796104809102d61f8c3d981210e8607ac0f280ab0aa50796048816b0fc61ecc4cb823b0ad60792104c1eb012204844cb816b0fd21fb4365876d130a4f4451c41e5a4f207920f8c687001d07ae048812129aa143451c418f991e320c3238c96825b143440d411f83e228e205cc04f26aa095422294d68107020404180b7017220c205dc15509a252f408f936d076a02ec0968ee51e6104b68ee8615130626fc01340bb817629c208fc679022b134c05d84d126ae431477b81550cda063c4f440bb9dee02ec549874d1dee047c0968115012207ac51089e883d7047c77b8115012213441de80bb0fa218dc17b846c822b04b408a8a2115c5045608a84d2832b3ef4134411589a21d341df83ad0176045407b838a8323431428f9381264e08d2096c12d09a602ec26883bf022a03dca09412d823e3bdc0aa866d025a063e00886b71f3d04b62f7811f89a202ec77b80370cfa134c390841905e61a5205dc4d109a602ec1d691a9174a3ba405d86110e9a055433682291796182422387370d020e5a05dc11f01760eb4490815527122d9c1138ee8821b009c9c394d281771d3477b8191025a02ec2f9810c817702ec0c8812d09a61d340798ef7031e02040ca803710cd063e0888191075a0ef4490874d1dee05547469387044e222c4a5869b1ec23bac09d8f1d032a0d14298818f0542177c2948f5d23c106569f491591dcd063ea1c8530825b19b409686811db22f12096c4d3022204b41d683bd0cda46a45cb8c42825b134c0968067201d04b605d874d086627bc1de892103e619b44a084fe817702ec1de874d12424c9c3368dbf0fae135c27f40bb88321d3407980bb2a221f0443340bb9dee1d341f380bb021a1f5c3a6892102aa10640798ef7044e252c34d87c111fe27a2086cf29227a43c48b0825e81771d34993819509fd02c62f087da815f049c8fe40699f6a0e0a02ec069025a02ec111920f0442002401b9479201a410408682092606089475f8971015e02cc05880b5031e0f5c0f5805d05a61d12112c2210e72403490783790a624574238801710450826806942f0d824f044ba8382821b13541db942e80d3088c269920f001251e4806825f006e08841c0812d0446043400b801d041201a403780b1016a) (ReplayFast.packedGroup 6 0x34c206dc66b0cd22a9406d865d03a21a7ca0d809f03c635ec69b86230cd62aaa0fdc1c5215a42e20f1c65d0d3e074432d82170f16404c30140db8cba074434f941b0cb6171c06d8d370c7e44ec80940db8b8e1544339865d0cda074434f941b013e0a5c0f193290fc61ecc06d862322e63c3459e8c0d093e0e6c18c8471049a2bba06dcea703be036a0f1c50f0b8e078c3f1813283c7171c34f865d0ce6506c04f82970f66078c126862322e63c3424f839b08e22a320f1c7b30cd6188c04c913883a319b40f686371a6e25440e881e30a2228220f1c66d12a2144431041d18c36144450d41c7a6c631fa0dfc3d7042506b66958c65035a060a0dac6690cd607bc04ac66d05ee32d49b1809b012a02445488705147506c63358a3a835b1e6475984091a2506ae3538098833f3c6c0d58a9e82f706fc048416f845e0c5a03dd24900f505b60648243053905ae0da81ad095227cc1ab911c80cf019c17b415da4ea2db2099c0f1124d04b613a91e280f74c2c962848706660abc3b687470d9a0d741af8c051de6034c0bd80ac808b188c2e28551059603c4022930502663e3c40f87e912fe1edc365871f0b2a4dd423b80d700f504564f0812281ef19c414d815f277628fa078cef701ee03c2086c1bd024e45c4a9f40f78e8604843478f07024e2b9432c40f1838e19cc090868f1e0e049c4a940e584760394078855b0472181c53540f184763edc7dc805109a245fc53540e58e8603949a38fb681cb04840ef874301ca1f54a2890790c32192c22284d1120e0ef40c140e59df61f940f182c4800300040fd40b5800256b2059c0011fa902b6000920a80f700048c8407980021aea03bc0010de101c6149891880df147c6c7406d847e090c70a4065a642112a020c0410482090c66d4041996208fc659400d80de04ec006806f00ca01b40708e0901c603947bf8de5008236746e08de517a21b8c3888e7f1d021afc0bd84d91d0501be036800d01c6399c05a80b31efe3704681806f07fa005c00c8e3107de162c4b98005041e0b841a6406d9cee00340728e7f1d020fec0c140419cce370411d82431cb63edc718400d80e201b4a9180411ce237940068e8300ee39dc7408387025e13341fa85bb027e382203bc00d1d0601b402080292a46409c0388f7f025e04fc7388de51d0213346e08e091b3a05ec29a920d20fa113446980db0476122ca2e84d5138d0036036804100e23dfc0068de5027e3672006c00d09b239da006c06d00823794a918e710052004c00b80711efe37041c380771cfe003470480c700f237ec27e8e7b08fa114c19e843680f33dfc6e0807100da005c00995231ce201046f280771cfe00347048079204e04bc0788e81099a0fd4a2e907701b62772006c00d1d0224c4a514079892e123473b8e7f00ef548c738806d00823794038812f1efe37041f980ad1d0101d62b0823880e720e47f8404982323bdc17b4001821a00043f1816b10d20124421800100ee01d403987f902ba4c2c30c8b33107501de03a810d0092210c00087e30cea1a2c2e4885d0b9a01cc3fc815d10e61fac99c88c680eb0434024884300021f8c33a868b0b9a1d9c14d93df118e0434024884300ea01e41238733038220fa039c86900021f8c08680731e0e01dc03c8049021a19c418280010ece269a039c0010fc6043402488871e0e1fe498587670c8a4f7a000c073000205bc03d812d147101ee0248359021a1a1c05d407380021cc4024807500f2091c43540018ea24aec422816f1e2e01ec0398001033d01ee0008115021a05bc0798f170e62077c0e88c0526ba08944364001822a05bc000807b078607ba03dc16f1e2e0004039c1df0c0a0b22000c16f02ba000422283c502ba237c02384d4800305bc9ec80731e2e05bc024810d0362045439887b300ea01e41118655055e05b488f84d504660e6c090807b00020b0c2b9822680f703dc26a807700f6088422e8dc9058637c20b6c07302ba06c407b822f01ea009a07bc2af0caa04340ae8073045a09241228d6f01ee411401380fd02da08ca124c15d00e601dc03d80791bee426407b9044848b0574039845d061608cc0b6802701ee091418f423384920432116c22d0466117426a424981222242119c07b00f2385c1618dde845b01d403c8da5058600020b6c10d0242057403980210aca15a415c816d03f2217430c804484470454024810d02de3c5c1ac8687058e040488f800e844301cc0ae822f28c906c615682c702024f541e89386822b045419c815c822b05740b78049021a06a41ac811482df1d440ae8221044605bc45781b10672226a0b7c221044605bc288882a82df057419c816f0ea2012403b8079045a21e2111c22300ea09440244227848e21ca110c50f0a2620ba0aec10d00920d64008815d04423bdc45c415d821a01241ac815d002106fe77b8742809304340df80490cea19c444a4049821a06fc4238091009201dc03c868d0d16216441f85d3150619ac113818303be0364781884f108a138c1908a8710a9089e086860d129d08260ef83ae837f0434024816b82d621a20d8d2bb10fd05be3a892bb044d0126423816f0fc60824119810d01221d440248891118a231c0df81b1113906fe03b8079061106c63f18f17021a220c60281df067203ca024c2090fc608cc3f08e9d049218640248a3f10ee)) (q (ReplayFast.packedGroup 6 0xf604d8c59007a313a071c66b0cd23ad407184230bb9038e039803318ca33c46608d0b1a3a033c01780cb1d923fc42a083f106d2017c22684630da631ec36f837281973194017803319e209c433586a10d3219b434f8cad02f2032c23e8d2329fe0e4422b8c7b16ba075418040cb98ca00cc67880cf019602ca039c0e300e5032e2018d30818f197434f87190c0501ce039866b0cd22a94039812b07d2170c21840738256031c35086990cda1a7c039841d01960c0409e80f522cd032e0958073083a54d2039c12b026601cc21840a9915207ba039c66b22e219b494986690cd6031c2ef858b03de08ec8b8812b07e200cc35086990d3e01cc6448c830062032c17a82f720920d64097837f103202a464040cb8066320c16582db01963202039c6690cd6031c2ef91711b9a04ac01986a10d3204dc17d8f8306fe4cec2a08072826f19a433580c70bbe162c09583f1025e00b433581ef006605040b082cb05b604dc66680cb19cd058611d80330d421a64334869f05ea0d641bf80a9037a335440c8cee826f00b401982cb05b604dc66a80cb19dd04de16d82cb028200b433581ef047600cc26681371942331c0ab86d10da63d2c36f91e317a2336c7dc8c6e826f050433682cb05d60b6c16c80cb14ca332c1ad8c9e8267318433591710cda06f49498c48825754640c1812918ca02f405041298cd619a446e410d8cd619b41c8845707a5031e06380e319ed039e335866d082e3f82071c051006619ac350866d0d3e07bc0b290e107a6118c0ca40c7806619ac3348dcd03de339462a8031018e340c2f385df083a0fc42c58cf926fe037636887792539032e137958926fd031e0198ce50cd219b43228d05018e032c0908992819719a433588dd0cda083c25680cb15522a5c1d18a8a819700cc67286451a0a19a43358aa50cbe1a840f689d50c6a20b452a816119e9031e01986a10d3207f205ec4150816344a050cd11081a34c204dc031005e32da04ac0951fca045c04d925718b5026e1fb840518b1025663d8c73080a311a047c12105ed01562de8aa48067031c05e808f012a197c02a865b01360ba41b8812b024e0b2c019858b0cd6197433480cb2612212c2f383f101ba038c0508c9d026e04c2066c18d070102860de866d0142046464040a1838a0b4405080cd1eca3292071cca919aa342465f80cd04f607ea06ec66b1b9a50e40f740cb818e00cc335866929bd031e04780950cbe015432d809b05d20dc409380330cba1a64334866d237616f426c854909de027c69840bd811e025432f80550cb6026c1748371024e00cc34c86690cda02f41f484d92a4215242778c60817b025432f80550cb6026c174812b006619749839309050e212c05e80e31efa004cac940bd812a049c3368c61037a0464624409b812a023c1b281270cda031a02ac09b025e025433682db0252015465a91672a6d015602a866b0cd2077c2f3809505c61a84047869905b60df4073812b013604bc141869f054e1b0ca1c94ef1dbd026e04a81270261015604a82db012a19ac35086990cd219b434f8d03024244fc54b81270262042402a40978cd619a40f78096812b025433580bd03de023c334866d01364d8c0ac80911522032c48b87428137026c65a40cb8cd619a40c185e711ba078a04ac66b017a07bc3348094818f0464a9b40bd818e023c150829f235219b406580bd29de1d0a065c08f235219a4a1c812505ee19ac35086990cd219b434f8119037d031e047829f235219ac33485e711ba340c17b80c7024a50e2063c1830066197432d869f07da40042de92771f1636243cc409f8cd6197433485c32376237204dc13d2a91023e063809f0136246c34f86a103423efc33480330cd619741429593215640ec13193ef011e4b0c99d40c7813e026c48d869f0d4206847df80330cba1a6433680c728362a8cac9903b1f4e1d0c528808e818f19a417a8cf50cd6197435086990d3e0044499808928f23f5c9f7409b9f7e19a417a866b03de32d450c809b22b202641998cf4813f196c32f8669013e0a14141941e813f3e9c019866b0cd2003c85582a9207635dc11d80c3013e031ca8c88dd05b6340a063c58b0cd219b41f883e9024e0bec6388ca319fa33e423b8d6b07be33dc3bd81290dbe50045e8953a813f19a433582cb0b1619b404783f1024e0beca95800505a24c340868cfe811f19a4335800f047619b40c185e711ba340c6958c7b18ca0bec204812f1a2603740eb40338cd619a42ef803280ef1a640c2852680b319ac336894703ca23f202ac119042500ce3358669154a00cc6818371195a0d9468581790cd2023c278865d0d3e036c14f8133017a032c75c809f1a6e468c02c8cd718f60154063862504fe01dc3d3852b0a3a34d2099c033011e036c8d494391252032a06dc66b0cd20be2019c6690cd62a9497d8fbf011e00cc32e865b0cbe1a7ca3880cb040e43fc7d7941e819719a431b87d11a6d023e0e880db29ca04cc3f486cb0fc61d4432e869f2836027c102805918f6083c29691a319ae17a414b92ff0c9e11ec10b8a3d019611ec13e83190a22143c04786e10dba1b9438f87850f2a18c4252867124024b6a10bd1a319ae08643368c33166e4dc4575824d049608ac63d8cc11742032c0e2830720ea52cc79b420f8cda1d0a102c0db0cda19ac10241e389ce) (ReplayFast.packedGroup 6 0xfe0948000807700cc0208c6f18d608f46364035a9ca0002003c0010b8619ac32e865b0cd20152000c65b0002122c0504001806a01cc3358669000234c465f841d0192177a000c09b006a0fc40008073008e00fc0278423007a00ec0298057000e1b441f8937f00c1001e01987791e9601e4003809480f332bc7ab8cb080a70fc403c86d10ef23d2c02983f10066020404acce9198e339c1c380bc81030fc4003d503000e4a74666403b80e600d4000809b008e00fc0278423007a0fc401d81d31ea2015c03c86d10ef233e494e8cf680f300cc7ed937f1941015e07491cc80770a3c21183f100661a8434f826100761b4402b83f11fb600cc33586690d3e4dfc650818721ea4d8c066800e807700cc350869f04c2108c1f8877900a600ec66e929d19bd014e1f88cb9253a32da01dc77907e200cc01d8ce9253a339a01dc3f10cd619a4067826d047a017c36c873d053a0d6401d404f87e200cc6788cc108623474067802f00be1b4436987791e961b7ca4595031a46335c9c08053012900fe023809b006a0fc400080730066107420b8cf1198200f4067805f0da21b4c7a586df2a06335c0298ce3007e17a46c5804f1a6e17ac6914053851e33040198cf10d421a7c0e9805301d2037c656826918f6451481f81631935014e04090a4809f00cc20e8cf113de53cc226837318f5011e01a83f100e6013c20b803d01361074660803319e2033c02f86d90e7a1b4c36f94fb0b16014c000865d0cbe1a8434c869f23520f8c0de83010196037c02380c3015e348c66b838904de05dc0e28079059603bc97d802706b20d1c0ee829d018e08ec0fb40cb998200cc678866b0d4219a434f826918f6003c9b18159089a0dca061c03319e2033c0578cd704de05dc16592fb06b20a740b6823b225231ea057c28f2236085401080ae809f026c01a83f100e600cc35086990d3e030c6788cc108623474067802f037a16c41808d23009e0432061c58b29c102ce32d80a1891a137a04dc0012a663eec62a403580e619ac33485e718ca3304698809b0185001e0198ce92a06333a000c0070b1601cc059803507e200046278cc11972108c01e8cb701ba015e019937f19650006050803518ca108c62c80070166316c0198c5307e2162c0008c5120c2540a000cc5b084631641c3805718ae0fc42c5865b0b46319c24283db1ece137c0198c53091a032c00091e7189a311c0c490f52a66083482340cb891a19b434f817902fa313462580e90a8203ec27e84bb2a66551423740a1806a0fc405980070b1600cc33586a10d3219a401780a119d2347468380cf04e2017c36886d91e961cf4a818ccf0b46347c0f380f519be346c04082891fe20dfc6528f5b007502860178007016600d406483f10b1600cc32e865b01ce108c6788d0b0b7a4d0c067827101960a4402f80a101d21b4469a877906ae522c69140e7805e001c059803501920fc42c580330862039c67380cf00be1b443bc8f4b2a0633342d195651a2902860c080a081cf0e1c0738117805e0fc42c5803300c21b443bc8f4b07b602f42428cc70b4633ca030c3f10066017c7ed8061018a328409781351f32320a073c387005e0fc42c580cf00be1b443bc83dc81930fc42c580331a6231846778d19084600bc0678d1100be0e1c36887791e960f6c2428d330b46335405ec1c523f500d605980730cd619a40c180bd02d2060c03980330cd619b40618c5318ae316c138805707ea31641e5845708c6113462e8c4708fa00d406482430e4605e40c08c4d1d92318a061c183006619ac35086690cda1a7c20584031a1a33a41e58463089a09a4639824303ae04bc0c540bd989e32e42018cbe8167001c059866b0cd24b72059cc651a620fa404dc6a10d321a7c0c180bd01ce013c044c1bd0601001e039803301360224a708c6519e233046858d35019e09c40178181000e12b40c18d31014202f475a8d1c800f026c03986990112538469a8d0b03023194660802f006633c413880cf1a62028468e848b1d6a217c05e812b000e18dc04ac09519c502862018483016502562f4803e8113026c0398089096a0da41f8891929c204aa044c073006619ac35086690d3e022413480df08c635f40638095030612f42ee848b022d025604d863700e619ac33481328113113434c809b00e619ac35086690d3e025405080890f02030c099c3f10bbe04ae0198c6519e233046858d351a6e033c017827101eb060424380b28187026c03980330cd619a425e85dd0186037c6328cf11982342c69a8c7b1a6e014c01782710302090c96740a1812a19ac32e86690d3e02843c5823708ae03d40c185dd03b6045a07ac65d012a1a7c050878b1afa1134039803307e253846328cf1198231ec071c20b06e5031601980cf018a31ba050c09b00e619ac33486370bbe19ac6608d0b1a6e06ac69a4095889a026c03980330cd619a4239848b094e060c2ee809518ca33c46608d0b1a6a00ac064824300a609c40c08722813746a424680730066038c01e94e11a2631946788cc1019e026c0748ec91fe2150425d83f1089a017c36986df0e2a0dcc63d8d7d1a460e241d280330d421a6434f8d31099a0c047cc8b1f028e0dea04dc03329c233c46328073019e342c0718d13007a19ac35086990cd232b41bf809b0db21cf4808823b001d026e02f81570141))) (q (q (ReplayFast.packedGroup 6 0x526414e826d1989007e01e81830cd2192434f80330d4219ac0f788a90386005c13291710b1600d43688f4b29320014aa1801e807b19ac33483f10bce200a01ac66d00be018c016812f023654ea017c0030d3e00cc350866b006207bc45481c304ca19a4015858b000e000462f8c510c92191ca4c8c6518ce1c942f385a10f060fc401f401f87e2335c2c5801f199a53dc36887791ae60fa4667401f8cda14fca7f8ccf19a23f7408e878319021b6c5374003805e3ee400081cd21c2014402680290cd607bc11d802b000e19a400f800318be311c62c86490c8e42f422a8c6518ce25ec2d08c5a80071a7c238866b0cda000c63b8d0f191e0e741f88171021d000e2c586490c8e000c6898ccd1a2a14e42d08d0c8007162c00186d10da61de436f8d73217a31ec63e85a118e5007e0198ced18a631bc673801f000500be0158007006600c4017809f19e100be01980311966001c66381c518a600bc00084e119da19a4015858b0cd6179c1f890b90da23d2c0ff95050b4245ac67440318cd2001c015858b000200cc33586a10d3e00d401e8c5f18a21924323950318ca319c39285e7006216843c183f104d200fe62d948b1ae6554201ec02b0cd2001c01a858b000200cc33586a10d3e138401e8cd30c92191c66b8cd90bce00c42d083f104d2333c85c86d10ef23f746b98cd129fe333201ec02b0cd200d4017858b000219aca81871d1e961b7c368937f07e230ec02385e71a56032c00189111a2500d62c580070002313c6578cbd0a7219243238cb91982168466140318056162c33586690bce0fc401885c3000e0004019803518a632cc66384e105a242e49b186750da224247a59200806b170c2c58647006a313c6578cc30a72168465c403581ae19ac334936301320d44649827108f206040568c51005e02d2018c007000200cc62f8cd319da32f427083412a0500ae0038001006619ac334866d0bbe2a946328cf11a56335c270826f0c8e34dc0d683f100564a5c6918031198205dc85c82cb0db24bec39e8359053a08ec06d81590e86245c0da40318cd607bc7dc823b18f635fc7d88e18805719a43358aa50bbe34ac0198cf10c8e34dc13784e10d421a64336869f19c600ac0e4803103be00d42788aa922721ee43a3803d05964164ac3802d025e07d4180403d8cd229040198cf125f60d647c98728806b19a433585df154a338c01586370bd21f2c5148f8f1e3606c2018c02b006633c433586a10cd21a7c66082610a0e4d8c0bb82cb0121001e00080330cd61a84334869f03f2001c2ef8aa5234633c4695802b006233041309363144a288c323833a806300cc33586a10d3e072c054402b8cd608ec0f7803319e2330411e8ce2800f00ac0038001006a001c01f8047006200ac00080410079011e000866b0cd20fc42f38798808319ac0f7858b0082168c6958d1d1f8a3302020c6690cd6003c1ac81ef0b1601043238cc3005e45ac68f40419a5a345c65e8273005e4dfc36886d90ef21cf4a45816d1a4253fc63b403d8cd600fc01881ef0056001c2c580010082168c01e80471a2d01063cc842f030500f601e858b0cd6197432d86690b6e179c1f886471a3e014c68a403f8056001c00085a70b6634ac3238d36806300ac0038001006200d663285a318ce191c62f40318056001c00080311a2e34742d186471a3d00c601580070b16000401986a10d3e00c42d18d2b0f32060c217803504d23304a7f802f26fe00fc69140318056162c000866b0cba196c33485b70bce0fc40208047009e345401880539ae61e0c36d937e809f191c0154047806613843348d2d1a1e121486c812f19fa0b6c17b404180661a8434f803504d253fc0208cbd1a4200bc54e937e8083191c6618d25005e4dfc01fd0071fb900ae01980010b16001c6298cf10b4e33a42d18cf319da00fc637802b196600040198ced18a633a41ff8183085a33bca7f8ceb071a045a01fc03319e233b4068802b196600bc1ff866b0d421a64334866d0d3e0214134800f26c60e042268969007e010414494790e8605ac034403f811a094c370402b806619ac33480352a9a06bc0f78ce7005231bc11d821e800f00cc0038c53000233b420981830b86162c3218cf30b6633a42178413006600d46598d9308ee2ce2003c5c30b16000400386450c9234b42d98d17080a060c217802b006b0144aa6402b8066138433586a10cd21a7c65e802f1c0e3484a7f8c7704d2090c3a29362800f00043248c5e800300fc00380010b8610c41f48034800f001c00085c3007e105ca734007809e015c0238073000200fc20b800700a60fc4019844d094e118c062802b19d216d4659402b818a018465c8c6b005616c2030c02f26fe1b44369876f0dbe0dcc6398d6908fa0e342c5858d0872512463e4057808e00fc1f880730066015c226845708c632ec67580e318e9015e000803f082e170ca73804f80e603cc34f80330d4209a43358669009e4d8c635404f80e603cc3348086808f01cc0238c5d29fe115c02740538b86197432d82910b6e5392023c001007e105c2e194e7008e01cc027cc4f0066314c62382430d3e1a84134866b0cda40e4334954101e6056c6244047807e105c62d838d08fa02cc0398c4f0066314c00383f1000211342318c4706e61b8436e8f670ede4524a45843918ce162c2f482910c75) (ReplayFast.packedGroup 6 0x15f41da857b0afe004c0c187c7133e010476e85af0922444200bc00100a20134268857d076a1a1c00b801123ba18e42908ed905ea3b7402340178002014402684d10afe1ad40d98ae90bfa134c29284b901d63ca484e83788027014400b801300320f245d5404d80a201342ad80fd024644543a1404d80a2048c02688d90c3e2452026c00100a2048c30980110e8617f47984047830601340234053830613cc27688d502050146048804f80a2013c0f84051809e014401589a30d0e02ec2868b7c80a3013c01589c2809f060c028805300b2024435780550fc63c5c8ec804f1e0226ea02cc09100a601445648be900b10156787955680a701bc048805300aa014402cc4d3020248ec556405380aa46a4048805300a2060c27693d909a2134c08080b903da19e42f6405580de1d0a029c15901222aac02a805100a61d0c0488aad030613b44468f0e80ab014c0488a9a80a700040288053064a015404881ed01e6077c78d8ad880af000475140558c2e2a1a029c00127f501460488a3a809f2cd47808b74809b0134343800d02860bda026c5d30305011e3af85d9080210546ae40438006175a020c0010cce4e1c0e740038c1a069c001403f82de2db201ec1672435005678387ed0eda1f8474e87e30ea2395c77f89ed24563eac00a817f04f2034c243876080130cbc0048efe80633c1c3f187511b4e00c4a59403b8ad607c201cd1c9064608ac1f081d9182640ea01ac02d033d00ce000886280631864035402d8ba600b2017c615033900b606c818280570b2c0488a690056275401682cb153e0404048802b09a61ab2016c2cb005602445a3402b80560b2c00885e9012219d4343802d005e00cc01892c5242e24943fc87fb032e3c5c3a8874b154a1f7454d823b0c2200e4a6d80352586379c0f58a5c807308641158e9714b900c6018802c806b1a1c46e8547095a03cc0ef8c05227d00ce90c80318a2a1a1c552933b11b900be0488966805b0ccc1658091002249044b385150a26443c542402b8666001a014c2c70e7e3c5c74e87670c661aaa00fc74f0c8a3c12004c67106a23ff440e86c90c5600e411e8f5e800f17244564003a8f2536a000c00300021a6400f8429000e04fc2a6820e800f000432e80070006007c210865b0cd219ac019869f0852177c2e0800900521a84806847104d2003c02e815905b6025a00fc0030056001c000866b0d421a64334866d0d3e00b408c801f083e4d0c5528088803f001c019866b0cd2007c00394cf000500b60038003000219ac32e865b0cd2050c09f8d03041e2a947ac8cfa8053000c0038001006619ac3348427083610949a1801f954a00a2001c66b0cd2546446e80030002007c5fe802b0d421a6434f8088803f060c015866b0cd200b400f951911ba344c2038d2a805b001c0c1802b0cd619a4a8c9343014634741fd8d2a805719ac3348fef000e34cc0198cef000200ac21486471a4d00ae0038d33006633bc3228d30805334dc67886471a55001e000869f0d42001c014866b03de010c87080331f020652014c02b037a00a40038001006619ac35086690d3e32fc9b18f8104d100ae336802d02321a7c01986a1005609a4014866b0cd2071a015c02d201a0002014c007000200a40a580e1006619ac35086690d3e00ac01780310406403475f82fb02b211c42148d308063001c0008029029619a4047402f800e00041b68028805700ac00380010052052c0188dab005e1b02018c02b000e0004014901f029600cc32d86a10d3e01640c284df04d2098424c828d21e900be000865b1e7236aa015c007000200a40a580e10c321a7c28a818900561b3c64981ed06ea2532015c0330d421a7c00380010052407c0708189175209840a5866d005600bc811803a805f240c2758aee805700ac0008029028a3242015c007000200a480f80e103122ea428a814b005618640de86ce805700cc350869f04c219b40de8cef197e338411e890315de042456140298cda18640148515005600bc649802d121900be0178029000e000401986a10d3219a48d4812100ce4224969402f805600a428a86190cd6060c0de802f0d9e1742017c02b037a0004019866b0cd233bc69885e31efe545c2c585a318f232fc4b98cd48057001c000866b0d421a64334869f0056060c01781490ba6179c180402f80021a7c1fe814f01e500ae01485150cda001c30c80010d421a6434f802b192200b40178301192610a42a681ba805f064c00086690b8646a40f68121129a019c12c402d800e050c000402b800219b40a481188053083c34c8548800f001c107401f800219ac33694f4800f001c34c854d00020384aa74007800219ac32e865b0cd2000c214841f1a06015400191a9052201dc25540038cd619a42f386690cd6367a000c007000200cc33586690056162c001801f18a6336c66384e11eae3d2c368802907e230ec2f38cf0805300cc335866d2172017c0318cb3005200b409791710236320a00fc669000600ac2c58007000200cc33586a10d3e00c40f79171047622a400b81c3005e138400f8cd304de526438f8f4b0e761b4414e8359006a0fc461d85e71a55007e01984e10d3e1a8433581ef1152070c00b823b22e2162c34c866d0c9200f400f8359007e017c031802d025e046c6408301031e14e42d08c8a807f1b4436c8f4b0e7a)) (q (ReplayFast.packedGroup 6 0x4c5c26a84ed0b7e255a004c21d0005001e0058967000b1434001c005000e000c07887e31e2e00240068a3912ca047c52d81051f260824098400d8006181c004c005000603c43f18f17001200347a7800301e21f8c78b8005001a3e5c2888a58801b02144ab40098006049c0344005800e00149b68005001200342898a34801b03cc0ef800301e21f8c78b926305910026001860712c900160048007000603c43f08e9d0fd21b2c090800512ba25bc40a867114d6184c007896b226a4e8c0d2937d0652127c14b800d0421003e003800512ae29ac30980030672003c0728954800b29ac0028511000e184c004800301e21f8474e87e90d9604844288a99152a19c489a93a3034a4df4194849f052e2b9c006c51517ca00cc995898b00f9001600386130012000c0908339001e077c0068004801f156c8ee805b0096157408a815100bd0036003800301e21f8c78b81df01ca0b240858a1e8013001c001832101f245041a18009033629aa004c00700061a1c00483810f7e29fc35a8b0900320dec2bf804909a9002607887e31e2e1a1c309895f0e9a0f0c88f8a3925c64c5a003c00301e21f8474e87e30f86002c51d8967000e2aac0048a5d01f245041e08aa6801303c43f18f17001650d47cb92631521001e00589671476000c07887ed14d2001c52e85091555001e0058015000603c43f08e9d0fc61f0c34382b7001e2aac3388339154e01bc89a40059462290c07b8a12800700440028009001a001c0098a2d1486284c51782b128d6054c51e8a3f0ab2000c30680310b8646ec5194013800e0f1c01480130e9a007a014c183009a174c0ef82c51e361d1c7ce8a52803f4c0c1dc8917272227d40348f18800f002c3438006802300140068d3f00ae0052004c011000a002c004832100ae005430a8060802b002c5704011800a002c343800d0022001e0278a3b149e056448b874d000d0046190895f00220ecc009c0110d8e00d45354011946a258452480350a222a02006c00b001328e400a8a9a800f2a4438281b6800b00ac016802b000a255c4ac81c10ff625bc0ba807b26161fb44e24005801a00ac008868705ea00145218a53006a2122002c5e9001619c40028a2d0352291400485cb003d001611d800b0bd254741998007005228f400180050f96004c985835100ee170c0528a2e8027186403c801280530ccc15781c100521da41674015949a00d43a1400d80720044015801512b2144452591010019005633a803b1426255c7a7855b002900ee01a803b15ce05d454c403b855e00ec51589550666042c014403b853605d42a54039805600b65188a47005a060c02685d30d1100b6008804b03be3c6c0218986802b00b407e81df02bd002e0488ef70122002c07981df0242002c81789888017024477b80590016024407887e3024200ec2b5801503be1d041cd804522fe024c0f94015810200ec03a803900ea17a4005806b0306024407887e3024200ec11d8015074214443a0896f12ba2044039895a802b299452c800b012203c43f18f17024200ec11d8f9303c22a64426801481033bdc04840758076015c0bd406b812201d404081df00d63cf2042cf9712b501ae01d8617045602ac035408181220484817800a80eb1d3402cc09101e21fa436587e3024200ec30b8f850606152c54c400b80761a1c03a800b0102055435b8058810737345334081a22a01d2022c2290875002e04880750076015c51c8617010603c43f486cb13960114177800b1626060c30c84a3034501d604880f10fc628fc01d81210fd2185c3d991cf07361b2c18189950a22134459e403b812203c43f187c30f66048401d8809172218749e9888927c900ee0408a270076024409080f10fc61ecc03a8575073615c42a7856b02b21fa4365843d097e186424f81a280eb15bc040803b012215ac03a82eb077603e450b80f10fc63c5c5098f97020a49e203ac56b007602440ac808101e21f8c3a88087172215bc02280f9142e289403a8085142501d601d8091010e15bc07c8ea90ad601d40ac40878ad600ec048815903de020407887e30f66048434385711c62153c2ef86830332021c0028ea90b46457c5134087812215ac343812103de38c42ef80f10fc61ecc2b885550a9e15d489c80810fd21b2c16581f9025a021c709871d0f0e022430c8d7b0346365471640898d0e4fba043c0f10fc61ecc89c82cb04010216165800514520d54183408180760794048812101e21f8c18c856b12ae05642888679146d01e633a8e970eca1d4c32292b280ef19d43fc87fb0ffe1d443a5876d270a07aa014c67100523c62015c0910056293a039c1e1002901be19485fb13a101ae1918c131fed01a6083953880030004221406780020e7a031c00101a901860008a8680bf00043ec405d8002169202cc0011ff5015600093d680a7000487740518002500a023c00127f90106000928a805f00048f2401980021a9200bc0010ccd004e5998a2e801b013400983fd009a004c02881830ba6005c006857d1b06135200bc14909a5004e02680510026005c00c802f014e134a00cc4d3009a006400980a680331a1c05d8017802e004c02681df00a6267200bd36d00a1004e028936d1ec2014402684d10afa005c00981ed096a0062009c01300a100660c18d631cfe10447404013a3ba005c25a804d09a2) (q (ReplayFast.packedGroup 5 0x140aa811102260054000867d006e001c0418f63234a1a6c02984d1001214146de8bf50299002694481550cfa434c033804127b2252a003c113002a00047b180b0800b00dc1528005027a1f6a002c13b0002044c00a867d006e178409e91a50d3a001426f81251402017400f82bd2a521402002c13d234a000400a85e109a2170c08881130cfa3bdc26c80072352001402a809d08ba247c15e8012800f02fc01781e8800b04e409285150d3613441cd8009000207bc0888113002a19f401b8ef723524a2402a8005008200441c880ed0a0a030418a87f5002e36b469d800d000d00161cd834f00c6014416089230026003c8ce80050016005e5118a151456182c513400b83de002c407808b1c05002e0058dac8013044408980150202000433e80370d62519c96084d10012170c0a3839b27b215342f08461261e0c9c020884110b6491441e400b9a76002c5d34015802a005c09e8f1c802f1ac410d40158cfa00dc77b872109a2106417987da8003005400091010cfa3bdc4894015800219f477b867b0baa15640dc869b09a6477c2c1801b1d3d00069b6867d09a2134ca5e83b502223d8c8d287db0d361a742be8001006e006477b84d1076a134ca5e867d1ec604948d2869d0fb615dc00b801f02724db4a68801d0029007e26981111dee3ba416080b702b9007600e937b1682248c6d14015802a006626883b50cfa01fc774937b21a50056269811109a252f433e80371dee14142808dbd0a2a4dec4ac895d12b637bc4b740018d860004013401389fe141407f948480230eb41d884b4801f1114118850509fe0084a42400d8806060a005c411030500263588392800b122403240038022003433c800500061a04008800d09a252f426984c123522b9486284490ac2011c020831c800b004400680031e6246a44ec40038022003400a91a909a652f42689413218a147c0c8800512921314396869d0006440477187c5270e08bc11a803f00e25142003c013000e36cc11e8dba800f01b43834003801e000c2a88015001200440068623003e001c0c182b30031001e00583290b8a46a426894bd07360eb49c3866108d20b743d88515093e1ea427f8545086a1a748e2803f000d007e00a800300220024007800d09a613441cd846905ba145424f88d70a01006660b8003001e060c01e85151ff1002e88684c880130024289800a802b004433c800c802738546d4823f1c45000e0018aa88023000c4c9400f800613c2006c0030c5d002e0018c1e8013000c508400780062aca002c0250046140a001c005000614344b74005800614b43a180050012000c00386130ce21a1c3a683c30306) (ReplayFast.packedGroup 1 0x8003066a00dc00140018e86000c2698ef70cfa00143908015000200dca5e82f30fb617842cd8172800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31471 : (runProg 6 (evenMask 217) (s31471,get4 s31471 0) p31471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3898 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R (R Z5041 u78 78) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1826,(R Z5704 u127 127),Z1826,Z1826⟩,⟨Z2764,Z7421,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7764 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4782,Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5326 u90 90) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6558 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z725 7),(R (R Z4937 u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,(R Z5493 u127 127),Z1657,Z1657⟩,⟨Z2607,Z6889,Z2607,Z2607⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5066 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1854,Z5768,Z1854,Z1854⟩,⟨(R u56 Z2829 56),Z7514,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4421,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5176 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u56 Z2042 56),Z6306,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u75 Z522 75),Z4813,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u126 Z1530 126),(R Z5357 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2429 109),Z6654,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3503⟩,⟨⟨Z777,(R Z4959 u78 78),Z777,Z777⟩,⟨Z1726,Z5546,Z1726,Z1726⟩,⟨Z2645,(R Z6936 u28 28),Z2645,Z2645⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨(R u109 Z1902 109),(R Z5865 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2877 u127 127),(R Z7589 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4667,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1282 u90 90),(R Z5206 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2105 u43 43) u45 45),Z6394,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,Z3323⟩,⟨⟨(R u75 Z578 75),Z4864,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1578,(R Z5401 u90 90),Z1578,Z1578⟩,⟨Z2489,Z6737,Z2489,Z2489⟩,Z3564⟩,⟨⟨(R Z810 u78 78),(R Z4980 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1754,Z5613,Z1754,Z1754⟩,⟨Z2665,(R Z6999 u28 28),Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4175 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1124,(R (R Z5115 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1962,(R Z6014 u108 108),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z7690 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4751 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u75 Z1381 75),Z5247,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2253,(R Z6478 u108 108),Z2253,Z2253⟩,Z3375⟩,⟨⟨Z653,(R (R (R Z4910 u20 20) u78 78) u84 84),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5448,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨Z873,(R Z5002 u78 78),Z873,Z873⟩,⟨(R Z1791 u43 43),Z5667,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7118 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R Z5047 u78 78),Z956,Z956⟩,⟨Z1831,Z5713,Z1831,Z1831⟩,⟨(R Z2770 u125 125),(R Z7451 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z268,Z4321,Z268,Z268⟩,⟨(R u71 Z1167 71),(R (R Z5144 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z6138,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7799 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4794 u90 90),Z456,Z456⟩,⟨(R Z1473 u61 61),(R Z5333 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6586 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3458⟩,⟨⟨(R u71 Z740 71),(R (R Z4941 u78 78) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5502 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z6893,Z2612,Z2612⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4075 u78 78),Z35,Z35⟩,⟨Z1056,(R (R Z5071 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨(R u56 Z2833 56),Z7520,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4469,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5181 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,(R Z6334 u108 108),Z2058,Z2058⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4828,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1553,(R Z5363 u90 90),Z1553,Z1553⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6678,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3519⟩,⟨⟨Z782,(R (R Z4965 u78 78) u127 127),Z782,Z782⟩,⟨Z1736,Z5568,Z1736,Z1736⟩,⟨Z2651,Z6952,Z2651,Z2651⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4145 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5091 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u109 Z1914 109),Z5958,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u56 Z2897 56),(R (R Z7593 u28 28) u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4719 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5210,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),(R Z6410 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3333⟩,⟨⟨Z586,Z4887,Z586,Z586⟩,⟨Z1584,Z5418,Z1584,Z1584⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6808 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3572⟩,⟨⟨(R u1 Z823 1),(R Z4986 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5636,Z1758,Z1758⟩,⟨(R u56 Z2671 56),Z7062,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1128,(R (R Z5121 u20 20) u84 84),Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z6030,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4755 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨Z2257,Z6506,Z2257,Z2257⟩,Z3384⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1640,(R Z5453 u127 127),Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨Z897,(R Z5010 u78 78),Z897,Z897⟩,⟨(R u107 Z1799 107),Z5687,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2719,(R Z7168 u108 108),Z2719,Z2719⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4049 u20 20) u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5056 u78 78) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1836,Z5734,Z1836,Z1836⟩,⟨(R u126 Z2807 126),(R Z7491 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z289,Z4347,Z289,Z289⟩,⟨(R u71 Z1174 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z6154 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3118 u108 108),(R Z7828 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z470,Z4800,Z470,Z470⟩,⟨Z1485,(R Z5342 u90 90),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6614 u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3472⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z4947 u78 78) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1692 65),Z5514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6897 u108 108),Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1070,Z1070⟩,⟨(R Z1868 u108 108),Z5781,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2851,(R Z7529 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),Z4527,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z6354,Z2071,Z2071⟩,(R u126 Z3302 126)⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨Z1559,(R (R Z5372 u90 90) u127 127),Z1559,Z1559⟩,⟨(R u46 Z2458 46),(R Z6694 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3528⟩,⟨⟨Z802,(R Z4969 u78 78),Z802,Z802⟩,⟨Z1743,(R Z5586 u127 127),Z1743,Z1743⟩,⟨Z2657,Z6969,Z2657,Z2657⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4152 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5098 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7603,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4738 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5221 u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z6426,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3351⟩,⟨⟨Z620,Z4894,Z620,Z620⟩,⟨(R Z1602 u127 127),Z5429,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),Z6830,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z4991 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5652 u127 127),Z1762,Z1762⟩,⟨Z2680,Z7083,Z2680,Z2680⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4229,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u110 110),(R Z6062 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3019 57),(R Z7746 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4762 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1439,Z5296,Z1439,Z1439⟩,⟨Z2261,Z6526,Z2261,Z2261⟩,Z3390⟩,⟨⟨(R u46 Z670 46),(R (R Z4921 u78 78) u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1649,Z5460,Z1649,Z1649⟩,⟨(R (R Z2582 u54 54) u58 58),Z6867,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R Z913 u84 84),(R Z5016 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z7314,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4057 u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5060 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1847,Z5739,Z1847,Z1847⟩,⟨Z2825,Z7507,Z2825,Z2825⟩⟩,⟨⟨Z296,Z4380,Z296,Z296⟩,⟨(R u56 Z1191 56),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2022 71),(R Z6254 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4806,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5351 u90 90) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2425 u45 45),(R Z6638 u108 108),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3495⟩,⟨⟨Z761,(R Z4953 u78 78),Z761,Z761⟩,⟨(R u65 Z1704 65),Z5530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6920,Z2640,Z2640⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4120 u78 78) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1075,Z1075⟩,⟨Z1894,(R Z5852 u127 127),Z1894,Z1894⟩,⟨(R (R Z2873 u120 120) u127 127),Z7581,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4575,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5194 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),Z6374,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3318⟩,⟨⟨(R u75 Z573 75),Z4853,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1572,(R Z5378 u90 90),Z1572,Z1572⟩,⟨(R u46 Z2467 46),Z6713,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3546⟩,⟨⟨(R Z806 u78 78),(R Z4975 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1750,Z5596,Z1750,Z1750⟩,⟨Z2661,Z6983,Z2661,Z2661⟩,Z3783⟩⟩,⟨⟨⟨Z141,(R (R Z4167 u20 20) u84 84),Z141,Z141⟩,⟨Z1115,(R (R Z5105 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7648 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u75 Z1373 75),(R Z5234 u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6446,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3357⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6837,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩,⟨⟨(R u65 Z854 65),(R Z4997 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5659,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2700,Z7096,Z2700,Z2700⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z6086 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z7753 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1445 u84 84),(R Z5315 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2267 u43 43),(R Z6542 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3417⟩,⟨⟨(R u7 Z713 7),(R Z4930 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,Z5469,Z1653,Z1653⟩,⟨Z2590,Z6885,Z2590,Z2590⟩,Z3642⟩,⟨⟨Z917,(R Z5036 u78 78),Z917,Z917⟩,⟨Z1822,Z5698,Z1822,Z1822⟩,⟨Z2755,(R Z7353 u28 28),Z2755,Z2755⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5042 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,(R Z5707 u127 127),Z1827,Z1827⟩,⟨(R Z2766 u125 125),Z7425,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6126,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R Z7766 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,(R Z4783 u127 127),Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5327 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6562 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z733 71),(R (R Z4938 u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z5495,Z1658,Z1658⟩,⟨Z2608,Z6890,Z2608,Z2608⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4065 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5067 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1856,Z5770,Z1856,Z1856⟩,⟨(R u56 Z2830 56),Z7515,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4427,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),(R Z6310 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4819,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u126 Z1535 126),(R Z5358 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2431 109),Z6666,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3505⟩,⟨⟨Z778,(R Z4960 u78 78),Z778,Z778⟩,⟨Z1729,Z5547,Z1729,Z1729⟩,⟨Z2646,Z6937,Z2646,Z2646⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4131 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1088,Z1088⟩,⟨Z1903,(R Z5868 u127 127),Z1903,Z1903⟩,⟨(R u56 Z2884 56),(R Z7590 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z334,(R Z4671 u127 127),Z334,Z334⟩,⟨Z1296,(R (R Z5207 u90 90) u127 127),Z1296,Z1296⟩,⟨Z2136,Z6398,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u75 Z580 75),Z4866,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1580,(R (R Z5402 u90 90) u127 127),Z1580,Z1580⟩,⟨Z2500,Z6794,Z2500,Z2500⟩,Z3566⟩,⟨⟨Z811,(R Z4981 u78 78),Z811,Z811⟩,⟨Z1755,(R Z5616 u127 127),Z1755,Z1755⟩,⟨Z2666,Z7007,Z2666,Z2666⟩,Z3803⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4176 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1125,(R (R Z5116 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1963,Z6018,Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z7692 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u75 Z1384 75),Z5248,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2254,Z6486,Z2254,Z2254⟩,Z3376⟩,⟨⟨Z654,(R (R (R Z4911 u20 20) u78 78) u84 84),Z654,Z654⟩,⟨Z1635,Z5449,Z1635,Z1635⟩,⟨(R u121 Z2547 121),(R Z6846 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨Z881,(R Z5005 u78 78),Z881,Z881⟩,⟨(R u107 Z1793 107),Z5668,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2716 u84 84),(R (R Z7133 u28 28) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3997,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5049 u78 78),Z958,Z958⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z7459,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z269,Z4323,Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z6142,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7808 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4797 u90 90),Z459,Z459⟩,⟨Z1475,(R Z5335 u90 90),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6594,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3469⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z4942 u78 78) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u1 Z1668 1),(R Z5505 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4079 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1058,Z1058⟩,⟨(R Z1865 u108 108),Z5777,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2834 56),(R Z7522 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4473,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,Z6338,Z2061,Z2061⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4837 u127 127),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1554,(R Z5366 u90 90),Z1554,Z1554⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6682,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3521⟩,⟨⟨Z783,(R Z4966 u78 78),Z783,Z783⟩,⟨Z1738,Z5570,Z1738,Z1738⟩,⟨Z2652,Z6954,Z2652,Z2652⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4147 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5092 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1920,Z5966,Z1920,Z1920⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7594 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R u46 Z2149 46),Z6414,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3335⟩,⟨⟨Z589,(R Z4888 u127 127),Z589,Z589⟩,⟨Z1590,Z5419,Z1590,Z1590⟩,⟨(R Z2504 u110 110),Z6816,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R Z4987 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z5637 u127 127),Z1759,Z1759⟩,⟨(R u56 Z2672 56),(R Z7072 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3818⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4191 u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1129,(R (R Z5122 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z1972 u110 110),Z6046,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7703,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4757 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1426,Z5272,Z1426,Z1426⟩,⟨Z2258,Z6510,Z2258,Z2258⟩,Z3385⟩,⟨⟨Z663,(R (R (R Z4917 u20 20) u78 78) u84 84),Z663,Z663⟩,⟨Z1642,Z5454,Z1642,Z1642⟩,⟨Z2560,(R Z6859 u108 108),Z2560,Z2560⟩,Z3617⟩,⟨⟨Z909,(R (R Z5011 u78 78) u127 127),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5688,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z7169 u108 108),Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z7502 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,Z4355,Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z6158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u108 108),(R Z7844 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z481,Z4801,Z481,Z481⟩,⟨Z1487,(R Z5345 u90 90),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6622,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3475⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z4950 u78 78) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1072,Z1072⟩,⟨(R Z1869 u108 108),(R Z5782 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2863,(R Z7568 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),Z4539,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R Z5188 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2074,Z6358,Z2074,Z2074⟩,(R u126 Z3303 126)⟩,⟨⟨Z559,Z4847,Z559,Z559⟩,⟨Z1560,(R Z5375 u90 90),Z1560,Z1560⟩,⟨Z2459,(R Z6698 u108 108),Z2459,Z2459⟩,Z3530⟩,⟨⟨Z803,(R Z4972 u78 78),Z803,Z803⟩,⟨Z1744,Z5588,Z1744,Z1744⟩,⟨Z2658,Z6975,Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4161 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1110,Z1110⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7628 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4739 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),Z6430,(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3352⟩,⟨⟨(R Z621 u45 45),(R Z4897 u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1603 u127 127),(R Z5430 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2512 57),Z6831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3593⟩,⟨⟨(R u65 Z849 65),(R Z4992 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5653,Z1763,Z1763⟩,⟨(R u56 Z2683 56),Z7084,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3827⟩⟩,⟨⟨⟨Z194,Z4231,Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7749 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4763 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5297 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2262,Z6530,Z2262,Z2262⟩,Z3412⟩,⟨⟨(R Z673 u30 30),(R Z4922 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1650,Z5466,Z1650,Z1650⟩,⟨(R Z2584 u58 58),(R Z6874 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3633⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5017 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4059 u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5061 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨(R u56 Z2826 56),(R Z7508 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4383,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1197 56),(R (R Z5172 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),Z6286,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z490 u90 90),Z4807,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1497 u125 125),(R Z5352 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2426 u43 43),Z6642,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3498⟩,⟨⟨Z770,(R Z4954 u78 78),Z770,Z770⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨Z2642,(R Z6922 u28 28),Z2642,Z2642⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4123 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨(R Z1895 u45 45),Z5855,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2874 u120 120),Z7583,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5195 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),Z6378,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3319⟩,⟨⟨(R u75 Z574 75),Z4861,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1574,(R Z5380 u90 90),Z1574,Z1574⟩,⟨(R u46 Z2469 46),Z6717,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3547⟩,⟨⟨(R Z807 u78 78),(R Z4977 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1751,Z5598,Z1751,Z1751⟩,⟨Z2662,Z6985,Z2662,Z2662⟩,Z3784⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4168 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1116,(R (R Z5108 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1954,Z6002,Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R Z7650 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4747 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u75 Z1375 75),Z5237,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6450,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3359⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1614,(R Z5442 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2538 121),(R Z6839 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3608⟩,⟨⟨(R u65 Z856 65),(R Z4998 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨Z2706,(R Z7097 u28 28),Z2706,Z2706⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5134 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6094,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7757 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4772,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5316 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2268,(R Z6546 u28 28),Z2268,Z2268⟩,Z3420⟩,⟨⟨(R u7 Z714 7),(R Z4932 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5472 u127 127),Z1654,Z1654⟩,⟨Z2596,Z6886,Z2596,Z2596⟩,Z3644⟩,⟨⟨Z935,(R Z5037 u78 78),Z935,Z935⟩,⟨Z1823,Z5700,Z1823,Z1823⟩,⟨Z2757,(R Z7360 u28 28),Z2757,Z2757⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3979 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5043 u78 78),Z943,Z943⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R Z2767 u125 125),Z7442,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z247,(R (R Z4311 u90 90) u127 127),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7768 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z452,(R Z4784 u90 90),Z452,Z452⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5328 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6566 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4939 u78 78) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1659,(R Z5498 u127 127),Z1659,Z1659⟩,⟨Z2610,(R Z6891 u28 28),Z2610,Z2610⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4067 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,(R (R Z5068 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,⟨(R u56 Z2831 56),Z7517,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4441,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5178 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,Z6322,Z2052,Z2052⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4825 u127 127),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u126 Z1541 126),(R Z5361 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),Z6670,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3506⟩,⟨⟨Z779,(R Z4962 u78 78),Z779,Z779⟩,⟨Z1734,(R Z5550 u127 127),Z1734,Z1734⟩,⟨Z2647,Z6947,Z2647,Z2647⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4135 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5088 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u109 Z1905 109),(R Z5871 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2885 56),(R Z7591 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4679,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5208,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),Z6402,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3327⟩,⟨⟨Z583,(R Z4867 u127 127),Z583,Z583⟩,⟨Z1581,(R Z5403 u90 90),Z1581,Z1581⟩,⟨(R (R Z2501 u108 108) u110 110),Z6795,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R Z4984 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5632,Z1756,Z1756⟩,⟨(R u56 Z2667 56),(R Z7058 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3805⟩⟩,⟨⟨⟨Z178,(R (R Z4183 u20 20) u84 84),Z178,Z178⟩,⟨Z1126,(R (R Z5117 u20 20) u84 84),Z1126,Z1126⟩,⟨Z1966,Z6022,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4753 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u75 Z1386 75),Z5251,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2255,(R Z6494 u28 28),Z2255,Z2255⟩,Z3380⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1637,Z5450,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨Z882,(R Z5006 u78 78),Z882,Z882⟩,⟨Z1794,Z5670,Z1794,Z1794⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7135 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R (R Z5050 u78 78) u127 127),Z961,Z961⟩,⟨Z1834,(R Z5716 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2803 126),(R Z7484 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z270,Z4324,Z270,Z270⟩,⟨(R u71 Z1171 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6146,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7823 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4798 u90 90) u127 127),Z462,Z462⟩,⟨Z1481,(R (R Z5339 u90 90) u127 127),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6602,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3470⟩,⟨⟨(R u71 Z745 71),(R (R Z4945 u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5508 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6895,Z2619,Z2619⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4081 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1064,Z1064⟩,⟨(R Z1866 u108 108),(R Z5778 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2836,(R Z7525 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),Z4487,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5183 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2067,Z6342,Z2067,Z2067⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4839,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1556,(R Z5367 u90 90),Z1556,Z1556⟩,⟨Z2454,Z6686,Z2454,Z2454⟩,Z3524⟩,⟨⟨Z794,(R Z4967 u78 78),Z794,Z794⟩,⟨Z1740,(R Z5571 u127 127),Z1740,Z1740⟩,⟨Z2655,(R Z6955 u108 108),Z2655,Z2655⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4149 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5095 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1924,Z5970,Z1924,Z1924⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7595 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4736 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,Z6418,Z2151,Z2151⟩,Z3339⟩,⟨⟨(R Z598 u108 108),Z4889,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1600,Z5421,Z1600,Z1600⟩,⟨(R (R Z2506 u108 108) u110 110),Z6818,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R Z4989 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5639,Z1760,Z1760⟩,⟨(R u56 Z2677 56),Z7073,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4195,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u110 110),Z6054,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7728 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z386,(R (R Z4758 u20 20) u84 84),Z386,Z386⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨Z2259,Z6514,Z2259,Z2259⟩,Z3386⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1643,Z5457,Z1643,Z1643⟩,⟨Z2576,Z6864,Z2576,Z2576⟩,Z3619⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5014 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5689,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7297 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5058 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1838,(R Z5737 u127 127),Z1838,Z1838⟩,⟨(R u126 Z2816 126),Z7505,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4367 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,(R (R Z5153 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2019 71),Z6162,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3121 u108 108)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4802,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1490,(R Z5346 u90 90),Z1490,Z1490⟩,⟨Z2401,Z6626,Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5522,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4115 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1073,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1073,Z1073⟩,⟨Z1871,(R Z5785 u127 127),Z1871,Z1871⟩,⟨Z2864,(R Z7578 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),Z4547,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u120 120),(R Z6362 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z561,(R Z4848 u127 127),Z561,Z561⟩,⟨Z1563,(R Z5376 u90 90),Z1563,Z1563⟩,⟨Z2461,Z6702,Z2461,Z2461⟩,Z3531⟩,⟨⟨Z804,(R Z4973 u78 78),Z804,Z804⟩,⟨Z1746,Z5592,Z1746,Z1746⟩,⟨Z2659,(R Z6978 u108 108),Z2659,Z2659⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4163 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R Z5102 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1937,(R Z5990 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4744 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u75 Z1370 75),Z5225,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6434 u108 108),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3353⟩,⟨⟨(R Z623 u45 45),(R (R (R Z4904 u20 20) u78 78) u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1604 u127 127),Z5433,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2516 57),Z6832,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3594⟩,⟨⟨(R u65 Z851 65),(R Z4995 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5656,Z1764,Z1764⟩,⟨Z2694,(R Z7085 u28 28),Z2694,Z2694⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4239,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R (R Z7750 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4764 u20 20) u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5313 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),(R Z6534 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3413⟩,⟨⟨Z705,(R Z4924 u78 78),Z705,Z705⟩,⟨Z1651,Z5467,Z1651,Z1651⟩,⟨(R (R Z2586 u54 54) u58 58),Z6876,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3635⟩,⟨⟨(R Z915 u90 90),(R Z5019 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z5696,Z1820,Z1820⟩,⟨Z2748,(R Z7333 u28 28),Z2748,Z2748⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4060 u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5062 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨(R u56 Z2827 56),(R Z7512 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4399,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1203 u20 20),(R (R Z5173 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2024,Z6294,Z2024,Z2024⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4809,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1498 u125 125),(R Z5353 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6646,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3500⟩,⟨⟨Z771,(R Z4955 u78 78),Z771,Z771⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨Z2643,Z6923,Z2643,Z2643⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4124 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨(R Z1897 u45 45),(R Z5859 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7586,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4587 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5196 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),Z6382,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3321⟩,⟨⟨(R u75 Z575 75),Z4862,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1575,(R (R Z5381 u90 90) u127 127),Z1575,Z1575⟩,⟨Z2472,Z6719,Z2472,Z2472⟩,Z3550⟩,⟨⟨(R Z808 u78 78),(R (R Z4978 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1752,Z5610,Z1752,Z1752⟩,⟨Z2663,(R Z6988 u108 108),Z2663,Z2663⟩,Z3787⟩⟩,⟨⟨⟨Z163,(R (R Z4171 u20 20) u84 84),Z163,Z163⟩,⟨Z1118,(R (R Z5109 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7677,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u75 Z1377 75),Z5242,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6462,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3372⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5443,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6841 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨Z859,(R Z5000 u78 78),Z859,Z859⟩,⟨(R Z1789 u43 43),Z5665,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2713 u120 120),Z7107,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z6098,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7759 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4774,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1447,(R Z5317 u90 90),Z1447,Z1447⟩,⟨(R u109 Z2336 109),(R Z6550 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R Z4935 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,Z5488,Z1655,Z1655⟩,⟨Z2602,Z6887,Z2602,Z2602⟩,Z3645⟩,⟨⟨(R Z938 u20 20),(R Z5038 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,(R Z5701 u127 127),Z1824,Z1824⟩,⟨Z2758,Z7400,Z2758,Z2758⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3980 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,(R (R Z5046 u78 78) u127 127),Z954,Z954⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨(R Z2769 u125 125),(R Z7444 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z267,Z4315,Z267,Z267⟩,⟨(R u71 Z1165 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z6134,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7798,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4793 u90 90),Z453,Z453⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5330 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6574,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3449⟩,⟨⟨(R u71 Z739 71),(R (R Z4940 u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5499,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6892,Z2611,Z2611⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4071 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R (R Z5069 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1860,(R Z5773 u127 127),Z1860,Z1860⟩,⟨(R u56 Z2832 56),(R Z7518 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4443,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5179 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z6330,Z2057,Z2057⟩,Z3231⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4827,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5362 u90 90) u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2434 107),(R Z6674 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3517⟩,⟨⟨Z780,(R Z4964 u78 78),Z780,Z780⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨Z2649,Z6950,Z2649,Z2649⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4139 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5089 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u109 Z1911 109),Z5954,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u56 Z2888 56),(R Z7592 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2143 46),Z6406,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3328⟩,⟨⟨Z584,Z4883,Z584,Z584⟩,⟨Z1582,(R (R Z5407 u90 90) u127 127),Z1582,Z1582⟩,⟨(R (R Z2502 u108 108) u110 110),Z6807,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3570⟩,⟨⟨(R u1 Z817 1),(R Z4985 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5634,Z1757,Z1757⟩,⟨Z2668,Z7059,Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨Z185,(R (R Z4184 u20 20) u84 84),Z185,Z185⟩,⟨Z1127,(R (R Z5120 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7695 u28 28),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4754 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1387 75),Z5254,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2256,Z6502,Z2256,Z2256⟩,Z3382⟩,⟨⟨Z657,(R (R (R Z4915 u20 20) u78 78) u84 84),Z657,Z657⟩,⟨Z1638,Z5452,Z1638,Z1638⟩,⟨(R u121 Z2550 121),Z6856,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨(R Z887 u20 20),(R Z5008 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1796 107),(R Z5671 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7158,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4012,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5053 u78 78) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1835,Z5732,Z1835,Z1835⟩,⟨(R u126 Z2806 126),Z7490,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z271,Z4327,Z271,Z271⟩,⟨(R u71 Z1172 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6150,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7825,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z464,Z4799,Z464,Z464⟩,⟨Z1484,(R Z5340 u90 90),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6610,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3471⟩,⟨⟨(R u71 Z746 71),(R (R Z4946 u78 78) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5511,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6896,Z2620,Z2620⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4083 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1067,Z1067⟩,⟨Z1867,Z5779,Z1867,Z1867⟩,⟨Z2839,(R (R Z7527 u28 28) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4515,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z5185 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,Z6350,Z2069,Z2069⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z546,Z4842,Z546,Z546⟩,⟨Z1557,(R Z5368 u90 90),Z1557,Z1557⟩,⟨(R u46 Z2455 46),(R Z6690 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3525⟩,⟨⟨Z801,(R Z4968 u78 78),Z801,Z801⟩,⟨Z1741,(R Z5580 u127 127),Z1741,Z1741⟩,⟨Z2656,(R Z6961 u28 28),Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4151 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5096 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7596 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4737 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5218,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u46 Z2154 46),Z6422,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3341⟩,⟨⟨Z599,Z4892,Z599,Z599⟩,⟨(R Z1601 u127 127),Z5424,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,(R Z6829 u28 28),Z2507,Z2507⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z4990 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5643,Z1761,Z1761⟩,⟨(R u56 Z2678 56),Z7080,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4215,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),Z6058,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z7736 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R Z4761 u20 20) u84 84),Z387,Z387⟩,⟨Z1430,(R Z5276 u127 127),Z1430,Z1430⟩,⟨Z2260,(R Z6518 u108 108),Z2260,Z2260⟩,Z3388⟩,⟨⟨(R u46 Z667 46),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1646,Z5458,Z1646,Z1646⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6865 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5015 u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),Z5691,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7298,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),(R (R Z5059 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨(R u126 Z2818 126),Z7506,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4371,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R (R Z5155 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z6166,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z488 u78 78),Z4803,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1495 u125 125),(R Z5347 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2423 u43 43) u45 45),Z6634,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3491⟩,⟨⟨Z758,(R Z4952 u78 78),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5525,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6900,Z2635,Z2635⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4119 u78 78) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1074,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1074,Z1074⟩,⟨(R Z1893 u45 45),Z5845,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7580,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4551 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5193 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z6370,Z2078,Z2078⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z564,Z4852,Z564,Z564⟩,⟨Z1566,(R Z5377 u90 90),Z1566,Z1566⟩,⟨Z2463,Z6710,Z2463,Z2463⟩,Z3545⟩,⟨⟨(R Z805 u78 78),(R Z4974 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1749,Z5594,Z1749,Z1749⟩,⟨Z2660,(R Z6982 u28 28),Z2660,Z2660⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4165 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5104 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1951,Z5994,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7639 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5231,Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z6442,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3355⟩,⟨⟨(R Z625 u45 45),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1605 u127 127),Z5436,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),Z6834,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R u65 Z853 65),(R Z4996 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨Z2695,Z7093,Z2695,Z2695⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z6082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7752 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4766 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5314 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2266 u43 43),(R Z6538 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),(R Z4925 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z5468,Z1652,Z1652⟩,⟨Z2589,(R Z6879 u108 108),Z2589,Z2589⟩,Z3641⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5020 u78 78) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,(R Z5697 u127 127),Z1821,Z1821⟩,⟨Z2752,Z7337,Z2752,Z2752⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4061 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5063 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1851,(R Z5752 u127 127),Z1851,Z1851⟩,⟨(R u56 Z2828 56),Z7513,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4419 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R (R Z5174 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4812 u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1499 u125 125),(R Z5356 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z6650,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3501⟩,⟨⟨Z774,(R Z4956 u78 78),Z774,Z774⟩,⟨Z1724,Z5544,Z1724,Z1724⟩,⟨Z2644,(R Z6928 u108 108),Z2644,Z2644⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨(R u109 Z1899 109),Z5864,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7588 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4659,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5197 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),(R Z6386 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3322⟩,⟨⟨(R u75 Z577 75),Z4863,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1577,(R Z5397 u90 90),Z1577,Z1577⟩,⟨(R Z2479 u64 64),Z6720,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3563⟩,⟨⟨Z809,(R Z4979 u78 78),Z809,Z809⟩,⟨Z1753,Z5611,Z1753,Z1753⟩,⟨Z2664,(R Z6992 u28 28),Z2664,Z2664⟩,Z3789⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4172 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1123,Z1123⟩,⟨Z1960,Z6010,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7689 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4750 u78 78) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u75 Z1379 75),(R Z5246 u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6466,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3373⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4909 u20 20) u78 78) u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5444,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨Z864,(R (R Z5001 u78 78) u127 127),Z864,Z864⟩,⟨(R Z1790 u43 43),Z5666,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7112,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z7761 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4777,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5322 u90 90),Z1461,Z1461⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z6554 u28 28) u108 108),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R (R Z4936 u78 78) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,Z5492,Z1656,Z1656⟩,⟨Z2605,Z6888,Z2605,Z2605⟩,Z3647⟩,⟨⟨(R Z940 u20 20),(R Z5040 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5703,Z1825,Z1825⟩,⟨Z2761,(R Z7413 u28 28),Z2761,Z2761⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31471 ok31471)
