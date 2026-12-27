import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34798 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 13288407110) (lf 155653)) (node (lf 123708011454609) (lf 7527136358968959959068) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166948361) (lf 9150503904843137646664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960203) (lf 909828289194442764) (lf 16040960203) (lf 16040960203))) (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 11611234445) (lf 918839882200645672) (lf 11611234445) (lf 11611234445)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 9932963860) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1080989264223535204) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161687) (lf 8265042159511796252716) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 5682263782215928414216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 855785094605422618) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1008916274136809496) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 15301640246) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 7305766411889671651336) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473723) (lf 882796793409601574) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 2684551179) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 8043699236229295472668) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 9150620998433449492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 5903633724897170210836) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 1105974) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1035940071326973992) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 136354877866086) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130791) (lf 828753600967917590) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 16107266160) (lf 14295408787) (lf 14295408787)) (node (lf 104466155454634) (lf 8855392013067104190508) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 7305586267904576503816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 828753601639006240) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 14227767320) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 116560715481146) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 6124985642184786214924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490121) (lf 12349472816) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000343173) (lf 900805696441352220) (lf 10000343173) (lf 10000343173)) (node (lf 126455045701766) (lf 119857237147676) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793849541) (lf 9150593979034708475980) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856897103) (lf 6125039689778361270292) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 12886040640) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 1080989262411497512) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966907031) (lf 855771897982861344) (lf 14966907031) (lf 14966907031)) (node (lf 1007675) (lf 104463671476246) (lf 1007675) (lf 1007675))) (node (node (lf 18143619768329) (lf 94560953106456) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 864793387331960886) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 7231844327605877866504) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 1071957877122252832) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 864776894657396764) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 972874283515314224) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 116553870016523) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1008900880973791272) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 7453250299084138692628) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 13690830859) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 7527109346167288709164) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287234073) (lf 14496522328) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952513) (lf 7453205266386399789082) (lf 17248952513) (lf 17248952513))) (node (node (lf 102815008792731) (lf 1026915279751708696) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 13422362678) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 765686710423339016) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 765703203097755686) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 8486276978811053899804) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512067) (lf 9150593972437638709312) (lf 13490512067) (lf 13490512067)) (node (lf 62129454243913) (lf 828753600296828940) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162479) (lf 107764890763326) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 122059347443786) (lf 286731)) (node (lf 8265006124671624773776) (lf 8486367050803601473564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125765) (lf 8486457146985404858440) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906463915) (lf 7453340366678639755276) (lf 15906463915) (lf 15906463915))) (node (node (lf 1155211) (lf 11543863340) (lf 1155211) (lf 1155211)) (node (lf 15906218125) (lf 1035933474257109032) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7969687076654419230742) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 15301640203) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 828743704423596040) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 7453340374375221149722) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 1117002666804314136) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 7379562422871689527354) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 118758396592166) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 109960223064088) (lf 1597579) (lf 1597579)) (node (lf 1876141) (lf 8855355975473992138780) (lf 1876141) (lf 1876141)) (node (lf 14698520779) (lf 136352864600136) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 7010438369321756573716) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 900822189384204346) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1026937269984591912) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 747674512212148236) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13872496543863466164312) (lf 7010555464011580047382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408773) (lf 85764591550488) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 8855446056262632734764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869901) (lf 5903651732698609958920) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 747685506053357600) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 1080987063388209176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342723) (lf 125356808634426) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604257418583777348) (lf 81373255860236) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3391821) (lf 104465416306736) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155205) (lf 1035913685262712860) (lf 1155205) (lf 1155205)) (node (lf 57727649128487) (lf 125354795368476) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793800333) (lf 9150611993433217990732) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 7010483405318030360596) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302663) (lf 981894679258415176) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491159056) (lf 1117019159478976552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568621060246) (lf 101166881873968) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 893021) (lf 107762206408726) (lf 893021) (lf 893021))) (node (node (lf 48930482233365) (lf 116553870016536) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935583406) (lf 900825483422728246) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832803997) (lf 720650714149552136) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 7305793446681575456800) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 1008892084880736284) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 8855355995265201438784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805189808295) (lf 7453178237092054122508) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 13154844740) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 131950724382760) (lf 40134926016521) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 1116987273641295912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 792714905257377812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 102266124582956) (lf 1532083) (lf 1532083)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 112155286749208) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744817) (lf 1026932871938015286) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348696) (lf 7305703361494888349704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 7969786164642314584102) (lf 3457325) (lf 3457325))) (node (node (lf 53328528744465) (lf 864776894657511452) (lf 53328528744465) (lf 53328528744465)) (node (lf 13893165251) (lf 125357211287616) (lf 13893165251) (lf 13893165251)) (node (lf 57731273269289) (lf 6494019602851450667020) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408241) (lf 972881980096708670) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 130856380121176) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7527172387765978988572) (lf 1368227) (lf 1368227)) (node (lf 118760746303684) (lf 119860189937736) (lf 118760746303684) (lf 118760746303684)) (node (lf 15235375275) (lf 7453376395475658784780) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155085) (lf 119856096297014) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 954873077803057192) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 8855473108646722584676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135255098540210) (lf 6493974572352735019030) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10182728842672787832836) (lf 1117019160754192486) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 8412634126500250615852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 7969660047360073564168) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 108861986488346) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663780156267462668) (lf 1026932871938015256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 105565599039546) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 891787499989942280) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7305703380186586021930) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 131948911722507) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 8265096193911231774748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 675621314945531924) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980976582794) (lf 12483354682) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 14227767336) (lf 16040452263) (lf 16040452263)) (node (lf 14967054535) (lf 891789700288266252) (lf 14967054535) (lf 14967054535)) (node (lf 136905775325369) (lf 882806692101259286) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256524826167014998022) (lf 864776894657298456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362575917) (lf 9150611975841031946284) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 7453178234893030866952) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 7969786161343779700768) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489035404) (lf 15301640216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 136351925076026) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 5903633720499123699724) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7969876242132420296752) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 10470088732) (lf 1613957) (lf 1613957)) (node (lf 1333122667058085896) (lf 9150666010240467468316) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1062970472097464460) (lf 126457528238156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 7969714097152671875092) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 1080973870792310856) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 16643981352) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 11812167728) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 909809595080851478) (lf 2105581) (lf 2105581))) (node (node (lf 10330573015638421438472) (lf 131948911853592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015844126878) (lf 1116998268757737526) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034767) (lf 7231871349203642138632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 891800694129475616) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 10469310492) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8486457142587358347328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 6125039685380314759180) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 1071965575314260038) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 1138728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068316686594672508940) (lf 442408) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1071978770998051014) (lf 131955623329876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974965) (lf 7969849205141493235732) (lf 974965) (lf 974965))) (node (node (lf 792721505079361672) (lf 1008926172627337306) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824083) (lf 8265006130714777223212) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 6272523563778688778248) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 8191102050933888303130) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 954865381221548056) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 1035944469373550646) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212065) (lf 855785093397463048) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 101166210678822) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 10469425180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 131954281152576) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 7453250294686092181516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539313) (lf 122058944790596) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 118760746287240) (lf 8855464086054305038408) (lf 118760746287240) (lf 118760746287240)) (node (lf 129757540335786) (lf 8781559983183671934988) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000834017446539126980612) (lf 131948911968267) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 131956697071716) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 1117024658043895920) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 112161729380396) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 6124994647185017716744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 10335617050) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682651) (lf 1008922871206674456) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 122054918258696) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 101166479114282) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 196619) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 9150539909450900865052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153092) (lf 8412697194487219961932) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676941) (lf 7305604288900155785236) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 900825483422728203) (lf 1187979) (lf 1187979)) (node (lf 62125695688745) (lf 1080987063388209192) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564253847) (lf 1071933685383413772) (lf 14564253847) (lf 14564253847)) (node (lf 1153058410315055288) (lf 101165136936982) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871553228934) (lf 1026906483658555416) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 126455380754476) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 6125039683181291503624) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 891813892027105312) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 16107044888) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 8412616123096857378880) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 82472767504396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 891809490222497840) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 102263909990440) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 864785690750451752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 8265123246295321624660) (lf 5302214727) (lf 5302214727)) (node (lf 62129722695729) (lf 6494001592850987663380) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140957193) (lf 13422911560) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 918828887084285996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 104465953628222) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018097) (lf 6125039693076896153626) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 900814488306286616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702560) (lf 981894675969933366) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025195679) (lf 747672311913824264) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 972865487422292000) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 119859653066816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 7453205258689818394636) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 1507432) (lf 3506533) (lf 3506533)))) (node (node (node (lf 900799099506311300) (lf 918828887084204043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532865973856059404) (lf 1035930175722176552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698586323) (lf 8855473103149164445786) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 108861583835156) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (node (lf 1515669) (lf 9150449846254446313516) (lf 1515669) (lf 1515669)) (node (lf 136903762026697) (lf 7453115184498247565320) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 7969759136447480545306) (lf 3383707) (lf 3383707))) (node (node (lf 8043618171440365453450) (lf 1026926274868150296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 1035951066443415606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 972878683709308936) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522871) (lf 104464745218086) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454623) (lf 8412553052910864777244) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745223) (lf 8265060189303468556360) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 7453277316283856453644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375481) (lf 8191264204709729747014) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 972886378143219782) (lf 286725)) (node (lf 864779649745649808) (lf 7822284264148849655836) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259970569) (lf 112163608428616) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960171) (lf 12349177868) (lf 16040960171) (lf 16040960171))) (node (node (lf 221195) (lf 11543085063) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 954868679756480552) (lf 11879686285) (lf 11879686285)) (node (lf 1728659) (lf 8486529217773582450784) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 972858890352525332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 8412616112101741101100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961290) (lf 5903624711100845686792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 12349292570) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521691) (lf 1026930672914726936) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 15435874358) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 104462731952136) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 108862791794726) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 94560952975371) (lf 1597575) (lf 1597575)) (node (lf 1417379) (lf 8265060165114212745244) (lf 1417379) (lf 1417379)) (node (lf 13893214411) (lf 126457259802696) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 6124994653782087483412) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 442379) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1080976068271767592) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 136355548954736) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2040055) (lf 91269531746326) (lf 2040055) (lf 2040055))) (node (node (lf 10537312389) (lf 16644104312) (lf 10537312389) (lf 10537312389)) (node (lf 104466155454618) (lf 9150539918246993887276) (lf 104466155454618) (lf 104466155454618)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7010510433512864399392) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682645) (lf 14630469656) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734143692805) (lf 119859250413626) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134604257418583777378) (lf 6272559594774731063308) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162443) (lf 972878686393663536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 900805696709787676) (lf 1122437) (lf 1122437)) (node (lf 126455515504774) (lf 8412724189696705167388) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886871749) (lf 123158993305676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648379043718479918) (lf 6272613642368306118676) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1302667) (lf 918844280247222283) (lf 1302667) (lf 1302667)) (node (lf 62126769446953) (lf 1117018059967332392) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577716375) (lf 972865488697360416) (lf 16577716375) (lf 16577716375)) (node (lf 1007725) (lf 7969849206241004863510) (lf 1007725) (lf 1007725))) (node (node (lf 48930482233367) (lf 102258474024984) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405487) (lf 954865381221548086) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 7305631303900850290696) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 104464342564896) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 900805692213231644) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 12752191550) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 123151745089547) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1026915279751708712) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 123159530176596) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 7010555462912068419604) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 13691347020) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863632) (lf 7822257251347178405932) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769369) (lf 958568) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248821441) (lf 7969714100451206758426) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194837147) (lf 1080958476085461016) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 954875276826345526) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 828759097586614280) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 828759099599880230) (lf 3309867) (lf 3309867))) (node (node (lf 35736342732825) (lf 9150359765465805717532) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 123158187999296) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243881) (lf 7010510422517748121612) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211631) (lf 882809987549134910) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 13556842570) (lf 548875)) (node (lf 1008911880453079184) (lf 8855301932278463594524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 9150539933640156676168) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040878283) (lf 855760901994168332) (lf 16040878283) (lf 16040878283))) (node (node (lf 1269899) (lf 102263909990454) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 1116998268757737512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 126458870415456) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 109962706092076) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350219) (lf 7010429355525432049672) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 8191210137324945391642) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 13422362648) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 107761266884616) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 11140923430) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 125353386082328) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 9150503880653881835548) (lf 1876101) (lf 1876101)) (node (lf 14698537163) (lf 8265096220299510841420) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 7453160227091591118868) (lf 1974509) (lf 1974509))) (node (node (lf 6346382602072256233604) (lf 954865384912748602) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1035944469373550632) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 765688910721662988) (lf 14967054547) (lf 14967054547)) (node (lf 1693419988264583272) (lf 7969786155846221561878) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575931) (lf 9150593961442522431532) (lf 4362575931) (lf 4362575931)) (node (lf 6241869853) (lf 6125012661583527231496) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 828759099197227040) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084564) (lf 15033171992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 8855473085556978401338) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 7969849220534656024624) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 1035913685531148316) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 8855473069064303984668) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 125358016593996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 7305631310497920057364) (lf 16175194287) (lf 16175194287))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 15435874344) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108004269683425430) (lf 101166881923120) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 892989) (lf 882787997316579350) (lf 892989) (lf 892989))) (node (node (lf 48929945329673) (lf 123151745089560) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935583390) (lf 918839882200645686) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832738461) (lf 6272640657369000624136) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 882793494874718240) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 1035913683047612444) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 9150503900445091135552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 84671790792716) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490145) (lf 107764488405060) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926082057) (lf 136348770959400) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 11543085096) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8855473099850629562452) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011731837104) (lf 12349243412) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 7379562415175108132908) (lf 1466531) (lf 1466531)) (node (lf 14564368585) (lf 5682227753418909384712) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 7010510430214329516058) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 125351036895256) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744801) (lf 1117004865827602486) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517664) (lf 96766150443016) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 792724800862027814) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293657) (lf 918820090991263772) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 8855473088855513284672) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 828755799320117260) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441009) (lf 108864805060676) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 14899019870) (lf 1106053)) (node (lf 1400995) (lf 7822320292945868685340) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 8486511190180933402696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130857723248842) (lf 108861046964236) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 42334217805837) (lf 123151745204235) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1026930672914726952) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726246480931749908) (lf 9150621013826612281444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 828750302432985110) (lf 991349) (lf 991349))) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 8486421102795223040044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 666607518621007880) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 111061009776666) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736230924) (lf 1035940071326973976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 111059801817096) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 792726999885283370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 8412670146501176623132) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 9150539935839179931724) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 6125012668180596998164) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980775231620) (lf 12482723851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 14630469672) (lf 16040583343) (lf 16040583343)) (node (lf 16577716441) (lf 9396248588) (lf 16577716441) (lf 16577716441)) (node (lf 141303956054201) (lf 891813891356016662) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256632915856673923078) (lf 900805692213133336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362575901) (lf 125355869110316) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 84671522357256) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 792721502327144480) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 1080990361923141656) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 7527172407557188288576) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 6272568601973985820684) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 882802290967740464) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 10469212171) (lf 1105927) (lf 1105927)) (node (lf 1333122667527872520) (lf 131951865233436) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 8707854107422429315212) (lf 9150666036628746534988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 8191075026037589147668) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 837764092583657516) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 972874284387729456) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 10067181590) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 136347495235608) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 12885426230) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 7305658325498614562824) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 118757993938976) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 6862963500321660567580) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 8855392024062220468288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720617126) (lf 6272613637970259607564) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 13557497930) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110510650499205) (lf 837764098019508268) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532865974057410602) (lf 864793387331960872) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 855765300040679444) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 8412580083304722071596) (lf 1515699) (lf 1515699)) (node (lf 16711885001) (lf 6493884492663606050824) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 747682207518474266) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1008908577555300376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 1117009263874179126) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 882806691161735176) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 7084387479601361141788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 136352327729216) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 7969759128750899150860) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359091) (lf 13154189380) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 9396092940) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112709673787525) (lf 131950724382774) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 136354743648356) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187332) (lf 1117024658312331376) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015911276699) (lf 8265096202707324796972) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 6493929528659879837704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 130852219371546) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1026937269984591896) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181763) (lf 8265096210403906191418) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 9127657480) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 108863060230186) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 85771235426332) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 8486484170782192386124) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676909) (lf 7453178241490100633620) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 981890281211904064) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1117015860944044072) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577667223) (lf 720657312494387220) (lf 16577667223) (lf 16577667223)) (node (lf 136905708208312) (lf 1071957876451164182) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143619768341) (lf 1080949679992307736) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 9150666019036560490540) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 6493974564656153624584) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 12349341728) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 16643981336) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 8486403099391829803072) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 675616916899020812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 909823888732012592) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 105562444922920) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 900814488306286632) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171752) (lf 91269397528596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731789) (lf 981896878281670732) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 1116987273641377836) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972287513) (lf 1507445) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018081) (lf 6272613645666841002010) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 918828887084204056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11806208975238779502624) (lf 1026930672914726966) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321423) (lf 7305676339897124077576) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 7010528451209908797478) (lf 3522857) (lf 3522857))) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347334) (lf 8412724209487914467392) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498697) (lf 7969714092754625363980) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 15973417070) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109960357789828) (lf 954857684640038923) (lf 109960357789828) (lf 109960357789828)) (node (lf 11068532865974057410572) (lf 1080966172666970152) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 7969885233938512265236) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 12349489300) (lf 105564659515436) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930377) (lf 76974940848136) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 765696606027989018) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539877081226) (lf 1080969471201902616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231053472) (lf 1117015860944044086) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942040) (lf 101164197412872) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 8191210143922015158310) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893777) (lf 9150422815860589019164) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 8412634141893413404744) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 96766418878476) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408249) (lf 8781560015069509140550) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 999907975907491910) (lf 548869)) (node (lf 1008894837821505680) (lf 8265006121918684200988) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745161) (lf 8043735289215570313288) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906660555) (lf 972878683977744396) (lf 15906660555) (lf 15906660555))) (node (node (lf 352267) (lf 11543830572) (lf 352267) (lf 352267)) (node (lf 15906250925) (lf 1008911876090232872) (lf 15906250925) (lf 15906250925)) (node (lf 14698569923) (lf 125359358771296) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 5903651740395191353366) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 8486403088396713525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 6124985639985762959368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 972878684917268506) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1035937872303685656) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 16107044918) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430691488) (lf 7969849198544423469064) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3350935) (lf 891803992664358950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 9060139032) (lf 1204363) (lf 1204363)) (node (lf 1876131) (lf 8412634117704157593628) (lf 1876131) (lf 1876131)) (node (lf 120410282221763) (lf 9150666034429723279432) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 6493929535256949604372) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 1138742) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 1117004865827602472) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 693631316683603980) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 7969741119849947774998) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 16643981323) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155389082) (lf 116559775957036) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321755) (lf 7969669054559328321544) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 91270202834976) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 1026943867054456856) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 123157785346106) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604255219359170628) (lf 7010429357724455305228) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195211) (lf 101166881767472) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 1026906486007955484) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8855446047466539712540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493358686254) (lf 6493974571253223391252) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 954873081225707592) (lf 1433739) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 15301640232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568621060294) (lf 792724801734443046) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007709) (lf 8191210135125922136086) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346057) (lf 105557411561496) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405471) (lf 1116994970222805046) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304989) (lf 87970057289736) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7969849211738563002400) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 918820090991149084) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 8412634137495366893632) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 7231817308207136849932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 125353654517800) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 1035922479140667432) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 140753663541484) (lf 7453277320681902964756) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940489) (lf 1026937272333533268) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 8412553061706957799468) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1007720) (lf 66526426767385) (lf 66526426767385)) (node (lf 1157561459784024256) (lf 8191075029336124031002) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 102814874558611) (lf 1116987273641295896) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744825) (lf 981896874993221686) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 7010555456314998652936) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7010555472807673069606) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893181639) (lf 8486529200181396406336) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 7453232280287582666764) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 108864402407486) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 972888577166475338) (lf 286739)) (node (lf 1008911880453062800) (lf 9150449837458353291292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125705) (lf 116561655005256) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040878251) (lf 7453367388276404027404) (lf 16040878251) (lf 16040878251))) (node (node (lf 1400971) (lf 109960491499574) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 12885426216) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 131956428636256) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 693636812966674454) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1080990363735162982) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7822338316140471222316) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 7453151213295266594824) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 7453367395972985421850) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 954875276826345496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 882780300735184904) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 972868785957175334) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 125353654517784) (lf 1597587) (lf 1597587)) (node (lf 125355869618308) (lf 112160655638556) (lf 125355869618308) (lf 125355869618308)) (node (lf 14698504387) (lf 8412670172889455689804) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 82473304375316) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 981886982677020730) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1080980466318344232) (lf 16040452267) (lf 16040452267)) (node (lf 14564352199) (lf 855760903269236748) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 792716004769005590) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 85765531074584) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 123156845821996) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 6272586614173472079880) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 7010555469509138186272) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084556) (lf 1035953265466703896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 126456320278586) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676933) (lf 8781316788803793485836) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 855780693203468336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 1080949681804935196) (lf 1220741) (lf 1220741)) (node (lf 57727649128457) (lf 9150620974244193681436) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 8855473095452583051340) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058063) (lf 7453205263087864905748) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 1026930675532202056) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 1117024657037197352) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568620961942) (lf 855780694075883568) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 761917) (lf 108861718052886) (lf 761917) (lf 761917))) (node (node (lf 48930482233353) (lf 125351036780568) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299262110) (lf 954868679756480566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8265136760400524181660) (lf 828753600028393480) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277089) (lf 108862389141536) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 1080949679992406044) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 112163071557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 7969687071156861091852) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 13289062470) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79790579942186610048679940) (lf 1105960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 105557411676200) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 140753663541424) (lf 972878684514615316) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879456905) (lf 14228185172) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 7527136367765052981292) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 5903588682303826657288) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7305658335394219212826) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 442392) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288670369) (lf 13690830902) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401323098144) (lf 7969786148149640167432) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178801) (lf 8781442903887011250214) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 1035913683047727132) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843527) (lf 126456722931776) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 7010528436916257636364) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457393) (lf 111063828348996) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 999917871512141912) (lf 1138821)) (node (lf 1466531) (lf 8265042150715703230492) (lf 1466531) (lf 1466531)) (node (lf 110514207752328) (lf 123158724870216) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857723248810) (lf 111060070252556) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 80999653353768227677749252) (lf 125353654517814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1035937872303685672) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 126459138850916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 7010483406417541988374) (lf 958565) (lf 958565))) (node (node (lf 10182981046451145187346) (lf 15435874315) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 8855355984270085161004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 5682272789415183171592) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7969903251635556663322) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 1080976068271767576) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 109963645616186) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 909801898499457032) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 12349423658) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 136348770959384) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 8486457122796149047324) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 6272586620770541846548) (lf 16175177933) (lf 16175177933))) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 972854493581082636) (lf 14967054487) (lf 14967054487)) (node (lf 140754200477912) (lf 12349259798) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10256632915856606773254) (lf 918820090991050776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 8855473077860397006892) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7969687068957837836296) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 855785095008075808) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1117019159478976536) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 828744804203675660) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 108863462883376) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 10470121500) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 131955086458956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 720657311219318804) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 864785690750533676) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 972874284790382640) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 972859989864153110) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 327704) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 918844280247222326) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 91268592222216) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 10738270240) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 7084324429206577840156) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 14497022040) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 900814492534374444) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292748) (lf 954865381221548072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 107762072190996) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 14630469643) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 8486367059599694495788) (lf 12416606357) (lf 12416606357)) (node (lf 123709622493385) (lf 7010393326728413020168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 7231889373497756303386) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 12482723864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194036617376) (lf 14227767350) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345490593) (lf 891813890416492552) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408183) (lf 7305766428382346068006) (lf 3408183) (lf 3408183))) (node (node (lf 106113677910173) (lf 7379535384781250838556) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 7822338331533634011208) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 8191120057635816423436) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391859) (lf 972885278631592004) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 85770966892568) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 109961632350236) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 972854492306014220) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 136348770959414) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 954875276826345512) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 9150666050922397696102) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 720658410730946582) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 16107233392) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 8412670155297269645356) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 828744803935240200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 972862188887408666) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 1035944469373550616) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 8486457139288823463994) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 972852293282758664) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 11409358890) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 4630683653) (lf 4630683653)) (node (lf 95668720124038) (lf 8265123215508996046876) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939107644646129676) (lf 8855419052257054507084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 7969687075554907602964) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 15033172008) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967005383) (lf 792721503199559712) (lf 14967005383) (lf 14967005383)) (node (lf 140754200232120) (lf 7305766419586253045782) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 131952938975276) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853197) (lf 828750301493461000) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 972878685319921696) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 774704900767809564) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 5903651734897633214476) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 118759067680816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 109960223064104) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 918828887084204072) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510992432) (lf 7969741118750436147220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 11543167020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865689) (lf 1507451) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 7010483408616565243930) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 954857684640038936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 1080973869248479286) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 7453250292487068925960) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 7453250308979743342630) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104918) (lf 8264916049926136627228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106338197510) (lf 8486511185782886891584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 720652913172807692) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359079) (lf 118759604682840) (lf 3359079) (lf 3359079)))) (node (node (node (lf 109960827576452) (lf 981879282806915083) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686315) (lf 1116994970222805032) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 111060607123476) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1035953267949748324) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 7527172396562072010796) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454554312) (lf 630578721601978376) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 96767358402586) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 12885426200) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 15033172022) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1013431976714764448) (lf 1071957875511640072) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391803) (lf 855775195645329446) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938193) (lf 102265050841116) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259986953) (lf 8486421118188385828936) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 792710507210866700) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424633) (lf 118760544075846) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 8781650087062056714310) (lf 155659)) (node (lf 1008911880453079196) (lf 8412580074508629049372) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12101532535098123517960) (lf 8412670170690432434248) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906660523) (lf 101164465848332) (lf 15906660523) (lf 15906660523))) (node (node (lf 614411) (lf 11543085067) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 1026926274868150312) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 8855473106447699329120) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7010456384819777716246) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8855337969871575646252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 6493920521460625080328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 101165405372442) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1080973869248479256) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 16643981366) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 855758702970912776) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 909818391173873702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 105557411430411) (lf 1335435) (lf 1335435)) (node (lf 1417349) (lf 8486421093999130017820) (lf 1417349) (lf 1417349)) (node (lf 13758980291) (lf 131954818023496) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 828744804740546580) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 864793392365174842) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 13690830888) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 720652914447876108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 747680008495218710) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 16644137080) (lf 14295474325) (lf 14295474325)) (node (lf 102816283967642) (lf 119858310889516) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869909) (lf 675614717875765256) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7969741125347505913888) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 1035951066443415576) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128261) (lf 8855464078357723643962) (lf 46734412128261) (lf 46734412128261)) (node (lf 13134604257418382426180) (lf 7305577262904345001996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375437) (lf 7305766433879904206896) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 1026906486276390940) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 123155772080156) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 8855464088253328293964) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 828750302298767380) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695883) (lf 954873077803057163) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 1080990361923141672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999917878626533526) (lf 91267720347686) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1007677) (lf 855766399552307222) (lf 1007677) (lf 1007677))) (node (node (lf 18143619751945) (lf 109955994943512) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144299262110) (lf 12482723894) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 7969714090555602108424) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 855771897110446112) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 954848888546983964) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 8486421113790339317824) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 7305604284502109274124) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 104465953521726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134925950981) (lf 126453166161960) (lf 40134925950981) (lf 40134925950981)) (node (lf 12550758563) (lf 1080958476085461032) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 7969786154746709934100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715085) (lf 1026937272601968724) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 9150422824656682041388) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297449857048) (lf 118755511042136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162371) (lf 720660609754202138) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 11543085080) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 1008918473160097846) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 7231916385199915925512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 7305703377987562766374) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293661) (lf 837755296490635292) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503794375) (lf 8855464081656258527296) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 747674510937079820) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309935) (lf 12751536190) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 14496366680) (lf 548899)) (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 8412697192288196706376) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040681643) (lf 107761535320076) (lf 16040681643) (lf 16040681643))) (node (node (lf 1663115) (lf 112155286749195) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 918844280247222312) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 136354475212896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 1117019160485757030) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8043699245025388494892) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 81372987424776) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 107762474844186) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 1008918473160097816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 9150449853951027707962) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 108860778528776) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 999890383721447462) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 126452897726488) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 7969669061156398088212) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 1080966174479351866) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1117009263874179112) (lf 12819226791) (lf 12819226791)) (node (lf 14564352151) (lf 882782501033508876) (lf 14564352151) (lf 14564352151)) (node (lf 1693419988130267224) (lf 855785094336987158) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 84022336846697872777953286) (lf 837755296490422296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124061) (lf 8855464070661142249516) (lf 4094124061) (lf 4094124061)) (node (lf 6510321741) (lf 7305604282303086018568) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 96767761055776) (lf 3522841) (lf 3522841))) (node (node (lf 990878240020267148) (lf 1080989262411497496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 131953878499386) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757741859012) (lf 5682272791614206427148) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375445) (lf 107763951239216) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1116978478555529244) (lf 13221666949) (lf 13221666949)) (node (lf 1333122667527872550) (lf 126454307012636) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1062962225558880396) (lf 9150621000632472748108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 87970862596116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 1035937874786959432) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 16107044904) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568218308758) (lf 855780694478536752) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14020074998952721350716) (lf 111060741341206) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10330573015638421454868) (lf 126450682626072) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935485086) (lf 1035933474257109046) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 7010510420318724866056) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7969885240535582031904) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1116978477548240924) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 8781343810401557757964) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539297) (lf 108864000032838) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760533807327459983364) (lf 327691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350157) (lf 116553870131240) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 126458065109076) (lf 16040845519) (lf 16040845519)) (node (lf 140753663525040) (lf 104463537258516) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 11879587985) (lf 14227767307) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 7822284272944942678060) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 6124949611188743929864) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 864793387331960856) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 981901273039798326) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212121) (lf 792708308187611144) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 12349390886) (lf 3211569) (lf 3211569))) (node (node (lf 87045020344130017658339344) (lf 1116978477548355612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486430125394151096454) (lf 9150666030031676768320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 7231889365801174908940) (lf 62129454227497) (lf 62129454227497)) (node (lf 3482023) (lf 118760409858116) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1071978764487688286) (lf 1204357)) (node (lf 1859747) (lf 8412616103305648078876) (lf 1859747) (lf 1859747)) (node (lf 118760746303624) (lf 8486529204579442917448) (lf 118760746303624) (lf 118760746303624)) (node (lf 130857723052202) (lf 7969903243938975268876) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81000833945388945089052676) (lf 126453166161974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1080973869248479272) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 9150666049822886068324) (lf 119311307530389) (lf 119311307530389)) (node (lf 958549) (lf 87970996813846) (lf 958549) (lf 958549))) (node (node (lf 10182981044251920580612) (lf 15436177510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178115550791936065562) (lf 9150503889449974857772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120410684874907) (lf 5903633718300100444168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 118757591285786) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 13690830872) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 7822338323837052616762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 118756383326216) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 972878685991010346) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 1105944) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 8855392004271011168284) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132458639373) (lf 8265123241897275113548) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177901) (lf 7010456383720266088468) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 1035951066443415592) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577667271) (lf 76974069186572) (lf 16577667271) (lf 16577667271)) (node (lf 140754200477880) (lf 972878684648833046) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10671546515) (lf 954848888546885656) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9150620983040286703660) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 693629116385280008) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 882806692772347936) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 15435874328) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 8265042170506912530496) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365639) (lf 7453160222693544607756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490133) (lf 7969885249331675054128) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 9328574504) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 837764092583575592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 8781370836397368541204) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 13422362635) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 900814488306368556) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332377) (lf 96765278486576) (lf 53332287332377) (lf 53332287332377)) (node (lf 17181802716) (lf 1071939182069088278) (lf 17181802716) (lf 17181802716))) (node (node (lf 85231410240267290920763402) (lf 864785690750451736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 954873077803057206) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025195727) (lf 7969741112153366380552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 130852622024736) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 116561118134336) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243941) (lf 7305631306099873546252) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 14899675230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900799099506311300) (lf 900814488306286603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 1026922976333217832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1745107) (lf 125358956118106) (lf 1745107) (lf 1745107)) (node (lf 974931) (lf 882786897804951572) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 14630871130) (lf 1812111379) (lf 1812111379)) (node (lf 1466517) (lf 8855301941074556616748) (lf 1466517) (lf 1466517)) (node (lf 136904298930389) (lf 7231754255613330292744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 93468823470106) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 954868679756480536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231119024) (lf 14630469686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709890961569) (lf 12349145096) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424567) (lf 7453340380972290916390) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954589) (lf 7822257242551085383708) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7010555458514021908492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3252619) (lf 111063962566726) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 9060024344) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 7822338307344378200092) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 8855473093253559795784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194661) (lf 5682272796012252938260) (lf 7584194661) (lf 7584194661))) (node (node (lf 112710479126669) (lf 442375) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 1026932871938015272) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 131956831289446) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 6494001593950499291158) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 16107044875) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 8486457131592242069548) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 7010438362724686807048) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 6494001599448057430048) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230797) (lf 1080980466318344216) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 8855392020763685584954) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 5534689831825006821388) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342663) (lf 855785096081817648) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 837755301926486044) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8412697168098940895260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601103884) (lf 119860458373196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 8781343814799604269076) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 12885426187) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 1035953265466703912) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716423) (lf 792721503602212896) (lf 16577716423) (lf 16577716423)) (node (lf 1007707) (lf 7453340372176197894166) (lf 1007707) (lf 1007707))) (node (node (lf 48929945346069) (lf 10469212184) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211743) (lf 136350985551916) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853149) (lf 7010483398720960593928) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 101165808025632) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 837755296490520604) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 11812012080) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 109960491499560) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 954857684640038952) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792527921200) (lf 747678908983590932) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2214731785) (lf 13691314252) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 7084387488397454164012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769417) (lf 13154345028) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952545) (lf 7305631313796454940698) (lf 17248952545) (lf 17248952545))) (node (node (lf 87421711769747) (lf 1008900880973791256) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 1117002666804314166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967070927) (lf 93467615510536) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 8191120071929467584550) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 8855446067257749012544) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642343) (lf 6494001588452941152268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457383) (lf 130854232637544) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 12482723880) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 131956025983066) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 118757188632596) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1080989263955099748) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7822320301741961707564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 792718203792261146) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 918844280247222296) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1080989262411497526) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 7231979435594699227144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454621) (lf 7379562406379015110684) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745221) (lf 8855355999663247949896) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960227) (lf 855785093665898508) (lf 16040960227) (lf 16040960227)) (node (lf 3449251) (lf 122059079008326) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p34798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18412250f7a1ee01b28b1cd0d030a33e28b0c1cb21c7017c871515f8b3200c23b4c7ef0ed1436e07090daa2bb18ac8adc6df0cdd4566371902ea2af017c0e58138a2ab13cc83450cb80be072c86551538dc640c2893c1bf00b20bfc89351518af21b5a8a7c563229b11fc28f514b8c620a2a11cc1c304711cc64038730a2930844116514787ce132a8a2c05d008601e28a1c2ff170901d601f805d00e941f6021905e8ddb010c83e40998dda026245ac30f1169432e09c8017219501f6022807c8e3f1f9438f51418ae6132a3cac7950df51fc63f8913f8f261e441af48098706107a3d2c79710121e9289ec08d05420352875c06b13450b5616a80d4816f02dc8758130a2770bfc445513985fe08e289bc0c105c144d624e84fca23301540a08130a1e70d4c16c4301867207ba17ec30105fa40fa870c2bd057e2a3286bc14122311c3e38780b68feb435c11d47ed824e129a3b8c80f0fea1a0a3a9c6ff0ee11d1e19c89748e57050406f8247052208e2381c0cf01921fb211cc0550e061f143a98239001a000c870470380aa1c0c39590f283e702dc3a381f2a2671c9c39a47638f8a1d8a3cfc7850f3d1bb637680b68e231c4405b5131854e1992897c03700aa037c0bf806f0e360442896d11106bd44ae07482d8a1ef43dc0f751298dfe1c22893c0f9025d095e1878256a2130184884512583a6448e152834ca243021412b511f849e44763ac8800a2370cc415d835e8de31bc43ab477d901e1df288cc05501be06dc0f7812f222f1c9c3a5511580ba0104865470d8ec61f14386511381d20a0c16c474f811203a4141874ea2231ff43c5510f854608f2886c6ab22171b3c3fd880f10191d663f78758a1e302f406490f08d5b1a4c23a84dd0a4e1ab237ac6f50f6d442615187eca20f421c2b547bf901e1efa3c3c2c306ad1dee3bd88190f0d1ff63ff87fc8e2b1c5405b5105821a0bea3d8c80f0f611be61ab86f90ef5440e0ff837aa203074c1a850ff8bb240ea868c37d01ce434238dc71b10121bf287ec46f0ac543ee02f81d7027143e607582028ebb201c3ae50f78e961bfe3fb86fea1b7016412390da80eb039403a50f580ae02dc87581348edf20643bd475f81a20d42162c75f0ede0b1203bc04100ed436e01b806c8e0f2024383503f8d061b3c81f87f28ea31a0c86d87d08e9f01240554717810a016410790f504b21d44404875e8ddf07fc1be46ed8e1e201c38246e98f3e02dc3778716800b1d3c3a986e90dda1bec3ce80048e271c4c05b4005800a01c23ccc7f70f3143d6107823aa1e701b4000812e8edf20243b750f1808201d2877c0610fd943b687580b68e4f1fdc39350eb8e4e1fdc3894005800a0f62868c08903424342391c8070e451cde3f28736a1d306f4097473390121cca3cac8070f29439e1b3834ca1a7038c0f780b70e8f434c3a34177811605da872c0bd05b1438e07d8138a1c304bc0368723100e1bea86fc1ef02221d2486ec8090e35436e40c87f2a1b31bb43a950d78ea602dc3768714a1ab005c015822c82f7022c081817aa1a7201c38750d1808e02aa867c0bf06a1433603082af0fdb084411e407b80ba01ea379c6f30fd9432e07580748697022c0bd43498696033c1a44779876a151c25046f78dee1de210ec21b043a1a42356c4910f6e1ab437ac6f51005432629881e50ad51e1e3c38358a18f027c22a50c58d36179435450c382aa063284fd09f0ef543063e586f50f1e0d6285fc6d90d6942f683580308df31be43c350bb85862cba85cc213009208b285bc47709da42ca85ac4770a9242ce09384a2a1631e1c3b9c8190ee542be3d8880f0f8d42b60f383588de31bc43c550ab8d261ab2854c53d0dad429e39f87b38ffe1eca3dec7bd10321cea852c1070d21428e3d790a190321ef284fc8190ff1427607782d8a1370dec84cc2d7059e035284bc54b013e07f40d65095855609a2849c6cf10221bc43ea85a2a123151c31c83c10895423e27b908d8db61ad2845c62f0a7a10a422550898ad2421e3fe87ff0f9142162d786d50941420e00b802d0795420610a907f84260c9a83ec05d01da01d2827c38d209d41ee6cb8d9b07f2363a83cc2c50e9e201c3b65077817a03042b1507581820344102507380c61a941f7407780ba03ac03b47298fca1ca2455c08d064e22aa838c0c7019a00c2837c6950b5241b636787d50ffe2042835c215042e1a42263c6a5098e018c23283eea0d31a8c35a50678cca19bc153906588de0352831c54308a14186342868b0991417e075905d80ba01d282dc0eb00ba103c03b505981f604aa106c54308a9081e10680bd040d415e27d86bca0ab18f436b505380ba03b403c5051854e194a827c08f08ca10ba266c4cd0d0e131a826c1cf0406081437185710dad412e2408483208d41263678357101a203c3c450478456089401850458d3a138c35650438a961b5a820c6cf0f7a40fe40c880aa07b0864134503b8d261aac2d190398ff61f4e40787d2a06f1afc2948629206b09cc819c6cf0ed21fbc40950318c7a40be2a186d6a05b1494282502b821205d2814c68b0d0e17442e582b10479409e349869d0d5940965e983311641408e23d847d0061408631182bf0cbd407e36082e706720cac188424584320aa4122501d8c4214bc21c501b857e188c1395019846a093a354c6930d51) (ReplayFast.packedGroup 6 0xa1c171c0e9015d0b6e17180bf05b5496e2a580a9036149661528350a4af11bc82849f793ee0ccc5c652558b12168a929c6dd0dad49462a086d6a49f1504762524d8a821282925c47f0a35492607e8172a48f429c0c852458e7a1f1a921c4a10d1616ba920c2ab069d48fe23c84a0a47b1b6491dc62b0dad48e61c683eea46f1b6436b43d38c6619ba1e4c3c900360f4a91ac7f30de6197a919c04b088a48c61c383caa45f1edc408522d8db61b5a915c53b08f2128a914c4292381489e0b49172a44b1ec43e985a10cfa123a911c533074a10f2910c3992115487e23c84a6a43b05a40d7521b8782129a90cc3bb242f11dc25252158dc615ea909c6df0b09484634585af00a20e241e5520f88ee128a906c2e92417098c19352098b1a184a903c6e303fe0de2902c3370645480e29e84290a31480629f91faa3ff1d0c40851fd873212828fdc1690a3547e61dd90848f671ecc24851f785560d328fac6e10dad47ce0f5856c8877188421d51f1824a129a8f7c5910b1e00c28e9c53123a547b626a848f23d70e6422a51e988f2146216ac2cd05a91e76293879ca22344441ac51e783fa07dc06a51e5857e09da8f1c2630c29478688586a8a3bf098c19051dd8f561f0a8edc26323b30ba419051d789f242fa8eac087010210ea8e9c08301024746199910183ce063a86cc7fd21553b1637186d68f3b11d4284479985560c7488047418f561d02004c0590f3a1e6486c8713001208ea745c08708ba1c3a743c08901ce03526fdc53d0a3d1d260f7874901291e566fd81bd0f2937ee6fd8e87038a3c2a6fdc1c3037e071c7454795838206fc76243d981b203846fd407187b21e5403851cf830e02528e6c5930c2500ee06e84350076026270cc5450361384670c85b91c21472e01f80ac8abf157c23f8518a39307440818172a38f18f422945838a2640aa2bec5830da615f28e2c10705d205ca8e1c1d1027143de1aa81b921ed04be0e182ff025d470623f85390aaa14628dfc22d05d60bea409c297041e204a8c4c62d231146f60b98177021214628afc1cd041540262cd915e9fef402422f8ff6a37716fc2e28690a37302240d751b78a921b5a1c7c391071e1a428dac809079546ce1b986d6a3630dbc36b450388ea140a8d7c2dd0dc20de28d6c1d9027146ae3178618a16342c41ab51a9802a41728d3c58d0b5d469615382d88ec31d843939126a347033c10151a18c6a1b5a8cfc5470dad467618781bf02ad466e1a280d4a33318d4821506583b641928cbc653232b164c30c477989d611dc3bc51938c9203523a4c7070e91464640483cea31f00d40c090f6a31b14cc367518b88de44ca832c2b320c946262c68618a30f1c7438451858b2617428c1d0dd022546063158618a2ef45dc088517f85e61a428bec385079545ee01783cca2f341ac11651178ace07c488b8130a0f30a442d9865720f208ea8bbc7230e3144ce159865282b304c48998158a2eb1c543e28642a2e70ba419342598eba09628b8c46d22df0e141f7501ba03604e28b6c04320b945ae0eb90e2a2d31e443675163839a080a162c28f058a0962897c61f0f994466057854b035541b631786d6a05b41b42d3501b820a0bea455c63920852066384871d0221205e1c283cc902b0e141e74813812a1c3412c480f8d9e20363c8835890130e2c1c48690900f0acc1a747ff85f2458a04cc08101311fd602c87f4800b016c00244c7898e132212bc08504ad1fde04388088fdf03dc89747e7811622aa3f2c1b722311cae0db872a8e2f0a5c38b407180aa01c2036c05500d901be02a806e8a0f1afc28345038d7e140a2d2c6950b49169e34a85a682af020c0ab4259810a09620acc08302b10576041815c87b3016c1ec4095810202521ebc05b07ad0f7602d83dc87b7016c1ed415b8106056a11dc059047504d602b81348263015c098413380ae04ca097c057025d1076043841c812f020404b44958d2e1252249c6970925124634b8490883f021c20f46ab8d261aaa188c6c10621142635f85088a0b1afc28247e18d7e40b218bc6c1062d0c56360831486271b0418946af8d261aba247c697091d1f7e198901a8b531a542d445a18d2a16822d1c6950b451dde3ff87768eaf1ffc3ab47d58ffe1f523e6c80f10191ea640787a88ecb203c3b2473d901e1cf2008c7f700211c763fb871c8e1f201c38746e7900e1b9a3d1c8070fc11e4e40387a28f231e4c3c847838f261e0a3b5c7930ed51d6e3c9875a8e8b1e4c3a2472f8f261cba3e5c7cd0f951ede3e687b68f5b1f343d647a18f9a1e823a1c7cd0e851f763f787de8f571fbc3d547d78fde1f5a341c8190d051eee40c87dc8f0b1e143dd47c58f8a1f9a3a6c7e50e991b3e40b86ce90232054367480d901a1b3a405c80b0d9d1fce40986ce8dd7204436746838fe61a0a008c6eb00211b9e3738010a1ef037c02a90f6a2cf01540da80e1028e091c01b817f21ed43a607c805721d1443e030910ea16f152485b5095811a4252217c08f085d02ce04480b2815f0224057423d80c208f2120c061048108fe030823e848701841214269811a09a281ec08d20790fbe03183ee8273017c09c40ad811202b2055c089015502c604480b080f3017403c502b811640aa0bac08b02e905ce045817282f3022c0bc51658d4242fa829c04320a5416e022905a848b)) (q (ReplayFast.packedGroup 6 0x391c09e8e929093410c42453299a4604ec68750178a7a41b2802d017200a16cc80350178b6a16e480b4e2d8282051c716532787fa3b4a992c235105d4c8e031806107fa092c7c153219e3e4c7e69c82491a753c7e125824d1e3d4c7613e82d8a63714fc36b531980c2017472a8e410496340a98bce691a0e092c72c4f3982823ce23fac58b0ba108ee14887f4800b001411d53158a7e06c2984c03f26114c4e83883eea62311b41f7530f9e66091c794476381a203041054739888a1cde1c3842e8e1b144c1a5421d843a08f2006c30f04da1cdc0ab8001001a1c3239bc7390e6e1d8c385825700060252986c0ab208602ba386c28f0e194c2e1b183208cdb12041ca86908cd319a4368866c884314f4210855e82b306f407c817f02760562984c0e500f14c1e0f588e5a2221aba422c8e5021e2112982c7fb0fa616823dec7bd031d4c0e34d86a8a5f7189497d5301808201ea97fc47b07994bf62a28580a5f70e7c2f885a0a5f30734936448b8cfa122c2d352f7835a06ac02380aea5eb10a422952f38b1616ba918c5af00a248c2978c63d01520a2a977c3ad077e00c2974c62706620aec13d52e7809602ca8cac08f011a465244bc897113b20fc44dc6a325ad225e97380c5004e08f495992d5107e225c44d886925d6243244bd2e72566023c044808d113a225c8c486310c32219414586170b0e187c15a863f0cba4bb42d14897912e4b9c95992e90d561fec3e9808f011a4624318861911fa161c30f85a2a5d34b9c0628027047a4acc41f808f011a4bac8c492e90c3e2252974d2e9011e022404691890c62225414582b50cba4a1c976c7d50fd54ba6047808d0c7e4ba244ed2e7018a009c11e883f1222227443592eb846a3dc2974c6310c2d4b9e95992d512424b9c43885e3122d4b9e95992d525ce1a8449089270bf221c2973d2b325aa20fc96b92e7123621a42f9822912014b9e95992e70bd617e41148864a5cf20fc96b92b310d617bc1148904a5cb1a8496b52e38d26137c29892c6a5c33e64703826d1f494b7e06380c5011e023434286a1108d4b762a186e320d940fe2c48695207d3b2627986b89b7336e421a8ec8a31f06d48c752db8d421ada96cc02704794b5e36e86b6a5a70b741be52c18d1e0bea8a3c20506f136be937856a9b4713c435c484d8a8621326cfc08f011218bc22848a58f6e123a445c6330dad22262a58450908f186430d862b0ca520fe9558309124e4b0441f88471111213631a8eda908f2294466884d018a009c11e836d06c208a496986310d3a023c04682f911161fec3e988e7108e17ac30f85a30b0e1862426c0c5004e08f496a889b25aa0d841b682f90112022c0d4884d11cf368c71b830f1b5d2336044808d229522be27a84a0911742ac35584d10bd6177c2fb882d11fa233426e914711cd20fe960887325aa22bc17c92ab0612249c44592d3107e1a740628089011a009c045823d10b217e496288010eb218c414582b506c20db41278e371b5e0bfc6cf817f030a36c296ac089011a0b4c95d52d385f20224046808b035206bc1b692d18daa0a2a967c0890116152409381aea587022404592c2a28f11dc35291468f8b1504274920e8e2b1f1438a52cd811e02348c451a9817246a2965c01504594b2696488650bb2219a964c5e70be623f26d7c089011636bc71b48978d3a1a6c44b52c7a1b21baa76dc08f01121142721c693258d368e0468edb1b4606040c28e429b473b6c044808d1b4605fc6e952c7a2164b162fc86aaa58715140ff81aca58309ac959c08f002a023401392b2a57f135c95ec4750921387e047808b0a763a126cfce1f1b3e06047104e8588f2147a6d7d2bd05fe387c74281871b5d4af6044808b1db238cc0c38dbea57718dc14552b98fe61f5c2d04edb811202340458dc11db6061c71a4edd9dba229295bc28b018a02e417052b5a32e185a959d18904593c062f985eb10d137fe6ff8f009c6f02240458da59c6e369472481851ba91dd63be87749dbb0ce44604e379c6e3b72958c62110211bde37b88048dcf083c37352af811e022c8a652ad8dea124235cc6a30d714aae01280c302714aa60c3817f1b954a9e06280b905b94a9637987f28f671ecc37552a3a45e123a950c6930d521fec94fc7d30f9a19e42d14e379c6e061c6e14da582fe06046d24ddb830a376a6ffcdff03023cd2151c2a304851e9602580ae84432aa454e839f1521087e10f82210d21107e22c838307ba1e9420f529d81de0db416c529b8a7a492a94cc08708b61c3a94bc1d3063a05ca94ac0ef2527073406a529181de4a3e0e780d4a51b18ac309528b854209f4944c21304d1448e0e69122a50f187c92a52858bd616a4941d0390d55448602f9120a3f711fc8fd52818a8a13a4859c477216549fe0289190a11b4234185527d86620afc824527b8cba49e63798800a11b073484652778c3618bc217508d8d46082c278908ca243018c266441d8a021072386c26d012a1c348905275837a03e40ab5273854a0b62938c2a5069d44a68948094a4df1f2c408526d811a0aac06a526ba09e49a631786148e371004246806f0e36044a933c107069502de02b80b6a4cb083c890526380a200c291cc2d10c7a028414550ed88ca48e2099c1b721da04ca930c1d3063a47da92fc31d21291d0629b8335012610fc3a08190a4bb) (q (ReplayFast.packedGroup 6 0x445e0dd91168e531764394530f81d6451278fcf1f261d4ea62f392ea8e8318a43a05079849241e2861c32f21854d2e1fe934aa57f149c95f52f58a7a4bd294ac2a52529473e01c91cea3ab18848ea53a78c6a19ba12bc29904ad1fde22c87f68fdf051c3f748af8a8222ba9cfc53f273d461e0ea91869f6b07547da526f8af249ba11dc039047534a62a58d28a66f1b8499b53a58a86367a943c5d7250d4e8e0ed8806a3f714fc8fd51c38206470a82bc6db20ad41163499044a41318b4904470d83aa1c32996c4ed2659368e36d8da28b0707542c1503d855240f29d0c3cd09414e7e0b4851ca73b05a428d868f064d4e6e2379399855a03529cbc31d06f54e5635f88f4a72713d42bd53918ffa1aaa97ec1ff25f94e3e27584a0a71b177431392548eab094492a87d30ea909061088240a717187c2d05277a4ee18529a2c14126894e2632f92790d5d42361b1908c9dc7051c01b90f6800b0ba41914003800600126edc46f03b6158a4fbc9f706560cbc5014dcd9b9a376c77153878a82128a9c2c0ef0af94dfe2f6937ea7074e0c2ef85f915294e0e54c85e318414d3e4c485df130941ee9a7907aa6b303b4170534fa6b24d3a9c0d37f183617e4549537f8bf617dc561537d874a0e84547537b98460e7c6285129806a44a2386c1090e19472e07291caa6f3084c116536f88f2146a9b0c1d52491430e29590c2a6b7165c01853578a5a135495053538dc219aa9a8c32706a144a606c912900d9145e08485170695461e2339186a683040c87d53278c5e16642138612a4cb03bc101820b05b20b8479bc5451a031b7c9aa490f806e03840364849809602aa3cdc6250b411ca634d8589260a1aaa2e9c6252075044e2a581b0801f017c02e800f1a46044c007805f264d003e08985d307ee0ff40078ff28dfb151c25345d38226003c02e936e826b149c23a848e801f0fc437e93610226174c086805d001e20dc09e9357109213b409a8d4509320fc4030805d1aaa16d448785f7121634043e29340826b04f41f8884901ea043402e85b126a24d4c9328d451b2611641c187c500c201746aa8f3706c60f746c1879b03860bfc3948134a6a301749a8926f1a894d4e09e83f11092126436b484980ba008c00983cf07964d4c9ad88490b164db29adc6b309fa4d462bc8d449093018402e935726a223a40878848a6af01746cd53518b6a3552991c3610cdd003e00785d2a4df0dc479b52658046004c221862d0799460e08687c49fff49bc2b64fb58a2a05d23a4c0db0e91056628081589b9b061c0bf8dcc9f370d7c2b68f918f961e3a37ed35b0227018c7e686fd1f36044a37ec5d302261bf47c8806300c2460c09e80f524ca0d8c79b85731f063ed47ff90db038a1bec3918130a4cb460c031900100c601849918f831f6a3f9414880e126ad460e031805f1d9944e615f833106bd3e467c8836d07e2018c89c91519fd6100c8005139819602ec01180131a020b7c31e863b07993e46031934f06da3cdc2bb836d22a23cda37ec6fd00c63d3237ec6fd0226174c0a3806300c2017c7c18ecd1f6a1d7607a90db0df61c8c3f246fd9f221d7408985d300c6018402f8fcd1f063b3407a86fd06a60d849a890d68dfb043402f80631d9a03d40a380df006e0fc406580bb0046004c16c925b2002100c9918feb00da0f2c37e848923053e6e031934e9f231d7408985d3028e20723aec1130ba6051c06f80bb00c6017c009817d030e05fc7668e131e2206dc055826b0e9e007c0648173061a017c0318ecd00c23e0c7da8f9121b6091c89c86fb1fca1d7494b92651f353e9e29e84509f23018c00f8291053a0a5c7d392971f2108ee0c3823aa6ef0a04055423b81b6025a089c06300ba363a007c13b106d002e01c80db022500262da82490522038c00483dd0016003c11d537589fa4dce2a3937188ee129a9b7d34b1b354db6031806126d71a942e8536985fe1caa9b3c8010d5d174e9b082f926ce174c02e8d0ea6cf018c73c82f926c14d9637a86aea6c7018c02f868b0d0a133a9b0c05d26c24d7c6bb536180c63f329afc3fd1fb14d763478689099d0006070824705221c3c05b86fb000201b29add35b26b30fec9ac535b80c6017483d535987fa403a9abc1c322714d5631b86d699f7364c21a8cfaa57b149c95e53538046004c1e7863907954d4617f8fe4a69f3ff420290008d071aa434187f8a69b1bd4354534b87ea362a9a4c68b0d0a132a9a3c5890b414d1614e9138a6870fdc7f95341a3ea3cda2e9c3fd1d01173e2e986850b9d4cfe2a3920e9e6f032476fc0bb04153ac675881411e6d044e0c381129baf4cfc76f81851bad4cfe0c3817f1b8d45fe2d5917ea43711dc2a3921aa67b10a4309413385fe0a7409951878a2a158a694c63d01521152680c023002618d431983cc8fdb15243f64ced8a761b5a674cceb1a0633a40c08d0099d733ac67681851a5133ae0c3817f19d5044e04b9187022501c6296856a8007003c0018070a67718cc2d753398c4e16a299bc2d306f9391e02f805d1c8d4cd631d86d6a6671a8c96bc30925ad1ae636e83090d714cc6161835ea65b1a8c996532f9a3604fc683532d80c6017c23b84caa64b050440fc81f264a2092995cd7902863472723ce472656342402f805d02763472995c05f1c8e017469e4e479c8e05040a38e269c8f) (ReplayFast.packedGroup 6 0x6aa8e3c54b238d55269c18a97183e179c61255478da606aaaa2c53f0a31550e491886d0bce244aaa0d4d9246e14fc217553f970a0ce45d7553d820a132a644cabb046a3222a9dc4870a3554e6124824d1a9954de3108e42a3370d0c8cd55358c6254ce2a28ec4a85f0274168828a98b350bc62c5531964a13744b3552f89ba262a282c4750a4e1412a96c6a50b9954ae26591ad0989500620b940120b954a634e8b84aa4f003c43a552582d2147aa91d1150825548605f80bd069d547e2f885f30bd62a5aa8ed4810d512d96293853316c953c627794f0aa371a549ed5507874a541aa8cc4ef0b09545e2aa91faaa2b1b6c2789068aa2715142c245058a0a202aa88d4cd04f5543e36f950d8a8a1b5aa85c30906f1203640687daaa131a8436d84fb0d69541e1d08c00aa0b152425155038d4a1a449adc59526b554060b48322a9ff13744d554fd875e129aa7dc477241e129c27594f980a20f34a7bc02f04594d9e9b385a2a9eb13ac90754f380a245e2a78c3e7082153be31a8454a9db0af412954eb89021654a2054e98dc246629b3c7d726cd43de12390f6a9cf0c2c17d54e5874a0e845fc54e38fb61d6c80c54e198ea149c63154df814a044aa6ec52d0a4a316aa6dc4ed241d53662a594cea9af0e8461a54d58d4613cc85f54d389e61aeaa68c13d1d55533e31a9236a99b1dac3ed47f18fe2197a976d2ed0cbd532e11a8f8aa99308d42dd4e85866241223d0c54902d23a12203c7d90f42101aa63c80907994f8e1d2813527c616a2a62c4c9099611ac2b154c387324ceaa5dc2b1043909ce15d86cf20921dac19b94bb04e5530615d9018a97f17e41619388a97b0cdca5dc25523b152e61618aeaa96f12041f08396a96b138ca57541d866207aca0e86cea967095413a54b1857a1972a57c5f9295b0af49c453e988364fa2282d0a10a0952ae1a791d8a953524ca53c04b035d52961cc8134a4830c9c9208322a9470afc32e54a184221742a4fc6d106f952662c59498a92f1a94a4b549d856208f2a4dc3e7082d52661f39402a92f0f9c2e8549583d60d7a84dc1610332426a844d08921551f8623a87e0a92706ac0d780e7015d524600c802f0795523ea4785e50bce2a424c0c4d509b213744c0548f981217f4555548d98c6137c606548b98c6138c4d05489857a09caa43cbcf09be2ed2a42c08b003a51d2851c5272145520ea38832084730a7417f813d01c208e2a40c69d0d362e0aa3fc693258d51f636885aea8f751a41919479839a06aaa3bc2a101d20b72a3ac323064a0234a38547381160234192547185de0bc401851b9811646e2a37c20b035951b606980c105b951ae86e8710a8d306ac0d780e70415519e190860d0d21164617785910d2151963199236a8c716442c59312a8c311dc27684a0a7c318e49f0545f82a61422a2ec7cd0f120d7a9f3c47727cd516e0f2818ca75714c49d553e789da4f9aa2cc04701d202aaa2bc547014a0f0c22a5455a8aa14942978c3ea8ab310c2948c74a3c31a4c8f054538d1a0c82a28d1072155513e1cc84a6a89b17cc553544b8a7611e4250922b28930e1ca23c04f079951160499100a88718cc97954418d4a1a42a1fd43f188614dc523543f8a5e14c4516543d8a7611e4a1dc05127730134253520582a6481262ccc5b0a5230d2518c637277128be51785250a5628c2517cc590a6228baa1cc63f056a19aaa1bc6270f99229645287d8a86314d4a1850c78a96431aa1ac625074a4a8aa19c4d30742123aa18c5270a5a28f2a17c5270a6630faa16c7d50f1550ae1d29224a853039c05554278d461a42a12c5430af5508e15a863f0cd138fe71f87d8a84314cc3f950ff8b121a6c87f541f85763e82898d1310cdd50763c8911aa5471a5c95141518f721cbc0a8541b8d4a0f9c262541989f642faa03c69b280d505e02480b2a73b14fc9ce54158db21992a09d03304f1504604988110f5a10f250fd4112826287c2978a30a82714c429b8c2aa82314cc29685351445503e02480aca607079c4074e578bb24c0a1adc7450f22079c19983270642054c19b910106b6024415a828a9c7f1edc24a4dad9c7e395c0c08daca81b079c896540b88d219aaa04c48702e2146aa03c5d90d5550163128728a45f48bc24a54038d4a172aa00c411008a105a9e8c32103a605d26e7c0a70515371e04080831b9e371c9e880830102245412285b91b7d4ffe8b084cca7fb17f42f28abea7f7079c0f189a4a7f31a942ea53afa75e281a9fbc0d1069d421e2b590870d5147c62a383c323e14fd619c93baa7e7003c46a53f1801e234a9edc61f27b54fbe26a91ed0d5d4fb63408508a7d71204018512da25a42aa9f4c1530f3947b62a587fb0f6247b29f3c6a309894f9624993e38f6e1f62820d0410f39026601c8098872b0e541c385aea7c30edc97953df83a2040c0ba53dd8bd619729edc5eb27b31f349ebc7fb0d5d4f462c593d0a7ab08f42e753d38d4613cc26253d18d42172a9e7c03105e24f362418690a14711d43ce90a3091d4f2e91287faa7931b4c33753c7821e1ab29e2d0a10f394f0e067820aa783421c35753bf80a211529dec3b908a94eee8889026a7730b4c9a953b78c3e1b3a9dac2c324694ece1d09284a7631fec35453af83ca25e29d6c00f1081231600788c4a757079c0c6400d85260032983c4e3260d)))) (q (q (ReplayFast.packedGroup 6 0xbe471155d7849633fa956d2ad0d51575617383390605574e8f1826328a5478e31891e2a7570ccc9d5559b8276574aac5c54f2b15549629f959aa7e318ac9f851c78152471aa18c53f2a494bf637192fc945f50c451752f58c5e4bd28e7c0db239d475629791d48fcf14e43f3553b8a7e54ea91fc53b247d113e177832082670164099444d889e1b5422655d3836e04c2ae8c043217950de34a9436a53f1a5494f42d185a20b2c06a55cf8a521baaae6c04f210604aaae5c7d30b51444688886aaa14f14ac23a810f0922429c86155c9854e4a42736c1e70a6215aa6bcce6d1af204f475b55c78096013c0d4546f81160224a3755c58116023c28f55c3a1da112aae0c4cb2b7f5624264464d87da1934a0155bd8d0e1a240855485818603141a79484ab77039405755b98b1e0ecc2d7400d81ba0032adbc1470276346aadac5c70d2156ce0ff8e18ab6311d42495233a8e248ca0d3c229034d48ce2a49233006156be05f93c2ab5b07241a55587ab0e2fcaad5c1cd0351565625b838eab1f00c40b29474aaf705940855579845655e2859c195130300140e69240834f069c2688981216618cca878be1034d3b7e32595970cd51f9e2aa924a834f069c319950e8d331afc3608ba2834f1a643f38981034e049c0d781b103923b7c4c081a70fce049ca2191b92af656541e0958eab2b510c253959388fa411aac7c127288606c48dc90472afe566c3b1842eaaf756948235443876611ec25353f18c8e185234cc981034e1a649f8958f2886191cabd822b044a4824ad28d24ab1f1f9c5f98b3f15a20aec6148981034e32842f4958f0c66115415d83b109fa3f04717905307de41eaac7d5931f7d4f3635293ccaaf7163431986470c2a40f4a96555d81160234193548f8392082aa37c0b9018651ba851d55d18c614cc6214699ab2a55ec2c68981034e18cc9f986990b5e08ac112957f0732349420d90ed023a566c27e81af02a6563c83d8c0d2146304234cd3f3130218cc2c681a705d2569411585af044a0e646929189011a00c440483890d32549485587fb0f6213f4a47900e9a4b023c69255a98ac6461cad3c1db064556960b2811d035d568e2968ab0ab4314b42b6559f8172031416c559d81de082aacdc11d02ce06baaccc5fd0bca2b2aa9dc1672a7538be0698e2eab2b26043f381a70c661634ac99597213a0b6405c80bb08a2109c0d695950361565e15082a70c29565607e9046ab27163431986d70cc648c49045591854209a2ac7c04500f526064c086d307a5523ea478135182217f455955578576094a4c0c5490a96555c4c050e5819e4392ac6c32b15d1555e3f39557054a548416c55578fce0ba4002819d29cd54362c68633213701442d74e2f81820b623f3c6330dc254343708633236e1b8431986d7034e18cc3f381fb03ea38bc169828b0dc20b4c96a825d21364fcc06a55538c663a66370866e9c5f38bc3f3819903463a64991c2e905f5426e31986492816482274cc36300091f9e11487e71c5f152c4c0c6330b1a48c4abf482983a60d2a3f3c53f0dc2069c41484d12aae260471791892412192474c830d05d21f9c37081a9063a231484d48298a7e1b840d384fd045601ec7179189241219244148e9985f20de41be83451bb60b5c890913c9053023437081a902c2059418e909b001e04e439c88289c5f16342a58633246134961c380308e7334947288d11028238ba098c0f50261069e0d387390dc218ccaa9822900921b843198e990dad25c626a89709d331b842a580af017e02f4074835106f5069e39c86e10c660ba48fa81a7033e0bec99180049a4b351c69281471d31351e09d813d1a8d562e22d8ff687270e4c21754e186625382ac4c46b07dd1cae7ac8d9d1f823b543958f8cab0f2ec419c8b86a7b31a4c9ec47398e72561631991a6aaff1634abf541f884a112a45bc4fd099921762a5842708951ce642e83b30782152439c86332a1e012c04482290f4a02eca388127116e411a919c11f116f0594a3d485da4662174323920890bb48cc39c86332a1e4c2404482292412192c174911306160bec08e819b09fa0014ac29311208e41ec43a885d283e22daac2c3b12a421e92ac1c5e7160956063148aa6aaff0894ab5557d865a0cc45c85579a08e559cabc557b8c8e19a2abcc11d05f555de314827aaaeb308c2f38a9aaae70e14ab3557194e229fc19c8a8caad718ccab59208a9c30aec13854dda9ba5382ab7cab1026a2aca39cc04b011208a439c80e9015e0b641d880cb2ace411c08e94e6aadb12ac259906a8e7308a402580890c6619a433786d32ada48cc1c3844508d21e9439c80bb024e411c0b39492aadb18cc1148669044a16acab5c6190c9609a2ab4c11d0061559e17582ed00614b1e3499481258d12be25d84af0d21551623f9544aacb3eb46c382471ef9558e23786688003016400055618cee123aaafc52f0ad9552eaa59468aabb14b42978c34aab70ce419593baaab335eca46cfa5048e3dc29b4cf3f1af63ae47e38fa526d23dc2a43c549204600c408f84a297c3555c4c0948c977b521c5de8bd509a62f82a43d48709b213545db5557985231cc2698c8eaaab3f147d183551e79554e0d286d6aaa302a4444554f96ea2e8480f8bd6aa9b0cac18b55398a8a48b207fc0ff02021a427b1d5391ec6092c6b1554b839e) (ReplayFast.packedGroup 6 0x1ba41eb489d90d60314061834f049a092c00e80c7017258e404788b51eee3dd47b2850107fa0b84a6a88c8912b0314061834f011a022c7af8f7b116a3bc2438c01d0186031c05c80c52c7221ac43892df0d6d21c606280b90db20b84a46887090d7219c44e485f90be21aa434c531065e1b040f3945c90bf023496689050bba17bc48893f112350ca696683289097350c2da8d38908f06146e8484390ce225a3cbcdd71b4d0e0641d884b0bd2210a194d1a90702217c3cb80c5004e08fc061808d0116352c69587ff0d1a4d446a7832911691ffe06380c5011e023442347978b6a245a1c0c0c50186023404583810f2e1a249a84797a30a031496c438190be249c95587970702348a3cbcd83011a1e5c6af830f011634ca3cbc3db1c3e031c01480c3003a023c00a808b0f2e453c369853d22aa51d41e8934b11511e5e70f808f00520054046808b2a1214e41e7851f0d1e4d2c19488a887b7031c06195150ac50e064348d831b3216c40478029002a0234045845f112a34c46ae830f0f2e0f741ed838107e236249f383ce8f2f022c0478d3101121e5c39987ff24e922562d8808b1a66140420f48698d42031c062808f011a009c35b86d10db2465c9ea4867811a022c8b9485f90be249c35088670d6e1b448ca48678d4203140468027011608f42e8868d10ce0c9c41f4867818a009c11e8d53011634bc0468d5b018600941938139068e34846c0830f2275217e43388fd10d222542ee85db29aa217a44ac0c5004e219411f8d53046a2252434c90d0bba175c434490d9202178c43248fd920a177443548cf88fe1482433c91110ce23f42fa85ef119e53544865693a1da1142b48c6390b5d5a3e31b9236ad1b00b42428dfb2b6e1462501cbcf0a62280ab45ca410a6231d2b44d68504be520ab43c3af283d5a16018817128e94e5e9cb828aad0705c42175681a6460134b0b567f866a14c43e653dd8c3e4f72a66c62704f653342d3567d8dda0df2b3dc2b30c2959e62349132a07340e42d256778aaa15eab3ac4230c254a1630f9284ace718fc8f1567183fe15fab37c1c3026159b62c492b8acd71a74888566988da199262fcc5f09c626724d3c4d509ba269ab33c4d509ba26a2ae4d5c90cc959961f684ccacc718c4b30c5930c29585e13182670459532634f94c8a8cf16bc1798051044a1a4440484870061199eb0b82a30ccd3dc67b88eb905fe3f1a2c1c31f0b06519ab2fc2c32cbb0ce4b2dc6c106564122b2cd53d2a55595e157821ca6c337ec9b08518acab48949d8565384be0c9a8bdc01922f5594602380b2ac9f08a416d55c988de5722976d2ed0b515786214939eab4f0754ad34e9b88fe0e4a0e0c2352bc106f60de81b503823a6a02bc05500ad3db6070964e8537297c1618b20852f0a6c14b828f1ed9593e0718d4480af015c02d8d20ac9b037c797423b830e00e406d80950c5208eab04c5390a8a05d2addc5492c1100fe01f95baac971f142a084e9009e1282b24c69d2589591e3188263064a0c8434681071f6a18629f8c59327e159162a484a6a71f11dc9c756438c8e4732785c1b5037606e47855641830e05fc6df4e51810a020c77d4e4b8d3e08d4aea4e3da03e0ce437c4e39873e1e6a719c6970a6a1f326d3ce391b4d36867198da09b5736ac71e81811ca138e672581811c7138ce71981811c813276b1f8c9c9dcf061c0c28ee6993b32745618acd0bae2b2293cd2790cbd58feb1e963f1582177c55f563f8bb217ac563563d8bce17cc2fc8c90993b327464b85e3192532762ee85ef193958ee2fa8c96ac734b6406a532b848e379a75bd32b029a050475b56378a821612b1ac0290799087e10f8268ac67119c28a8736ac63074c18e91bcac5f1d2c38e811aa007119c39b4fb789fe05d2744d003049a3eda69ac21f2129345668a8d3502823a22001c24b0b6a000ab16c03500dd34560a681431a2958a6311861f160557c600b962886270b9c18955b783aa05ca683d5f12b6e341ab15c08501063702b14c02d0799589e318953885531b6c2c2421984320aa411e562581f643c409c5623a1de010c05f905cac43033c09c5469a8d2072c0d5561f81d6082a89bd13717c625f40f28a0ea26f44dc52381e3135544de0f581e7127d4146153913720a115a62318568abdf18b4af7561d80ae0164183561b8bb216f2b0cc4291bf5585e1588242ac2b466c8ec913d06ed584e26e853528fd534e35194d2a727150436f9392ac2314d40878494a54317ac30f8695254219d43399092ac1f14fc91b415182a21252b06c467085d2cae347868909912c6e093922a92bb2c6c4af84d512b925965918b2b09ae259258dc4e309ba2c6ab05c5930b99582681184a0ac0f10b428c56058906132ab01c32f0f99580616995ff8dc20dea880c2e70a620cbc88083390e761dbc18955fd80a23492afdc63723e952360328f63291957e602f9475020600c2afbc5b90b663f3aafac1c902e5439e0e690e6abe7066c0ba43d788b20e0c1eb471b806e1c6aaf8c14702823892af7c58d0c294dbe29d936eabdb164c8f155eb82d257a63478322abcf14bc3e655e58836184aaf1c52f0ad157861738302abbf0eec99d510789be441c86254518a5a1354a285279a4f21aaaaeec13d02763522aedc53523c1575e02f805d2bae38c2aecc06100be017468c8e8f028e)) (q (ReplayFast.packedGroup 6 0x98c80193e9064d44661cc85a8a1e744640d450d78be216a2857c331286d427e376866ea0a7005c08e9492a00718c413186189fcb0d941a74f83a5ea0ebc7bdc0310b36099c7bbc42923553dd60189023075e59127b1c0bb218e57f42284f5f8da63d76368844a8a0b1afc34b85049eb718f4aa84f3585664a4a78fc0e9009202bc3a7854b222647d416e4f1181fa57ca780c6d303613bc60e995aa9ddf194c23486189ddb108c31791cc9dd711143d24ee984fa0b6a76fc50d02e938de1508e368f47011482e476d8f461db2758c1bb2531172608381090b87170c2e486908b831704ada4eaf8aaa0d2a71ec32b1c7939f62c9860f0b9939e636a866e9c6f09f416e4e218dbe19bc36a92128533021414c87129c2720249314ddf817e03043294dd785424c72480c2b3120137368a084ce9b7f3fbc1fb8d969b5701340954da78c4e189458c4c5d89ba138c62e4d8997da2eb419c8b829b032e045f48339175135ce25b84ad0d21357e57d8add06722ba23a3c96d0e8e25f269ecf3d1a7a05147494d5d8b12586a6adc145029605347104965888246c24aec95d12c9352e2a5844a9a5f3ac46b94d2b9cfa10d46d44d2180a20f42682c3330a623e6a679c16f000933be3508afd8c8e582a542c32703a60c824e4c9c9150a33cc1248cee950b092c1268dde939337f49958cfc92373d8caac4911a26e2412486c1d50a1a05da482cf1f263e3522434c8f110d12406346860d26a123f634883190c3123c647881eb03ca2702478ca8503c62722434c94b128a079c49448598ac64abc06a4735a62e1cd468982471cbd1d3608381728e6b21641248d048e17052c675456b96ea2e8419c8bd6860318a413c41b38c563b7a03ec6d900fa41a20adcbbf06660cac4fa41578d822e5203ec62b122201f207cc62515f901f631580f9234e134403e854f0d4613b40ad8157182a3034608898b29b2287408790c9215e4afa0abcc0d02ae300c1d28c1c82af262c36c81570d6d056e03e88d900fa13b407c908b0ac218ac36c866f0cca192415a913127e6035416a909903665484002960f02b62efa0ecc3310666275a0d9c62b0a1a48da0adcc15181a2c2c6018b95143a1a5c314886881f318ac48886d90732134403e854f01f21a8c35b84ed1316055e60a8c0d1822537409a87b10f8e15ac0f58309177d03e6315923711fa18ac36c93f3093214f41e486a30b1a519c35b407d8db218ac337873500fa1b6431586650c8e24140ad815703b606cc07c83fd1b0619bc1518d550b6a0bfc5c141578db218ac332890502b619bc486873511fa192489893f309da035407486a302ad06ce0d986d9120a056c07c83fd1a4506ce36c862b0cde24140ad84b51219055e48086b681f34fcc31586d90cca1924898866f0c8e24140ad890d0e6a23f49488d9b1eaa3f6448d906720ca06cc0ec81d51fce3b4c78c830101f2386c02588f081f303e40a080df006a06040ab809504d643cc86b430185fe199c7c5415781f21c24382870b0e4e1cc43a690e90602055a48dc6d90c5619bc332890502b624347ec86b127e6192439a88fd017a03a42768900922315bc91b47358db224140ad873526963fcc1fb8d9a921b41ec0768079008a24341fc83f51fdd24367f983f3201d241625884bf0d69240602889010b1a519c36b856f21f924061e483cf070e418c7d3856291fb005401492cd09da0f3a0adc15b200123c6889862b2c0246c422480ae8e6b18ac36c90530cdd056e31586d90cde414c0ad407d81da01f20add07b1b1e4fcc31586d90cca1924898866f003a4a4432391511e9a037c36b84990ade0a8c7c1824b02b6158c6ed81b303b23f949a28ecc82b723c406f84ff0a7e14f4286908307923c448c481b500a21d3c9458e13061a00d40c0815b0e6a1bfc0368147025639e2478c4410a16400a473c1e72185237623b944091b71da413b48c9811e02348c048658a5e3ffa00ed2cd003a219245dc475021e124245ad027213e407a456c015004e08b200ed2cd011a4fc400e48a98dbe494244ecdcd1b55225627a921291230eec9c747ff811a557434693f10ffd223644688dd0a4a236a446c5290a5e23c2438c4f5270d0076964801c90d71b844454865803a21ac43285f9120121ae780801d803a249a42dc6350cc9007600a8025003a031c014885b004e4c4c8aa80c5011a023c36894d50ca6185a42fc6d328dd216e37492b290b3092c1268e5890af0c24972483b8a721b5a374c6312329172e31e904287b71a2434685ca87af188c93e43818112023495d43299e6a0504757420987fa454200ec32910be0074104886710b1082600e886b10e2082441d885710b60314061830d06720d1c1c082f91c6d0e0606180b90405082617c8089011606a406180b9041615148dc401d90ce21ac06280c3003a031c05c963907ae1a8c1049185122d08261ed8e1f25560314061834f003a031c05c9639011e009400a808b0b6217a4374851f0da614e429f820922aa223445483810256239a374c68b0ffd0f5e00e808f004e022c1eb85210d1640a43ff43d790d6007406180c701720314b1c824b112a0d3c047808d01160f5c7748f5d1eb6140445688bb067222421ebc86b003a030c06380b9018a58e412588952556022c1a7879500aa023c044807f113a3bbc7768dbf1dd6116c1fe80d90532) (q (ReplayFast.packedGroup 6 0x3f4c2188f5b23923c0cb7e8e6b01ee05fc8d681111fae1c643c9841cae0b5c0c25c8fd4ae070fec2008fcd2ae63f22b7fce6b27aa5bfc6bb5701828e5bf2487c3f11cd601ec6bb890f2dff051c71396fd8272072c79d490f87e201ec6bb8037121e046c08b817d01ea03dc75a91c91e05243e13583f100f635dc01b871d0e3e1c2438096ff1e76243c70180d9012a05f40c295f51e05243e1f8807b1aee0a0c7d096fd121d5bfe38f87010e3a1c2413583f100f635dc01b80df239e01b470182831f425bf61268fd8a7571b7c2a1866f08a203a442451ffa75614c48ff56fb8a660e9471f92d890931144424844aadf35be4624862916615be63138625162d5bde31f933ca14f079426b90a6a1631a5430f96028f670ce48588e4a8eeb5b843ba8e4a8a0b11d40aa86c10a0a1ecc2b390c28ef70ce43bd96e090b7191c42d56f5876e469ab1ac0152c695bce34d85e70d5550ce52384d514754d962f893652865286650c85e713855bc6234842eaddf091c1104cff828633fab76c6210c3e312ab75c25d0c2d5626ac49348add32fc45a996491519473632891ccadbb5b7450756e788ee4932981c53126055b9619c880eadc7328c56882c317e55b8619c8312adbf28ec2988c62adbb0ce44f84f579caa340c1268e449e5f3954615d5dd1d392fe679786571ead280e50185350a5a28124c7cc710a5a32324c6c98f18562fd4270898c931f263c5fc84d712fd263e26984db131d5b6e4c8861f13295b663088690935326a44bd81e712755b5e9be851ead1b041c0bc51a18a8e4682a51c623294550ae312942a9177149c45d54338a5a50cab38c4252d19357634d8d5ca3a314c48e8400d837e0032b26c6e32ce1592e31e90a8a8ef09fca3b50b9850242e2a7ec54729f958b6070964caa230364b1650e7854a439a90cc4eb243152160149484a82b18d4a0a51e98a7647a20d0c1a12a2155460ca9550a34f18b48d356438c56590ab15c0812c55074623b964a82f707440bd55d180ba5742ad4c4672b5155063159540a95f18a4a575445866251129f1c62527c552d631194b49a8f04fc6a35485802a5212a0fc53d283d54662a19518887714bc21d54638b1e518a9fec5f127f94e66309861908da4e6285ec04d21793d762a18f5d0b095b560258387088a0f3288bc1d324d93b7e0ea80fd033a3b7a7fec3690dad36fe0a1911687e73ff46df83fb07e6362a7fecffd1fd610046c754258dbe5092121c2af0485595629783a509aa59529e0c4e32782432297dc7d30d2614bc97d86250cf21f329e5d3cb0d5d34160f38d04ad5713b4b5556d38d4613b435a56d18c6e46dab67c69f0381373e31e831f1b9e51c2b66c6e105ae0f4ab65c549271d101e71c839f080d5b2615890eea85b4e34a16911aad8f188432d56c58d2e1ecaa89c6e32a2549ee93d86aaa85714cca154c5f8d2e317ab61c3e70d4a11dc26256718a8a59c2b60c58929911bae19a86230dd5522623c943d22f13ade3708eb6a067188ca444f4187920f3c02590629d7731fc0aa8a5286530ca46b84d7d9e823aec0a08d7c84f70cd40498537206609eab5fc6950d2e301ab5ec6a32d773a6c34856b98c5259fab5bc58d034e5ad61db933aad67186430996b1855a194aae4d5c90cdd131e23c87c509d215548e08387098e45842be54418b165102790c4cb01f654aa750c21904860abc1904d4d9e423a840a08d4cad5f08648ec8327055e074c1a756ad85863e92ac9c47b2b255aae23b920f0942013c1e6802d070a54aab54c62f20851fc60f387f08ee31b041738770ad4f3ddc3459618abff4264aff56a5a0124602b51c5ed0bd630a2b50c6e12475198633186610dad4d8623c842926c2129aa85c6dd2a15274e4f989d50656274a4f9c331065a27cab4fc335065e2b9aab9c0632ae548be34b922ea6fb05cc0bc81d50a3108869be8221153d5a7600c802b0255468e05f91a2844308849be839d15254d6e091811d26b55a6e0279190a6fb4df4110569981ce02c2b4bc429267a422c7d3868d00964642b01c6c12c055a568278412ac73075c1578346ac370ce45df560b891a046a20ec45b083957ce0d6804703551d860268049035d095e107876104ad56d637586790b414fae08093eaab57156c2be50c3865e47fc861555981fa05d2aa8c0fd039205d2a88c0e72937011c056548d84522c9aa37c2bf05762b3aa33c487090a411aa09c6df24755046ab38690957f2afc2eb85e115252afe54a85ed157d4cf6317933ca767187c9d953e9805e09a41569326a7cf166c7bb53d5808601ea9a2d5110b454cae360832f28fd40be31a86df205d4c7e19c81e32cd54c762fc92c50586447a98bc759049d4b9632395eca5bf1b8431b82d30cdd464e3259192a5b30e943cd52c987861bf295dc679207517562c9801b0032175411e821901a649da94cc6d308a94a4e33b86730a6a1eca947c5932a5949f6277949a861f3f1c7cc830f1e0d49d61f387f4a4c71a745bb4c5f8a6a317a928c3e709de133262fc10f0f65269e4d38c5ea353023c233928e9c4f3ad4735813d1aed35e6642861f191934266bc8d091c4e052c68e4d09828a04fc6844eb785a60dda69eceb71a79465e19a86292821461619a8629012614dca09517382ca414a8a8c63f2bdd4506316826725de469a89dcf8d05fe3b52898c6850d12) (ReplayFast.packedGroup 6 0x199c11a8d58a0f3177480c503d8a9212a237bc6850d0e13e48fc45918b224f3a0e0c33903821bdcb79400d830200322bfc6e30afd3096612951f270230642fe8ac0984b40f4612963b159940f69bf93810bde2a62808d1a72c2d372604080871b9140162fc96ac9fb72cf47ebc2bb17e137f67998dfd03023bfa7d0c2bb05862cea633c6950d2e319a7cec0850102021c6f84f9585860afc4de4f8f8c6e456a78fc4f50a8212a2781c5210a99141619785049dcb0a2c767c6d10b093afe3488ebd890e12140184e6b89aa2ab26dccdb91d9d071631e820c837b04b40db81bd038a3b923fbcebd0fee3afa713cacd14d20afc5454cdd8a721b6cb3b4cdb8b0a073c2bd4c458b1a27ce8e696b2921f548c9094829a00611a48f1474d8d822ec2204c40921d91c7e318859b04c21852380c2632295159e349910c8ac305c42afc48702151076046939a8637074c18d874c87372ff461783a118890dfeb6e89fc868f0d1c4e785d913950d1e2ee85f3149906d60da83ef21da185c36a855e851f5624830426d8376071474e425784ae3d5212cc2211f95095e2b3900e843b05b42b0924a808b01141e841cb88fe13220dac599085a186a097d0051f1d03de7ce8e1b04da3efa056d0110cae3ef203dcc7309ae323a02cc34928e24902008ce6b043a4c8c05691c91e0603dc04182fb25560bb403d8fa10e9e4a2c8848e031f2a3dbc1078059002204e4083c0cf017a075c0e591af21c9004601c82ed00be09ac113956706fe004438491cf2df901ee17d82ed015a01ec87d8fc280f70bec1768e6b043a4c8c05691c91e0601ec0da8e03030a00347ca9621251101ee17d82ed043a4c8c05691c91e0639ac113807b027202f40e5905d1e761fbc6bb40ad843a4c8c7358eb5015a041c04480e7025e3e8417d8049036a503c346821504d60a041448fd71f2a3c0c03a8d771c4e096412b8f6f047a0ac430a4259851e3f0c8668f6f041e436c12c86fa825f041c10e874e820f39ac7018039015a3ad407a821d2646041c13582fb05da57d47818185025e3e8406e8346825f02b410e9323020e0bec17695f51e0609ac75a827d221210747ca8f6f21ce095c7e141079cd6380c01c80ad1d6a03d410e9323020e3e848848f6f083a439c7e1812f0e4a437408881851e0607241cd441d8dda389a083ce6b1c0600e40568eb5043a4c8c15a8107042640f494490951ede02fc0678fc305fe1c0478181850e3e107410286e306ed1c7e07a917721d11c0610e839ba38a0bea083ce031cd602b410e93231f2a0e6c0c28f032bea041c17d441da1f2389a1cdc26d01ba39ac01c8eb501ea0d1e04a87090e3a044483e8e26836b087402481b5015502b67358eb51e7604ec10e932305f61a3c34483471c06022402481b50e9e02b47d08fd701c63c0c0bf80751aee00dc494839b048e5bfc7e14347836e04ec07a8cdb19ba00e40c380db0222437c1cd871d06a61c243a58095012e08ec0f8826b13e614bc20e9048843b4c8c735817d068e0bec79d82ed0e3e3ad409d821d1c061c0401c80db07363f0a10ec07504391c7e10e8347264601d4373c90f035108761a38f3b02fa39ac6bb8037028e037c10e8fc307361b9c75a439b837203d408890df0e320d543918fa1025e44247b7421d868e3cec7358d77028e0bec17693230e0208741cd4701835206c429f882887374c8c1a44347a0fa0e6a10ec1b5043a3e848668f6f05f60bb4991804901125c0479d837d01c61b4436981ab0f3220a40e98f9506a2083c06582b32ace3f6c1a3826b20f23f621a3c049237e02bc1d884251a9508760248283054a46fc05786391e3d06d69918e6b017e02f407480e701ca3e8479d8d77006e051c0da817d05f61a3c344821d1ede43dc1a88fc2836b039c79d8e6b01ca35dc0a3803701d23e8406b9323068e3ad48e48f0301ee05fc0da811121be1c7c1a983550e023f0c86d96391edd0d1e0738f3b1cd603946bb8147006e03a47d080d7017a02fc0db8e6b01ea4c8c17d91c51e0605fc86f835306aa0d1c7e14fd78e9a5a34064853d2ce2559a398c3a9283d0e6e6bb839b0dcf470c7eb439b9cd635dc01b817d26463ad471380f507365c040888f030e321c7c39187310e021b9c7b7912721b63f0c8918fa08dcf433410c8fc3233a3e521cdce6b006e05f407a81110e3e1c0438e87090e32015417d86890d1e4c8c04581971c06020406c9511012a025c135841d26be3e847e4928b22120e6c7ca86e71edd5c0617d82ed02fa39ac0fa81391d6a03d4b818f03032e380c01c81110e321c7c391870120fa35dcb80966f1f855c0eb81907d1aed5c0e73580f502fa00dc08887190e3e1c8c39887012e023f0c893919d1ede08647ca570186ce3e8486d96ffa19a3dba7ebc2fb05da39acb8093232556017c7358f0301ee020c01b805505f60bb410a817d02221c647eb80d901c2380c7d0804922124a2c0188f6f1f2a0dfc3734fd79cd600dc0be8f0301ee044438f870125560bec0378fd71faa4d7c7e483f709723f329afc0512ae64d7c7e64fd788025c0c0288fc8921f4c540bd441d81ea037401c81110e321c743918709012a09b47ca903d1a6a3dbc0978fc280f70fc4113841d00f635da20ec00f05f6089c99192ab2ace0dfc17683f12dfe088c4878489045239ac01b97051f9a0fdc7e48d250792))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c00f805304964db4462881e80a70184792401f806e448426891c911f20fc406f814710662074412806f0a62078434e86fb0dfe422439181311a72209440d806300be014c118871308be3b32009c3690196017c00f8013025602ec8e480c9040a018402e8d0f1cb60334352881f1c5a4c62066d1c9003e004c09580bb019208149b1824b00c6018472a95d70ba24c92065c0cb23920334064856308fe0da447c80bb040a0ba446984b30d22248c428801f002604ac2a7883703ca4f042f385f3263223a42c5882a81974724064836901960d4442288b1003e0da400991c9025602ec0648205004246c472388369163153c0648369239223e405d806100ba08144288923106e079499093c0908b008406580c901761b44315863105ba08141bd4369906e23b445091c911f214b449184e306d2077c81388030f9615b21b4c8a1116220dc01080cb0176018402e891b108a0da47fe828524760b72422c05f00c201746a683291ee20bfc42248b1a392234c26888f900c6018441b88b126c6248c45088ed204e14b440187cb1a3a342431f93f9122608d42b6806100ba34e40a08d549a73018402f8ea29a3b4db4aa14d09a04e1fe43b988010fba1d643fd852d0d3a4d8c03180611a1208d49b589129a131ec4031805f1a3a532448986a5099e11cc68484909a3b018402e867d0cfe1244183813b027a34e2684c06100be094409e81471d1d30ae31886149163472447c88d309a220dc06680c90a9e158c2558c2b124622c44504c2b80420ba40b49431064e484c304891986ca1b5a458c69d11da14b4a28902710061f2c010805f00ba22c448c91f523622474af182f911be341c92d82bd11092466360861d0da251fc19688850b96578c46f48eb8c6a47d21a0c2e704620d0418148d380be017448c8837239223e446984e309ae23aa48ccd3d106d242e002957e9207137408796fa91ff0af493c48d380be017417c8738908b092c68e482b908a20aa468c7d50e7d232e2ee9346917b14e4a0948758a9e4322427c53b243d2106369866a804753447334021906e21b4684800f0196032405d806100ba004c010802305b2242c17c822d0e6a21044658203109e151443a93bb1d26234c2fc88d10dbe222a43ac8cb109e21b4011800f117a0aec74988749197017405d80cb10da008c16c80611a120be439a883700be2414683813b29760924aec484f909e3424011805d0176032c16c8021002608b448580630aee49bc20a85ad0dad213e420805d0176032c436802305b201840108d0905f21cd4009822d106e003c45e805f11a6549c15d8d07277624142fc926f07a62342420c0230176032c16c951512150f4684784f70d0e4e1a011c8370196240c43680c924ca4eb41e89319118a008c1148841119621142f9884f021e23aa465c8410196240c0649265275a08a402f883700ba0f449af8739001e23fc27588ca91ff20dc065890310da032493293ad07a24c6446285f31245231602f805d1855210699680cb120621b406488ff24ca4eb41e880232632535442040238196240c06488ff24ca0f4405d8dd7222618dc00f80230352583ca55834a87a30be46844023918a4eb40658903019223fc9328637106e018c02f805d0046004c9af925b04521ce48898f01236e0f4420a84fc918b23fc31b950f11fe240c817863711524eb4065886d01924994031805d0046007c009812b26322464420c837001e210408788c4a75b22f441b81eb11f2078c47f863700c6017401180131152543c81793ad1233105411483d0920723fc31b915b121523fe41b886d1a12003c06580c90176018c030805d05c218c448188d104520be447f87351216529c48c85f3297624141018545082e49bc36b54bb80be017409d81471a4d529e06580bb05c2242c00788d100c6017427d8416a83f24140c389c8921720dc43688bd019202ec030805d11f2082c0f58904920718c411488bd10da0b0c030805d019602ec17088371a12032402f82f90e6a341c48593bb120a17e410582032a72240a485c05d019621b405d82e100c21cd441b800f0192017c683890504164eec2f785dd0be62344485950912314eee02f805d1ade04f4756539b89fe10ba474c82f021e23a29c0c63b236d4dfe0f193baa6bf017c02e8d5b1a2e04fc68153438c621b5a960c6bf2b9d3e467c8835ca4871894b2a51f986565b82749c06300ba105a684c8371a1223b48fc805d00be3a4c00f8d090026391c095810d117a032c0649243069e0ca2921c33711421a7419c86ad116223cc909c2e92a013a4e7498922a3f3032405d820b27e64726031805d09de105a684d3f3019202ec02f805d2392082c10184f5024e34228e4d3f300be01742758d3ca0af049c96096449d2722f406580c90176018402f805d069e4fcc82b88f9114220dc10581eb1a9a0ca417f8e92a35f585c8ec5105a20a4af28cec5410af545de2959602a2974cf43459202a24f16242eb85a0912b150444a507f8d1e41fc75e5123809e529a18fc26324160c9434681db100e478a10fc691063e087a649c32d065e278a561cac32246324c2fa8c20a24717a42ee8c1a95872a6456185db159144366cd934320010f6e34686890d1e1744a5d83daa1f301448df50f7865a0cbc4eb50e9a5be3092873c3b72d21436e1dd84f90d6a1b4436992428ccf) (ReplayFast.packedGroup 6 0x1e860ab86bf1822011c2e2853b0c5647d45df8c1d0d8e0cdc18e88a9246e4fc460a8c2918461764983898a8e83055c00286bf1822171429d936f02ae011c31591f50dde0c9c34693a30c291bbe9b781db0a7618ac8fa8265069d171602386bf18221bbc2149643184614f460e862b21160e642e2923718522f8440f45c58d7e304491486ee8b07003cb0c8171240610a4315831d2d4a185c832809b1f4d144e1319453200510fe0498cae808f003c0ab86bf18221d0421f84790a76011c0c888d90a26160c216851528e9160e00784790a7616340c887a12312482428f826704ca160c23781710062194c2e283b3072d1e8600781690f4210b4a3a47c985de099c1904191878e4ee2023c6bf182210fc23c874111b2055c60e87c90852480cb0c87a102a605c4b238a1d106e02440c888f31036011c9644837801e3e0c1e192f48f931f2441b8c030d7e304421f853b08f21d040ab9647143a2c2c0498cb301664b9c02384a6906f1afc60887412426055a3e4cc27183a1afc608843f0a7611e428c944b09da23520c8cc272d461afc608843f0a7611e436286c30cf21b1c46284d1245612840868399032223442d045138d7e304421f853b0e8223640ab940923b250f441b443f801e1afc60888d902ae144c2c6843f085246ac133908b078a0ec475e803102e2586221fc5130e82055c601843f0f92591c50e8b0b0126505c65947c98b1a18b435f8c1102ae48c4476443f8f9210fa289c7410d7e30440ab86ef11d2228428980049143055c35f8c110f921bbc6138c1d11d222843a0842911da591c47986852c3218bc8ec85832d2d23ceb0c842923564cf4132821f08de1a8432948edabd650c2450cc2917c22282474c62f0d7e3044214853d11b2055ca0492030d1646ac13388332116012c7d347c98d7e30442aa8c270f921afc608853911d10b7eacb80e905bd23a635f8c1111b222c40ab86bf1822502428c8885885a20ae00788d9208d1f2635f8c11183a1f24214862f240612147a0908a8f9330344158c030ce619e461496a325064b623a0c00f0d7e304446c81570f9223cc44284790a76237c3a0858d09da48ac250804f076651c4a1348df91f20c74b0c47418d7e3044442853b08f21f2446c8157180613b4a25922b09421e8428f810d009e0e6450e815302e2206c3a088ec910b23cc0ed88850d7e30440ab89070b1a23a429e842911f2237c99e491d88de453a474cc0d110a305448e88e919c124764428c151806241c60688f30a9e1b1433d84d12bc61f1c3d8848f12270e648d3490791e6076c44286bf1822055c377853d085218bc47c831d0a3e453c343846f2d2d23e631784291eee185c2c9918a91e71f2435f8c1102ae21b4479853b26de47a40b7831d09da512c31695ef24a6201a479c88502ae1afc608886d087f30546138c0d0dde10fc474c4d7131510fe2c68c0d18061afc60881570d8a19ec36188e90a7e28748d38399091e1ed43d5901d087e106c04988eda0062c2a474c58d0c5a1afc608923124221462436d2032bc21a2c43646ef983a303460183c90ddd221635f8c110aaa1afc60885390f921b6c44284f70af522163e4882b981a055c35f8c110db620ac50e8539245a405c3168631180630741e48b0b074a024c65796990b011f2661487c911d2221435f8555182122163e48c29110a23a660a88d389c6262a442c00f0f92134435f8c1111b2055c29c9409110a303423c91e9240610b4823944a910b1f24a978c288f93221461388d303b6153c0ab8c1518521afc608867321b222843e48c1d2bc61634601853d08524cf47bb88df88de0c748a748d3801e055c35f8c1111b2234c606853b23d250242169047184e307446ad6a319c9234e442848909fa3382417c53f105d23164508c28910b1afc60885550d7e304429c8c27110a055c46c86bf182230a44508c1d2bde0c74458851a910b003c0ab86bf182214e446c82b3110a30349b791e902de10ac30080d51d8a5482442c15711b21afc608882f1852309c24488850da2228460e858d10da22c491885189163003ca3348a18d8a1b1c95048858d8a1b1c36b862d25423072417c00f02d220bc900812320fd21b629e84291eee58c428e48518bce5302422cc0b2a0e306a41bc2671067003c75e9607006120be17481692bc21d84905949290574e7c98d86092739209600783cd2c3205c47bd481f8d8619e472b85d926092076348881b801e40220f0c22703c11bfe1d28bb48df709548a846ef874a337a1b4c62b0cd508c6860856c83c3003c9ce920104be3af2098d5ad0361033631a820c81970c740bb4021801e048cab440138dbe1992007c02100260c2400788d50042004c36e8ec8819319cc33d92ac817714d4950406f8c724562009c01310d9018e31292c080c31b4c1be405f8dc61bba009d3f31246004c29191c911f220dc45084e30d3a41143fd88030f621f2c030854f22424d8c2758d1d11da018c479853f00be2142031c4e3117604d442883990a96237c9f1890704524cec44294b51239018627185232111017e0f2856c80bb18849c44053ab961fea00fc2471d4d004e00984eb1d25004e1b491c9019202ec0659363040a004c00f805300be20cc030805d26da207c41785e71ab1017e02f805d0276348a029c05d1a89007e0098369019602ec8e480c9040a)) (q (ReplayFast.packedGroup 6 0x3044601847922321bf2603d08709453016372904286230c444124b5b843254b2415c6e322050c4603892cf024e15245b0869d172a3074613832d1616464c1cc928480e330a46128071105630640238c1d16c2309c6068a1d0d3a187caed4071984a01c41888b5b06222e54415807116c22efc5f08b570ff61f9c3be90d8862301c44158311183a309c30f804716c2303434e873f23c2300c2968c1516bb1b8c80b4311972a20ac5c48c1d184e2d846068bbf0d3a0b9c813873f0ff62014601877d0f220c441ab8255056a0afc9788b0a905720ac6144b5b97c213442aa964c905730940388c19043f1b343658c1d16c2309c60687e30d3a300c35487fb24424892038cc29184a01c460c8b610d3a5afc10f8c1c80e301c4412cb95065e2872038cc251852301460c8070843f011c6138c0d18221aa430f8527221501c6412869d0d5201c460696bf008e309c10f8c1080e31fec3df87b1008e301c607852708ea4af409a93d900e204341cc86c510552096b5f804716ba2d6c41293daa40307fca894c059852301460cd52f1819301660e8b95182230345ab87fb065a1ec436686cb244a50ac23a92bd0732043460187fb0f7e2c2c362c54b0d892d6660e96a3184d2d5e355869d16c120965ab852716b101c63fe87fb2d7e011c03887cd104a30149608bf4905720acb148c18a3fb193c32880d4971347bc5a491ef2c362e228f7cb9506722d828f3c69525714726313941ca38f538c9c651bd8a62159a8d4c05111b1466e2a4923a982f179c60b47bd8f7a14225dcc62728fd2e4e23b8f74942b286c49984e31429285e0ad8b9318362ee450b8983263e2d6a8c9c4a722a311f423d9141844e44f61118030908b0304068820280e301c44228bfaa24306c4025925c9fa705841684cfb99f6362a701ce031fa610d47e44131826206ba88bc127207a4e1c02892fea227049c99148139c0e00d406c8812a1b3054cb7050c983ae133a860c2f321f142f68e19468a10f049c843509983a651e2843c68f29cd41fe86a8174816303a40585079a71a0aec3ed875b20f110762ee9254801f003c20e4ebf801e3afa75ec00f1d7916460078590a0cf003c85e4059801e0162832c00f2731412e0079592a08f003c88b5029801e57226e7c00f1b9d408e00796a4a013003c8a04f83801e46a27bdc00f27d53dd600795029ee3003c9ad4f41801e504279ac00f2bfd3c9600791929c27003c7094ecd801e57f2751c00f1e693a4e0078f749d0f003cb444e67801e5a1272dc00f23dd216600788589caf003c9e74e47801e56ea69cc00f29050b4600782d09a4b003cb0a4d1d801e563a687c00f246534260078d2499c3003cabc4cdf801e466a65cc00f290d32d600795669967003ca384cb1801e51d2657c00f25dd329600792f897ff003c89e4bf7801e4a42583c00f24d92a56007929485ab003c16a49ff801e3a1a491c00f23cd241e007906491fb003c84c48f3801e419a476c00f208d23a6007904a81ab003c06a4031801e00c246cc00f20452356007902891a31514a0948c58666078c1af48a19036478a442c30b26452116312861f17fd20de4228fee83b307644ff833515d520ae313861f160d2096293853317ed03e631380f8903f46f428e47e38bd61b341d2873f0cea19dc452938a8f434a8c33b947e8f3718d485447418a660e9492186750cee22943cd473fa8564ec2399c3991a51055e26e81568ddf106cb2146c58152471c0d7841b28bd171629388bb021e491a1e1c7d50cfa168a18fc7710b3e04d210fc52727b506fe34e8566832307ac407415d8be6176454a4157a8564f5a038c6210c4a3062023c00f0d7e055c46c8c11008e0f0c10f807108f214ec0c8815d02e206fc21694710062099c190800f008e0f0c0ab86bf182205740b888d9043e01c429d862b08f206440df842d0062099caf7864b02de47d41a741bf801e05c429d862b08f206448c482672b7200c20aec00f02ae011c1e186bf1822236410f80710a7611e40c8851f085a51c4193800f0d7e30440ab88d9008e0f0c10f80710a7611e428f842b085a1634315819128e21a4483991f526de0c7c5858c030caa1b04133860f0dde563c0188a1d282e03cc0498ca5197232b46588461053e190c0df87e30e66057210fc00f0b1a10a48d58267043e3af41e291a6843f003c214858d2356099c2c1908b078a0ec4b42407187861afc60885c50d7e3044038853f143a300c1e1858d02ae1b142889189200609945859417043e024c35186bf182214e45f084fd19691b161e1858d008e18ac91886bf182201c429f8a1d0a72300c1e1858d008e18ac0ab90030a422c2c0499417000a23f435184b317c232d2038c3c30d7e304403885c5890a121c415407182ae0f0c60186bf182217140b8888502ae1afc6088169143a054c02383c30c5647d45df8c0d0b1a1b1428c90030a9e2c2c91b9413182a2f840f39445248a01c22e2c047078618ac2c686bf182248c428f43c38d7e304446c81570b8a11e439f908b075e0f0c412473f82ae1d043d091d9001e171435f8c110e7e10b40ab874102e22364133943d00611cfe0ab86bf18221d040b487a10b8a47a4b238b0b008e590c611854f143a054c601853b0c5647d45df8479183a1b143398679115248dc60a8c2903ce51142ec873f210e1f5426891fd0f35) (q (ReplayFast.packedGroup 6 0x18f48cf4ebb9d762eba9a5c58b18c10826104934b1b1d51166bb83fd1f9950ae3e2923307d63c8251fca3f0a522892a08c52b1871500e1858ce0a7fb043c6d453f98d3a42ac37a93f2a7eb18e485453f3891e1e829f5c5350a6628a25b7cb6f0a522d8a247c67b091d4f6e19a833314b14f5e29a852d148d4f3e1e5838520f54f26197832d13794f061ed83eb19694d3e9a78986a7770ec4b4853b981fe04aa9d8c049009a06c2630c3c12d2102ae06080aa933f599c63084e3133d4eb688a85849d9f11f44764e6b953a14dc4e349c58a66271259ac6d51d9d2ae62f38b3495574eb455c85df15562ada55cce6b15714eb62fc85e7190e135463553ab819e02f416e53838bbe2b2a60fc0ef05b92a5e9d586a727062a5c2f38c1ea75717f42fb85e5158d4e7eac08a6a9c07380c547539d951e179c5fe53998f2e0ff4674538b8dbe4a529c4c3bb234d4e1e4e8833315194dfe00e8caf1cb616ba9b8c6490e6d4db63608ba0a6d7102cb1187f49423079caaf49d793ae18a450853638c5248ba9afd40f05154d6e9ad85e70bfa26129adc9470bca253a996c0fb11d94cae44e8932a64b163c1475321ab3255d24c8c9391322024c4b0531f89c642ac40187cb03d64a6e298856c934b269426a899a99730eac65c52458c4a579a5f2c15325352aae26a8aaa95bf2f942f38a8693a7274c922832f066a2b7a98cc02f003608b2983c53718594c1659c832d17594be697792f8a5ff13ac1f29400a5f32b142f38c94a5df176460bc5f315952a4e4d385e70bb231744a6415da7fa05749fe8c1715254ab616b866ea543429c53f52958c56191c3325291920e19a2943c6d5279101061de8419008212a2941c66925164fc2937c64724db0f9c2c99402a4a73dc417d52478c6a4eaa90fc129243d491619989d2a48700840d8523383a248ca73cc6df270a39e42bd51038dbe0074814c635284a40a488148418daa2102919c3cd2dcd3a1e74392258bd617cc5674c0f8d82303a13dc62904f5487e0908030a3db047c0184f9b8a9253d2432c62110c9196632c8f9a9d0f32642fc8ac496b30ccc7194b5789023dd250bc0fd025521d61238d26905f10b4801430581460f3210fc21f143a3074613861f16c21a745ac882f008e285c60c8c1d16c2309c5ac8b57060a21d461182e90c3e1a748f6903a90eb1fec3f1c7d3250d0c1610f8a1d066a2c2c60c8305066e476a182c21f143a309c5ac8b5710061f2c3fc87730ff61ec43e98c1905d22d8460e882f1d0e262c606833516161b3434e84dd021e22ec3f184911822300c23986810d4a14f431e8691060a3b140968c1509fa21d48304e87984e30749438c22843f30641748c1d184e187c5b0869d16b220bc023821f0ace3a1c60690ff2076308c8f6c58711b93a1e2968533182a300c356c6e32d51087e6138b59183220bc5ab87fb0fa6307430f821f0a92049c2d4839926e1087e3668c2716c2262c5ab8c1d0d3a303426e87e318061ab410f8c108d5b5aa43718c150da2262c23a86ad23da0434052932306ca46ba417cc1910ce20bc5b08047183a309c50e8b59177e187c1998b57037e201429185370a6a14ac3c88c03181a3044a1e898b03c659ac89c833716163a1c31e9686a10f0ba4113920b02ca2282417cb610d3a306460e8c2716b220bc2a48c27024e4a141cc9087094d20be34e8c0d16ae20043fd8bbf290a0ba490f8c1102d2484c92081db105d487e3e9861f008e149c2b383311616089c90f80a9244a18fc2a595a51141489637993dd056a1c0290fcc03219f0e942d441e182d20ba490981e103b6490260cc0711851234e1138030904b073486782048dfb150437e477789d25b9a37ec4e90af5056e29c8ec480e32d8434e807102b61bf40238b95183a2874412877711a6305429892250dc218948d08c0291a71504a094777943a307434e86e10d26303429a877717c242ac99587fb0c3a18943d88c032152304418fc475063d1dde6068c1d2a5e2874606869d11a614d43d8898b021e12541d2877691a71fec60c86a88eef40bc601415b8dfa01c45c4877716c2056c3498047172a307450e8bbf11a6305498181e708ee18943bd8c0302a60554b0c8c1091a72efc50e869d008e234c268921f03be440c60186250a6e489660c8566a43f487c3bd51038dbe442a3bbcb610d3a440c37e815b00e22e5460e8a1d177e2f8490f96e10efe1ff43bb94072baa308c11786a515f9487e0a981550fce3042881c6fd22062d82885c5430b09440e0ad8b8911a728745df937f13151bf637e807111a64366370919a983317cc54d48d380e21bf44698b610d3a011c5ca8c1d181a2f8460a852d21561fec60792df1615303e196943691a71bf403885452d411bf65b088d30df92d760939087270d234e5ca8bbf25023054469832b27ea07ac4c546fd96c22e24038869d008e2e5460e8c0d177e0cac4688be1182a409c9fa852d0ff6077ca3f877d286e18941898b0b1806054c188c0a90a9606b2038cc29184a2d8434e80710622011c37e8c1d184e287430f8a178ace14c429b852b182a300c5ae8c108dfb2d840388b9506222e2450b86fd0ff62d5a37ec77d0626309c50e8bbf2162060cb354071984a2d8403881270a920c4437e84d1241d1bf6613869d183a011c30f86a923c21fec3e98c1d024e4a0460a85250a5e) (ReplayFast.packedGroup 6 0x8d45fe406d81c2091c164875300d94936a7b83cea21b442486683769c3700b400d812a9c1f3b341c38225079d141634b85048413082488648d59c36100c707483f90ce20fa343c68b0d0e23527e6c49d075e599a1fdcd7707f63f32056c0ad201d165e06980c120ea4b4a2cac68d0b2a165c82cd21f05f53f7e64781e514a91d7e069875e9fa30bec02690589ee73f447b985b51fbd449ea228fd898bf3f646bb84031f910f0e30f8697066a1bac1e18c5e9c7f38fc89345d78bae1624b7d4a3d8a5e14a429b8a3ca3c3276c29b8b0ca0531b7c814490f8a8212a49269393097a243a491c9232be5288e2958529144519c633891e0979f2f0c1d28bce96df2dd429a89f096cb2d945b749e9866627c24f3c9e713d14d1635587fb0ffa1f4c9a252b79cce159a924c08d01124ada18fc7b1063d434e26a95a083771884b63955f2bc6197c2b482950376434a362d2bd026a043436251c5a38a4922263c779098e1ddab44d15709991bfe1cf86fead0f069c37255679a3a559c018568586721e1a446ce1f111959de1938a852ab159c69dd88ecaccf4b2417d48918a822242b2cc3e10825595619983311255301e2a48127180d340629c8d00a9fb53f417d564dac1643e2578c1e515e1591e2c588dcac83078c522563ba7763382b1cc3eb2c6313f4a9556298d12588627e9500ac17415c96783b319c157e611194d09a13152c05482272b4a34a47ad82231a1156ee03593d51af556d61d98cb494af0cac1988a56aacf059484c8058a857433410c91d8a7f7091c7cf53af9a5234247ad50f9824e43e482b53258a624f62064c10f0a6a03247194b8b8d125402570c32b06622b82576caed065a2e2a5edc6a508ee13a4a1549ffa34627fa4f3c3330656279a510d5bb1441291650581eb1489281e50393fb275e2f6a964c68f2591421e2c59324843f1a9c10f4ac390ce421a038c6a700e11dd619587748e8313543a0415d82ba2b0a66ec4f119b9070634d81c09ccf19cc733504ba59e412a9f7d2cf2acd3b3e9678ece8197074c06551278c3e449a90ec53f24394eee2c793ba9b93020c6e44c678d26319a9b0c52d27dd4d1634a95b4a1871b048614f63813e3d8a1adc53106b54aee35196aaa527189c9a251978a6e465a338c671252534964338d2480070ff40015009811a402201ec03d2c15399e36192ba9b8f14f49b04d39a8e6399a38dc14b0e352e36a3995f895c7371cb154a43a8e634e2503ca07127207ac521496f92de2bbc1968b8c92df0cc41958ae2925f25bc199832b125d2d06498833512ad27a65a0832f13d125be498832f12dd2806b108a01066a2bb2b10c33106662762a43d487141e0cd457d561b94920ccc5f4549d8d1e0bd4a4e54c7844e531ab0ac6a507ce11dc275952aac0f36043138d5e915f21c445741d188ee1f140e881211ee957fe5b6853713e157f650785371799446688c9056abeb219c174932302422e4aaf5c13d1da9513e17c944f0b51579e4fe852b1745576e634852d19095766ab98f74aa075a2c292852b148d53f6347949da9fa4b229e4c02d07d6540a964c2eb243e4b2465a47ef9e3a3a0c7ac87ef1b3921c61de83ab243e2364438447b894212a423d921e974f0cb453549bfa79226fc19a8a5695cb41f4b3e4ab99572177c2fc8a6494f707fc2a295b301fa06b24fcca7b0be62e9a362c3990d89277e4ef89f9066a2b924efc32d065e277a9edc54927b5506e277941aa93349d4a4e9498a097049c825964496bb13d49008b5cabaf076c92c42e385060b8a626caa30bce313255ccab914cd573e93a96c929312a0e27596c294bf297c15f8a82aa7b0f6c1f18cb4a82354f434849cd939a177c2fc89ca947f28fc29b9410ab93315429b8a52a83711fc2aa941a8deb1bd482255bb8a4a288a9f5d3eb2b7527364e685e7149556ee6188537146d56b62759216ab030ba4ac0559983a6201aacbd1d9150a0d3aac9c6a70615563e00291d902c2099406a558d82de563428e868f2b4d56360b7851eab1318dc9af558185aa09f45424ed9ab4e49020b5c2f1090604dc0b5810a9b431e5c2da88479b4259044238ed894670ddc1bc81f511f928965128a32aafb1a3417582ed2af332bc99d53db824e53d2983cc6909ba26c262ecc6f09ba26da519d30714652b7e5c085d91705270656f85d90be62a224ded3db13820cc44de49e198ba27841988a0898bb0ccc19a8af496e32de426a8b708ac30bc42b049a598ba2692abac33515d10c6e18d81d32493492417d55698a92549aab3c12720ae550e17d952f877a0eac65a55278d4a0f9c27584771e4253d2a91cb6d0a662dd2a8fcbcd06722e62a89cc4b0a6631a2a88cbe30a5a2f5aa83c10706f2076c2675503890254aaa80c68f2cb1538e5be84d516e953460108cb505f55306abe958d15f552ee0ed81d7099951d635283e721aa51d2a5ac1f506f52b4ea5a833106562b4aa5acb41065a2b52a55d4a7147614cc51654a78a6a14dc61a4a258a6a14cc51254878666521aa50c0fd1109521e19889e4a9070134018547985f643546d55475aa561a2c46ad4a111a951c635283e726921742a34c34523b139ae1d28bcc938b39ac29a89c4a4eb1a9493a546783ce446a9fec09327f9517e19a89ca81cf039c1454ecf8a92049ca218ecf0945514e50e8537180551462988a1ca897)))) (q (q (ReplayFast.packedGroup 6 0x40c402e90d52216160425884b32ada384c10441bd828e050471840b786ca000418480b7036b13f4317919e816f0d9400082f906124cfc05b8017005a43541e7863d0cde032c02e40b78612000417c933f17c2433487d8739016e30946ce8fc11d063e347ac875d1da902de1b293a6801339fc7a98f891f7a459c78b4001816e002400081f904020be43e2883f036a15dc3168ec4836b163431691a72462413483290832d11061683d917d01975b746cb840507fe362a05dc58d0c5a419205bc2f900121f141e480010402503c0fc82f3061206f4612805d04125b742b985771ae63b143188c25079243548ab8ed326325b0c10483630b2618142ff860704820fbc0da930b1f3a115c0ba87951b3623541ec80bb0e6a01ac07a892d016e061414b8efa817730941e48221017604f473b405d983250ac8c9400185f2002437182f3107e0c241a9837b219a000411582250452251c02e40b39e9a24f202ec0b30f8a15942c6862d234e48c484183cb238248248c490fb070a032c7df96b32316115cad584d100ba2a6c7a68a1c80bb017454b9399149a17a44e7405d9b92015c809826d2d5a25544e489051e9a07cc49582b700b90b261648b548b73284c3858797108e36a46d685b901262ff2509ca1309ba286a6fec3c91d96088439a8e232275000617c80090f8a0f24371837b219a0bcc41f83090002088c1138631037a30948c989072dba08246b990ed07224c441f7861720221d7a483c593023106f63718fbe80030be400487c507921b8c1bd90cd05e620fc18490d52632505c87d8fbf184a241c7739193041212c487683ef2382034422b81751b923b4c0de96ad125a211c6fe800119d1464e54791a9043e1cd4605810f14353d36a0f87349dcf1a942c98e8f9ae61742483d5ab0b0a15f407886d50a721574b068907160e185a6aac22b19d708944a3c58b023124f62f48a4c82b325b411a89b680130bcc41f8309001213f45f0815906e241d47df8837045608942c6862d24620464b594837879220da0acc30900122f8427e82f902b208ac114858d0c5a469c91880b30c26186484182ad251224f4675837b000a1b848e18739128d33ae87d92970e724caa49ec4fd279d05661e48159048205747c68d9d1f825bbc7fa41598b262d6c612900e82334f345ab803080130bccb7081590b1a18b48d3800906e241d4676866f1a45002617996e102b218b4adc800b107e23b407991a708ee16343488229045602cc120848905f20c24004893d09a212ec24c91f5128e2a6c7118118927b48ac90786d306f624f48e18a9b0e6a27244828ceb030e051c4994ceb99d6287249ed5bd099a032c6ed8614801743b498892088013056441f862d2b7223b407991a708ee0bcc2c68691045208ac05996e1001212ec83d40098482122417c830920f61344259849923ea24640048d550e6a2724482806b030e24ec005892b295e24f26aac239152e0ff455d89cf12a607947a64d238e6e5aca004c1190012363c22f8d9882331cd44e48905030e00e408c87190e46566c6914009847235146c18d6b1b1e35540dc80089ceb117c6c74d2b9a5639d2711ce23027a051c74782471d21388e7118e45048e3902711cd070282091c711415985e65b84120847705f220fc184835302b21a142cc8ee7044e18c4a63881b242e464c42786d3250e5b9c25c83ef02160304068907502ee503c9cb52878da618c43374ee78b32085c342815d04824354a7c94fb291208b490b803300924a1cb7384b909620fbc068907502ea3b4c0de92a90e6a2724482813b01ea3b9c06d90dea5533a04b568f55255224a20acc30905e65b840ae824108ee0be41a986912df609ac11182270c625bf4b7f8c19102e35cc25996e7202657c476684990c324df4b598919217241d425d879504721cd44e4890500723b9c0ac806b0e91205e40b84a4adff089c8f191af105244cab7ec6311d315beeb70824129f253ec90b8d73250e5b9e0ae8209043e46a45af94cb1841056669b8d9502b2349ab70c59311b95b766cb96c39fe610046cd4fbf8c5619ba11ccd9b1fce3efc7408ed304723e2ab56cd9b1c5a3d5241bcd97106d3b2e7a58d8d02823b2a8c7d18f12a946a610f8a98a31f13942708abaa0af367476a8f591c3a3c740a0918e9fdf4b3c7e69056930f152c92d837120a9128eb5583c92c6a45ec09391a90945251e4bf89871312251ca578958906f087c41b4d979fde365c201900ead5715242a583c8ad4b069c1e4513babba349a5adc64716b64fc2395cfe922761caa40bc81720f55a8e69382ff1ab15a66023821f1612306c6008a1b0d2a46121fdc3fb1fa943469bc93f0a12b1d3c868505987663bba7bfd12718313bbe65a90589a9b317c60c4a9199be425430c861b0da23a8c1be4a8f843e262252dcd7d2bee35324e1cd5508023dfa4a6c62b0cc924d69bc968a80bb24ec49e805d1269252602389c31522296c547869704f5250e77786148177254c4a18929129225444a6832f01754ece1568268925b24ec49c893d125a24dc34e93b2ad2f3bbcb45568da0f63062b45c6150c2e023c40d566784123062a7bc235108d3a967ac8d9d02823b5272ec04f079d008e72e82470045397672e813d1d4951169918350a5a70a04193475384963dba2c7c04d20d61a44833858f045907ce06d81f28593) (q (ReplayFast.packedGroup 6 0x241e495f122f620fc17494f900a2384c5c986852dfd01a600080092d561b849aa94f880130004184800900ae13f40ff85450dc620ac2c084b5096212ac259965700d230941048a8f05f237f2034c00100120c2402b88d109f9015e23b87ec8013000418490b524022f8441b80038dc23efa000c00106c20dbc41f83090006002402b8069212259c49dd863900de4fd41e2822505da13f44a382f9045205cc07b91d902d62e342669077001e4822034c00300020dbc1848069016e40c431e919f09f902de00080030012015c028822d26f2085c8d540698002000c1b7836d0612442c034863d21d2467c5f0900e80d3002400182f900a24cfc926405788862592004d1a7000600041b0836f06120024818863d233e13f40658c1904fa4762004c0030612002417c92dd26e90026001800106c20c243a7910921aa032c2268c1923b200148e18fb5099a43b43528e7c80070024114800300ae045c00484d100020d841b682b5107e0c2497382f3221208ac11285ad0b56251c8d88d73095e126427e92310a7215bc03480b701ef4a2c8c440b7a3b2001412a8153016e03dc50c8a1a81ef011c07b8693273a25248c29582816f046c05b935b12a617a44da411b823617f449e411b939617944e740b7816e17f42f48b37189e31b463d83350126171205bd321155e29a49fe8aa480d302dc809958b2016021cb568955127e046c7408f5500d2061c7058de7026636ea08dcd131a92061c67e4117893a573202bd1a70013000c000836f00120f2424c86d7050a53e2004c00300020d8418482f322120024142827d23b2306410484b7071e3b9c87693110c2d0026000910905e6000c98c8009041212dc02b946d1dce0fba02bc36f15fa4c444a64009800244243a782f906c20dbc1b682b50612306402b91d9000a470c94a862b02ba199454d860f001206f44c2897f130624cc4ac8589066a024c9494057808e087c60d8a1b18022c2434a827a8013356467d82c8800700041b0836f06da20fc1848057022e0bcc17c874f221208ac11282290b5a16ac4a391b10a4605cc83d817f2a920624190898b0012000c3f787c50afa495c08d4189a51638dc00280c11a461444b59417fa0f6148c00091090e9e0be4179836106de0db441f830905ae19940bb832113160024001857d0aba23ca004d1c3121a1332001c00917c2285423b869119d2211c6d287970e16356c0a6829d1b52130c72a8e5301b2117c0014177a516001479291c303aa13320b9c38522e20fbc332946c823716e45854117a34e015e000836106120bcc17c8057079253e4028847704fa0c8440b8c1880af00043a782f906c20dbc1b68309019630648ec800504aa09f486a93192d324a5408b923b0c5619949888056822f16142be855d2c1102de54d8a1d016e547407bcc01181626249fe8b08816f1fec40087650eb2093c05b82c901e70cd40499576816f2c1411a8ad6816715742ad88fc80af485c5f0854d0a460fcc00491c30a1a1332004c047000a22744fa89d7143643dc963400180020be4179883f0612002402b822b044a486c9dd806f128e41d45f084fd07de554c83d805daa92403a02bc3090012000402b92dd00b901b645190f480bb0dc40da40578612015c004837100020be4179933f00ba01b481880cb01570144926406da0ea032c83d805123220e14839405780120dc49d380008013000417c82f3107e0c241a9805704560894114863924364eec037894709fa2f841208e9900da2a5c05b954907fa0024059969301560fba059ce891e9e39ec0a389528013486c54b80b70166470c00440b3952e421c39c9691269e254c22480b2816f34446b68d570492254c557810f139d01b66738d9d1f823a0c7ac8f8d006e051c123829100da252c4a089531252188c0c4932480af000417c82f3107e0c241a980b706f61b4436986e10dc630940b9937509fa01441d7848908ee03dc111803101e6015c8e184b9097612d4348901302361144ac590b91ca205dc8778241051a16c40bf80552c5a3a047aa8037028e3c2ca35811682ff34dc0f985011b2905de6cd80552c5a3a0401b8f55028e3c2c08b90df0e3205fc3878eff05223bca08dc4450c220a2a02bc83f061202dc1bd86e300020be40b9937500a213f41d780f7044600c4079847709121b8461286d105e6042c08d870321de0864120942b0562170c0bb828d051616c460c805709fe5b540f981bd2c5a25540338e81022e1c647aa87930e461f943fb8ed11dae06e474541f39b22107c6ca411b907e014400083af044600c417c80f309120c241bd86e1184a366c0f981bd12aa1cd4ab28067022e1c64391966f1da503de05b837b0dc60c240b984fd08ee122400082f926ea01443708c250da60bcc1a990d5229208b49bc956d042e41ac1908d730976306402b901304da0a5c0de962d12aa1cd4482956500ce03dcb6a937d2b160adc14c871d0e4e046cb37817f1d190ade7c982471ec103de48289c91e9a03dc3a442979b0e349c6b78d131ac235246ac8e751eda57740428132837b06f479741f3951e388c8d44173861202dc1bd86e1184a1b8c00082f905e620fc99f8be100ba36747418f59028e24b40bf81871e3a38748e1804921721cac1908703042209040b981190b924d2205bc00105f20bcc41f830906ca02dc3e28543205e) (ReplayFast.packedGroup 6 0x7fc11c932305f64a2c176826d21da4624034426da5160a8c136822b234e383c8c4423983e607fc00180090002013411c812b00d208a4016946d07dd09b61e496e6847313f45f095cd07e60816aa48fdc83ff002400180010d4a07fc17d868f05da0bac10241ff83e6000c0ff858b009a0bdc1128229254e04620ffc009000601a627e8be1106d0026000823900124c8c17d889705da07fc60c80690372317a034c00100124c8c11c889705f60bb40ff8f7e8013000c11c81f3025204840048229254e396c17b8229254e11dc47683b3210a35cc0344009800607cc0948121047200248768117050a088c98983e907225aca08bd46d26320fba004c003047207cc88496e70012127c08b827d050a3ff483d91d9183108e600081f3000608e417d82ed07b609b411492a703fd09b617d93231832317c02896352ae508e60008129024257d417b8b932c8e58d46a641f3800207cc008420589fa2f84a95883707d608a411592b3006107ce0f9800309fa2f84ae691a7106d07ce001800106a607cc06380c101a241d41be83750da21b4c3af90cd05d24c8c026940f21c657d448d8205045243a4111935f2352487c3cc918f07d2415c24e96e6840b048402680c708ee163c034868507d235cc47693a083e700040f9801083ff23b4adc86d5288507ce17b81210252000c00081f3045243a411181ff1726487c120891b2352463c807849d2b2a5b9a0ffc08d0172030c9af8205293d07ce090812908ee000c9598b930b1e1a1403483ef1ae60e14842931880d30024476862d2b71002612094f92dcd000e00180011135000e00182d70dc2000403480d10012451a05dd161116d002603480d10012000c16b82d32566000492c81f308ca0ba405d947883e70004001806901a2496400481f305d213f47e881d3269206f20f9c001000601a4068925905d2002423381d389fa3f4426640698012000c16992b305ae0b3c370800101aa041c03482fb036a0de427e8bf7165506d60ed84fd165501a6001800105a60b3c16b92b301aa041c00486e100d2074c1bc84fd2d3a07245fb8b2b000a51e4ac888e9111606d478141d380d2000c16782d705a64acc06a80090dc2337c0ed81d303de233c2a6888b18320f240bb41ef9d360e340da90731a6901a600182d325660024000806905a60b3c16b80d5020e1b841bc84fd17ee1332034c2d3059e4acc16b80d509fa52ea004c00305a64acc370800108ee0024068907506f249641749323009a048487195f50b1e1a14034846508d60fa48f48eef2ab24202034c069037a11c4266849b0cc106f6237928c80d3119c266849b111605747ec40098006000423b82d705a64acc16786e101aa002499182fb25161a2403481b500020bec3469323251646020dcc0512ae506d69f890ec80d3041ca838bf7099d0026001800105a60b3c16b92b301aa041c370800906f207245fb8005036a01a423b9061099241cc98c8385267506d626681170936222cb334009824204a4001800105a60b3c16b92b301aa041c884847701621b841b38cdf03b606f40dc800900d3045c24d888b1a9900265958d3d09923dd44c59073070a06d47ea806903de002467d41ef92d208d44c941b98dc206e20dec1d303b64dbc82781b9a476126ca5d41b593863e220c4d161203501a68c78e02801310047e4400180020024356806881ef0bd4b4d4069801200042a5883f061201a4455837101ee0f041d883c509fa2f8465a82f90356470c1128739128e262c005907a81ef18e42a5904b09fa0be40d591c301ed01a6004800100d20dbcb54417f80ae05de27e80ca80d30004004883f061201a40bb84fd226a122423b91f1293a261c86a8e93042e55b4257862f00020024184854b11d630940be835320860dc48098d9b04da06f4b168e811eaa00dcb1781ee82ef01a40048001216a0be44c380aa80d30c2400480010a9623ac612805709fa2f846ce8fc10c5e0be474189870a9605f4821891906e23fa47ac93b11dc645241238f8c80130004034800902d718b4a994009800200241b7806902d605fc18484fd02ed05fe2d691b682ef0c2441f800100d200240d3816b216a420ca4882f3045616b42d58ecd128e08a4a3696b282d7469c03440f7a10e16ba034c00906da000403496ab079246c4093912080d300241b0836d000220fc07b85452a66046c03495b303560a1c074947724ba0b7497e80cf23b2005c7574069907e000400480f706da0dbc2a28585023a048c17a92fd103601a208dc0b325f903de000805700120d841b7883f061213f45f0883705ae03dc6cb8c192b1e18acb3440f785ae000402b830909fa0d841b7883f07e630648ec862b02ee1992033c32300bb067491d400980020024033805d0b5a54ca02ec0670012000441f830905e60be41158225045216b42d58119034e017427e85492b7246dc48c83711a3a06c43d280bf2512250a02ed0b5279e2f8402e40b79d0657ac6ce4069895612cc3484067a34e0026000883f00125aac25183c92be245ec09380b701ee019c1b886d705e6384c7668289096647a4098406781ee01a418480b71832309400080092d560f24af884a3024e45ec0be883f06a606c40d580a323860bcc7098289172612cc48c82412026366c11c826d1eaa06f474080672c5a437c07a8ed281ef53e400440b780d2))) (q (ReplayFast.packedGroup 6 0xd963608cad063727f45cc809315d10b7631791ab2766184a16bc52320da287a167c6950d2e266a164c3350662283215bc6c1175d0a66310861f18910a5e46c88ae85235b6c3108625135d0a362988c3684db0ba465a93e904d90a2634a9092850f59545a04285a38645ac191426d8d1a07bc65a425992ba0cd4a19423988ea40fa102c269128507fe344868f03b643220f9c5992d1641c432941ef884e46aa03dc07b1375074e51a8335163d07460b0818883731b4c1b981ac836b35ec79f81411d7106963608ba88347068c31186210c3e2c420d1c1a3165e18a462341a38c4a189c58a4189868a00120bfc10712c505de3118627192d046ea4090aa820f188c31389ae80bf5204355405d9e5204ec72f4001a7aa0002001c62f12850006001805d0002017ca9982852586017c08d9207054a480416e80e925fa56cc53d84ab09660bdc2c7405d8006000402e81770452041a0bbc6e126aa0b4c99b8eb70346069496881f505565112083c0011136000c08380150052219c9678c19079e05fa083c0030002041c8898286820f3064083805c8257088c11394d0820f000c000817f00a257e41c2912680bb000c000805d020e226c0d341078002226c083411785ee1a42083d2b30006000402e8ce1005a23a4b38801b00060004b058be109fa041c0c28204820f00b4352963880bb017400081170dc20ddc959800306fa041c0fd875f1d4618ac9a94107a646068c91d405da566000c0008107022e1b8498c812b05f6048c010924d113605fc60c805d210104ae00080032566045c17b9319196a012409580d10d1a1a2434790d5020e04e4326889b09fa56fcb18412b8dc223f47788a32822f041c000889b050d041e001800121f1000e00186e3022e04ac1e996fd00061b8c000812b06fa080408b902f06ee07e40c4810729f21ddca3c868f0d121a3417482eb1b9a1d7c0f78a908257000c08b86e300020b4c959812b03f223f40c4855b0dfa05dc44585772cca13341f4800a82ef40bc6d194f9036904ae0018117037208ac884800105a64acc0bb902f056a074417d8ceb025600b4005912712922d847b782351845074600082d300064acc47486e306f21a2434682e91a6a49643af950703de46020dec2ed027106e608b82d3000640bca7c800102ee368c0dad47905d2353208bc0030dc600046d18117206208a48868c250372246c8d481b5079209620dac4e9036a41ea0dcc0010006368c08b82290dc6089c818827d050a493c1e481b9264635320dcc2f7000600041e48da3025603f41938d4c822f000c37180012566045c1bb837d040207e40c481bd26460bec18d868f0d121a343f38dcd1a6a06e4886875f1d4649ac0e8806f282e246c62f8e0283a31b8c3af910d26320fbc100875f1d4654b20dec0010006045c37192b305ee013488681d100de08940de90590eed07466d1822d28f2246c10b847709d21bf48d48691097e41ea08bc1170002004208bc00300020bdc08b836702ee51e403781bdab9a469a0bbc6e302ed045ea3682f72566000c371800106f203bc0fc8e3705ba349415395ef1b464c64a3c8c1909d20744919811703fd06d62748777070a48ca0bbc4e92c6d000e000889b000502ee5588a7f157a255455990a713a100268ca89068007000c004863501763a620b9cc932d3e27ea083c381256502ee00480bb0006000416992b3020e43b40b982fb0e9e05da0b9c10700120b4c00186350dc202eca2c90ed02e611320bbc1b90899041e00482d325660b3c37080bb03e6000435283ed11fa041c0bb82fb036a1a3c1bc84fd17ee13220bbc00900020b4c95986a503e60a42004c0bb03e6000c00081bd04720024876817705f61a340dc844d00925a448df90b90c7a18620bbc0010482246c02690ed02ee0e1440a83ef0c7208a406088490da6165a0bbc001089a05dc1148f5f212905de0bb91a88013000c0de8239017607cc00083eb03a64c8c17d82ed0372002211cc08d01124acc9688d9e83a707cc000804d05ee33ac14341bd817607cc0018001047206f499182fb0e9e0bb40dc844d071a00264768008837b000c0f980bb047206f4876874f009a074c2264239802a022404792b3089a08a440a41d3870a20541f7822928d906f60f98001009a0bdc0de8223120d06f617b86a5051902ee0f98003000208e43708635215206f41be837703a602ec14441d38c6a1b846ed866a837b07cc0008289000207cc11c80030c6a09b414b868505ee0b5c37084fd03a641341bc94bb11fa119c0de4297800207cc11c826d05a60a4617b828da8f20bdc474858f0d2203ec27e9086851358a417d423983e609b411c800109fa2f8483d8204850f309427e8be11fb909b600a802910ce4acc11483cf2ccd08e60f9800104da0bec026969d047109b6352962084731a947bd84fd1e4107ce00180010a8e07cc6cf823905f606e49b94239847243b42a388eb0252048413683ef2626030411188490da2165a136c547075e18bc225423987d6165496488dc83e7000c00081f3108653f4000800303e6210c09096710002000c2a388eb03e6090411c81ff83fe41ea11ccc252352087c61092eb16bd07fe7e6820883e7151c23b86a520d64d2c1ed82fb11ba04a42ca822d0c7a3b6a034c91b1535000e000889b000500260bb8c18800707cc00180010012) (q (ReplayFast.packedGroup 6 0x18941d28cda99fb0ccc19589fc99f713fc8274ceb8432598a674ca8d14e21a744e88acf19ce2af498f895499cf4e2c97c4cdb8d264d1433a8673257108de11b82c48e9f18ac06782ab0e9d29362a08a4c995b4784299853513b1325e11491ae99271774b604a21947a2882426c84d205131163168c449447149451141ef8b3207ba37bc6f721b52d5e19991fe805300a45ab4c7b81824bfa17bc2f72181078643381e08f7b14ac3de4c6d8a963d8a629c8672b01313e169958891bf3b3c88b483396aa20ca2c1c58311be21b2622c0d31889312626a9364988f022c6e74c3b89de485213dc2bd04f530e6312861f18a930de8018829085d30b65299603175d308652396031749306e63f8a5322ee2eba56bcad718171a745ba4c0798d24c1c9a688ba9803098c28983252ba611a47e94bfd8c62098c8f18a8523fa250a5fdc2d31f1d064e0f2819297ef18c4927472b9cce1caa5edc533074a558439f4b5f8a822d7a5eac7410e7e1a745be4b938dc24a525c7cb2d16321d045924b8d857a197a5b8c3a5073e3032532ca630bb229925afd6a103452d56045808f0a3902c60588fbe80cf0ba40334b3196622c62556ca5f15592d06b6384390c7e579259bc58d0c5a18649b895ee891f1ec42474b318c52188459e4b2f8a5e48d21dfc3bf075a3472594c2671a1d2c7e1a1935095cf200437987fb0f522b9a58ec23518dd2c4637193530b0a336c100c2011e492c263608a7e903f10a499e853d20065acc23780d1103d2c0e339939095fb10a499e8ddf1091123e24787cc95cf4074b63841b15cd2bb626a94fe95cf18fc9044ae197422f5c6378ab103822dd256bd4ab174230d451d8ab118e21b041979536959b0a941704ac9964a0cb45d04a9989de480241dc6df10752a46516862913c92a3e26c8134920727c45ba896d1206137433a873e94f718943138ad8946728ccaba89fc94cf299c360872b8e56159a533cb470d3a4ada526d52717b528ce196832f13c9287e2b3947f0bce317250dcb5b1849284e6378c6914262ac22e7c64727e2590c10c904f0b9d28664e8852b15652856af7920904d2034c39b4a13a71a2c92506c24b1ed125264a48e2693f718c400449f58172031417088cc93bb4b3447649d78c66456a4e1c0750dda0a2a4dac8091a41266eb518d869313273c552809314d1261e1999302930b2b3456485e1153125267d08bef1f4225224c1c42301a925fe758901484eb0af413a49738c4623224b8c2e9064e2a1483f49698ec2524a4b2c53f02ce414a171c04905c52586271897092b3256461886291641256631186211619254e2ee93e28ef70cac3bd449b89364f624a6c30b1fde301a24dc49b0acd252e26e897292930af457c42cd8c6e0b34335494783ca200c3e5955e8ae7387c91f8573245524f6115953c926b188c30f8a628fe30b0c3f848d9919623643e848b584aa22d2499c3f1000124b6345861291e7089c1118eee91d74454b3e48dd844a2372455c8ab14ce18a455148dd9cb655e246cc7732d9d060e19c91f92cd60d5c0c18f9491ab05543ba48cfa1aa24d2464c2bd24f522de29e88ea8f2b1e5458b8621167522ae311862114b9012e098804b29511f963f28a0d065e2e3a44dc2632ced213e29590c2908f13bc20c484383e65a5a41bc6952059129627584772a861292415c3970061129e3458599079a129a40bcb231866024c51c47f782763d623f7ce2d26511fb60d085848fcb0ccc19589fa8f4b0ef442747978c2a185c2cc842e8f2b18a43118c528f27109c1d494b68ebf341c7228d3b027a3a423aec3b3243d1d3e7928614872f3af41cb46079b4e181a1f5c81b07d600c2385c70b11911d26018842d204505fe0f5817e8e5719d414447238b0e0b7238cc46f2d651c3e9eb96de8e171a2cae244b98c3e12e431384d516411ab68fc86ad203d126e34d869d16e1012e025849a82ff078c4ee4107820e05fa341c69309ba11d434146fd97220cbc507423183d608c2356c25502a65a9a326cd3f027a3a52303cc4b0c522cca302c6bf19010f065ea833116450b2616483c115f117fe34a966c87830b241e045e5874a4f9496c45c982d23b648fd45c5932e26843a089aa8b731aac3fd85b90acd170e8e1924103ae0c8a2dcd4370c3e2cf22cbccbf0f9916562999434838b02a41d481c48b1f1a241f395008b031a9427583e72a025b822bbcd2b19f604f46dc45738756487a2b7c1411d8d156e87691710c251436763813b1e8d11c61bf852b17b2579c19c8b7682ef05dc59d861f16610e06238838089d305b408544bb9c36397225cc6270c3e2ca20f9c59b03e5041e083861f12c10f1e1e395b4896f36041d0856a896b164c8e692890c3107ce40d81f3011a5a2a24dc49b0261128e61d90ff1871126e05780bd069512661d4862f10b9122e640852718e511c61968331171d117e1989034889305a429f8485085a147a222c1eb17d1110e06993f6883f1204a13438195ce0cac57c429985320e0464b44058fe648bc95187d709150ffe2cc83eba7d207ba1f4cba517c60ce45be41f3903618342ff80c503e50f7e5708aec87b331c43118b2487830ccc4f143b18d7e2dda1bac3750c4a189c58640f981f22fec3148b02872f10b41cb4391871a0f7cb5943818c3e18946294375963a18a46164373837e2e021b7c5eb0e81) (ReplayFast.packedGroup 6 0x2ee34a88b7146210cc163863f184202ec48185812c06279c6498bac8b0327c46498a4e89471aac3fd876d04b2167c4a387b10efa1f4c00080e10c3e31c44cf8b8514a6128c63f88bb1371128e490863d0946160421481d3175e1864173825504c20c5c75e81532c31167e355876d04b2038437088b7146210cc16b863f058e02ec34c859f143d0b1e518864925aa098c16391da8b3f20043ee87fb0176190c481859f29c6324c62e490396ea324c637459f90021f743fd87b10d2a240c2cf895b13ce53245d6831f18f9279e4b68b47214e2dda4adcb7d2992322a481c495026a043c4d14643a866190a12cc76d04b221b633a86730d3a2b745be89f11ac2189c298828884b30004070877904b110de36195030e55096607086a70eda1aac3fd87b11206256c36684370d9609649e58399146616748458971043221b419a8a5313a240ec87f88c90b0e279c527495b886e1b2c35386e1116e216c436833521fe293a481c76d12061b0c4a3ce670ace4f5c51d91bd18c51b0e36186c90b71240e35587fb0f621f4c3b686a701c2167437088b7145e216c509886d11f3189c395486d92ba279459388bb12cd1db696e80e08e4714f495784a28c871a544fe8a3b13e20c7c52045bb8a8e11e42148dc72dae0e6401587230b410ed61da89028b070ba41ba4581814e0ee497a45138c7e57b2251c4292006144c345858286eb098c8ef8829058f48e466f429584c6476c47c886c83a7161c84583990b4903862ce81d3289a1674251822703a60dd40708c4316da28b45e681e7066659ac19b8339192e2e62070c0e10d9643fc2ce84a3044e088c0e988e3145a314419785931732098c1749003138a0c9c2168171006103862ce83750b02187c2ce8353094609ac0e98aa716da30e434e84330d56314440082350b121d643ee85bb049e09446ae829501c21184321876d058d128e2ce81d3289a16740e98375094628044a344a38b3a074c2518b9312b616740d183750b01128e0e983750946251e6d3858089471b2c87f84a283a7074c2f585f3128e33a24fbc2632bda1944acb49e9a8be29924a3c1d325f22e4c74346fd99fa1bf20e9c6a703a60dd4103913706163cfa2e9cbed0666293a2c0d43f0e55074e000837503a627dc4f48625287e1cac113822321fe289c197894705d2482c2c085d30b0e2714801853b02e23ed441945d38c4a174c9b3869d09c625b22c0c62521fe16046454947974a2d1c5d78a7f12ea59242718946944f160452749e98c4a27a42c386750d561fec40087d30de616a41d28ad71a9a31c24fbc62506ea0004a1f872b1466358434e86ab0ff61f4c2d48399074a10dc4fb89712d020be4ad649f78a764e3a0e9d2df03a527a631285d326ce1a74a71499399161d0463744338c8e28c20e9c6e10c4a18acb50852303a633b42e790ff0e562ce419a8a4e83a75a84291862506ea1a9c87f872b03a609645ea41d39726074a1bac43306ea17ac2ec85f315464e2c550437586ea264c2198bcd16da2a9c62a8c390d3a0b0c98e90ff207649ec1178c510b0e279e31f952c9327264c21986310dbe2db4553869d0d5620043ac87dd252a31444879439203127661d08a8e9327399c1ba8433140227640d1872b0a462db45168aa718aa264c34e852b258a30fc3fd87d308f2513c7ec49d986ea10cc5008e671b4e2db451681bf294e14ac87f8c3f18a250f486849958a46504a1bac00108662764111822706ea238c14b437586ea27642198e6716da28b4a55869d0ace40ec197858717322714318815a86eb276421983750c3a187c0ad8a292a5230f45fb8c31278e26524ecc43306ea068c87f89d9149a31424ecc375034610cc733899396da28b45538c5529562c6434e83351c85128e5898335144d0dd61ba843321fe128a4adca2d066a2c62251c6e30c564a5445e88a92902128c5138993278e30ba1bacbfb06e9243e5b68c5119262a9a100c1f904010dd630e815b0c4e10cc53d8b5f161e276434e8375278e256a219c433121e17ac2f98ce8921f10cc4f38631044e243c4fa82230c4a27a414b821f073e16a43ec87d70fa61eb440087e90d561a74a4095292bfe164c5a049e98c4a52ac39589f7074a16a43eb88010d565ba434e89e893ef28ec1998bd693cf10cc4878625290e1cac29b95c92bfe57f434e8f951a49243e21986df0c56243c9aa8d011152148c312872b13ce174c4fb86aa93cf1a74a4092e513cd27de3fd85870fa627142d483a513ed243e31588a9086652aca438d10886710cc6738e86920713d448744338c4a240c34e86ab0ff61f4c2d483991b2e0004219872b186e15045fb84f5008248fc9bc8971146530de31289031b2e1a7435587fb0fa616a4219872b074a174c2c384370c62056c56b89c585d2098c9058c37150a00b40ba443794760cd4592443387321a7400083f10dc6148c21b84330dae18c4a0b89c509ea34dc9d6923f05f25a5470049c5a7d6271447f8cac9b2f240c34e8d969b3f1afc5594d978c4a1aac3fd87d30b520e9487f862b271622a46374029805a00a2481c6252bfe1cac6b08bf7120535864f8833515b935661d295ca9a9b59ccb634d378a823c7ca09821e858b106c12a8618841f083c1624b038bf229da249c3a509251e2e34987890f162c0c3e64d3581264ba2692c62524f13446312872a9a0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327a1f1c62f0846352a1c8c3e30721038635786ab0d3a03821d8cc010e010cfe8fe833a867b10a4a18433b8c5e49a4309826513050b1e317856321fa59d2160c54b08524cf4af081692b1a247214fd4dd181d0a564b0894b173506ee40187cb10021bcc3fd87a923aa06ea149c2c71a3909668e1813905e20c8a107c9751732055c5d041d396da055c5ba413593263142070cb7d29c6137c3bc8b608177189c144403b8b3a00ec74386a7017603842ce813503a60ba44fb84330d4e164c1dc8f7683a700ec35380bb01c2096410786e52c9621b40e9425981761bf401d86950d320964149869d0d561fec402877d0f220a5430f829f0f990a565d78ebb23f10a4e05d86fd00762e144f88b770c3e14ac3954259807602ec5a9869d04b1083e91480e083a702ec01d86ab10021bcc3fd877d0fa6038409a85931eee095499e863f0dfa1b0c2dd954f03a6083c35689fd0a6a299a107cbf1151a25cc57d41d3970a2d4ca518adc830733aca96413580761a9c07080bb0c5e52040e986e503060ba436b9017026a521c21b418383a602ec01d94810d561fe43b987fb01c21bf410781830d32540c12c85670c3e0a4a0c1c0bb0d4e00ec0e986e501c214f4b25818283a71a9c05d803b290203840e982e9052a0ec407080bb0d4e00eca4081d3052a167421942958a861aac3fd87d30c5e0a5457e94870d86161c91085a083a703842a180bb0076520435588050f221fe43b987fb0fa61bf40c1820f03a61a6412c82930c3e159c14fca1908e21e1a149cacf193e392c5d7425997e22a345078bd90c3e14ac72141d38c5e074c40f420f8fa61a545c28b8313e22d1c30f9347216245dc1cc8b6f1b8e2dda0c1c0bb0dfa00eca4086ab100a1e443fd877d0fa6038434a85d50d86083c12c8699183616e40c195e684b318bc57e85872075083e5c18add271a29c209ad1db04c6128c22191330c2e0a942238700807700ec04cc6a70b3a4bbc2c9926f143500ee14f803b0c8e4b94941403b8176520435587fb0fa600ec36592550ba500ee35394810d561fe43b988010fba1fec05d80e1053e40bc13582590caa026419d803b08c220143c887f90ee6520405d8135041e36248568a4e841f20143c887f90ee61fec3be820f10061f2c05d80e106fe079c3bc90d30ad504d61608c8a807720143c887fb0f7e1ec439e826b16fa2ddc44f89f103ce0d641af83370526476c3bc8b470ad6538c0aa833d0fc21e7409a91d10aa200ea19dd5030f7e520407080bb0c5e1a545f68a8d16a62f642c48235192618fc19d82e923b6098c90583370c2e054c181841b27d90cee5a9948117221dc423a877915c1026612c80bb01c20a7c81794810d5620143c888010fba1fec3d8826b0862167419f80710b06026419d8d89149e42b4645433b81c202ec19f88050f221fe43b987fb0efa40bc135865505820cec107c35706b2038c0f3820f13f90cee402879110021f741bf833903ce29fc1af942319250b061f48abd2d9e2e9204cd503100a1e4440187cb0ff61cf45be8b7714e2227c4f88b4709be079c47381551cda23941af818f0aa2154c19d82c10131160e3538bed151a2d4c5ec88c11926276431f8ae1264e0c2c479446185d20ec644d94e6867f0ba48ed84a30886314c3258668853f096435380bb0b3a0a7c32393f10cd210cc945429f84b21a9c05d859d053e10cc4e9429f8b3e520435588050f2220043ee87fb0fa6096432a80bb2a060ec42ea8583165a2ce453589e51106221c11a8c9303ce3574b35835f08c20cfc14f82c122e917565f68a8d271a2bea107d01f2baa5b3c107459fa05e03822c1c627253d0ec61d8943715b910ce4b883b986165a0212cc0e10852590c12c84330842038405d862f0e62422c1dc853d08520e643bc94810d561fec3be87d30b3a2124a9085830b3e1ab4a438a1327ae336c3138ae90f9234e22cfc0e101761de4501859f0e52278466d459f8176189c57d4583a9021aac3fd87d30176160a12cc0e104b210cc210425981760384214964329021aac3fd87d304b217544de938d13c109662cf80e10852590c92394810d5620043ee876d161629ac5968b3901c2190c36489e51926079c31f8259220d1db605d8afa8bab10a4b2192470d5620143c887fb0fa6189c2ea8643149e2b2ca338c8a8c87488439445d58c4e2a349c68e67177628249718bdc8b3f02ec07084292c86491ca4086ab0ff61f4c2c1c58315ba520435588050f221fec3e98a71271a446c4f681e716f1160e5a78ad5271a29b2228c26303de574c8ef83250cc2311a210c4290a7a4abc317847f0842453490181d508a2028442c8f252dd5128e131959688671b7c80b42c784ce290a12cc54f229502ee2ce80bb1d0e02ec07092dd0be617642ce86e1116e4b7c42d91a1145e367ca408a9314ca27a45dc40bb81c2000412c863d017619dc34e89f10ef22dbc5ba915929c61abc3fd87b10922043c4b640bb817603843bc800081771aac3fd87d304b2038425186cb0176219c2c185870b4502ee07082590eda128c36586cd0d561fec40087dd01760b1c36380010d2a306c34a86ab0ff610ccb018ba317424f1c4ba443390021bcc07089f113fa215451d893f14820b9c3418589149e10cc2c0c63f0cb510ce35283e7264e1c7c2ea8cb513f50b1e35587fb0d2a0a5461692212509) (ReplayFast.packedGroup 6 0xfbc09c890f056a082407c80472d7e262c2bb8b1908be2eca487c2e9247603c40cc8980903f00046eb881e86d3192c1b4481f8db23efa19ec33d041d0ea629e862f103e2bf219ec53f08520cf4af0958d0d160ea2481d189188a4a22473c3b70b1a5ad49f086392d66462406083e3089a01249bb48e58d2e5082471c3bb2095233e12a9032919b164c25c45bd8bba16242de48c987ce1a9479048c189a20b1c2bfc5550a7215fa35dc6a30d75227e44f88c112ad194e3b18ddf2786194a170c0cf05c11ce639c8d5b1192351c0a48d169193356c67f8d0291830b0c15d8962914b229416182bd15dd229659082bb17a5227e15e82bb12f5175e26b85d685c302f417048959e5a3aa40a08d6490db3d241fe8d408ee306c43b881ae81df567406780ee80471cd405b8023027e052c68d82491a31008e0118d5710bb09246b640b7816e04fc0a58d2690b719b421742a586420a94acb48558d2a1a5c55440ef81de0b82424c54320d920ce3af96ad0e6a2414126824902763462417ce4f1a8a04f474b482b8da63c040d781c92c3d20a641482bb217520a653182bf158120565fc8f548fc30e4441547dd92a2250415f89448f4b079cad0479388ce158a073c0e726bd1dc60e4959c8edb18e42c68afc8e63095481a4719876e422a38ac60d0c1e55aa37ec63f0d87163499e46838c464a94a58467fa94a469a33dc46520c919161cc88368c871664417889a8bab273c1978a7c8ba7106c81145cf8c563c9433245c595a2177465045bb8d2a49122dcc62b0a8213d444a91b31621167e3608ae88b1f4a8c33e91e6880b1a5420241258a92049489196448b07323c2968c728b0304943d2457988ea1652147c599051d101620286790cf622942d3456998ae0e94639455996e2535a146ca3d1442288c1464553ab462af22a8cb2d0a5a2c9225cd1fd24d111c604680890515113e12f844e88c304749d7431f9972391a04cc03b0132074c353829f9eb6109c047831e81c310cc0ae4099853e026407044338b262d6a070c29f0c5e00eca87829f03a618bc01d859d01c20ba42239617119e192cacb40e183a61a9c01d829f01c21fec3e9862f0b3a0d24185844726f24fc47e38d892c0e49521d7c62f075e21721e7c3cf2b850a7e0e9803b0d4e0a7c4fa8f5b084e0c7e185812a853f1a9c14f93a50c5e00ec2ce831f03ee07f422388cf086647f464e44478a9602949df44338d4e074c1858fd8863f1674353803b03a60c2c14f93a521aa0b6c21984d10c5e152c2be93b1063e46b49bc9149119e4e8c8ec8e870aba0d2c84b905d26d110de2a580a5277910ce0e9803b0d4e253435381d306163f5414f862f007610cc2bc904288671a9c0e9830b053e00ec2ce8437043e4f54219912718be029440a443789de0a7a219c62f0a96418c22a8e19084e39721d4c62f20c6184c8d5809f001d0e5e0b28326863f18bc21485570ab2418c04f80d513e61a2c40d81672c310b0638c8612853f074c317803b0d4e301214ac4270061083e19e868b0581074e01d859d03a6083c370923b0a7e152c2e792f8841f48940e9c03b052a1b840e985452475074e14a803b21b20b1c14a86e10076466c14a86e1007653a491d853f0b9e520435488010fba1fec3e9803b0d2a17140e9813524aa18946d38c35187e243c18f863f1586083a14ac03b053e54d4000803b27b60b1c35787fb0fa60a5414f82270446000401d8c3921fe4d9c2d485870cea0e641cb83a9041e2b0c17491db105227ec89943978d5e1fec3d8853f255e0cfc2a7843317b631441f38907072e32d2219d0a32112318a1d4c29518724d9c33a867f0d5e1fe43b9829f0ff617140e9961d0cfa43fc85188030f96200437987b1044e088c1d48bdb09223144471810d120e0bcc00843a9a146318c61a8c71156223bc62d96c72abe15a4af183410aa619140f48714867f14fca9d8832853f00ec14f833b9532000214fc59d00760a5414f833b058d0a7e14a859d00760a7c19dc549024e53ea14fc2950b3a068c35787fb0f622e3c14f8bdb18aa52b4553429f986a31c4a578ab0852b00ec2a58295015241b414f808b0372233214fc001067e152c836833b053e04aa19fc42707521664a5b433b8002047409182f910361e4c09542c795da522a14fc37124b50a5696e80010ef21a9c19d84b912ba0cfc01d84d101c21fec00085930b1e0f9c35293cd0d2211fc14f829503a204e416384cc867f1a9c4ae80e10ff61f4c4d3938d08e10cee07087fb0fa64acc01d84610c4e10dc0e88447067e0cec219433f8c5e152c2c9833f0582027ca6e845507324f2a19dc03b03a2189c31780e10ff61f4ca408471267223241cc93670c7e431c2c3833a88e343fc56544478c5e152c2ce8a130b260cfc99c809f23d510de07087fb088e31c46468437175d111e07087fb08e2164c313862f10021bcc3b287d30076152c2a88447057a4ce49ee839908aa18fc04894b30c29154631380e10ff6302c5588ba111925bdc14f44718c4e1f4c2ce94811426111c9c6930526ae322a230c62f01c2200437992b300762cf44b38b2d15ba2c9430f852d27960e6423081d121fe2ce42c990c7067d118630f852d27960e64317859d15d2118433e9361014a1604467446185ce1b0434e868321162c9a223cabd14d629fc21bc52d181d10ce59e8acf271a)) (q (ReplayFast.packedGroup 6 0x148c435898f29ba1bf42c185510bf20b1c3f587fd0d5e5bcc4d34583a666160a4a2c2bd238d0fae1f5821327cd154685194dd0e1e154411380a92a4a088c38793af0aa123f60b384872c3123ae2148f5a8b432dd42968b7c88a71ccc2d043c5814a0f1422947058e0a26a2425c62307ae52f481a4829ad6e2cdc8d347679bb656a430b475385d2059496995a48e933334b2d469f8c7a10dc9d746718c62477c131868d12850d9e0b88748850b0ba499188eb050a246c1b381b48cc705c4b3846618946477c1598ac28abf01549f84511ab0e02646c0450b856209144a140cb8d421ad201cc6df0af6032c01c850b22ca00045df8545143a14e42888a9b16c2304461188d51729144600085390a8a15f4174898127be072481586a30991142e01c80cb0a1630a20c2c69f170d00e636f857b0daa00e433740cb8dbe4674a12857d07e2061498780ca830b0fc436f919d284a15f498781848a171b7c8ce94250afa142c1f8930f01960616115818481970fc41e480ca8a171b7c2bd86d50a1619ba287c2e92b2d142e9c28039000246946eb822900e20a9617482a480734e142be94250dbe467401c93850afa07e45fd940108da4acc47e4039a34a08a401c8d21070a41f420b4039a0fa106201ac0350072344a274c68b0d1a042a217c1e525350f4eae390f2830306047034329a34e4de218dcf3503f707ec06a42d99f4e418c83b42d783b62c1a163c62329610a9e8d380510c5a08949e08008843b17e44b9416d8eae1d9a076c82917ce2a1c15e8af2801b023c3198395001a10bc8d380d3018203442348b370b9e19a413e86e105b1003631980ed0cd2182c99d8051072a023c0b6800d08f24dbc1128f4111da487c26195bc801b05b4319839501da19a4307860b08d2192c332808f267601441e583d30db21b4c45882291e8255f447690530a36505c10e84b3098612fc42c84170abe03ac17c807b1f463f147cb8e051e7a003478241dd9e623d641248f2682db03b43348633072a0f4c36c860b267619948c3860f00a2290caa9808f11da54ec0b6830b238903b607685110cca461c3198395011e0774a0488ec83bb4a2c07685110cc257ba076c58d011e25142348663054e142c07688fd058e4b7c3198395011e3f0c94e81dd026e23b2163c08f0c660e54332933b073201444a286630a164c6c676846905ae19842879295246203b447e88ed2afa0a9c65892df054633b41718a3329aa04dc0ee84e9253a0434338875306520c6c4a3884b00f70b1c03d4947928e29aa425c6c11095251e59f93a91671212e24a87b710064d8c8138c568ce328cc5ba8a7113e22d1c5b68b8717062b742f386c10c52538c33847539b6a0bfc6f0432994762c940498c3481db08a44a286630c660e5494a82a319da48c4330850f2636199416b82a705c64cec0288cb1056a023c16c909d01da252c7a0957d129a56f417c83291bfe55c41f48d890e8e06d40f28d3d08121d4c42543659e8e34fc1258f228653274c1bf832906ca24c449b8697128d253607d82fb29aa0c2a4a5c08f11d9251e5489048928b18cc1ca858d234e18540288cb12515142e285888a8ccb18cc36f866508d2182c99d883b0e6d25064a089451b2209246a94945849a091c7c249419f7235a41258f66924300041854713aaca1c4c126824b1ec91c4e6b282491a9d039e073960080b7016c04384590e252476368929882933f0c17c81492c463de20a4cfc302920c2c0ef86ed06f601d4780891d1d8204ec737491d83be470c6d28fa913a209247f341498292243ea6993d4903f0be47804149829213cc9ea4149903e01d417c814890db132c266847f20ed05260ef8149238606a240fc81f0db645549ea481f83be542c89b4149829204ec0a18e70829338a40a48ec28e0b29140f287048e2b4dac9794705ac822f7a23ecf2d04923c8a025c5492456541481e847d00950da636f83692475183687d800486d31b5436f836922b6004c30684ef05d2023421a8dd701da39e420b84bd097e1a4221ac64911fa08040c481d50af909a635f903481b31e74634405580aa036431a844726f203e62c696b481b303e49bc804d009203641098055086a535413444358c56023437084350352497c0b08f350c92199221ac6e103ea07ec2e74269861603e49bc804d2646036607c937900920134109826906d202fc06786df0dc2036207cc6332a1e03e2150c143028a352207cc055234e084c04680f9077e4a2c38a866881f30154319808d0426469c1d6925f01f2192415086d30cde0b8c54a802103510a868d39053195d03e633286690da61b8417181ad039a567206cc20b1e0101564688054812f1d849bc405580aa03e431a84472d6e4de202ac0550c960a843344055812e1b4c07c81a726f24ec40268033217253e4370817d2512427490e86690c1e015c02a409781f205f41b4826523365a948d39011217200cc026921d00aa18ac307866480ab4f5427e8be1234e000485c964302ba091470e8ff51b3a40347c6822100aa036412384351f82025c1cd8dd721ca4994382823320ee25fc7ac40f98db203e43198369233246dc2c691a72a1a0f2c174841e86d3084c134928b06d1117e43683f50806350a07cd3790092013402180510036005c36c82550002086440f80bf017a030494495412d5248ec677919b0a46) (q (ReplayFast.packedGroup 6 0x253629395b08c9f193c776488d911a083a1e1c5350785252e0468b2881931374064448f8d2e123a253c58d094d251e36a8e988a0b149c28249378c422e3232fc6210cbd24a631191e491fb17b420348dd84562372460c52f25610e462cc83908bcb14cc2f241f38b2607ca458c8672b1d227eb05886b85f22176a6d88498da65b4a070c0e118491b7e1148c1c859b1b7c16647df85d21b64166c4a30c960b323eecc8916f5161e31086f30f561f5c71c839f0b0e2d0224ac7b10f7e1252323c64728291e6e36c92948e171aac3fd88010eca1bcc3ef86fb29451ab61a281a6858b461416291968ccb0eb497946638c56015498d8828896b10a431784b50a7a22c4331851e872b3f6c56741819d5a35bc09e8e688203227c3ee402980520ba443381010446089c131920b244e03f43218030820300a4433810105f201344588225072a19943ae81808ccb469c080439590ce11246704181ab9a285cb0c4101820200a43328c2505f20134116968125c2489c9f39416820329ac980866505f250ac48d402985f24c0433282e90002013438580292d5e170c1ca8dab142e386c08092411962260406881810f360fbc899891b0d5a3cec54489cb03c6253a0c0cc252172246c0c081b512511e6e1749440872b1c2c109804d10ce5a043ae901080531c2c1098867009a534408e817d26021994174800121665abc2e18029184a08b485c891b1af6381c0da826b225100a600082e92d5e170c3cd844310ce396c3168029072a5aca3cdc66505d200a448d9369152e2612385d3010cca0ba400091d9150a0c9cb3b8f112aa205f4b5785c32b2e0accaf78c25123606d46bd8e0725c244a2332c001030a0b6a27cc2410df1118e2c385a488bb1b741f4445b832e27fa21acf511e960fdc6a444258bde16a21b3c4f906164fba1a2c58d2bbd0b669d98a14837714bc0dd4151821e078c0a842d585aa116c2318ffa85ab3fe422e900683033c1c0c08f3e80271b7c424801282eb0d141bd4013802608a4332957e814f4fec6b84013814e4b3431980010026275c2778434814f1634319950f0dbe1b5c29c89c50b5e2cdc1b480a7000a5484939866e814f000431986df0dae14e4a87858d138a15042d7908302ea4394337409b81361e6c2148f5e81370144053809b005e4eec116409b88fe14f495784291bf605c40188267013505be66f8320813718d429e84290e165a9c9f391ab0c2e0d9c0b7868b1e4a146404d82d8814f1094214853d255e2174050958d014e21ac16a929123b121ae214885d050621aa44ecbf3191e079c52a486baac6029a212c42905022172053c53d16aa109429e8519090a2d5442e80a7281244f242ec6351f4d109629e9409084a450240cd1fd2bd9037606d80dd1e6507b60f695a08df308d47b746c580a20f3427c8d208cef38bc8728bfe8aff1e1c562456f866e476c6c044918c3e188c59986210c3e312c30f8c69092219dc36486550afe1fec3d887bf092a187c4758c76892b11d436244918c3e1954248856f0cee15fc3fd87b1092a292445d8c768cef187c983456f8c3e31a2248c61f092a124463444958c3e26c2248c6550d9213742b7857f0ff61ec42488677092915fe74386ae8adf187c2b7449589ba42ac3fd87b10c3e1b248458399092a15be0878a488ac3206c3a744c39bae0a9220bc0a3051507962a1922c83bb09047b7418584fa0a92097cd870ade3d1a081c69b030901868d380610086417405c83ad11d90186b1192750086072c8d3840b076e0eec2d585ad082e0184081905d0616377c3564103881e3284021905d0dda41f418580c11bbe54846918103134e15542be4103815a55545f540618086469c205840f082e16b41dd83b72c4649d40e5807520ba1bb483e8ddf025e328408180611d8a269c0568c9e82073284a408ddf05f207740f281a91c32040c12bd077099907960f28c5d015907965258c6b18f24f1c4d941dd8afe230498a80ad190e2b1c52589b303ca0772097c5ab008641746ef80c1017e41f403a85ad090600b4012802b2c46348c35682f9262a32d41148691040a05c42b0857f098603ec37c812f1b4229442f189ce825f04bc12b8c8e8df3230444e89cd201d1ab67b795f71ee5105e8d384172d9a1e8a20bd1a7081e102c2d683b70086072c82e86ed213e02f4060915d0da654840068417099a04144a644178616158c8a7816702e24712208cab1163a2dd20e5c4f30d46072c20b84832c0a041434885ab0821105e0e595150d4613cc8aa86d1082e1ab49a4886d0f4616ba356c4170086417405e8138882f072c2798416839713cc8aa86d30d461ab437c81cb2386492a3bfcd5710ba367237cd4d522aa1b441f283e70df11c3e12087128df3469c2c696f51a451ab627986bb0d4612f48bf91a688fb11f47a345a1a7fe15f22c1c4ff0e6d154e07a88188aa305d4002452d9332079c49b43c58d2a187c405420fa1461c3c1e2820f29b90faea6c96b6878b428c317855104d61c3c291852d29ba10a447e92af2bb60f141f5452da9ba168485185830aa210a437c964310d6544429686ad0efe1f549c685528df321ac4c785a12146160c2a886cd2a220afc19c86f90d5914b6645852d18dd21ae5d2852d1741160e2c190a28dfb10a448145838b06074c37e95db27c2000237ec5530dfa160c0e995da8dfb) (ReplayFast.packedGroup 6 0x18940e9803b00a606fc03496cb2ad20e643948af4837f015c0e98be317ae1d042ec85eb17da49bc5f8405783a602645e6803b27b6015c0e980990076014c10781bf29022c645b68c3518a21354a0387fb0ff2200c40287730f961e44140877d0d820cac19c95d51c96407c43881ed046e0d5a0dfc09900a606fc58c429185d25aba0dfd26f013230e414886a703a649bc372820f0c6200ec04c81d303424c6c9128699037e2db2148c1d3013200ec195828197320686174866080af02646214053813200ec0d086270b3a1a4c140829100ae245c628852f00a60b443fd87fd181e2eb486c8bed066242bc96092fb008e31f42c0844902d2252c182ccb3064d0b464db904509c62b7c35740578866014e0d086270b3a3a1c02b839900a61abc26890b480af015c0d04291850206846218c8b0866323455e82bd129e4f6c60a42818c4e43fa12ec12706ce012a12bc2b324ed080e185964c834309ac01d81a10abe080a0d0c1d30342026412b833117c6074c5e685eb0e822f5a12bc5eb041e23e2101c1d3041e189c04c820321fe305c39542038c4e0cc487f859d17ba2f445e389c10e8106860e9820f0c4e09ac56785f301321cac198902517be1d045e440a58a9618bc6a58455014a0a520c5c6e1296a0c6a071c08d011e031406392b480f3038c012847700f201dc8b081a1093a062ca2484cd0996073c344820323825544920968c840701e40348206834301e40348777040d01e618580e300f201a40128f3b03421274af89447093e062ca24838b0406095c148825d23820a02148c4432a4252ec58392711dc90a062d0855d0aa109761a495871f85095e01d9003069236047e1420380d2080a0d0cf3b00d21ddc101418b870a511a03cc0692396009407181a1293602f418590e303161ddc03c418b893a511c69e838507f6262a071c30b0f8a01a4103807984063cea034c02508ee152412b81270f8a59140d780a900d21a9403c90bd2a96133c12e8385060901e6012800080d3095c2a48127035e02a401284772a0a0494b228079237242dc31884a70ab601a4185825d2be2062c7bf4069804a049c12b8549035e02a407181ab26860dc431891b308ee591409284a70ab6541403c82810c2a142c034418b9036062c4e54257824e095a03cd05b00f203940d84257804a000412b4069a24e01a2146c7ef105d09762a494db0f8a0094b43938084af1524a6d830b08ee59143e2802526861b94356825704ba0e1c1c2838b20063064893914501ca20aa12ec4772c8a1524012943b0799095e2a494db0f8a4d0c37286ad061602a492d87712b5e0724380834f0a223f0a101c89d0076281a0c5c387200504de1c1845907b9039ea258025266a4aea012c257077a0eec275847727b6088c2b980e7004a02e406188672c2a417409c889711e602e40618203004a04e41858d3d106a00ec41640e789d6088c2b98477115e039c1f38a8320ee5002073c22304ae0eac90f84a501ce217418540e789d6088c2b980e704c61a6412e828104fa090412b83ab243e53d436986d527b61de423b88af051a0ef401883bb07321ae41688a31193a31ec39b96b30d0a13a409b83510ac60dec262907d07aa0a4465082990206326c23185ff0fa217543dd8735139216f411a818b13dd0a460e994810d561fec3e9860b05223214271900e85232554148841c8c1726b46488c8309c602b2168c0e725be31ecb5840e78446095c1d5921f29ea1b542528477115e13ac2b993db0ef221cc42e830b121a182c07380cf017a034462792b481cf1a14a6291c3120243f407384c51bbe0f94168935e921b13ac11185730ef231ec3cb48f38d465454a62425789d61ddc9c795ad247e1b5436989cd08e2274c486830b11e60f84209916d2c4a095a4e9d38f0daa273423895ad0da613ac17c88f315ca59624e6c4eb0dda1062486c2f91d9113a6830890d09d1039e31b82d301cd272e0188cb32ca52716a90935e81c71b84b6840df81be038c6b74305860a591214ac08f052921ce30a96f10c31108621086e4861f102c20796048543281c2f78704829b3a94150814c81130074044808d01160c3c9708872937b16242ee80ba93671a949e449a99f3626924d3c9a70bba178c4d749a7935a17bc4d9499999be0c8a20ec41d13610536693814d1d391d562ee8754932711fc815498f890650423c2d157020b04149e64175a75605d2151cb810df22b12121c24305460dda390c5410a863482273ceab027a35b201ec48d007a139c3c28720902b2b3c4348814930b2a6c61382bd2971260eb40928a92ff03f40ca8daa92f7215cb2749778d820cacb724973866645a446246f18de240624b1ca5d057e2a024b0c4771e41257e0aa877a92570cac99846c5935a24e4a7b896a82ff05fc495895703ce257a0bfc17f15e227521e5c05105e6202496b83cb217e475ca0c86c5045208942d594650daa19bc2a6959f1d7d0f2e028886b079514b62968976908b05940f7881b0c5e290cacc861488b7116c0cb88448cc71b8433148718d2a44ba23dc54110e211ea4adc6251ab12546161865e929f187c2f6839f25d9002e2c6841f00150f4609383d089ef13dc58d445f89b24f2a21ac45f0869117636d845c88b7072422d416faaba05ba147c593051d124e29984928e9f03143a74929866224a2281c5270a05)))) (q (q (ReplayFast.packedGroup 6 0x28e17485c8801f22cc003800f117e0d24041808701020214195888711460ce41898f091c121e040cf8769125248f448f400f800e003c0408085298222fc44380a30f121d944948055123d028e47d886f0576525441c400f801e001c0408085110e028c0b1815f1bd9058e45f8081010a44946f480b5857621ba051c8b30d82001c44388bf2982020c0408085033e066ca6d820f11de057c34b83150f021e0c3b486cf1252187491b891e813b208c41382bf1061003e007860f001e18443048007010602046e58f1b0146247c16f809d1df9028e36c866b036644aa007c083010a3bda003c00f000e021c0408e14800f028c0038215016a034c068834d02c6108c0bd40b5816a02040078085014658ac6558007042a23ec45f88b311ea05ec1958525055208a4a6c8909078a247a05ac6a3000e085405a91f702c6499c28b96d882c7001c00780830102370c0afc8bf11660ce445140b58c1e003c03f871f016a152c993815f004206ba0afd3270e3e003c03f81c902be520c08940b58146001c10a8393209e1cdc42d817b0146001c007808301022b8c6e28083010242dc0ff93d31b8612dc5c440a3801e020c04080a303aa372a051c215000e003c3c986a31b920d2c933870d00561a442b18081010e034c237846b0b26098448a4007842a003c0518163016a1e4c00340b58106020404280bd01a205846e08311194a0012003c00f01060204042800704c63702003c0a32d52003c0be80b5000e0204042827f063a4bc46fa8deb2b3a4d043598dd31b6636fc6f9427f889e0594051862f088e4eba0b1c62f1111028e10a80a30db25b440b142619c2208fc6f24215801e085404180811b95085610a85150102021c0078e14842b5514216853f001e18c40b3807f03e6098446941f385161dc40cac2f90255003e054800f0db218dcb68960f02c7083c0418087010223d447088ef0f3a1f0c3d58163087a0e9409f41638c4a04fe11489088147247c041808711f623d447091d5216e1e9c9e288ee801f003c48f8083010e02147898ef704fe183c77e8f1b013b195c78c400f827e1b4436c8195042a058c0b3809d014607cc309861904c2003c19f434f91ea0aa63b790a10106021c0428509116622fc340954c842b04fc36c88fb0152020c043808111c242dc48f88f511de10ec8ee879c832b04fc8c386d90da2028c05481952a760cfc21581f3042a5af20cac8fb027e08a436c80a9010e02049ca81951166247c45f88e112120cac21d8695069d05ee0bd904f0d464d74267885b01a2145a0cac09d014601fc0b0816510322284b3c91da827f067c9a1403dac4e090ca9c803d0c5e13c40ca95390c3a05f4041808511be0e0c09f836f007e0aa41b386091df23bd42008d2c86df54e40ca861d11be0e0c09f854502fa02040d88da903fa4c3c1ea867707160eac43742a98a8a065c154413f8b5a0f2201ec243032a151436d950909f60dbc01e94a9027e0f340cb8584879b1514a548087010202140d88da903fa1e8c1e68df119f2091433b814b1bca37e41238820827f13ec36d813e879b021c0408e17027f58cc2bd403d86de0f4427d83f1032a54e42a2856502fa020404283cd035e36a48e1803d027e18246f9413f8102021409f86091bdd04fe24688ee807b021c0408e0d1c2e36dc09f803c87ab02d40038081010a33c46f9871b1bdd0f3627d817d016a001c0418085007e0f340cb83670c1238d477c8ef50e3634b21e6c4fb0a8a0aa21b3c0b5000e020c0438f151a6238ec38d8f0c832b151436d8367032a13c42c243ab8102504c3168101114a03b403583a119ed0e2e0438081010a37e43048de8870702040428047117221dc54d88c711860cc415d88db11c90d9ea9c8083010202141b3836f0a8a1b6c27887ec86df1b6cb5443679b8218246e44243848624921a8c8930df2218a121c6dd0612215c121891511461be4437434f8f5a230218dc2f924310b461148c94850318e4b5b8c04846f4b5407140718b3a1a9c0e9809900e201e40e9803b00e204d6353820280e3026409a8c43013204d4631805729ca083c029859d0c4a50140f68071160107b62f8845e80e3087c60992e500e104d602b813503da1d042f985f1153507b602b8099180604d426a85f118920e84357867d207104d60f68057013200ec0e98053046e2fd45b18281026a070454e428189be02645b19027100a1e443fc877310021bcc3fd877d0d3a17c45868c2f050230c430f81bf0cb6144c5cb4281a5ca4fc445a8b96846f0a042f882368503015c029859d043e01c457f828125ca302211bc62509be0e7c35787fb0fa6435a0f6c20f00ae02640e980530d4e2ef40f6823717822bbc5a68bb50c4a1bfc318869d0be21ca48558bd10ff620043d4858708721bbc5e942378132074c5e681d30b3a189437f87410e5217c410f807115d64b945dd41ed80ae074c3538bbd041e02645e18bcf18c62edc31285f1279506fe195901f2baa5a1438b4135961a06845cb405780ae06fc0f68281026a49bc11b8b7d16ea0dbc5c242378c4a074c01d80530b3a1a7474386ab0ff60b441958d59046e2c92168c59d03a63a1c01d869d041e189402982d10ace2c940d0936c85a3083c31283a519b617ac4cf93f88503189487f423783422e8209ac1ed0132167497c813483db4f6c01d41bf80ae) (ReplayFast.packedGroup 6 0x1f6c3ad94ec83930fc400081ed045207220f9c00117b107b655989a300d631f42f483f10db218cc0f2d3d50cce2dda0eac9a309ca1384640951518e906be0ea81e5035d078e0ea81af03c607966408099187e18941d281ed21fe30449378c7c83c72acc0d784890b3a079460883a10bea078c5208c110db2268c035919907924f546c641e5a9aa06ba0f1c1af15660e842fa81e303ca1ed43eb85a90b4a18942c48c3f0c8e31f20f2c4d1074258444d141e38bea459463e8b770b1208d42d287db0eb643ac12841d5835e12244ca820e835f31fc55981af1902187c4d184dd297d06be0d78c7f0c3e0d4c55985ef03aa1b1c33c862f03ca31d40f18a41134607ac0c79331164e1e243e9845283c731d434c82e906a605f40f3818f1346081c593810f113632ea0eac1af09120d4c47b862f03aa29042a59539041e078c195833117462c9c13180a903de07ca0f1c62f2a7231d463f8ab3058621c43c494951345075663f8ab30586187c1998e330f1223144d141c9831e2c9a0d7cc7f156617bc1618c3f074a065e30f92ec81bb188c0f3967f01b9063e5ec826b05b631fca8a8c750c460cc455982bb134607aca4a8789031e065ca818207197a32fca0e419786622acc15d951518ea52543c787cb0f121f4c0f58623032e316c107869709ae1f34aaf8cd5187e1accb5441979566049c276854909523b3c1cc842518ed063e6658cc91e561f34103964d041d0626559818f1902215c0c4823518f9063e0008ab303a631dc114822b164e063c0cb824118fa179c4d1819b18fe5bd400996cd187e31d4a2a8cc7015e18a482284e3258e379c400826f262d066e15e911f2c91065e0e98c77044a5264000418f83a631dc0008ab3045e08d493a8c7c83130c2442b81dc82f705ec123824d1f1905ee5068fc082c71a943fa415f846a25b209ac1eb18c5039e2a58019002e01243b08051276231b40b080cd041503763c49138816b18cc0b484490b1a426c02a8304813b1a5c8c64087865a1a0a042c3311379020e19a89bc8103149c425407f8bde0e94ae587e912a100f606f80dd1bb9001e437803d0ff6001cb79891500fe228c34e86ab0bfa247c93788d680ff001c01e87fb2c92228a01ec08300fe021c3b2873d007a0204042809d016a00f443f91d31079027601e8353026a001a041c07f010e1d9401e8081010a1504a0980831252221a041c03d0102021444094e1159d01fe0418087044601fc04e932280ff0ba403f81270c86487a041c8b30efa00f404191f91145027601e83532b26001a043c8ef013a039c3df8083010e1e7447088f5007a0d4c00386a7027f592c914842081cf1efc03f8083010e039c2c6813f0f3a057c43c887d0a7a1b0c7bb82ad2512026c19e84b50ed9057e3b2803d0102021405ac331016a09c209fc765007a0204042887b066209c415d886081cf24243b2803d0102221c974886e813b027409f8765110e00f4040808506620c0204ec7a902be23ba01ec8bf000e074c484809d123e228c009803d000e20e482288fa813b195401e8007114621bcb24891e807b22fc01e809d01cd057e04380810c4a488a073c00703a6242204ec09d01ce247a0a0c44911d9039e003822900021a9c03f863323ea198cb6688dd01ce044e009858d068a5ad42a640e78dc201fc0b881890b9d02763fd82290efa1d94459888701060204042832d062e09e413882e70c520ad444c888f0dc24e9a01ec8bf000e074c4848229110e1fec3b2862310de02040428274800f090c45f8007007a221a003c86f000e0ccc0418081010a0aec073809d04ee1b240c787430f1e446a073c113000d02763b4878d2235001e0038852807b00f400382430106021c04088f510a622fc199809d11de11d40a0409d924a027447d86db0a82039a0a0c7bd0227078c41c409d800e214c121809d066622fa04ec531007a24941218083010e020447a88bf23a6079c39d87bd21420d3c23984750a0e0ba4477854f0d4613b42e184c8807b027401e88fa813b249436d8539268500f64378243117e001c4298333007a22cc49291d303ce1d0c3c793310fbe247a01ec00710a600f44928cdd11f500f601e808301024404451403d848622fa007c695276d001e4928243007a42dc351800f02f6058c0b2816105d2170c0af800700fe021c040809d0226065cace95af0ec6587c287826700aa384c052885b1b6e37e467c813d0201044e17481650b8601fc08981410092206c0cd832123565484057419b85d2099c85c8e13234d050604380811b6e376409d883882270ba40b2807f0cda23b40a0811303623c0442d904f136a1b540608e2f22da502c10481a3070613ccb4a414182ca0ba433688ed009242e414988450886216a04ec00f02f6058c0b282e90b86001c03f80811b52065c024881b013a19b4018819b052502760408da900ea021c0428e2b1cc23934686826500aa0504895809d1cc905ee007816302c20ba42e196af02be22fc8598f1102f5066e1338443108a5af20bdc081010a23ec41c81eb1ba637446d8831d1baa0bfc4514163801e0ba42e196af117e001c03f8083010e02040028981064e4904a90826702c60474091802121e205ec41c819b1dc236f414a80ae83371a8448a808303d63454358835082f701fc240881c82c7426477886d50da60124986415f801e)) (q (ReplayFast.packedGroup 6 0x18acb2188bd1152106c06c805685fb1a7401d86ab0ff61df45628c9505860aec64c8b3327e24b9412a901f175107a60f4856c84eb004c41d950f12e1087e10c966080b3076c823805883b30e9420241c981a203042e740dd8c0e1f32042c1652a42110c65283d2808f26ec00593d500d6561c1a48d708017002ca8a81d8801700045df800b03b21e6c0e480dd183a1a540428a9b16c2002c0ec86a1184e0b0c30f80472cba2e5417490b7044e30348c8807f1a52300a0e4c0850392083a023ca9b01ba307461385ef05861a54042835303b2011c58582db06620c4485b820f10950376042835303b2011c033889f0452309c1078c0d1616261434b833107ae212c8f74085982a0d4c00581d9008e28740f38085183a019c114897b184e2c2c4c280dd040e32f2042c1e7010a14c454d81d9008e086c3cd8c2684374cc4007c791001d072685b81d88017002c61140858666086a005c0010392307400585b116c22a6c2ee8235010a07749ea898b043e0d24065421f84c6476c174942b054a0be4a90908d0b8620ca0e4c2290015032e1208f7c810b0cdc8ed8b888017087c042858d03b2019c613821b16160afc311833106a6032c2d8804715360b6c2f182e916c209040058235198a072435185c30d060f5c3488e9f0b6e11cc17e421f83b202140338c2704362c2c15f8331172a2a6c3d98b60810b2a6c0658c1d0436011c0428b0a819716c454d8b61046a148c06581d903ba1b5c91686b3041e305485a94508197032c3158c268197076410f8001177e09d417496af15361b4430e8047019641a460e84ed2a2a30344c5820f042a01fc50e96a91805087e54d8001177e0b0c5b0827505d25abc32a8c23046a087c31882db1ed5032e36880cb0d42162c6b987f484eb2a6c18981d90daa5a3c613800104ea0b0c5df4275862618ec0008b8903b21b54b478c27183a17bc34a863d0c3a086c6018b950656596c13a85290a66514c0c484f718190c4e316862b1536000460e8c2705b626142f7831197120d247d64275808e300c5978c14843f1b540ec85dd0bc63074a328c26843b059440d41d983b208740008bbf06620cac58581a11729076610e8c290002076401d86de843b30a410e821f043a30a43158274858f0b1c37d9032861317e4385421d985200041148a9b06122bac5a4869d0622309c10e96490c7e1fecaf78765119d0c4604d8c28861330a41848c27013708a4000843301350c2654d85f904522c2c5b0869d0e1509d660e827500e10236046808f235504f62a29342803f1cd409e801f03010c1635f852b0f990c068738a9685bf4f5489342ad840e329a0d7c0551051026e0098067034e090416f809b055a0cc40d742ad855a2cb459c8add13ca08d40f382071e51026e03380131536463c5658a9b05be469c1cc858d0026019c0d390c50ff6200c3d887cb157a274453881e71422556c5538a7f18c2026cab742df8482019c5468bed16a60c2c9d442ad8bce17f458241afa9020aec15696f3055220144f881af16f90ab66118c8b149e137ca0642a990a24474b7940678db245540008066852b0a344aa4067a34e0a5411490e524e2567c36c82a92a1a0b7cabf82ad044a019c3ae8a1685530a54114959f21ca1b64938858d2a1a0b7cabf822526460aa418086a307950c069dd86a31cad0b7e36c800d0882222a156c22912150aa602a9188852b18cc36c866e84fb09f402a427f9c16378c1258cf484f31acc6ce427786163e9213ad50f007505ee0bd877e84e33b5483e87f684c32cc4314862318a904ce64280531659001e0038132848b001c3884243872a438457d82c314d508be6808188843700045df42158c3e1a541618972841704642c5822c841308fc122821b26a107fe99182e9009a25fc9bc832683e731cc6478a550a0a2ec20f6cbe91cd62f5a0eac1d506ed07961a495210985078e21388e683ab260c8ec41138226222a0e4c23505863d9a0d7c1e7227d063e11a819a8313063c5938b7703122f640e48c11035e31dc0f1802518b506bea46818f96ee062402b8c8103923044a6a818e80af498c0d781c91822075402b8c7683ab075463f81c9182208a459381af18ea0d142c691a718b6083cb5a8399166e135461f8055215618a452087fb066a123a0eac229164e2acc2fc862311fd06be0f681e51566075463f85f917b20b0c93192c510021d6412980650d4e07246088c77035e4a1462d839909ea10620f6c1e517b22acc0ea8c7f0bf2498c114870b164d07960c48b7683ab2acc0098c770be6498c35381c9182207945ec81af0d56316c3fd83b50fa630fc31281d483cb004c0e98c7683ab49549c58c7c83932ddc0f28c771566072464085fd03aa1abc3fd87d307e21a7404c803b187e189439f8c5b124244620f2cab3039232042fe81d50d5e20043ac83f1134601ac000822917b2555c59341c987e200040e481e504522c9c3cd818e83cb075463b869503ca31fc30f893317b2078c62d84ed216e54545209503040e44dc63a833319863ffa0f2c3f103e607248b281e309da316a0e4cab321d62acc63e81c903ca2ddc11a8c7718fe187c3aa41e58db207b45598c7d0bd20fc40f241ed98fa072463b858903fe07b459341ff83aa18dc31e8c7f11fa30fa0f6cc7d039231dc2c48ab30bd207540f68c7f0c6a101c61f41eda71a) (q (ReplayFast.packedGroup 6 0x7b43e68243199507b60f6834906a255c4053952286a30b6c353830b04863e7a181c6270c3e234459e41ed80e200ec2a29413244a07b401d85452826545c2ce834d27b602645b2869d060507b601d951703121afc0ab81ed0bd6187ca8d8cdb0ace0e6434e877712da13745ba41ed80761514a0995170d4e07b410195290607167404c81a302ae062435f8c590acd09760a98165063a174c3ce425789de104a0abc59d0d4e00ec185815705d2028c99196812632013411682172b2e290c069825682af01c401d854503da026412e8ad307be25bc053815712a9097604d93db290d07b6a0992248263026c27a92cb08f5029e2f9859d0d3a02641a681d300e200ec2a294130d561fec40287d30f22029c12e81a30b5204c418183a507be07b41bb8356860725bc452835717ad04c62b583a52a3d029e34e85f303a600ec03885450b3a504c35587fb0fa60d3404c89f50096029c2b5831f2a3d029e2f9869d0132074c038803b0a8a504c35587fb0fa60d2461c85a9014e0be47e340a78732167435385f30d3a0d340e9807100761514a0986ab0ff21dcc31889f50446089c1a4830b02560bec016859905ca1f841818131050601d4053431f8c4a433a0d7c61f0d3a06bc161927885b3055c4ba404b89ea012a0d7c9f90bd62c0a042c3ad0b1a4b34316822511da00844b2887305b202141df40418a921de4020831f005e166c1a840b5816a06ba1cec6a7073a004c03d439da4ea327a1bac0a3078a19541ce820f06ea47e40a987e686eb1df43c48374878b48a4107439d974214cc5cc809908522ea4114890286eb1b341ba8533154e5a145cc437595625a145d0435d873a002a16acff708b20b521adc4fb0d710d6627c8ca085df1de4014425f866209cc0cac177205e5be2014c001005222120c6cf770311012e093950522a2012a0b7c8b7031101a6114863d05160ad48ec8337025a326c5f9806914aa0ccc1ab87890fa604fa096c001025a152c3a9814f84461a7a096d153025a454c1e2406997e6249c1148c9b00d2077c0b7925b191e40bc0c6814f1761063601481c5032901a61148c9b0152152c5f98ad100d240bc65196e30c3e17bc0c68bb1044e569417482ef0fb61e441ae83370642097c9d7418d8452326c034902f17e6053e195814e80d301a4475818880d318f4602806917e606341958d091761063664785250a962fcc639807b092a1e241ac833708a2561a0b7c1eb1375053e475860517e62b4434a8ca30c3e17bc17787db0fae1e443f993310916077c093925a827f04fc5f98a5515a20624302852b029e150ca098ca3042a26ea0a7ca5503122fcc647889d029e2ec40aa877b170d053e52a81890a56181456883330436328c31e82e904c6476c44d920b25ca0d6c19b8153194217143e783590b1216943c483990e7a4dcc0c68c73091a1e92096c2e90312295431e892700021de44dd807b18e6043c7ef88bb0f5e1ee4850872f029e04b413191db06ea44c491c816f0ece1a2c1f284ce878b000445b8ca3078e323c52a877918e626ec03d8fdf0e460f121e3c61f0e32326a1e2cbb1065e1d3408785350d2e1b3c6d787450a9e2f94a2d43b580160d3c1ce8c5500ce312a1d5c00105d24c8c4bf898087531ce408043a187e6104c005439591c6026a1c9c69523910e2e132816e86df0cd45994351842621ca16fcc0b0d5509b629e818881370b7c136834d259a08a400086a7234e026c1e3835106de2fc400082db167a0aec13b436f869a000416f826d0136469c96683c706a21a9c11482db06de0c2c802436f85b62bec15e827686a308a4966822b044a2a341a8836685bf0d3400585fd0bee026c567426d869a09b41b782de84db0e4c1a68229259a08ac112826d06a21aac3fd87b106de000416d838b1f4a2294556438b845208ac136963b001613641ca84b507150e562c683a90cfe06221c9c09b06990e2e882818887072b644f5946716cd0dde15d82c316290dbe353892086cf2b3c3858a6a86a3082ca40434d8d4e002c00080e10be202641a683c9069e0c2c7e5434f8ab2002a1a6c0e100e24a0401d434b8d3a2d4a19fc05717010386353800100160c2c4d880e12b762b1216fc00b0b1a18b484d91a722fa0b7a10fc62d2d92087a19ccfcf049635d218bc2630c620c84acb844305661e5a18ac5e100150c4e270800a848b1c1c122431185a657ec131870123b251a40cf82e9163d0bf666f88b085df1ccc2d442cd8742002a089c6e102250aa68ed82632a4207949af40d98b3600ac13382ef21023ddc9e8409180762fa202bc03b17d2036401d961b1492015c0488b3305522b12048cc4b0a6e16c404885b10d3a15bc97c8ac5048244440e082351ede079c5d482f3059a3212048c6a719323274b76878b05f9015e01d961b01b216c434e86a700ae024464c8c9d0d5620143c882fd8ade15fa048c05700762924b0d80d90b621a742b792f905fa444202bc03b1492586c06c85b10d3a2ccc02b8091100a1e44562911b05fb079c8178c8481231a7497c86aa80af18bc35386931932327415f86230d5649ec3fd863f0eca0c1402b84290c2e3e9c12a80911251036606c82fd08663a1a17ec03b1929036634e803b0d5620143c888010de61fec3df82fd2c36292464a835706be0cdc6c0856f03ce00145998c8502a603648108c9881b3) (ReplayFast.packedGroup 6 0x237498c405781a60e2a01cc03904520384a40809b00a6015c03c8b8313e22d4c56e85e72de60aec38587fb100a2e143b28791002603e4079838280f3015c01c822901c2520402980790026090c0488bed16720c2464f40918bce08d488f96f280f300e4114805701c20904a4380e12902014c353830b226e3dbc11a8bed1672322c4db82bb09c644b202bc0e10072090404d805300ae179c2fc91a727120e746378a4f1706327c1cc8013136e322c37a961080af00e4112822b045218b496680e12902026c029869300ae004c0e9815b052e0984a5581890d7e024402f85670ffa01e411a820d066a066c52940a785f236a2048c9f112da4f1c5ba407985b2327a02bc03901c20904114858d0136014c03c8a4f13ca291c4f8893f046a138c822805703361fec4008a3b041e294c3d88759267603e4127839925ce2a446f3826f27e501e601c82290b1a026c070805300f22df456e896d00be138c19a87fb10021d943d886f3058e2e1499d8345073258445ba40798072038412082290136014c349807912ce26ac4db823500be066c3fd89b9012203e44cb4079807208a42c680e12902014c353805700f61aa43fd87b100f208d40538b2d18c6066cb0894c31919024621894172d72024c654407981c231bc0898c8a80af038412082290136014c1a2877900be2004379831b0df2327c59c893718a100e60709481007600e43188b8114924be402b89b10122321402f84e300f1024601d89b102b6493c60381888073026c0488779007600e4070813314924be40a08c68812300e4070948100a600ec1a68241282e04cc6258b330c0e06cc52492f9192a46f40498235195100e6070803b192a00ec04d8039067e4b7404880e102ae0d3412080530bce08d40ee82f90262331c59981b304f50246315809082af18740d1809186d209d201cc03b01c2026c02986a701220c2c96e92b321aa4c64120941705f204c416f9413117a0da4390817902ae1a2c34295d109de18acb4a8617040200e436291ad0e7104c65128a3f09ea48aa048c053007604c496e902f00ae024416d900516fd04c604d80e100761a9c19f94170dc64acc572813128f20bec2a084f50b72161464e91611c0e3f746bd8eb9028a2642098d319067e026c01d868d05d604c451282df06d2055a16fc0e10d4e068c64e836e81c30b7c01d836701c10dbe01d81a513be0dca1b3c3e70b2649b4a4b83db0d0e17021a8d213031102362c9808d0c9e0d4406a862f22b20ba435283e7279a1a4423f907f06ae04e443690cd1d1d0d5e317843709320a4a1a8c593011a02fc06782650971060e2c98182847b164c10c823d0ca230aa19fc03b067d0d3601d8b80869700ec6258b33295e3262197d16d04ad0c0e65a803105f6246c07e90f124810b7e11592cd0c5a026c3328225196a241a16ccb390dd6293a0e9c09b0456074a13dc6930ace1a74a9489f104f62db2106cb2512ce4f1c4f241d38dc618e41db820d285254620dfc779013506ce1b78a48828326c4089c4d5014f1abc03cc8030f9610ba031c03b1361014e04d80530b1a4b3403c80a70d4e05040318acf0cc61b84b668113039206cc66f8cf301a9018e02991a714e21a7402992cd00c60e641db83bb154e2ac426a90ab15ce0a9c9c1414194e21a7403c8053151a050456783670bbe573c5654141951a01e453580530b1a18b496680a700c615943538693016a4cecb5a941713a20e6455381e7058a024c15640c992ca4b340a040a780a6029c9c4809a814f00ec5628a7f014e27441148ba704522c240318565041e2ac453584d5035e188c3148acf07d62a9a053c03b02fa029c4df832f045229da053c03b158a018c58480a7159e2ac426a8565041e06bc04d822901f24e7a053cab100762b1403184d5014e19542b2820f035e188406493e1013506be48987a0814f2b2c031869b0bbe029c8de40c980762a7c11488aa814f124404cc623045229aa031c063157a255404d86a700a608a4115822500262b3c18592cd052e2a3404c869b0bbe0d9a04cc62d01362b3c11482db14d6090c5388acb15620cc43118ccb0d3a4f849799613010a2742031c03b00c62af40098ac480c72af40318079807601c61148ac480c7026c56784ef00c600742ef8071054e2b2a038d4752c7d018e01d8ac501362b3c4aa889114d62ac431184dd0d5e1fec54c89d1066a0322029cac50077074c04c803b0b3a1a9c03c80528077014c038803b1e6e4894031803b00a601c479b809918aa00ec02981d30342018c04c81d3035e2d2c0538a80835f187c031803b00a6074c04c826b16da1a7435587fb0ff220143e9877d0ee61e440d08b9924aa06fa031c03b00a6074c0d081d3035e018c29983031a0e0cac1a586ab12b61fea031c1af0076014c0388f37244a074c5eb832b0d82189401d805300e23cdc34982df0ff61ff43e6806303122dd41ba8c70835f00ec02980711e6e074c2ce82d917ae2d0c5cf81af14e90b6616c83038076014c0388f372449053e0b2814e83db506c0c441578c564b7445e8872817714640c4405383a6055c0f680bb00a507b60f6856500e107b60ab8b2d0177026405d41578076234403840bb817600ea025c09b259e012a05dd2250d4e16741a68b5d02ae0c0c3fd86af0d5654c433a867303da02ea181c3030d4e0c2c0ab869305b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c03442d382ae024402e862500950b2e089854701b9059e0b381888593085414c42c7918a0a62001c00306b1097e001825e832b000c0ca42b78006326a034c00300d104b6001812c827f000c09f42b380063f7a023c003008d07ce00181f28547000c40b4299800626ea14bc0030fb90a16001889c84f7000c650427780062622137c0030b89094e0018568848b000c3f2423780060f0210ec0030591083600187948403000c14c4177800605da0ffc003070105ce001817283d3000c3a641d9800625220e9c0032dc5071e00196f88383000cac341bf8006249a0ddc00317dd06ce0018c328363000c5b541af80062c5a0d2c0031795068e0018c408337000c4e7418f800628aa0c5c00313c505e60018b5082b7000c5b9415780062aea0a0c00315a104f60018b228267000c59d413180062be2091c00317e5046e0018ca28227000c62b40f380062ec2070c003191d03760018c728193000c5a240a380062b6a04dc00314f902560018a548123000c5524063800629a202fc003151501760018aae80a7000c51c404b8a5e135c0ec40418bb6002a01fc003170d00ee0018b3e807354ec0c4401f88f20622001c03f045200ec0708c950006090417c82a2800700ec4d88039003e31a426a8565041e014c0708c952de6200c3e5800323e62fa2001c03b1362014c0708c952de61fe43b9869b25f2000c5d4804104822e04151823505ce0dc402e83068073026c00180390076321402f87790095017e01d803901c2325402f80031752014c01f8c852a6a2fa411388050f223cdc64c892b03be0cac34d81a509224c1ca3f95130446118492d405f807e00e4070805300765bcc02f8c831e6e58f2020c03b007200fc09e8c85008200e401f8631027a46dc107803b01c2014c64a8c692de6135440187cb007615b42228062808303843538041193a00ec0298241192a532c5c0404181c200fc3188039236e00ec09e89a502361fe43b982370006014c1698a310c96192464a818b066e2ea4b678b80807f024404a8003007601040d2803901c2014c64a8c9917022ea431581c1065a2fa4b7986e129d21fec8db803e8123024404ac04100762cca048c053057a01040708053007632540488b808083000c01c80e100a61a9c966858d0082198c481841b012a152c0df83ff06021bf4b54805f03121fec3df822519c200841b881ab02a61e742088b2518e2066c5ba409580720e5404a80c90d4e00e4020866301462c9400180e100a60cb45a18b9f031e2e7204ac0c901c2028c02f88010de6000c0298095065a037449b8b9881bb00e40208003065a1a9c3318bae812b1a9c01c80410cc62cf401c804102d6083c353866301c2028c02f88030f961fe43b988010de61fec3d480031206106c1a9948102fa014c58c8b2d16722ba456e888312ba2b9caf1843b03765b1cb678341074e07a40e380950c820912064c039008205ac10786a70cc60384051805f10021bcc3fd87650006014c06482c70b3e098424d40c981461a9c01c80410cc60384a40826100060adc2b340a38d4e00e4020866302d6000c07080530bce17e454b8ab9189a4e245558bab18d6321c314852f0d820cb40d7404180824b3401c80030d4e0ffca0140418072026c04291a6807f00ec349951301b9007e01c93db0135000e01c809b00064b3400f854502d608ac112803f03c60084ab3403f8006026c01c8229259a007c1128545007e45cc657403fa34e000a00fc09b00061a9c01c8229259a02d4316801f2d520edc1f190c705fa1b9200fc6a70072000c11492cd016a00fc0c4801f0c5a026c26880410146135407080530d4e25746458c8d057a0244a7140a38d4e00e40018229259a02d4070803f0312007c316809b09a20104555805f10021bcc029895d18e224dc61a403f800600e4114833d0191007e07086a70072000c11492cd016a046c3fd87b100a6007c95e839518de2c9463882bd01222dd200fc10d003e000c070811b0ff61ec433f401f814600fc991800506c6007a01fc03f0071028e01c80a3007f05943538039000608a496680b50136014c1ca88ed03c600fa051c0030d4e00e411492cd016a014c0d5854b0a9200fe5928c35295e31c200fc2e91301000e01c80e100a61a9c07980a3193a017c400875900060ad416d93ab21aa094c09c806500c6007cb2681ff0369007e17c836d2d59000e07980a3022600e403181d110ce00ec07086a7193a014c86a9319285604e4001826726f200840218123003e266c5c04003822600e407981d121aa04e4a1580a300c6219c07086a7193a014c8ec83430246206c4a180030da21b54142836305f206c401f96ac8247044c01c80f30146026c029803b0092048cad9932313520d8ca6f834a822700ec05180e10d4e327407980ed04ed028e0798039022604c4a42862b0146435402a91d90a1e110ca9082b30e9e15843cb859b00a20292098c62b007253a43ff96a10a7e435498c805505d251a443983270d161a140cc819f2ba203c47929352822703cc01c81132d42015417491d9064e0d840ce9322822703cc01c8055054903ce01c80f306220682079c2630c6200e40be80e100a61a9c64e80e300be20043ac80f3285e044c20b82e92416015c10e8bfc8227098c13582b505960a0c12782530ce20d844098f9881e7068401c4079805a) (ReplayFast.packedGroup 6 0xba4000805706ae10dc18e8842811b020403480790a9653a4317809f02c202340004079814a031c03480e9124218ac01c82e900ae219c0e886e12d4218ac86a807900aa0be48ec930b26a20f440cf866b0c923c949cd80f10086408a074c0e92d421b8417481d126465a040ea8057033a4d42074c0a5018f0adc01f8141023617bc18b82bd04f600040cb956904a5020619d80810c5e044c06385290d7e050405282b70d2a01a412f8122810303a4089950f02360294a998123057e0cc401c86bf056e1a54177808101b903a601c85292a1e046c052953302460afc19886bf056e1a5442540e58a4e410206ac03104ce5a2c30c84692735031e2a28069012f05a41748097064d007e0b4801f024a15240b480a1210247b4a4940b9a8ae0ebc687894b108a4202052c069007500e60b48038813f01a407f908100de1b5c04f80c1014a02e40d681ab2be64bdc327823f05d20c8c48c864f053245ac063868506b60f8c16084cd093a13f4473840f193a06d2063c29922d63dec327827b01a2031c348802d023e163448080d514b6112c187930881ab0f941e740c7806220741c483e281731b5c05280d106d60c8c12c868f0d121a341ad861308de133a052c0d1018201a4211846508ce4bdc1b5832304b24d7204fc06901fe420401c806f02d606b4af980b9014a02f404f80e5273616641c6838707420ba419183271232183c00484af04f6082452d8298815f3ce475940a5a1023bac057899905e2029205cc0ff00de05ac0d595f3035a420405c80bd01d2039400289191ef603fc95a83192be606ac840806f018e03ec14c800904f644cc1048d7d1ede16cc0da40c7903a206cb5986130b8e0aa205cc06f01fe074406a406f8ffe038a01cc34d0072023c05c80c3018a031ca42806f2a66216201cc34d0dae00e4a9981cd210202840c4868f06a60c8c19380310556248a0c4c34d01424204034818906ee15d41b981ad2be607d405741cd86ce0dbc0374039869a1b5c07f803906de01bc1bb846f125903fe1328327064a1a34b3d4039869a028484081cd035a06acaf98d1d196600c4193803906a603ec16b81db06ee0a64072861101fe12cc7f28d3c839b0d340e6806f039e453a0e6c16b069a028484081cd0ec207d6a908d1c839b03547c181cd2bd206220b5c1f503f502861ac836906ed01a60349535014205840b291db24c218c4a429271100e05aa050c00500d254d405081fd03ee521492084430d1a0c647518c2a83ef01a40fb80a180d215140d682e925a501a6906806902c2098c318833f285e0682034c30104520adc03481130c4a09ec0df811b193a02843f187e88143098c05086310cb6197c31f82b502d7105c450406984c618c4054854b2d5201a497886e51ffa0c42037c169069a0e02034c5cb0a961b64034845080cb080403782010b1a18b4b59841b02d60c6c13d83cd0dc6505c36b8541068a4e6c017802d00360e1c1c8937f040a05d409c8e1b1b5213bc266825704ee0a8c2a780650a061f043ab80cd04a1081618d82010c5a0e44017858d040a02fc197435b81a20304063867a863708a4100d2dd022608045fb82b7193a0804371831b068a4d0a18dc27b0b120f3406e84750bc908060a0827b193a0adc10092550fb61d6c08d803b057a093c066c235007d02ce959800106b60f841b1846b05320f34059831b00ea102c0668e2127364454695811286374acc05984bd097e13042ae837b0ae20c6a1bdc6e306fa161459a837b0e720bd476f866b12021a421eac34507a905d637181f902e90f561b18c3a87a700ec311811a879b460c000835b079a03721e8d25906c24c8a082d1c3020a18321e6c00106b60cec14c810f01290f2e0898095012600ea1e3c3bb02810d0613d83c102810c560338ac485bb0f041dd8c9483930c541e08ace8347149429481a281770dcc13682dd06ee02ec01595b680b3163415792cd0c66426c2d783c7075a32cc46e817119620c9c0e495210886079402c83750312183c42041c98dc20d040e48998878f019c0d386330b1a426c9668013045208940008141078e0f2a162c69705890f2e01d80e1012a048c5f082bb1a090f1eadc830b1ddd002e1fb800a878b0ff400543c387f2002a035c06b00150f062f4800a877717d400543b187ea002a1d3c40300150e8e1d1800a873f136c005439d89a6002a1cbc5fb00150e562f6800a871713fc2a6438389fe158a0c4c51b03110e0628e818886ef147c0c443758a4206221b9c42903110dbe215818886d310b40c443678aae06221b1c555031105c60b8818882d305a40c44359890a06221a9c48703110d3629f8188869714ec0c443458a720622157c47f031108261578208854f4b34153434386561eca05bc10d016d072606381c886831b84956433f8dd2206202bc0bf00ad087e10f8240867b17bc1e1431b8c562c4218bc5e312890c46a3983b08613043c14c4307862e0c2418384c706210c5e04a853702250c460c4852b01290c2604a853501b90c1e070853101290c0603491da85fb000414242eb873e002a16fc43500150b662c492550b4e440c1cc877704a50aa648d8140851708a415b8625022507860d082a881430bc41cb406980d24b7c17480a103c20c5a050c26300d24b7c31b82a5138901a6131863700d20a2c05082e9150a219c792866880d3)) (q (ReplayFast.packedGroup 6 0x1940918095050a00fc4af80f280cb163405a402980ca00a2050c229014253a41e940a1814202e414040bb8142046a05cc0130235028630f82b70452028205ac2af0175028632a83d28063054c050837706a600c2052c3950b1d027e1a686d6811f3f641e28d768107081c40a407387ce0f6a034c30100cb01948ed952100d2098c31880e3030a4d7c02480d903de32cc01894a1241501968ed9521159a1c0202cc1bd0b8500260108008804b09b41b9844a8013004401280090052046c029c2e91d42000413d814101ba025401d803f057a000c11a8299062e043c15b8053045651b41b6836100ca0c8c1598a171c81014e1748ea105f23962014c0250236009400481d905b6014c34b805907a600a202cc27b0282178c66b405380220372014c1d9060e08743e68789012a0b1c091400985d200a42c59441279a0abc03b82e90c5a08ac1338008805300940bb801118ce0adc17486a510ce164c9e68691055e1afc02c807704aa099c4838053020a0864a96802900760a6406e811b012a050403d833c80531a9417485930d2253ac008817525ba49448fe8d2100e600a2029c307043a0764029808300c6062c164813081070c1c10e903480ef0ba404740598d4a0ba434882af0d7e00940bb801118ce0c1c6128001052208740ec952d0fe618fc379865d00a72b3c0998273037500961748867004a355493793f100020ee2012c07700a6000401296a080a700ec03b80590d7e1634029862b0022020c07c933b0732037404a82c50225020e13d81410682048c142803f05761bc488d40778022014c03b407985d2261c9028b5680ef01dc15b827b007601e4b50826d0d7e020a03cc2b704f605040918285285901de13d82b7060e505c03b93191a42027c03c80950076044c129843e813f02d413d4079838e0adc2c48c67212501de13782b680a709ec31583070022004c8178195282609d415b8c67068a162435f8053079a087498c96171a420a24021884702b9014e35f830700a61fcc40887d70f6e01dc02e89bd027901de2c485a308ea1774249809080a7162405285dd00a611d42f281af066a063a029c053066a04f2012c01100b2004cb7a838a8023009403c8011056e0f1c012807900ed007678c90130a02402a008c079004a248400e801080ef24847ec401d824e01e414c8025013e0ecc24e82f9017201dc00e932c813f01e401287770002027a05cc2f91fb1027e1858207050a3cea03bceb51faa05140a18d7700ee3cea012d389013e009486a9614813f01e401282b709d609ec85a809f016b1b1c04140a5816a018a04fc07909d642d418382b704f616243bc8025038e027c052877727260d8c1cc86bf106d029627590b500f20adc13d85890ef200940e380b901860e6405282988187169c3ed8791028200ec0918285223502e603c809f01720a6427590b5060e0adc13d85890ef200940e38645014902e637086bf069648ea052c07909d642d418382b704f6162434a8779004a071c23b84a1242e0d2c08686bf0d9e0a243a285dd068e09dc0c98156813f027c27584771192027c03c80250ef213ac13d9389056e327485a9651014a020a05ac3350335020e18381410076020c04a40a5879632da04fc4eb241e0d2c23b9505242e48640128079013e1a94a79409f8d7e0adc34a8307077a0e643bc820d04f632749a390d525661f5ca9787f326f205cc047ca851f6e0c9a046c1cf070502066c985011b3101e604086a308ee21740948079004a45e203cc08d09da1a8c42e896108ee023c1c2807922dd0236046808f90925182046c4ed0d4621744b083ed08ee0484094849f2bb2022c04780c325561324847914e8103217437b86a309da11dc094812112c2518c08b407981a2438cae0406f8d2e039202fc34d0a92037423a869702461514070854b0226017c35f8523028201bc15b8079045200eca0e829880f318a4114803a80df037403d859480bf1b5400f80f300730cac0914029897a12ac1d04021803e18b400a401f802a015c00f95330042152c04f81650052078c4ee40298002007a010c01f0002050402b811b005200840894029802a087c2f1927504f5008600a821f00421fac3ab80a5057a093c93a80cd04f5008649b80a4803f2214052801f0662017c02b8179002a0894037802105f200a43328002803f048c052805702360afc01c801f01ba149c34b86bf1095015e034806f016a005200fc54900de0054115904b2712049c1d982250002559a00ac01500721afc0408079003e015c05282b70c4e1a54091833104e6050200ac0690daa025c03480810c561b54046801b002a006403c801f00ae029415b86270d2a0124921820303b2077c05c81d9066208dc0d281bb00be0e942f7819681731afc367879106be048a046c07900d2219c05c8039011a08b205cc06901021b5404b86bf00ae18ac0ec8079003e029415b86270d2a4de48ec83371d0a048a046c02b005e166c06a407980d2023405c827b00f208b205cc08100ae5aa437280690abd023602b80812d5218bc07386e480f30204317807901ba00e435f80572d521b9403780a5056e189c34a8019005600bc840826720460a4c0a9841b04ba03943e083310faa4e3402f407980ae0204317806f0171007e10780690346223400f4057810201e42a594e90c5e027c0378165011a) (q (ReplayFast.packedGroup 6 0xbe400b914111da02ac0038029237612b483490bf05b600ac4c095af08b6565c48e8e7d005a2b3c4aa82210aee26344b18fb0805b000c00086a3217e0b6ca8a801127aa0ba42e18291004605ec080898d13620bac7d7402b8006000443382e900421a8c1c782f9002e450400388ed005246ec25690bf05b641a415786bf0b7e5454008820f27aa170c14887390752255408382cf120a00ac03b82870e6205fa015c6d30da23c04a3d93b12172211406a402980020a44947400780060ba401086a3071e219c00b88ed05f24504a8a93d50002170c14883ef2622034c22b84430ec638bc3349597051a040485c8955134e3dac7d68ead120a00f400340178006008417c951527aa0ba400085c30522120c0858165040e005c060846d098619a44888082802f000c351802b05d20e3c43380171cae164c1f7402580020612010c00300020a4417488672646013435195150d760e3c35b8d73095a419c36c8217023a03f492080d105c20fbc18191bb0105007e3458497277100564c99240802745b4482400d800613cca3840099b021774ab84003802200540018001028200242f185ef04f6573c15b40098042037434b8141001a00ec00980030012009400f4021802a000401495cf005218fc01f8141001a00ec001827b046a57bc12a802101e60cb415e824f02da40ca010c0030caa0054006802100a500a601f8141001a00ec00182b700520c5c13d4029805200340044029801a037434b8141000600ec15e801300ca07a4079832d0b261cc415b863f00260194934825320dd007e04380f280370ac406980cf017e0bcc1208593119a1a94b5d861a8027005410792dd01ba14cc089400d8282037411482b7000617bc0068113063e1f6403282530a661eb421c841b0fa61fa432d863f007e18c40c182410c2609ec3468685046a26d47c0400d801a1a5c06e400d802a04b4079800d012a0c1c032915301c2580c3e3829900f610ba006c63d002a172c0548029001a04ac017802d00364eba006c08b037211c2001c11b003e004c00a92df001a22b400682b7002a4b7c0128009041e00040329319006205cca3c82e500e60bdc65a827b00060124081843102de53bc11c82ca80630054370910d000253a4001807324a6525a001c01525be002414c800d056e00c4370910d1ede019414b800302b6028c01c80c88063005496f806301360cb4169400d8532005496f800900021b8403096cd2dea573c959888b04f60774abe88e911ba251c17d811d01fa03ec1c5800d06f234f40da95d70b6a0dd4ac28409015e35da006c633104a413400683748027007c00a811b25be00042778a99002651e41768b8b016615f459581f90271007e06e811b003e1a5c00a800125be01940048025007e03cc07082e7002613bc01882b707aa09ec2c482d908ea040c3a8403189de004ca78884d1366011493e401f8532046c26b8031021e007a01cc32d009606c200fc015107e02540a080010dc24b7c315926f2d52007c04f827b0226254c15b4031802a0004937827b002a00c414c883f25be025401d814100724afc3da87d7271a0adc31994e9003d00e61a696a08063005496f800905321b840be803b01e6429c0b78113012602c4053402986e2207a00ac015023603740188095024600c400a802900ca07a45ac878900720502023c2cd014900e616182c6806300c401080f28063048c01f803100720c34107830b00ae06cc0488527008d015e10785330a520174023c04703da000a01cc30d0692070400a8065061633640e9965a80630c341a481c1002a0194018829f03b20b6c3a44031861a0d240e08015041e00c431e822924920c2c09581c5184a3f1a018c01503b203740a08527068638f413d82550b260632012c00903d1005600a806901e600540188f370062009400a8229056e01a40f4812301ba0a7c03d8113065615e2018c025002a08a463382b700d209140f48065060e20443db80dd012a11d40aa830900de213c0f9894d2d8a106c0ef839904a613447ae402581ba009434b8015045e083c03481e90c6e01940e0803910161dbc0919049056a11c4089826d007e0dcc8fc8223044e00c2012c0150142005403481e900ca0e94091832b11ca02743eb8783004a09ec9f88255203e00fa012c8cb0281005602f902f041e048c02f801500ca00ec06e81410d2e0aec012964327e20dcc12a8268804b050401d820f0246017c00a863504f6009415b89bd285a07a402b8284804b037434b803b041e18d403296b72dea02e404a8be10f12123c182802481735adcb7a814105fa446a05ad02f041d005610e81ff0a96005202fc05f043a05040328113024600ec06e80950126505c05a8013050a446c3c482ad1c6502d6089809302460aec06e8065056e094c69a94cd0ed619e404e405f80be00540ff811301ba14cc05a82b704a60374032805f080a504c03d40b5837e18cc00f401580ae0054368888a80cb02d403286290075007e0d38663003e237402f80b880cb0194089401f8b1a007c02a957f267657bc23485828173059c82940b580ca0a2a050c229056d019605d80a125be02e418681c1016a019415b86cb02460a7c09f8285101902e603282b70c4e00ec05d92df00d203ca05ad02f017500961cc80248143019415b86270075019605d8013014203e400082290012) (ReplayFast.packedGroup 6 0x4f5401f8c711372015c1da806b01de362c6b583c90452090a01fc031072e00cc6728ce312fa265c01f832b000e25d202bc03113722fc403581eb1a89013e0088ab10d2e00c4001805b009e015c0038051040e27445468abd12aa07ac26b810f00f213cc661404f8062000c02d89d1009e25540288abd00be2b14312861f0c4e2a9c5678a6b002209b43ef805c80bf000c0338099159d01769508ab080b7000c027854b154e016c3108625062a2b3a02dc03100062a340288abd009e148c4aa8a710a922ac434b81eb12ee29fc00386d322a9013e0188003151a014455e895503d6013c5628067159e016c53583312272188c3c4805d113e2ac410784d71226123a02ec00300622a340288abd12aa07ac0278ac500ce2b3c02d8a6b22721e24311833105b6090c4e882070a6232f42cb405b809e01c202bc03100a22af44e88531040e2a344aa81eb14e229fc1a49571198225da027c031151a014455e895503d629c434a8057154e0044107805b00ba013c4bb8d0914fd0176018800300b6015c553863d12aa014455e80111562135c1078a8d03d627449c38207021e017402f9237159d017e018869512aa07ac30f880f00f255c202ec003002a330c359905480b7000c018805100ae2a9c008820f0d2a16745468abd12aa07ac5388a6b0c4e25dc53f94cf159e090c16d91390f1242bc35f8cbf012e081a02bc031151a014455e852f12aa29c434a81eb0c4a25dc53f843100ae18c40f04057800600c45468051157a25540f58a6b0662015c36c8acf04860b6c89c878919a216ea02bc03100062a340288abd0a5e2554538869503d618944bb8a7f22aa001a02ac2f90029014e278800280a35454001404f8006189c30f8a6b2d1e2b3a026c003009a019c642804f07762af2027c03127aa001c0008abd07d2012c4d5404d806232349ea800700022af41f489ab072e012e0358d86808b0e7c6c2403f872e18849da4017802e083c2958044802f00fc63480030062072c00380010ad654540188017040e3d0a01fcab100622f5c025803f18c6268402286bf0429012e01f8c63000613c4022803100062f5c5ba8c7129aa45940038c6f11aa2e82022c00309e21b6c1a283630af500fe01f80310c3e2f5c1998ab10bde1fc201fc03117ae079c2b2800300622ac463894d5040e26849ea8007000201ac2b58d3e807b0e5c0358d1280770b3471f40398292347a019c06b072e366a018d333000500b6739824d1a1500ae1cb83bb135d00961d38024801740040058d9a803b0074015802d074e0204699402d9fda1404787402b9b320e9c7f840158006534c00a8fc3000300040038348805325f400fc2c31371005600193330006243c001801f0e8e00a40339571066e005403582290dee0b6c044891b04821a8496d893d0b1608ac368821105f64ee433294d0802b00a411480030052019c00f957105b6357c00a8d628053007cab88d8100520eec9ea8d7b00d61d1a014d4d30005007e001800709e6007a010c00710ce32bc8d3401f80064c8c026833723b2084c00280fd000e219c00f8caf1cb651f435e401f866e5a048ec4015857a3f5a003c0030042005400382e9000254542e193d5040e21a416f8295009e000c35185c30052004400f8a171db2133a010c02d00060084a8a86a3002a25549ea82e90002170c003829110ce5364b548acf0d660a3c436898f0ba200acb388abf029900b600182e9005a166420f402d85d200042e18867005a089c018913d090655ea018c2f9004100b601082f90006545401691a700424f5400383a10d661a8c00a895505d200042e18295130256bc3b1845b253a05840b4838327363efc2678577159e1a1c4b18abf030100b600186a3216e0ba41e4822b236900961d88d8e8043000c00a895527aa0ba400085c3216e001c1d581b5004234bc1d883a71ae9008600182e90d4642dc433880919c249fa00ac00100420a9400a802504fa0b6a010c003002a4f541748001216e001c1488867123625040108f8b00061a8c1e283b10786355c0188d508043000c00a93d500020a4448d82f90e6a5454351800712820ba42e190b710ce00840158905106600b4124824b07620f0c6b68d6700631acc93f85ad10120144b5485ab24221642016c00302fa00b407a81b72b361c9439390dd01be1d2c08a811103e200cc1d18037073a363413c96a9236900ae1748001291e2602010c003002a4f54000829112360be439a95150d460ba42e1800710ce02fc05e80c101ae5484436959724821c4c359816502d20a74b548383099e1a1c2408e9b11da450402a8ddf05aa0b7401681c301ea0bfc036401580061a8c001800105220ba401093230b864f544359515040e0054033927f0056241400b8a0707760b347d98d8d048e3e02015c003000e00040f284c3000a02f44c9807d099d005600182e9004254549ea80010b86001c1488015099e569c92091870056009416d402b840e241439a89410e0a0e5c06f802b005a566c39687270f3e00c409b8233036e016a018cd95048e3eea016c8751d5900ae7538f6b1f0e06dcacd82b90e4e016a00ac00300020ba4a8a82070522005405e82e1226e004a014c4cd0996569c00a4021800e000414882f926023dbc0478338802f2f5c09a852c800f000c17480210d460e3ca8a801127aa00042e1829110ce)))) (q (q (ReplayFast.packedGroup 6 0xc8412d805701c6015483e815706aa019c8a18e5880af00bc1748047066e0c84a158acf00ae01ba023c02f28562b3c023806f010f015c090406f80aa1cd2023d42b05d2011c034c0d122d9011e00983210292096c07180f7222a11f2017cacf013603cc082812700f600bc028811e805f03cc04d804700a200ba023c0551c9100be0f58c8c802701a404780ed005e004c64c802f159e01441dd85dd02160ba4a158113008e003404840478022083c567808f191a07ac59e8c9f0726002c65f402f80a2004c017808f009e01e40348046805f023c017801300d20044043806f18d1021e008820f00de321459984d703d6188c19880bd011101be02780478bde03b2017c011011e004c00380df00a204a45848855126a083c026802f010e0f5c052806f065a011a043c011041e021c0648a608027004c09980fa81bf4f54000800701be00b415e80e481f74f54047804f00d2037a076c0551cd1019e02a8e24802703b4028810b00260cdc567808f00ce026407d805502ad019e43391a70f920efa009c05101da042ca158acf020e023c02d80d1002603ec8d383b700cd042e04d80f3020f2b3c0478105805a052402a80f7a0fa3922016c055005a398a076c00700024f54567806b01da03cea9f807a81db015468540eb86a6042a06fc06b072e35ba051c0df0145032652b8190812f07ac7c891f2811b001c05e808c808b01ac022408d8c620ba40898263023a2b0c4e1805501e61ce2040c0e701c2135c08a401581ee005200dc01b002901c617a8014803b01c400a4017802e276a005c2a70102014404c80970a960d340cc808d017a4c3cb55800b19f60072005c4150015025e028814321de00540408051028603ac09f82a700e202c42c9906d0dae17342e886010962025c98783c91ae61e140a982f5027a032204bc015012e0202075c01500e202c409686d70b26180c2e640d785e60052064c09b0192033e7f08d83074e3f9a064c44d01ce15dc042409780e201b2040c081044e26cc04080b1017602e404c85930446035c65a811881030044040408999a63354a2e40838172026436981408103013c07680a1016202ec09b80b90132035c0b4815d0192050c60f808100f602c405d80b900b6033c04c82bd0106025c26b80eb01e23eaa041c015057a02c405d80b900b6033c2f78fc11f5a0bcc26b80e702260532040c143183e016c06780990106022404084d70bde03ac0728fe881db02c405d81370172026406b81690192083c0ef80ed009e2c94198911b0f1231a463883d90bde4a7a076c0b1017604dc05c809902ba03240a18c1f00b6083c0ef80ed06620412075d42b01d622c2082c05b019e0264027810512ce50ac45884d701d703ac0bd40ed816202ec05c80d702d203240b380ed0d2e01a40b0945c81db041c26b8b3d0c3e19640768fc082cf1a5c064946f06be1e240b087cd286e188c0b34169802a1b4c36880b10b16439c33288ed05f204244b4416784c24f8464c41618d7e335466784d706a2039a0aec0c9016202ec05c805b0132083c0ef8c630d2e05740b08b7d165a51bc646862328ba25dc35f8351174905861988b2c82bb02c405d80b900e5056e050946f053505361f3814c826f02c406480bb011e02e402d800700d23ef409b8fa8812b24ec3c3809482af39547ab8e452c460924720408d819e02320a9c01d070101660eb80590135011e30f8046826b049c09a414d8166132c266808d055d05068b080fc80b7034402d410982124292017c0a114de29d40a0965c804f005c51d4019805e009c00c8292810b02145b64137826e0e740704025802e28d2005c14d004a002a0a6cd8b1fe60f147f540c781c20b34078409f81420b341ae809e806310340634029806200a2004c031001101660188058810b00c4a8f406780620212001c067000505160189162828700c4ad741418062297a09fc4ed000504f6018845a826f117400141018062040209ac03124e104ce0e58002826300c40d040ed806203b2096c0310a1d03be01880ee825700c43294129806255c2093c03105c104960188980824700c4415412180620a9208fc0312b39047601884a2823700c44fb41178062110a08ac03107d1044e01885c2820b00c4a604103806224ba07fc031140d03f601890bc81f700c438240f980620dfa079c031234503c60188d8081d300c46c440e780621d1a072c0311abd038e018935881c300c42b540df80623b7206ed68f0005036601888f081af00c442f40d580624142069c031226d03460189520819f00c43b140cda9b2000a064d1650005031e8348002818713ec00140bd89e6000a05dc6b5000502e636d800281671a8c00140b18d42000a057c6d9000502ae0188bcc815300c450240a78062283a052c031150d028e01888a6814300c45eb409f80622f1204ec0311415026e0188348813300c41034097806225e204ac0311261024e018897c812300c45f5408f80620b6a045c031151102260188af2810f00c452c40838062255a040c03115ed01f60188b5280f700c45f8407980622fa203bc03117d901ce0188be280e31acc001406f806229ca036d155000501a6018824280cb00c4150886880c700c4b274061802e28da02fc017138d017600181cb2c2d016e018915e80af00c4774404d873e0c4c631403f800600c4107804f009a) (q (ReplayFast.packedGroup 6 0x2554028820f008e00b44ba800d02023aa46668d651e5a37dc07a81b7006e036c0c3811121be1c74b2d87090475003612082110479002e00980150016021c073400b802a1bb400a8063026a004c4aa800b134e05647be400b80aa0054047826b026a004c4aa800b050609fc0068e731d8e3d1c01a91cf030e154a006c01500c6004c4aa800d0055005602a801d002a0cdc8ec80192172001c00b805d003a005419b91d9003242e400b801312aa24fc0178f4c80330cdc8ec8255000a001c00982290202007c34290e7201200640b8401f800a476400f858d0211007e8048006802b0074003800d0026255400a89a7136e004c4aa815f00523daa00ac015022e44cc00e95ef05d2001c3cc91a720125bd490483ad273603aa00ac01d000e004c4aa8713000a47648b68043018200846ef801504520ca480496f524120eb4b414015802a004c4aa89a7003e3eb2010c01312aa1c4c02191d90042585a00ec01312aa039c04d871327aa003400e402181624f540b187150da200c200ec01312aa056404d801301ce25547be8f65134e08a4080401980222684049899712ce1a5c1989036802f002c0098955137226dc01485e302be3daa00ac0930027004c0868015026a013c04d942b00b201a402d8832802b005c0098015021e029c0278013021a00641748087000e50ac089801d23b200140b28213004242e4011402f8086585a011c06d017a048c0114019802e004c00a810f021a013c00c80f301f2028c028803901fa00bc9ea8032805f02f4017403980221b4c2a5806d007d00be0088081021a00bc05d803b007202da01dc07b0bde178c078816901d100be05880e90bc609c405b401980a2004400b8013002a043c0868019009a135c03680a9005e00e603a81228033004c086802f00ea4f540a48018805f013c01780170026005408780ef007200f404e402f809e005c0098015021e1c4c0238057014d006603680bd024602647a24017809e004c01782c3007a0064086804700b600ec005907d00be178c00b80e880bf35bc0c0806b010601b200bd07d01ae001c08980bd002d016e02380010136034402d814505d2044c00e40478016090201dd07d0e250066017803d002a1a5c009810d008e006404d803b00220b0c02f875f238606ac2a2834d0a96045404086bf010a07ac4328f33066201ec072405f80ea4f5402ecf0100d9006601e8013021a0ba4a1581130031011e01782c3007a004c00a810f021a035c02380072856044c419916d008602fc02e812c808f026c07c8f2d028e05246b2403d80be00f4009808f0446443c1148135002a043c04386ed01f201441b28013028e01946c3403d80260434047925b0dda021c17180390dce01ecb56402f805e00f407980470072017e02880ee8073004c086808f0136496c37682e30dce193409d81470071011e079809b008e00ee02b803b0e25015e0088013021a588c381805100ae470c07e81392a8e152c0369083019d015e286864d112a093409d8038808f03cc04d800b20fa1c3a01ec013021a001c174942b0226021c01e907d017a008a01ec013021a00bca1582e90226021c00cc83300ea45b402181a9017e03440b2812d00320084b0b403b829211f200ec0c3004601d400e402f802600540878a52802b004400a8229014201441078c6303d6009c6388b7518d21a5430f897702622e82013c011004d00560288014803b41f470c4017821a005a00ac0b30029005e273814b265d0056008801702b60054009810d003a01d4091806c802f00440508c6303d6083c0ad808f002e017c04c8061197e32f4311941c803b00440508c6303d6056c0478013021a0074268814b265e02ec0418d3a803b00440ad808f0142318c0f58015002600741748113017a139a00ec011041e056c04780a101c2026c9b68ac91f5633348248f2d003a18744ac90430131005600880a10166001c023805101c2083c04b8c628027014401e80130452321403c804f005e004c00a8057007a0b442f181eb0262026401d403d8022013c02b8015005e004c30f80670aca001c174806f00ee31bc01e807f024a02640a78c5080df0054a1580670aca013c017801300e2089c6848073007a03bc82f806e80e7004405085d7015501c62b285ef01a60264794803d046a01f2033c04f005e17bc02b8015002650ac0288c8b16fa01cc11a82c31ed60354046405780260054174811a807b17bc0f5803b80aa395200ac011005e004c04d805701664f540238051041e00ec1148015025200f41ca8ab5014a022453b403d80163fa47398f47025e01c406c92ab1ee212ba00ac011013601ac1cb803d1b0e00540638d8c8077004402b80b300a2083c02393d5013600bc00980ad009e01ac6c380e101d200ec03340ad8022083c1cb81c9025229e40458ab701130cac118405780a200440098057014201cc26b8089005d024611a80ca8113013c11480790bde02f402a8e8280f717bc033c22901e1015e0178057174a04cc0088c630d2e083c0278b7d1af2597a02bc011041e00bc0f5805726da04cc0278ba118d20cac10d4057826602f400884d70d2e07ac107802f009e019c5d485ef00ae3d62033c2c301361b04195945d043619640788fe880af002c077812b0159011e00884d1009a02e405d402f959e004c03d802f05d250ac0898047066e) (ReplayFast.packedGroup 4 0x5c4ba893f12da41e43ba896702aa09b406e401780024f5402540158002001c9ea80f1009626c2009c0e700d60e7c0188151019a03e2007c00f0c6a002c013400d803600740078003009e001c0148013002a003400b802f0c4a236200ec01b000a001c9ea800300460074094800901ce00440358d8c803b000c0118001009e0f0400e82cd1fc500761e080010122008c00093d512d62da4035835d1afd006e027800701d200049ea802b00320074001806b0036008c9bd8d7e8057001c074800127aa00140018023005635fc03589b680570d7401540118022031a019c011013d00c600880b4805f00441a7402d802212ea015c011073500a600880e08017002c8214025801601b2011c0110791008600880a0803f0044012401d8022267200dc01118c900660088c6a802f004461a401580222dd2009c01118d1003e0088c70801b00445d0400b815e0016008801312aa002c8e18059000a25d407386c1001a00543898055011e018c1418051041e03bc0d48da5020624ec04a800f127100560088013001601648e1800512ea1b04073895500ea4f54b1290cb035236940998051020624ec04a8939041e003a006c00b04324aac00d90ee8017002cb11800b002a003402490ef018a084412080d704150056008800b002650ac073809b2212))) (q (ReplayFast.packedGroup 2 0x1ac6c68023019a03e4016810f1a25002e00584330009002e006800f0016007c06680188017001c006800f01d2001431a800b136e004e027800300024f540358045002e014c04c83bb01fe34fa007c007001e004c0e4804f01e6005c4dc4013809e000c00383c1002a0b3400980030782005431a80070016) (q (ReplayFast.packedGroup 1 0x2c002809300024f540108433000e000c00480cd004600cc6bf806b014a022c0208fe2801300842198013000f000c00393d501d204a400480e70022) (ReplayFast.packedGroup 0 0x4a000432a80048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34798 : (runProg 6 (evenMask 217) (s34798,get4 s34798 0) p34798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h76 h82 h84 h90 h91 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34798 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R (R (R Z7825 u40 40) u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z804,Z4980,Z804,Z804⟩,⟨Z1833,Z5661,Z1833,Z1833⟩,⟨(R u117 Z2748 117),(R Z6995 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5116 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5837 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),(R (R (R Z7165 u40 40) u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4684,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨Z2310,Z6732,Z2310,Z2310⟩,⟨Z3355,(R Z7353 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4842 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u104 104),Z6849,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3594,(R Z7610 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3979 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5004,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨(R u62 Z2786 62),Z7038,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z289,(R (R (R Z4366 u63 63) u91 91) u127 127),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5143 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),(R (R Z5868 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7217 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4728 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5274,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6757,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3420,(R Z7413 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z689,(R (R (R Z4867 u63 63) u76 76) u127 127),Z689,Z689⟩,⟨Z1726,(R (R Z5550 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2581,Z6888,Z2581,Z2581⟩,⟨Z3658,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5035 u63 63) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1955,Z5736,Z1955,Z1955⟩,⟨Z2831,Z7069,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4468 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R Z5180 u84 84),Z1199,Z1199⟩,⟨(R u107 Z2233 107),Z6313,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7260 u40 40) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4751 u76 76) u84 84),Z551,Z551⟩,⟨Z1564,(R Z5418 u91 91),Z1564,Z1564⟩,⟨(R u126 Z2386 126),Z6785,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3455,(R Z7452 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4908 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨Z2652,Z6920,Z2652,Z2652⟩,⟨Z3737,(R Z7728 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5066 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,Z7112,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4551 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5224,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2260,(R (R Z6675 u40 40) u104 104),Z2260,Z2260⟩,⟨(R u126 Z3305 126),Z7301,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z628,(R Z4778 u76 76),Z628,Z628⟩,⟨Z1637,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1637,Z1637⟩,⟨(R u107 Z2440 107),(R Z6827 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7576 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z762,Z4932,Z762,Z762⟩,⟨(R u107 Z1793 107),Z5636,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2672,(R Z6961 u28 28),Z2672,Z2672⟩,⟨Z3818,(R (R Z7771 u40 40) u104 104),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R (R Z7834 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z808,Z4986,Z808,Z808⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u117 Z2755 117),Z7003,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4252 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5122 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4691 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1433 90),Z5256,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2320,(R Z6738 u28 28),Z2320,Z2320⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨Z664,(R Z4847 u76 76),Z664,Z664⟩,⟨(R u65 Z1694 65),Z5509,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R (R Z7623 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4002 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5009,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u117 Z1905 117),(R (R Z5707 u63 63) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2792 62),Z7044,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,Z4376,Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5151 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),Z6051,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3092 u64 64),Z7239,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4733 u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1499 u125 125),Z5295,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2356 62),Z6764,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z7421 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z699 u94 94),(R Z4886 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1739,(R (R Z5576 u63 63) u127 127),Z1739,Z1739⟩,⟨(R Z2586 u18 18),(R (R Z6896 u40 40) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3672,(R (R Z7700 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4102,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z977,(R (R Z5046 u63 63) u127 127),Z977,Z977⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨(R u117 Z2854 117),Z7073,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4484,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1207,(R Z5185 u84 84),Z1207,Z1207⟩,⟨(R u107 Z2238 107),(R Z6493 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3191 62),(R (R Z7267 u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z559,(R (R Z4758 u76 76) u84 84),Z559,Z559⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5431 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6791 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7461,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R Z4914 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,Z5605,Z1759,Z1759⟩,⟨Z2659,Z6926,Z2659,Z2659⟩,⟨Z3760,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,(R Z4180 u84 84),Z160,Z160⟩,⟨Z1070,(R Z5071 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7126 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5234 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨Z635,(R (R Z4802 u76 76) u91 91),Z635,Z635⟩,⟨Z1641,(R Z5458 u91 91),Z1641,Z1641⟩,⟨(R (R Z2475 u40 40) u64 64),Z6832,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3531,Z7584,Z3531,Z3531⟩⟩,⟨⟨Z776,(R Z4953 u91 91),Z776,Z776⟩,⟨(R u107 Z1802 107),(R (R Z5642 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2676,Z6971,Z2676,Z2676⟩,⟨Z3827,(R Z7792 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R (R Z7845 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4991,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5686 u63 63) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u117 Z2764 117),Z7016,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z247,(R Z4340 u91 91),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5128 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,Z5854,Z2159,Z2159⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7191,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),Z4704,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1469,Z5262,Z1469,Z1469⟩,⟨Z2330,Z6744,Z2330,Z2330⟩,⟨Z3384,(R (R Z7378 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z677,(R Z4853 u76 76),Z677,Z677⟩,⟨(R u65 Z1701 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z6867 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7636,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4039 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,Z5014,Z922,Z922⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7051 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z297,(R (R Z4418 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1174 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2220 107),Z6075,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3107,(R Z7249 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z515 u43 43),(R Z4738 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1515 62),Z5301,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2364 62),Z6773,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z7440,Z3441,Z3441⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,(R (R Z5586 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,⟨Z3708,Z7708,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4118 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z994 u18 18) u28 28),Z5054,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1974 u104 104),(R (R Z5746 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2864 117),Z7078,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4502,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1222,Z1222⟩,⟨Z2242,(R (R Z6515 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z7281 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4765 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5441 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2403,Z6810,Z2403,Z2403⟩,⟨Z3500,(R Z7472 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R Z2663 u116 116),Z6933,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,(R Z7753 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4188 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨(R Z1097 u18 18),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z2024 u104 104),(R (R Z5787 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2933 57),Z7141,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4624,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1280 121),Z5240,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2274 107),Z6719,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3333,Z7329,Z3333,Z3333⟩⟩,⟨⟨Z644,(R Z4816 u76 76),Z644,Z644⟩,⟨Z1651,(R Z5468 u91 91),Z1651,Z1651⟩,⟨Z2484,(R Z6839 u28 28),Z2484,Z2484⟩,⟨Z3547,(R (R Z7595 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z780,(R (R (R Z4965 u63 63) u91 91) u127 127),Z780,Z780⟩,⟨Z1818,(R (R Z5651 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2680,Z6976,Z2680,Z2680⟩,⟨Z3832,(R (R Z7809 u40 40) u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5695,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7026,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4359 u91 91),Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,(R (R Z5861 u63 63) u127 127),Z2173,Z2173⟩,⟨Z3018,Z7198,Z3018,Z3018⟩⟩,⟨⟨(R Z465 u26 26),Z4722,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1484,(R (R Z5267 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z6751,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R (R (R Z7390 u40 40) u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z682,(R Z4861 u76 76),Z682,Z682⟩,⟨Z1712,(R (R Z5541 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6875 u40 40) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,(R (R Z7650 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5019,Z938,Z938⟩,⟨(R Z1945 u40 40),Z5726,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2815 126),Z7061,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4423,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1189,(R Z5175 u84 84),Z1189,Z1189⟩,⟨(R u107 Z2224 107),Z6099,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3120 u122 122),(R (R Z7255 u28 28) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4745 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1554,(R (R Z5306 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z6780,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7446 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨Z2632,(R (R Z6912 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3715,(R Z7716 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5060 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),Z5761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2891,Z7096,Z2891,Z2891⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4512 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R Z5211 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,(R Z6533 u28 28),Z2256,Z2256⟩,⟨(R u126 Z3301 126),Z7294,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,(R Z4772 u76 76),Z621,Z621⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5446 u91 91),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2431,(R Z6816 u116 116),Z2431,Z2431⟩,⟨Z3512,(R Z7484 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5631 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2668,Z6940,Z2668,Z2668⟩,⟨Z3782,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4211,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u18 18),(R Z5110 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2115 121),Z5829,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),(R (R Z7153 u40 40) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4670 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5245,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2282,Z6725,Z2282,Z2282⟩,⟨Z3341,Z7339,Z3341,Z3341⟩⟩,⟨⟨Z650,(R Z4832 u76 76),Z650,Z650⟩,⟨(R Z1655 u94 94),(R Z5489 u91 91),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2499,(R Z6844 u28 28),Z2499,Z2499⟩,⟨Z3579,(R (R Z7600 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z794,Z4973,Z794,Z794⟩,⟨Z1826,Z5656,Z1826,Z1826⟩,⟨Z2684,Z6986,Z2684,Z2684⟩,⟨Z3858,Z7820,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7828 u116 116),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z4981,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1834,(R (R Z5662 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u117 Z2749 117),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5117 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5838,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2948 57),(R Z7168 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5252,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2316,Z6733,Z2316,Z2316⟩,⟨Z3357,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z656,(R Z4843 u76 76),Z656,Z656⟩,⟨(R u1 Z1672 1),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u104 104),(R (R Z6851 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3596,(R (R Z7613 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3983 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5005,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u117 Z1900 117),(R (R Z5701 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2787 62),Z7040,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z290,(R (R (R Z4367 u63 63) u91 91) u127 127),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z5145 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R (R Z5872 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7222 u40 40) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4730 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5275,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2348,(R (R Z6759 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3422,Z7414,Z3422,Z3422⟩⟩,⟨⟨Z691,(R (R (R Z4882 u63 63) u76 76) u127 127),Z691,Z691⟩,⟨Z1727,(R (R Z5565 u63 63) u127 127),Z1727,Z1727⟩,⟨(R Z2582 u18 18),Z6889,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3661,(R Z7693 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4076,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z968 u84 84) u91 91),Z5036,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1956,(R (R Z5737 u63 63) u127 127),Z1956,Z1956⟩,⟨(R (R Z2849 u53 53) u63 63),Z7070,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4471,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1200,(R Z5181 u84 84),Z1200,Z1200⟩,⟨(R u107 Z2234 107),Z6335,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3181 62),Z7261,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z553,(R (R Z4754 u76 76) u84 84),Z553,Z553⟩,⟨Z1581,(R Z5421 u91 91),Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z6786,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R (R Z7456 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4909 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨Z2655,Z6923,Z2655,Z2655⟩,⟨Z3738,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5067 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2913,Z7119,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4552 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),Z5225,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2261,(R (R (R Z6681 u40 40) u104 104) u116 116),Z2261,Z2261⟩,⟨(R u126 Z3306 126),Z7303,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z629,(R Z4781 u76 76),Z629,Z629⟩,⟨Z1638,(R Z5454 u91 91),Z1638,Z1638⟩,⟨(R Z2451 u127 127),(R Z6829 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7578 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z770,Z4935,Z770,Z770⟩,⟨Z1794,(R (R Z5637 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2673,Z6962,Z2673,Z2673⟩,⟨Z3820,(R Z7774 u116 116),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R (R (R Z7835 u40 40) u104 104) u116 116),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),Z4988,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1848,Z5670,Z1848,Z1848⟩,⟨(R u117 Z2757 117),(R Z7007 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5125 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R (R Z5846 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5257 u63 63) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2323,Z6739,Z2323,Z2323⟩,⟨Z3376,Z7367,Z3376,Z3376⟩⟩,⟨⟨Z669,(R (R (R Z4848 u63 63) u76 76) u127 127),Z669,Z669⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R (R (R Z7625 u40 40) u104 104) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5010,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u117 Z1911 117),Z5710,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7047,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z294,Z4384,Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5152 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),Z6055,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7244,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4734 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1504 62),Z5296,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2358 62),Z6766,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R Z7434 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,Z5578,Z1740,Z1740⟩,⟨(R u82 Z2596 82),Z6897,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3675,Z7701,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5048,Z980,Z980⟩,⟨(R Z1971 u104 104),(R (R Z5742 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2855 117),Z7075,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1210,Z1210⟩,⟨(R u107 Z2239 107),(R Z6495 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3192 62),(R Z7270 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z561,(R (R Z4761 u76 76) u84 84),Z561,Z561⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5432 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2394 126),Z6806,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z7466 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z4916 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R Z2660 u116 116),(R (R Z6927 u40 40) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3762,(R (R Z7746 u28 28) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z161,(R Z4184 u84 84),Z161,Z161⟩,⟨Z1076,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u104 104),(R (R (R Z7132 u28 28) u40 40) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z365 71),Z4582,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5235,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2270 107),Z6715,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3321,Z7323,Z3321,Z3321⟩⟩,⟨⟨Z637,(R (R Z4807 u76 76) u91 91),Z637,Z637⟩,⟨Z1642,(R Z5462 u91 91),Z1642,Z1642⟩,⟨(R Z2477 u64 64),(R (R Z6834 u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,(R Z7586 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z777,(R Z4955 u91 91),Z777,Z777⟩,⟨(R u107 Z1805 107),Z5644,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2677,(R Z6972 u28 28),Z2677,Z2677⟩,⟨Z3828,(R (R Z7798 u40 40) u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R (R (R Z7846 u40 40) u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4992,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1866 u104 104),Z5688,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7017 u40 40) u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z267,(R Z4343 u91 91),Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5132 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z462,(R (R Z4706 u63 63) u127 127),Z462,Z462⟩,⟨Z1470,Z5263,Z1470,Z1470⟩,⟨Z2334,(R Z6746 u116 116),Z2334,Z2334⟩,⟨Z3385,(R (R Z7383 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z678,(R Z4854 u76 76),Z678,Z678⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6869 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7641 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z35,Z35⟩,⟨Z924,Z5015,Z924,Z924⟩,⟨Z1929,Z5715,Z1929,Z1929⟩,⟨(R u126 Z2809 126),Z7055,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z298,(R (R Z4419 u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1175 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2221 107),(R (R Z6083 u40 40) u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3116,(R Z7250 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z518 u43 43),(R Z4739 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 Z1516 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2365 62),(R (R Z6774 u40 40) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z7442 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z4895 u76 76),Z705,Z705⟩,⟨Z1746,Z5587,Z1746,Z1746⟩,⟨Z2620,Z6905,Z2620,Z2620⟩,⟨Z3710,(R Z7710 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4119 u63 63) u127 127),Z88,Z88⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5055 u63 63) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1975,Z5750,Z1975,Z1975⟩,⟨(R Z2876 u127 127),Z7079,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,(R Z5208 u91 91),Z1223,Z1223⟩,⟨Z2253,Z6517,Z2253,Z2253⟩,⟨(R u126 Z3202 126),(R (R (R Z7285 u40 40) u104 104) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,(R (R Z4766 u76 76) u84 84),Z599,Z599⟩,⟨Z1606,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1606,Z1606⟩,⟨Z2405,Z6811,Z2405,Z2405⟩,⟨Z3505,(R (R Z7479 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4923,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5614,Z1764,Z1764⟩,⟨(R Z2664 u116 116),Z6934,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z180,Z4200,Z180,Z180⟩,⟨(R Z1098 u18 18),(R Z5102 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2083,(R (R Z5788 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2938 57),(R Z7143 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R (R Z4646 u63 63) u127 127),Z387,Z387⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5241,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 Z2276 107),Z6720,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3335,(R Z7330 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z646,(R Z4819 u76 76),Z646,Z646⟩,⟨Z1652,(R Z5471 u91 91),Z1652,Z1652⟩,⟨Z2487,(R Z6840 u28 28),Z2487,Z2487⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z783,Z4966,Z783,Z783⟩,⟨Z1820,(R (R Z5652 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2681,Z6978,Z2681,Z2681⟩,⟨Z3833,(R (R (R Z7810 u40 40) u104 104) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z7029 u40 40) u104 104) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z286,(R Z4360 u91 91),Z286,Z286⟩,⟨(R u7 Z1145 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,(R (R Z5862 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z7199,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4724,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1485,Z5270,Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z6753,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R (R Z7391 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z4862 u76 76),Z683,Z683⟩,⟨Z1713,Z5544,Z1713,Z1713⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6876 u40 40) u104 104) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,(R (R Z7668 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5020 u63 63) u127 127),Z940,Z940⟩,⟨(R Z1948 u40 40),Z5727,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2816 126),Z7062,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4440,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5176 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2225 107),Z6111,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7256 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z547,(R Z4748 u76 76),Z547,Z547⟩,⟨Z1555,Z5310,Z1555,Z1555⟩,⟨(R u126 Z2380 126),Z6782,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,Z5593,Z1752,Z1752⟩,⟨Z2635,(R Z6915 u116 116),Z2635,Z2635⟩,⟨Z3732,(R Z7721 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5061 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z7102 u40 40) u104 104),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R Z5220 u91 91),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2257,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2257,Z2257⟩,⟨(R u126 Z3302 126),Z7295,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,(R Z4773 u76 76),Z623,Z623⟩,⟨(R Z1630 u64 64),(R Z5448 u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u107 Z2432 107),Z6822,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3515,Z7569,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u43 43),Z5632,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2669,Z6942,Z2669,Z2669⟩,⟨Z3783,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4215,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1102 u18 18),(R Z5112 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z7154,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4671 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5246 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2285,(R (R Z6726 u40 40) u104 104),Z2285,Z2285⟩,⟨Z3351,(R Z7341 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z651,(R Z4835 u76 76),Z651,Z651⟩,⟨(R Z1656 u94 94),(R Z5492 u91 91),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2501 u104 104),(R (R Z6846 u28 28) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,Z7602,Z3589,Z3589⟩⟩,⟨⟨Z798,Z4977,Z798,Z798⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨Z2685,(R (R Z6987 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3859,Z7822,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7830 u116 116),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z4984,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1838,Z5664,Z1838,Z1838⟩,⟨(R u117 Z2751 117),(R Z6997 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4250 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5120 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2126 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7173,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5253,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2318,Z6735,Z2318,Z2318⟩,⟨Z3372,(R Z7358 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z4844 u76 76),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u104 104),Z6852,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3613,(R Z7616 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3990 u76 76) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5006,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1902,Z5705,Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z7042,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R (R (R Z4368 u63 63) u91 91) u127 127),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5146 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),Z6039,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7223,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z484,(R (R Z4731 u63 63) u127 127),Z484,Z484⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5276 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6760,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R (R Z7418 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z693,(R Z4883 u76 76),Z693,Z693⟩,⟨Z1729,(R (R Z5571 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2584 u18 18),Z6892,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3663,(R (R Z7695 u28 28) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u91 91),Z5039,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R (R Z2851 u53 53) u63 63),Z7071,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1205,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1205,Z1205⟩,⟨(R u107 Z2236 107),Z6405,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3182 62),Z7262,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z555,(R (R Z4755 u76 76) u84 84),Z555,Z555⟩,⟨Z1582,(R Z5429 u91 91),Z1582,Z1582⟩,⟨(R u126 Z2390 126),(R (R Z6788 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7457,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4910 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨Z2656,Z6924,Z2656,Z2656⟩,⟨Z3756,(R Z7737 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4168 u84 84),Z141,Z141⟩,⟨(R u117 Z1064 117),(R Z5068 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7122,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4566,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5229,Z1235,Z1235⟩,⟨Z2262,(R (R (R Z6683 u40 40) u104 104) u116 116),Z2262,Z2262⟩,⟨(R Z3315 u127 127),Z7304,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z631,(R Z4782 u76 76),Z631,Z631⟩,⟨Z1639,(R Z5456 u91 91),Z1639,Z1639⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,⟨Z3528,Z7579,Z3528,Z3528⟩⟩,⟨⟨Z771,(R (R Z4936 u63 63) u127 127),Z771,Z771⟩,⟨(R u107 Z1796 107),Z5638,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2674,Z6965,Z2674,Z2674⟩,⟨Z3823,(R (R Z7777 u40 40) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7838 u116 116),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4989,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1853,(R (R Z5671 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u117 Z2758 117),Z7010,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4324 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1129,Z1129⟩,⟨Z2151,(R (R Z5851 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2962 121),(R Z7186 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4700,Z440,Z440⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,⟨Z2325,Z6742,Z2325,Z2325⟩,⟨Z3378,Z7371,Z3378,Z3378⟩⟩,⟨⟨Z675,(R Z4849 u76 76),Z675,Z675⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6861 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,(R Z7628 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5011 u63 63) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u117 Z1914 117),Z5711,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7048 u40 40) u104 104),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z295,Z4392,Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5154 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2217 107),Z6067,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7246 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4736 u76 76) u91 91),Z493,Z493⟩,⟨(R u62 Z1509 62),(R (R Z5297 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2360 62),Z6767,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩,⟨⟨(R Z702 u94 94),(R Z4889 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,(R (R Z5580 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u82 Z2605 82),Z6900,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3677,(R Z7703 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4112,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨(R Z1972 u104 104),Z5744,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2857,Z7076,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),Z4492,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R Z5190 u84 84),Z1212,Z1212⟩,⟨(R u107 Z2240 107),Z6497,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z3193 62),(R (R Z7273 u40 40) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z564,(R (R Z4762 u76 76) u84 84),Z564,Z564⟩,⟨(R Z1603 u127 127),(R Z5433 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2396,(R Z6808 u28 28),Z2396,Z2396⟩,⟨Z3472,(R (R Z7469 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z4918 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R (R Z5607 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2661 u116 116),Z6928,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4186 u63 63) u84 84) u127 127),Z162,Z162⟩,⟨Z1079,(R (R Z5089 u84 84) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7133 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4586 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5236,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2271 107),Z6716,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,Z7325,Z3326,Z3326⟩⟩,⟨⟨Z638,(R (R (R (R Z4812 u63 63) u76 76) u91 91) u127 127),Z638,Z638⟩,⟨Z1649,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1649,Z1649⟩,⟨(R (R Z2480 u40 40) u64 64),Z6835,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3545,Z7587,Z3545,Z3545⟩⟩,⟨⟨Z778,(R Z4961 u91 91),Z778,Z778⟩,⟨(R u107 Z1808 107),(R (R Z5646 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2678,Z6973,Z2678,Z2678⟩,⟨Z3829,(R (R Z7803 u40 40) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7849 u116 116),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4995,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5692 u63 63) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7022 u40 40) u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z268,(R Z4348 u91 91),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5133 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,(R (R Z5856 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7193,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z463 u26 26),(R (R Z4707 u63 63) u127 127),(R Z463 u26 26),(R Z463 u26 26)⟩,⟨Z1471,Z5265,Z1471,Z1471⟩,⟨Z2336,Z6748,Z2336,Z2336⟩,⟨Z3388,Z7384,Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4856 u76 76),Z679,Z679⟩,⟨(R u65 Z1704 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6872 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z5016,Z926,Z926⟩,⟨Z1931,(R (R Z5716 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z7056,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4420 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2222 107),Z6087,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4740 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 Z1520 62),Z5304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),Z6775,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,(R Z7444 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R Z4896 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,Z5588,Z1749,Z1749⟩,⟨Z2623,(R Z6907 u28 28),Z2623,Z2623⟩,⟨Z3712,(R (R Z7713 u40 40) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4120 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5056 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1976 u104 104),(R (R Z5751 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2878,(R Z7080 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4510 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,(R Z5209 u91 91),Z1224,Z1224⟩,⟨Z2254,Z6519,Z2254,Z2254⟩,⟨(R u126 Z3207 126),(R Z7288 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z609,Z609⟩,⟨Z1614,(R Z5443 u91 91),Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R (R Z6813 u40 40) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R (R (R Z7481 u40 40) u104 104) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),Z4924,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2665,Z6937,Z2665,Z2665⟩,⟨Z3778,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4206,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1099 u18 18),(R Z5105 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2089 57),(R (R Z5822 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R (R Z7147 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4647 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),Z5242,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2279,Z6722,Z2279,Z2279⟩,⟨Z3337,Z7335,Z3337,Z3337⟩⟩,⟨⟨Z647,(R (R (R Z4825 u63 63) u76 76) u127 127),Z647,Z647⟩,⟨(R Z1653 u94 94),(R (R (R Z5472 u63 63) u91 91) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2490,(R Z6841 u28 28),Z2490,Z2490⟩,⟨Z3574,Z7598,Z3574,Z3574⟩⟩,⟨⟨Z787,Z4967,Z787,Z787⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨Z2682,Z6979,Z2682,Z2682⟩,⟨Z3835,(R Z7813 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3974 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R Z5001 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R (R Z5697 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2772,(R Z7032 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z287,(R Z4364 u91 91),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5138 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z5866,Z2177,Z2177⟩,⟨(R u57 Z3022 57),(R Z7200 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4726 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1487,Z5271,Z1487,Z1487⟩,⟨(R Z2345 u125 125),(R Z6754 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z7393 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z685,(R Z4863 u76 76),Z685,Z685⟩,⟨Z1723,Z5546,Z1723,Z1723⟩,⟨Z2560,(R Z6879 u116 116),Z2560,Z2560⟩,⟨Z3649,(R (R (R Z7680 u40 40) u104 104) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5029,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1949,Z5729,Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z7064,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4466 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1195,Z1195⟩,⟨(R u107 Z2226 107),Z6305,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7258,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨Z1556,(R (R Z5311 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u126 Z2382 126),(R Z6783 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R Z7449 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4904 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨Z2637,Z6917,Z2637,Z2637⟩,⟨Z3733,(R (R Z7723 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5062 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2900 u64 64),Z7103,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2258,(R (R (R Z6551 u28 28) u40 40) u104 104),Z2258,Z2258⟩,⟨(R u126 Z3303 126),Z7298,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,(R Z4774 u76 76),Z625,Z625⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5451 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2434 107),Z6823,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z7572,Z3517,Z3517⟩⟩,⟨⟨Z754,Z4930,Z754,Z754⟩,⟨(R Z1791 u43 43),Z5633,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2670,(R Z6944 u116 116),Z2670,Z2670⟩,⟨Z3784,(R (R Z7764 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4223,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1103 82),(R Z5113 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2119 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R (R Z7158 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨(R Z2294 u76 76),(R Z6729 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3352,(R (R Z7348 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z652,(R (R (R Z4837 u63 63) u76 76) u127 127),Z652,Z652⟩,⟨(R Z1658 u94 94),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2502 u104 104),(R Z6847 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3591,(R Z7603 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z799,(R (R Z4978 u63 63) u127 127),Z799,Z799⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨Z2686,(R Z6990 u116 116),Z2686,Z2686⟩,⟨Z3860,(R (R Z7823 u40 40) u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7831,(R u1 Z12 1)⟩,⟨(R Z807 u76 76),Z4985,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1844 u40 40),Z5666,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u117 Z2752 117),(R (R Z6999 u28 28) u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z5121 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5844,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z7179,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4690 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5255,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2319,Z6737,Z2319,Z2319⟩,⟨Z3373,(R (R Z7360 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4846 u76 76),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6854 u116 116),Z2507,Z2507⟩,⟨Z3614,(R Z7621 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3999 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5007,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u117 Z1903 117),(R (R Z5706 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2790 62),(R Z7043 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,Z4372,Z292,Z292⟩,⟨(R u71 Z1165 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),Z6043,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3071,(R Z7225 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4732 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5291 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R Z6762 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z7419,Z3425,Z3425⟩⟩,⟨⟨Z696,(R Z4884 u76 76),Z696,Z696⟩,⟨Z1730,Z5574,Z1730,Z1730⟩,⟨(R Z2585 u18 18),Z6894,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3671,Z7698,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R Z5041 u63 63) u127 127),Z976,Z976⟩,⟨Z1959,Z5740,Z1959,Z1959⟩,⟨(R u117 Z2852 117),(R Z7072 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4475,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1206,(R Z5184 u84 84),Z1206,Z1206⟩,⟨(R u107 Z2237 107),(R Z6443 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z3183 62),(R Z7263 u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z557,(R (R Z4756 u76 76) u84 84),Z557,Z557⟩,⟨(R Z1600 u91 91),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2391 126),Z6789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7459 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4911 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5603,Z1758,Z1758⟩,⟨Z2657,Z6925,Z2657,Z2657⟩,⟨Z3759,(R (R Z7739 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z157,(R Z4172 u84 84),Z157,Z157⟩,⟨(R u117 Z1067 117),(R Z5070 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2926 u116 116),Z7124,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4568,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2268,(R Z6695 u116 116),Z2268,Z2268⟩,⟨Z3317,(R Z7305 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z632,(R (R (R Z4783 u63 63) u76 76) u127 127),Z632,Z632⟩,⟨Z1640,(R Z5457 u91 91),Z1640,Z1640⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,⟨Z3530,Z7581,Z3530,Z3530⟩⟩,⟨⟨Z774,(R Z4952 u91 91),Z774,Z774⟩,⟨(R u107 Z1799 107),Z5640,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2675,(R Z6969 u116 116),Z2675,Z2675⟩,⟨Z3824,(R (R (R Z7789 u40 40) u104 104) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R (R (R Z7844 u40 40) u104 104) u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4990 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨(R u117 Z2761 117),(R (R Z7011 u40 40) u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4327 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5127 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,(R (R Z5852 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z7189,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,Z4702,Z453,Z453⟩,⟨Z1461,Z5260,Z1461,Z1461⟩,⟨Z2326,(R (R Z6743 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3382,(R (R Z7372 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z676,(R Z4852 u76 76),Z676,Z676⟩,⟨(R u65 Z1700 65),Z5519,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R Z7630 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5013,Z917,Z917⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7049,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z296,Z4412,Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5155 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2219 107),Z6071,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z514,(R Z4737 u76 76),Z514,Z514⟩,⟨(R u62 Z1510 62),Z5300,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2362 62),Z6772,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,(R (R Z7439 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z703 u94 94),(R Z4891 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R (R Z5585 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u122 122),Z6901,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3707,(R (R Z7707 u40 40) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5050 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1973 u104 104),Z5745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2863 117),(R (R Z7077 u40 40) u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4496,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1217,Z1217⟩,⟨(R u107 Z2241 107),Z6499,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7278 u40 40) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4763 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5438 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,⟨Z3498,Z7470,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z4919 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R Z2662 u116 116),Z6931,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3764,(R (R Z7752 u28 28) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4187 u63 63) u84 84) u127 127),Z163,Z163⟩,⟨Z1090,(R (R Z5092 u84 84) u91 91),Z1090,Z1090⟩,⟨(R u71 Z2023 71),(R (R Z5782 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7140 u40 40) u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4587 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5237,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2273 107),Z6718,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,Z7326,Z3328,Z3328⟩⟩,⟨⟨Z641,(R Z4813 u76 76),Z641,Z641⟩,⟨Z1650,(R Z5465 u91 91),Z1650,Z1650⟩,⟨Z2481,(R Z6837 u116 116),Z2481,Z2481⟩,⟨Z3546,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z779,(R Z4964 u91 91),Z779,Z779⟩,⟨Z1814,Z5650,Z1814,Z1814⟩,⟨Z2679,Z6974,Z2679,Z2679⟩,⟨Z3830,(R (R Z7808 u40 40) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7852 u116 116),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4996,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5693,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7023,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4352 u91 91),Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5135 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5860,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7197 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4708 u63 63) u127 127),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1472,Z5266,Z1472,Z1472⟩,⟨Z2339,Z6749,Z2339,Z2339⟩,⟨Z3390,(R (R Z7388 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z680,(R (R (R Z4858 u63 63) u76 76) u127 127),Z680,Z680⟩,⟨Z1706,Z5532,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z6874 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7648 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z5018,Z932,Z932⟩,⟨Z1942,Z5725,Z1942,Z1942⟩,⟨(R u126 Z2813 126),Z7059,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,(R Z5173 u84 84),Z1183,Z1183⟩,⟨(R u107 Z2223 107),(R Z6095 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7253 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4741 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R Z6777 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7445 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5591,Z1750,Z1750⟩,⟨Z2625,Z6911,Z2625,Z2625⟩,⟨Z3713,Z7714,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4132 u84 84) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5059 u84 84),Z1044,Z1044⟩,⟨Z1977,(R (R Z5752 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2885,Z7081,Z2885,Z2885⟩⟩,⟨⟨Z334,(R (R Z4511 u63 63) u127 127),Z334,Z334⟩,⟨Z1228,(R Z5210 u91 91),Z1228,Z1228⟩,⟨Z2255,(R Z6527 u116 116),Z2255,Z2255⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7292 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,(R Z4771 u76 76),Z620,Z620⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5444 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2429,Z6814,Z2429,Z2429⟩,⟨Z3510,(R (R Z7482 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R (R Z5616 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2667,Z6939,Z2667,Z2667⟩,⟨Z3780,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4207,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1100,(R Z5109 u84 84),Z1100,Z1100⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5827 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2940 57),(R Z7150 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4648 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5244,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2280,Z6723,Z2280,Z2280⟩,⟨Z3339,(R (R Z7338 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z649,(R Z4828 u76 76),Z649,Z649⟩,⟨(R Z1654 u94 94),(R (R (R Z5487 u63 63) u91 91) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2493,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2493,Z2493⟩,⟨Z3575,Z7599,Z3575,Z3575⟩⟩,⟨⟨Z788,Z4969,Z788,Z788⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨Z2683,Z6983,Z2683,Z2683⟩,⟨Z3854,(R (R Z7818 u40 40) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5002,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z5699,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2783 62),Z7037,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z288,(R (R (R Z4365 u63 63) u91 91) u127 127),Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z5142 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R (R Z5867 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u57 Z3033 57),Z7216,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R (R Z4727 u63 63) u127 127),Z473,Z473⟩,⟨Z1490,Z5272,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6755,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,Z7412,Z3417,Z3417⟩⟩,⟨⟨Z687,(R Z4865 u76 76),Z687,Z687⟩,⟨Z1724,Z5548,Z1724,Z1724⟩,⟨Z2566,Z6884,Z2566,Z2566⟩,⟨Z3651,(R Z7688 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5030,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5731 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2825,Z7067,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4467 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5178 u84 84),Z1197,Z1197⟩,⟨(R u107 Z2232 107),Z6307,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7259,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z550,(R (R (R Z4750 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨Z1559,(R (R Z5312 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u126 Z2384 126),Z6784,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,(R (R Z7451 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4907 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R (R Z5597 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2651,Z6919,Z2651,Z2651⟩,⟨Z3735,(R (R (R Z7725 u40 40) u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5063 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z7105 u116 116),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4550 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z5222,Z1232,Z1232⟩,⟨Z2259,(R (R Z6611 u40 40) u104 104),Z2259,Z2259⟩,⟨(R u126 Z3304 126),Z7300,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z626,(R Z4777 u76 76),Z626,Z626⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5452 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),(R (R Z6824 u40 40) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z7575,Z3519,Z3519⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1792,Z5635,Z1792,Z1792⟩,⟨Z2671,Z6960,Z2671,Z2671⟩,⟨Z3789,(R (R Z7768 u28 28) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4227,Z194,Z194⟩,⟨Z1105,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5836 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),(R (R Z7163 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4682,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3353,(R Z7351 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z653,(R Z4838 u76 76),Z653,Z653⟩,⟨Z1659,(R Z5496 u91 91),Z1659,Z1659⟩,⟨Z2503,Z6848,Z2503,Z2503⟩,⟨Z3593,(R (R Z7607 u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z800,Z4979,Z800,Z800⟩,⟨Z1832,Z5660,Z1832,Z1832⟩,⟨(R u117 Z2746 117),(R Z6992 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3861,(R (R Z7824 u40 40) u104 104),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34798 ok34798)
