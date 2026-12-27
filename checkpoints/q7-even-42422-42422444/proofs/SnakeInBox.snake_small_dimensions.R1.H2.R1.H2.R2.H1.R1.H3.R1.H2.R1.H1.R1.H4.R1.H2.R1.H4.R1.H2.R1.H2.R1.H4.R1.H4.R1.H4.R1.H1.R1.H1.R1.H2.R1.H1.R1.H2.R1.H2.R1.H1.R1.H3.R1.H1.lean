import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s43965 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 7527109351664846848054) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906183) (lf 1130500274902138922) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076773038304280644) (lf 6125057710773940551712) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604689) (lf 100066027552796) (lf 3288604689) (lf 3288604689)) (node (lf 12349489316) (lf 8265042170506912530496) (lf 12349489316) (lf 12349489316)) (node (lf 6375989323) (lf 792710503452475400) (lf 6375989323) (lf 6375989323)) (node (lf 128108541542600) (lf 8560145024297365651492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 33537051025421) (lf 123159932829786) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 119860995244116) (lf 4362592303) (lf 4362592303)) (node (lf 6376071191) (lf 999895880608120840) (lf 6376071191) (lf 6376071191)) (node (lf 141303956299993) (lf 8560181056392919564330) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1130525561656688652) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101305037) (lf 1044936278015803404) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1071975470918910040) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 9150449851752004452406) (lf 7449485359) (lf 7449485359)) (node (lf 6107521091) (lf 1130514568956166192) (lf 6107521091) (lf 6107521091)) (node (lf 1062977070777794724) (lf 8560081971703559094304) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1466515) (lf 116559775957036) (lf 1466515) (lf 1466515)) (node (lf 135802505322663) (lf 8412724209487914467392) (lf 135802505322663) (lf 135802505322663)) (node (lf 1712209) (lf 882790193923571720) (lf 1712209) (lf 1712209)) (node (lf 893005) (lf 8781695104366632828964) (lf 893005) (lf 893005))) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327646) (lf 9150612001129799385178) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66526963769417) (lf 999903577189629960) (lf 66526963769417) (lf 66526963769417)) (node (lf 893021) (lf 8560145030894435418160) (lf 893021) (lf 893021))) (node (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1130491477735243802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269373598) (lf 6493992586751244533782) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244321) (lf 8560262132181328658494) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9887652997286160605188) (lf 3441003) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040583343) (lf 7379562422871689527354) (lf 16040583343) (lf 16040583343)) (node (lf 51132458688581) (lf 1130514569895690302) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805324288167) (lf 7674737335355692335136) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1252030385236402194) (lf 105565599039546) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008921229322190992) (lf 101166075904008) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040902830) (lf 1071957877524906022) (lf 16040902830) (lf 16040902830))) (node (node (lf 12819095703) (lf 7084387479601361141788) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 138004682154094) (lf 141300197695665) (lf 141300197695665)) (node (lf 12765570287955625001034) (lf 999917870841004040) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018049) (lf 882809992917844030) (lf 17249018049) (lf 17249018049))) (node (node (lf 7046750245) (lf 105564659515436) (lf 7046750245) (lf 7046750245)) (node (lf 126457260597442) (lf 1130500274231050272) (lf 126457260597442) (lf 126457260597442)) (node (lf 123710025179345) (lf 972878684648833046) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 8191264204709729747014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1216014783430770704) (lf 3219847) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466419) (lf 112162668904506) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 1130534361642156102) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500755045) (lf 7969759141945038684196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 102815008792731) (lf 123158724870216) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 116561923440716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 102762974726248130400632900) (lf 999890383049900040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 8781650069469870669862) (lf 1859795) (lf 1859795))) (node (node (lf 123708011454609) (lf 8043681221830785957916) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 138003608223752) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 7969732107153134878732) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707))) (node (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 1130512369127571492) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005126304) (lf 6051252716781923729434) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195205) (lf 8191327260602071187536) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 8412553067204515938358) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668971721) (lf 1130512369530224682) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474425541) (lf 8560027928508030550048) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11879456909) (lf 112160655638556) (lf 11879456909) (lf 11879456909)) (node (lf 1396149973036711974) (lf 8043699256020504772672) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7449862223) (lf 936825693675814920) (lf 7449862223) (lf 7449862223)) (node (lf 7449976907) (lf 7674737337554715590692) (lf 7449976907) (lf 7449976907))) (node (node (lf 10478164998020038606860) (lf 125359358771296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 1540282755513466950) (lf 107764488110088) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 136905775325369) (lf 882806693846089776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1130493676490096662) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832738461) (lf 8560172032700990390284) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 120410282221763) (lf 1130531061630828592) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 972878685319921696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 125357211287616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12396644407632502259728) (lf 792721498568917000) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315497005) (lf 828759099599880230) (lf 7315497005) (lf 7315497005))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 136904298930377) (lf 972885277557686280) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 7969876242132420296752) (lf 2105595) (lf 2105595))) (node (node (lf 10847144912193109418018) (lf 8043618180232095678508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167501956) (lf 1130500273828397082) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 7231871356900223533078) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477613) (lf 8265006138411358617658) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 1130531062570352702) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 8560226086891635212320) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12215107735) (lf 136351925076026) (lf 12215107735) (lf 12215107735)) (node (lf 34638576115739) (lf 9150566955237920948296) (lf 34638576115739) (lf 34638576115739)) (node (lf 696403) (lf 909817289648668680) (lf 696403) (lf 696403)) (node (lf 131407076245678) (lf 7674728331454972461094) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 137999446966280) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610379350171) (lf 1071984262045827080) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 3288637449) (lf 8265042159511796252716) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453701) (lf 1130512368859136032) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025113761) (lf 7305766419586253045782) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277117) (lf 8191291226307494019142) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 8265123232001670463546) (lf 1532083) (lf 1532083)) (node (lf 8707854109071898132676) (lf 1130534361910591562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032807) (lf 7010555471708161441828) (lf 8121032807) (lf 8121032807))) (node (node (lf 120409073885339) (lf 116561923440716) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 119860458373196) (lf 4094124077) (lf 4094124077)) (node (lf 12544308438262711230532) (lf 101166478606344) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 991349) (lf 7969786166841337839658) (lf 991349) (lf 991349))) (node (node (lf 8265006124671624773776) (lf 7822338307344378200092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 7010528436916257636364) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681))) (node (node (lf 102266259734699) (lf 8265123224305089069100) (lf 102266259734699) (lf 102266259734699)) (node (lf 57730333810761) (lf 1130534359360454692) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913040483) (lf 7231862351899992031258) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8781650096957661364312) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 7379562420672666271798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044953874296258756) (lf 1130531061228175402) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307766132933) (lf 8560036935707285307424) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14027202705) (lf 125354795368476) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 8043735284817523802176) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040730831) (lf 101165136265224) (lf 16040730831) (lf 16040730831)) (node (lf 7449894955) (lf 7969930278730879074340) (lf 7449894955) (lf 7449894955))) (node (node (lf 10537361549) (lf 1867876) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405487) (lf 126458065109076) (lf 106115691405487) (lf 106115691405487)) (node (lf 5973385289) (lf 118759604551688) (lf 5973385289) (lf 5973385289)) (node (lf 136904835801273) (lf 972878686393663536) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11611185315) (lf 8486529180390187106332) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 138001058545686) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338139) (lf 6125012669280108625942) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 7674737351848366751806) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 119860593524939) (lf 138002266783818) (lf 119860593524939) (lf 119860593524939)) (node (lf 13208364209916567371814) (lf 7969849211738563002400) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 14295474323) (lf 109963377180726) (lf 14295474323) (lf 14295474323)) (node (lf 9076653868811560468630) (lf 8043699260418551283784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573321) (lf 909815090625380360) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307430383788) (lf 855785095410728998) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6375858207) (lf 6863008536317934354460) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 136354877866086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136354476007624) (lf 936857579513495560) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105565) (lf 7969885249331675054128) (lf 2105565) (lf 2105565))) (node (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912811079) (lf 1130512368456482842) (lf 6912811079) (lf 6912811079)) (node (lf 53332689952801) (lf 7231916392896497319958) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 7969930296323065118788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 9150449853951027707962) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301387) (lf 1130522266879852612) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805189808295) (lf 828753601907441700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 50029725442067) (lf 119859653066816) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455804051482) (lf 125357748158536) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14698586323) (lf 1044925280483049480) (lf 14698586323) (lf 14698586323)) (node (lf 1666395640378834994) (lf 7674737338654227218470) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 87046201075363972919820304) (lf 9150422815860589019164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 138000520839176) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 828744804203675660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619))) (node (node (lf 1333122667527847972) (lf 8043699245025388494892) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 48933703852103) (lf 1130525562998865952) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890896033) (lf 7305793441184017317910) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309887) (lf 8560262136579375169606) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 8707854107422429315212) (lf 1130534362313244752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047258185) (lf 8560081973902582349860) (lf 7047258185) (lf 7047258185))) (node (node (lf 981871590655615122) (lf 1671244) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 14832804051) (lf 1071950177184858120) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 999900283755282474) (lf 16712130743) (lf 16712130743))) (node (node (lf 2617548835) (lf 112160655638556) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1130496974353940492) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 7969786150348663422988) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1044946176573243466) (lf 3195149) (lf 3195149))) (node (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 138001058676774) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369789635) (lf 7010555466210603302938) (lf 15369789635) (lf 15369789635)) (lf 3457353)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8265006136212335362102) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1130507971886301232) (lf 5302231115) (lf 5302231115)) (node (lf 1062977070778040516) (lf 7453277327278972731424) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3422773267) (lf 102266124582956) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 8265123235300205346880) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966972615) (lf 1044917583901540360) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545496207402) (lf 8191327236412815376420) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 14832345229) (lf 6715389547731715719196) (lf 14832345229) (lf 14832345229)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (node (lf 8120901705) (lf 882809985133166600) (lf 8120901705) (lf 8120901705)) (node (lf 1121531562716496056) (lf 7231979457584931782704) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15369347237) (lf 136349911810076) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 1130514567211335702) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195727) (lf 7010483406417541988374) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 7969903271426765963326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899086345) (lf 3424615) (lf 4899086345) (lf 4899086345)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921925) (lf 138004280049768) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726957799) (lf 7969876233336327274528) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1745053) (lf 123157516910646) (lf 1745053) (lf 1745053)) (node (lf 16711688377) (lf 9150503904843137646664) (lf 16711688377) (lf 16711688377)) (node (lf 123709085524113) (lf 1044923081459761160) (lf 123709085524113) (lf 123709085524113)) (node (lf 909391) (lf 936849888703545382) (lf 909391) (lf 909391))) (node (node (lf 14966595743) (lf 8043600157037493141532) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 138001460928574) (lf 141300197744825) (lf 141300197744825)) (node (lf 51133398212635) (lf 972888576092618760) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636487262) (lf 7969930285327948841008) (lf 25636487262) (lf 25636487262))) (node (node (lf 126456052433063) (lf 8043645201829859950636) (lf 126456052433063) (lf 126456052433063)) (node (lf 127007486189767) (lf 1130534358689366042) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517664) (lf 855785094336987158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 8781623064364780814404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 918828892453732493) (lf 3473785) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318457409680) (lf 109963645616186) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886871693) (lf 1130517868967493702) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076843046387410583718) (lf 8191102056431446442020) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10404224882845128286226) (lf 1572928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015911276699) (lf 8043735291414593568844) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698569875) (lf 882796790993436680) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7969930279830390702118) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454623) (lf 8412580074508629049372) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570617411) (lf 138001997414408) (lf 5570617411) (lf 5570617411)) (node (lf 9224371956933029609626) (lf 7010501415318493364236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 999906881764573252) (lf 3326211) (lf 3326211))) (node (node (lf 32438747488291) (lf 112161729380396) (lf 32438747488291) (lf 32438747488291)) (node (lf 48933166964745) (lf 1130500274499485732) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345375905) (lf 8781541974282720559126) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440961) (lf 8781695123058330501190) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 12416606373) (lf 136351925076026) (lf 12416606373) (lf 12416606373)) (node (lf 5436465223) (lf 1130534363923857512) (lf 5436465223) (lf 5436465223)) (node (lf 136904835915977) (lf 1044936279626416164) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 126457528238156) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368581) (lf 891809487940616200) (lf 14564368581) (lf 14564368581)) (node (lf 1693419988130267224) (lf 7969849217236121141290) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 1130511268005314572) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832853205) (lf 891813890684928012) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 1044949475108126800) (lf 3326221) (lf 3326221))) (node (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 1130514568285077542) (lf 119310502125765) (lf 119310502125765)) (node (lf 1035953273856082082) (lf 972878684917268506) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 7822257256844736544822) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 138001058709546) (lf 119311039013061) (lf 119311039013061)) (node (lf 107598678076773038304280612) (lf 6493992592248802672672) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088337) (lf 102265050841116) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 7449731147) (lf 101164465094664) (lf 7449731147) (lf 7449731147)) (node (lf 1117020816129425608) (lf 8781505953182282924068) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 51129237069837) (lf 125358956118106) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 9150566961834990714964) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973270551) (lf 1044931877552914440) (lf 5973270551) (lf 5973270551)) (node (lf 141303956299961) (lf 8191327239711350259754) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15235080355) (lf 8412697168098940895260) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 1130534357749841932) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101304989) (lf 7231979437793722482700) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1044957171689521246) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 8043699250522946633782) (lf 3154468903) (lf 3154468903)) (node (lf 12175256455500821782594) (lf 1130517867491098672) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1892455) (lf 855785095008075808) (lf 1892455) (lf 1892455))) (node (node (lf 1728659) (lf 119858310889516) (lf 1728659) (lf 1728659)) (node (lf 135802505322647) (lf 8486511185782886891584) (lf 135802505322647) (lf 135802505322647)) (node (lf 53331750395977) (lf 738678302235164680) (lf 53331750395977) (lf 53331750395977)) (node (lf 892973) (lf 828755801064947750) (lf 892973) (lf 892973))) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299262110) (lf 126458467762266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709622493385) (lf 1044939574134423560) (lf 123709622493385) (lf 123709622493385)) (node (lf 892989) (lf 8781505959779352690736) (lf 892989) (lf 892989))) (node (node (lf 3691307043) (lf 7084387488397454164012) (lf 3691307043) (lf 3691307043)) (node (lf 8412634141899923931268) (lf 1130493676758532122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926708908190) (lf 7231862349700968775702) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 8781623061066245931070) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9887797112474236461060) (lf 3457387) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450033) (lf 7527136375461634375738) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1130517868430622782) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 7969885240535582031904) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 100066162565266) (lf 109963645616186) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638710399003) (lf 9150539933640156676168) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008921229322158224) (lf 855774093314916360) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 131407076245678) (lf 8191210143922015158310) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14966579351) (lf 7379535384781250838556) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 137998104625160) (lf 141300197695649) (lf 141300197695649)) (node (lf 12765570287955625000986) (lf 1044953867785797640) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17248821441) (lf 891817192172601406) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288653833) (lf 7527172396562072010796) (lf 3288653833) (lf 3288653833)) (node (lf 126457663258823) (lf 138001058627616) (lf 126457663258823) (lf 126457663258823)) (node (lf 141302345490649) (lf 999900282413105174) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 8560199086184591867974) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 8265096210403906191418) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323533) (lf 1130517869235929162) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273498697) (lf 8560054952304818077732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 120407194837147) (lf 125357748158536) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998013082) (lf 9150539935839179931724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12544308438262711230546) (lf 1044926379994693640) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1859763) (lf 8781695105466144456742) (lf 1859763) (lf 1859763))) (node (node (lf 864779649745649808) (lf 8265042150715703230492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 138004279394312) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 8191093036038052151308) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761))) (node (node (lf 102816082649251) (lf 8486457131592242069548) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745221) (lf 1130514568150859812) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445746397715736690848) (lf 6125039693076896153626) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227973) (lf 8560262142076933308496) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 8486340043499488362550) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 1130514568553513002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474425509) (lf 6494001599448057430048) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14026940557) (lf 116558702215196) (lf 14026940557) (lf 14026940557)) (node (lf 1396149973036711958) (lf 8265060184905422045248) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14027448523) (lf 738672804676943880) (lf 14027448523) (lf 14027448523)) (node (lf 7449976875) (lf 7969885242734605287460) (lf 7449976875) (lf 7449976875))) (node (node (lf 10805813403) (lf 126458870415456) (lf 10805813403) (lf 10805813403)) (node (lf 4228309023) (lf 9150593983432754987092) (lf 4228309023) (lf 4228309023)) (node (lf 1540282755513466902) (lf 108863999754248) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 141303956185305) (lf 891813893100847152) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1130494776001740822) (lf 125907840311491) (lf 125907840311491)) (node (lf 8265136760400524181660) (lf 7674737324360576057356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227927) (lf 7969876249829001691198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 120410416439491) (lf 1130534360165761072) (lf 120410416439491) (lf 120410416439491)) (node (lf 56631493189671) (lf 999900283084193824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 1409068) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 126456722931776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12396644407632368042000) (lf 101165807435784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906676941) (lf 7305703377987562766374) (lf 15906676941) (lf 15906676941))) (node (node (lf 6375596059) (lf 8486276978811053899804) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 136354475212896) (lf 35738356162593) (lf 35738356162593)) (node (lf 123159866671304) (lf 999906875724562440) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056429) (lf 8191237171017337569328) (lf 2056429) (lf 2056429))) (node (node (lf 100617059360931) (lf 8264979109117012951084) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 138001058578458) (lf 1630279) (lf 1630279)) (node (lf 53332690051105) (lf 7305658333195195957270) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 7969885260326791331908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 8412580091001303466042) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 1130534361105285182) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805726941383) (lf 8191327234213792120864) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 100066162565266) (lf 109964048269376) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107603027) (lf 936838887815544840) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7969876236634862157862) (lf 958547) (lf 958547))) (node (node (lf 53330676293661) (lf 8412553052910864777244) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 137999715434504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 121510733439179) (lf 6051207673089068548108) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139))) (node (node (lf 7046832165) (lf 109962706092076) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964805) (lf 1130514567882424352) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490593) (lf 7969849206241004863510) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211583) (lf 8560226107782356140102) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 8486484160886587736122) (lf 1466531) (lf 1466531)) (node (lf 8117504253868195217548) (lf 1130522267685158992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274569) (lf 7305703376888051138596) (lf 7047274569) (lf 7047274569))) (node (node (lf 120409073901723) (lf 119860458373196) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 9150566957436944203852) (lf 4094124061) (lf 4094124061)) (node (lf 121510599237843) (lf 882798990016725000) (lf 121510599237843) (lf 121510599237843)) (node (lf 958565) (lf 8560081977201117233194) (lf 958565) (lf 958565))) (node (node (lf 1008911880453079184) (lf 8043699236229295472668) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 7969759128750899150860) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449))) (node (node (lf 102266125508770) (lf 8412697176895033917484) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933703852041) (lf 1130496976098770982) (lf 48933703852041) (lf 48933703852041)) (node (lf 827491) (lf 828753601236353050) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 8781695132953935151192) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 7527136373262611120182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1044953874766045382) (lf 1071950177655177258) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 130307766132901) (lf 6494019613846566944800) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 936845490254913676) (lf 126454307012636) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135802505339063) (lf 8265096213702441074752) (lf 135802505339063) (lf 135802505339063)) (node (lf 13893198023) (lf 882787994900283400) (lf 13893198023) (lf 13893198023)) (node (lf 7449698347) (lf 8191291207615796346916) (lf 7449698347) (lf 7449698347))) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (node (lf 106115691405471) (lf 136353669906516) (lf 106115691405471) (lf 106115691405471)) (node (lf 8120901717) (lf 122058139484168) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315186392) (lf 999900284157935664) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 1130507970141470742) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 7010456384819777716246) (lf 794719) (lf 794719)) (node (lf 3244315) (lf 7969885257028256448574) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 12819243183) (lf 8412724203990356328502) (lf 12819243183) (lf 12819243183)) (node (lf 119860459299010) (lf 138002669437008) (lf 119860459299010) (lf 119860459299010)) (node (lf 131407277777123) (lf 8191210140623480274976) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1745043) (lf 112162400469046) (lf 1745043) (lf 1745043)) (node (lf 12953526455) (lf 8265060189303468556360) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556937) (lf 936836688792256520) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 882806693175001126) (lf 1957999) (lf 1957999))) (node (node (lf 10805829787) (lf 7084369465202851627036) (lf 10805829787) (lf 10805829787)) (node (lf 1441187618913386528) (lf 16845283336) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1117015867454554312) (lf 972886377069330440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1941725) (lf 8191246178216592326704) (lf 1941725) (lf 1941725))) (node (node (lf 100067236438178) (lf 9150422824656682041388) (lf 100067236438178) (lf 100067236438178)) (node (lf 12027736546106405347394) (lf 1130514567479771162) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 53332555735073) (lf 7305703369191469744150) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260715) (lf 8560226106682844512324) (lf 3260715) (lf 3260715)))) (node (node (node (lf 774704907479523460) (lf 3408249) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751766673) (lf 7822320309438543102010) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 1130525565414785092) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266394310) (lf 7305658340891777351716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455803985946) (lf 9150611991234194735176) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14295916739) (lf 1071946878649925640) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 7969885243834116915238) (lf 2056439) (lf 2056439))) (node (node (lf 10625756967207516225552) (lf 7379562406379015110684) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 16845832200) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 6493974566855176880140) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 909834889216999492) (lf 3260675) (lf 3260675))) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 1130534359092019232) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345441489) (lf 7674728322658879438870) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 8781623065464292442182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1130534362850115672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121032777) (lf 8781442902787499622436) (lf 8121032777) (lf 8121032777))) (node (node (lf 981886983952629915) (lf 136353133035596) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11658630518499585654812) (lf 9150593979034708475980) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14295916741) (lf 101166881308680) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 1044936280029069354) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1130500272888872972) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 8560081960708442816524) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 1071967774337515594) (lf 3244301) (lf 3244301))) (node (node (lf 33538393350187) (lf 123156845821996) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 1130507971215212582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369789603) (lf 855785094605422618) (lf 15369789603) (lf 15369789603)) (lf 3162443)))) (node (node (node (node (lf 106663500726404) (lf 3473755) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 50032947060803) (lf 1130511270421233712) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062977070778040484) (lf 7674638256163890004000) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5570256915) (lf 105564659515436) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841255) (lf 8412697187890150195264) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040714439) (lf 720660604922314760) (lf 16040714439) (lf 16040714439)) (node (lf 1630362445313294378) (lf 8560262117887677497380) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 990879889489084556) (lf 6862963500321660567580) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309471) (lf 9150593986731289870426) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287332425) (lf 891817184522125320) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058409375531192) (lf 7453340386469849055280) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 125905692565637) (lf 6863008545114027376684) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1130517865746268182) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195679) (lf 8191075027137100775446) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7969930293024530235454) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989885118226436) (lf 3457383) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16040452267) (lf 9150611981338590085174) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140427) (lf 138004682702958) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407277777095) (lf 8191237162221244547104) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1745029) (lf 126456051843126) (lf 1745029) (lf 1745029)) (node (lf 136352328261814) (lf 8265096218100487585864) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008921229322191048) (lf 747687700647411720) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 909359) (lf 972878685722574886) (lf 909359) (lf 909359))) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 138001997799494) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909905995) (lf 1044946171204288520) (lf 52232909905995) (lf 52232909905995)) (node (lf 25636487230) (lf 8191327243009885143088) (lf 25636487230) (lf 25636487230))) (node (node (lf 1035927981531652258) (lf 8265006130714777223212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007486173379) (lf 1130493677161185312) (lf 127007486173379) (lf 127007486173379)) (node (lf 12986944728738600452128) (lf 882806692101259286) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 8560289157077627813956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 864788446912544912) (lf 9150485882748046737466) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510062301381) (lf 1130522267014070342) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10404368998033204142098) (lf 112163608428616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015911211163) (lf 8265096220299510841420) (lf 105015911211163) (lf 105015911211163)) (node (lf 981901281160872082) (lf 891803990382395400) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056419) (lf 8560226090190170095654) (lf 2056419) (lf 2056419))) (node (node (lf 106113677893777) (lf 105563585773596) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 138002265882632) (lf 13356277955) (lf 13356277955)) (node (lf 9224362949183415074970) (lf 7231862344203410636812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 1044942878038360132) (lf 3350935) (lf 3350935))) (node (node (lf 3959808043) (lf 9150503889449974857772) (lf 3959808043) (lf 3959808043)) (node (lf 57729259986953) (lf 138001058660388) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445746397716005191888) (lf 8191327228716233981974) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522881) (lf 8191291228506517274698) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (node (lf 1515699) (lf 7527172407557188288576) (lf 1515699) (lf 1515699)) (node (lf 6376005711) (lf 720652908340805640) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899593) (lf 7231979450987862016036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 136353133035596) (lf 4362592315) (lf 4362592315)) (node (lf 14832804037) (lf 909823886718533640) (lf 14832804037) (lf 14832804037)) (node (lf 206716307144808) (lf 8560145027595900534826) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013838499) (lf 8486457122796149047324) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1130512367516958732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 909828289194442764) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 1071971072872398928) (lf 3162383) (lf 3162383))) (node (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 1130517866820010022) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 1044936278955327514) (lf 1876069) (lf 1876069)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 130303739125925) (lf 8043618185729653817398) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 1130507971483648042) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076773038304034852) (lf 7453223284083444187168) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 5436219409) (lf 105563585773596) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 9150485886046581620800) (lf 34638307680279) (lf 34638307680279)) (node (lf 6375989319) (lf 882782497342062600) (lf 6375989319) (lf 6375989319)) (node (lf 136355080093896) (lf 7305793448880598712356) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10478164982626875817996) (lf 1785946) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228341815) (lf 8412724220483030745172) (lf 4228341815) (lf 4228341815)) (node (lf 5570617367) (lf 1071953475719790600) (lf 5570617367) (lf 5570617367)) (node (lf 136905775456473) (lf 8560262121186212380714) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 1130488178931875862) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832804045) (lf 7969849200743446724620) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 1071978769453793374) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 113813212455107) (lf 999895882152001584) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029942616135) (lf 882806692772347936) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 101553310987325458780586000) (lf 747685501624123400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693645) (lf 7010528451209908797478) (lf 7315693645) (lf 7315693645))) (node (node (lf 6375612447) (lf 8043555121041219354652) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 136354072559706) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904298930389) (lf 891820483057057800) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 7305793455477668479024) (lf 761917) (lf 761917))) (node (node (lf 3691372583) (lf 7527109346167288709164) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 1130494776270176282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269275294) (lf 6494001593950499291158) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326241) (lf 8560289153779092930622) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719405) (lf 7822284280641524072506) (lf 3288719405) (lf 3288719405)) (node (lf 51132727140421) (lf 1130522266477199422) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143526599) (lf 8191246169420499304480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10604437650) (lf 123157785346106) (lf 10604437650) (lf 10604437650)) (node (lf 33539064422427) (lf 8265123239698251857992) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008921229187940496) (lf 882795691481792520) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040706222) (lf 8560145025396877279270) (lf 16040706222) (lf 16040706222))) (node (node (lf 14966841503) (lf 7527109337371195686940) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 137998775795720) (lf 141300197630113) (lf 141300197630113)) (node (lf 12765570287955624935450) (lf 1071975465952673800) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 141303889002688) (lf 909831590682116158) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7046832167) (lf 7822320301741961707564) (lf 7046832167) (lf 7046832167)) (node (lf 126457663250626) (lf 1130507970812559392) (lf 126457663250626) (lf 126457663250626)) (node (lf 123710025179297) (lf 1044936278686892054) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 8781560015069509140550) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (node (lf 3691405347) (lf 116560715481146) (lf 3691405347) (lf 3691405347)) (node (lf 121509793800333) (lf 999910175803162698) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047274597) (lf 8781415881189735350308) (lf 7047274597) (lf 7047274597))) (node (node (lf 102814874558611) (lf 1638472) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 8265123241897275113548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12544308436063486623812) (lf 1071947978161569800) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 828759099868315690) (lf 1728691) (lf 1728691))) (node (node (lf 1008894837821505680) (lf 109961632350236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 138004682096648) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 8560027917512914272268) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529))) (node (node (lf 837765199746654370) (lf 116559775957036) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933166948361) (lf 1130517866685792292) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746396616225063072) (lf 7010483408616565243930) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3342661) (lf 8781695128555888640080) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1161964990027153412) (lf 3473749) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 972891882211819716) (lf 1130517867088445482) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130307497681061) (lf 828753601639006240) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448519) (lf 747680004065902600) (lf 14027448519) (lf 14027448519)) (node (lf 7315480619) (lf 8781541981979301953572) (lf 7315480619) (lf 7315480619))) (node (node (lf 88521223397517) (lf 1835104) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 125358553464916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1777753) (lf 111063023042568) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 909828291610361904) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6778298403) (lf 123155772080156) (lf 6778298403) (lf 6778298403)) (node (lf 125908377182403) (lf 1130496975025029142) (lf 125908377182403) (lf 125908377182403)) (node (lf 1826911) (lf 8560262104693537964044) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8191237178713918963774) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 8486484158687564480566) (lf 7449600047) (lf 7449600047)) (node (lf 981897982156300482) (lf 138001461477438) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61029808136231) (lf 1044936279357980704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 136352327729216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912858317001) (lf 882793492458504200) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909))) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047702576) (lf 126459138850916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136354476007636) (lf 1044942872669356040) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056413) (lf 8560172052492199690288) (lf 2056413) (lf 2056413))) (node (node (lf 127005338427555) (lf 8412553061706957799468) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528771) (lf 1130507970409906202) (lf 4899528771) (lf 4899528771)) (node (lf 53332690018385) (lf 6494019608349008805910) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424553) (lf 8560181070686570725444) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479093893) (lf 3506547) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 8486367067296275890234) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114947140) (lf 1130512371275055172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726941351) (lf 8560289137286418513952) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269787) (lf 112163071557696) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 9150593976835685220424) (lf 32439015923739) (lf 32439015923739)) (node (lf 5704933395) (lf 972867685371379720) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 8191237165519779430438) (lf 811091) (lf 811091))) (node (node (lf 10625612834976808796176) (lf 8486340029205837201436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027620231053472) (lf 137999849668616) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122610245066955) (lf 6272568601973985820684) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 1044939579503476798) (lf 3219847) (lf 3219847))) (node (node (lf 7046733833) (lf 9150485875051465343020) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 1130517866417356832) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 8191210135125922136086) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244351) (lf 8781587036667273412678) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 119859250413626) (lf 1466515) (lf 1466515)) (node (lf 8707800064226900869260) (lf 1130525566220091472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738633) (lf 7453277329477995986980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120409073868947) (lf 123158993305676) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575917) (lf 8412724216084984234060) (lf 4362575917) (lf 4362575917)) (node (lf 119311307530437) (lf 972870983906312200) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 891813892698193962) (lf 958549) (lf 958549))) (node (node (lf 1008911880453062800) (lf 8265060165114212745244) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 1130493675819008012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 8560054939110678544396) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 972888582535184458) (lf 3326217) (lf 3326217))) (node (node (lf 102266259726498) (lf 8486484153190006341676) (lf 102266259726498) (lf 102266259726498)) (node (lf 57729796874249) (lf 1130500274633703462) (lf 57729796874249) (lf 57729796874249)) (node (lf 843875) (lf 7231871359099246788634) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 8781695136252470034526) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 7822284278442500816950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874766045380) (lf 1130534359763107882) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108474179749) (lf 828759099197227040) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1204243) (lf 1277980) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8412670166292385923136) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966972619) (lf 891795194289242120) (lf 14966972619) (lf 14966972619)) (node (lf 6644391979) (lf 8560226089090658467876) (lf 6644391979) (lf 6644391979))) (node (node (lf 10805813389) (lf 1884262) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372719) (lf 8412724223781565628506) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288969) (lf 127555697704968) (lf 6510288969) (lf 6510288969)) (node (lf 1153058410315186360) (lf 1044936280431722544) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15369281699) (lf 9150611967044938924060) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 1130511268676403222) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 8191048005539336503318) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 8191246185913173721150) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (node (lf 119860593516738) (lf 138003206307928) (lf 119860593516738) (lf 119860593516738)) (node (lf 128108608643271) (lf 7305793446681575456800) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1286277) (lf 116560447045686) (lf 1286277) (lf 1286277)) (node (lf 16711622839) (lf 8412634141893413404744) (lf 16711622839) (lf 16711622839)) (node (lf 114912724066449) (lf 972865486348091400) (lf 114912724066449) (lf 114912724066449)) (node (lf 909415) (lf 891813892429758502) (lf 909415) (lf 909415))) (node (node (lf 10805829783) (lf 7527091322972686172188) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 138000118751274) (lf 106115691389105) (lf 106115691389105)) (node (lf 1794139) (lf 1044943972181000200) (lf 1794139) (lf 1794139)) (node (lf 140754267504860) (lf 8560181059691454447664) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 126455515504802) (lf 7379562415175108132908) (lf 126455515504802) (lf 126455515504802)) (node (lf 113812943986883) (lf 1130517866014703642) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332287299617) (lf 7969786155846221561878) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8191327254005001420868) (lf 3309867) (lf 3309867)))) (node (node (node (lf 918820095555379332) (lf 3424633) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 864788446912544912) (lf 8043681238323460374586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082829) (lf 1130534361507938372) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394278) (lf 7674593222366639472676) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 50031738740763) (lf 125357211287616) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584825526706189451290) (lf 126457259802696) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14295916691) (lf 792724797103849480) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 8191246172719034187814) (lf 2023651) (lf 2023651))) (node (node (lf 106113677910173) (lf 7527136358968959959068) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 138001460477960) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029675210) (lf 6493992581253686394892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))) (node (node (lf 3154485291) (lf 8412634126500250615852) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1130494776941264932) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709622460577) (lf 7674737329858134196246) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375425) (lf 8560289158177139441734) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 1130531064717836382) (lf 1695823) (lf 1695823)) (node (lf 136904835916005) (lf 855785095276511268) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 981886983818403986) (lf 119860995244116) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 121510599237829) (lf 855780690384781320) (lf 121510599237829) (lf 121510599237829)) (node (lf 136356019617974) (lf 7231979454286396899370) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2886000675) (lf 8043735265026314502172) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 138001058463756) (lf 55531042054213) (lf 55531042054213)) (node (lf 105180088500219139439820828) (lf 855785093665898508) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260685) (lf 972891881070067792) (lf 3260685) (lf 3260685))) (node (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 1130511269750145062) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15504007363) (lf 882806692369694746) (lf 15504007363) (lf 15504007363)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 8486367065097252634678) (lf 3288719399) (lf 3288719399)) (node (lf 6107537483) (lf 1130512369932877872) (lf 6107537483) (lf 6107537483)) (node (lf 1044961022799544484) (lf 7969786161343779700768) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1237139) (lf 109962706092076) (lf 1237139) (lf 1237139)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (node (lf 16040845519) (lf 738675003700232200) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 8781623046772594769956) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 8486529214475047567450) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526963769429) (lf 936853181466918920) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 7969849220534656024624) (lf 2056411) (lf 2056411))) (node (node (lf 15369281669) (lf 7822239236948668891180) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269373646) (lf 6125057705276382412822) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 8191291221909447508030) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162635) (lf 1130511271360757822) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407277777063) (lf 8560172043696106668064) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 116558702723204) (lf 1490998) (lf 116558702723204) (lf 116558702723204)) (node (lf 1531963) (lf 8412670170690432434248) (lf 1531963) (lf 1531963)) (node (lf 8265082710607389065360) (lf 765702099425329160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 999900283486847014) (lf 7449927759) (lf 7449927759))) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 138002266234954) (lf 141300197744817) (lf 141300197744817)) (node (lf 52232909840411) (lf 972891874627551240) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636356158) (lf 8560262124484747264048) (lf 25636356158) (lf 25636356158))) (node (node (lf 3288653861) (lf 8412580083304722071596) (lf 3288653861) (lf 3288653861)) (node (lf 113263121064130) (lf 1130494776672829472) (lf 113263121064130) (lf 113263121064130)) (node (lf 123710025212121) (lf 891813891356016662) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 8781695121958818873412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 8043699252721969889338) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323589) (lf 1130525565549002822) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 8781397866791225835556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404369013426501156891) (lf 116561655005256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 102816351084699) (lf 8412670172889455689804) (lf 102816351084699) (lf 102816351084699)) (node (lf 1744981) (lf 936839987327189000) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 8560262118987189125158) (lf 2056403) (lf 2056403))) (node (node (lf 123705863938193) (lf 7527172387765978988572) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 138002668584968) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956382669815962) (lf 7305649320498383061004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 1071964475802632260) (lf 3514795) (lf 3514795))) (node (node (lf 10994520702001000833058) (lf 8043735273822407524396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 48933703852101) (lf 1130507971080994852) (lf 48933703852101) (lf 48933703852101)) (node (lf 8302034753247350751392) (lf 8560262110191096102934) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 8191327257303536304202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (node (lf 1466533) (lf 7822320312737077985344) (lf 1466533) (lf 1466533)) (node (lf 7449747535) (lf 738667307118723080) (lf 7449747535) (lf 7449747535)) (node (lf 1117020816129425608) (lf 7969849213937586257956) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 33537319477275) (lf 1736788) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356211759) (lf 8265123246295321624660) (lf 35738356211759) (lf 35738356211759)) (node (lf 990910679573217476) (lf 936845484885409800) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 206716307144792) (lf 8781505956480817807402) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 1130514566540247052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 936849886958714892) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 999917876880851032) (lf 3211535) (lf 3211535))) (node (node (lf 97318390292645) (lf 7084387493895012302902) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013063) (lf 1130525563401519142) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731139018789) (lf 8191210137324945391642) (lf 57731139018789) (lf 57731139018789)) (lf 3457357))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 8264979114614571089974) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 1130511270018580522) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307766132963) (lf 8191093047033168429088) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10805715085) (lf 109961632350236) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 7822338327135587500096) (lf 34638307581975) (lf 34638307581975)) (node (lf 7449731143) (lf 891789696731021320) (lf 7449731143) (lf 7449731143)) (node (lf 136355080077512) (lf 8560172045895129923620) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10478164998020239958042) (lf 136354072559706) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 8486511196778003169364) (lf 4228341807) (lf 4228341807)) (node (lf 6375923735) (lf 104465953177608) (lf 6375923735) (lf 6375923735)) (node (lf 136905775456441) (lf 855785096081817648) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832803997) (lf 8560145011103226118156) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 1071984267011932264) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 120410416455883) (lf 1130525564072607792) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616103) (lf 891813892027105312) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8486529200181396406336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396576851988690042896) (lf 765699900402040840) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315693613) (lf 8781415882289246978086) (lf 7315693613) (lf 7315693613))) (node (node (lf 2080595991) (lf 8264916049926136627228) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 125359358771296) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136903762026697) (lf 936856480001851400) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711431637323710524) (lf 7674728336952530599984) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6912663591) (lf 7822257251347178405932) (lf 6912663591) (lf 6912663591)) (node (lf 8412670172895966150788) (lf 1130496975293464602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610177917086) (lf 828753600967917590) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 8781695118660283990078) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477615) (lf 8043645209526441345082) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 1130525565012131902) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407143526567) (lf 8560181050895361425440) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12215050386) (lf 1523770) (lf 12215050386) (lf 12215050386)) (node (lf 34638576115755) (lf 119860189937736) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728595) (lf 891802890870751240) (lf 1728595) (lf 1728595)) (node (lf 131407076245678) (lf 7305793449980110340134) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8191210140627843104918) (lf 7822257242551085383708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 137999044263944) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12765561280206010400794) (lf 1044957166320730120) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 936853188446388286) (lf 3162371) (lf 3162371))) (node (node (lf 7046750217) (lf 8043681230626878980140) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 1130511269347491872) (lf 1646665) (lf 1646665)) (node (lf 141302345490641) (lf 1071957876451164182) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 9150539925943575281722) (lf 1499315) (lf 1499315)) (node (lf 130305886822541) (lf 1130525565817438282) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755017) (lf 828759099465662500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 120407060603027) (lf 136352864600136) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575931) (lf 8486484170782192386124) (lf 4362575931) (lf 4362575931)) (node (lf 12544308438262509879364) (lf 792726996127137800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1126035161941164210) (lf 7010555475006696325162) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1008911880453079196) (lf 9150485866255372320796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 828753600296828940) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 1044943977549987910) (lf 3227913) (lf 3227913))) (node (node (lf 95669055742114) (lf 9150539918246993887276) (lf 95669055742114) (lf 95669055742114)) (node (lf 57729259970569) (lf 1130525563267301412) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859683) (lf 7305631313796454940698) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8560289168072744091736) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 9150422830154240180278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249747652) (lf 1130525563669954602) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 125909316706469) (lf 7674593220167616217120) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 9150503900445091135552) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966989007) (lf 792716001010696200) (lf 14966989007) (lf 14966989007)) (node (lf 7449894987) (lf 7969903257133114802212) (lf 7449894987) (lf 7449894987))) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405495) (lf 9150611997831264501844) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288981) (lf 114361557975048) (lf 6510288981) (lf 6510288981)) (node (lf 141303956054201) (lf 936849889374634032) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6778363941) (lf 9150593952646429409308) (lf 6778363941) (lf 6778363941)) (node (lf 117111747322053) (lf 1130500273559961622) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338139) (lf 5903651740395191353366) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 8560172060188781084734) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 113263389532354) (lf 138001998348358) (lf 113263389532354) (lf 113263389532354)) (node (lf 13208364209916567371846) (lf 7674701306558673305632) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 1286291) (lf 105565330604086) (lf 1286291) (lf 1286291)) (node (lf 9076653869361651826838) (lf 7822338331533634011208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573325) (lf 891800691847462920) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 8560081975002093977638) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047702560) (lf 136354743648356) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136354006204616) (lf 1071964470836232200) (lf 136354006204616) (lf 136354006204616)) (node (lf 2105581) (lf 7674737344151785357360) (lf 2105581) (lf 2105581))) (node (node (lf 127005875298467) (lf 8486340038001930223660) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302198343) (lf 1130511268944838682) (lf 5302198343) (lf 5302198343)) (node (lf 53332690018337) (lf 828759098526138390) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8560199085085080240196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 1130517868833275972) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 6494001601647080685604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437539397651) (lf 116561118134336) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 8486529204579442917448) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 745555) (lf 999889283538255880) (lf 745555) (lf 745555)) (node (lf 679987) (lf 8560172046994641551398) (lf 679987) (lf 679987))) (node (node (lf 10625756950164884652048) (lf 102265050841116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153027619828400288) (lf 138000118136840) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245066907) (lf 6493929530858903093260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 1071961177267748926) (lf 3227907) (lf 3227907))) (node (node (lf 7046832137) (lf 7822338316140471222316) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 999887086058979360) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961569) (lf 8560145016600784257046) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277119) (lf 8191327255104513048646) (lf 3277119) (lf 3277119)))) (node (node (node (lf 113261375897744) (lf 3539325) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550856883) (lf 8412724206189379584058) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132620) (lf 1071971068376105040) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121032805) (lf 7969786163542802956324) (lf 8121032805) (lf 8121032805))) (node (node (lf 837756402579759250) (lf 125358016593996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362575901) (lf 8486511192379956658252) (lf 4362575901) (lf 4362575901)) (node (lf 14564368595) (lf 1044928579017981960) (lf 14564368595) (lf 14564368595)) (node (lf 16712130791) (lf 936849888971980842) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 7010555458514021908492) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 999910180299456586) (lf 3178765) (lf 3178765))) (node (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 101166210785318) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504023779) (lf 828759098794573850) (lf 15504023779) (lf 15504023779)) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 8043645207327418089526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663051) (lf 138001058758704) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 7231916398394055458848) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040714443) (lf 936831191234035720) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545496207434) (lf 8781587017975575740452) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 14832378013) (lf 2031736) (lf 14832378013) (lf 14832378013)) (node (lf 106115691372703) (lf 8486511200076538052698) (lf 106115691372703) (lf 106115691372703)) (node (lf 8120967257) (lf 130854232637448) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315055288) (lf 1071957878195994672) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11611185285) (lf 126454307012636) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 1130512368188047382) (lf 125907571875973) (lf 125907571875973)) (node (lf 778331) (lf 6125039690877872898070) (lf 778331) (lf 778331)) (node (lf 3293467) (lf 8560181067388035842110) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4899020805) (lf 3408231) (lf 4899020805) (lf 4899020805)) (node (lf 11745452199) (lf 8486529194683838267446) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 138003608961118) (lf 1679437) (lf 1679437)) (node (lf 128108608643239) (lf 7674728328156437577760) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14295474309) (lf 119858981978166) (lf 14295474309) (lf 14295474309)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709085556881) (lf 999887084514967560) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 909828290939273254) (lf 7449927759) (lf 7449927759))) (node (node (lf 12819112095) (lf 7822239228152575868956) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 138000521404464) (lf 106115691389089) (lf 106115691389089)) (node (lf 52233044189259) (lf 1071965570347876360) (lf 52233044189259) (lf 52233044189259)) (node (lf 7449862207) (lf 7969903263730184568880) (lf 7449862207) (lf 7449862207))) (node (node (lf 126456052375714) (lf 7822284272944942678060) (lf 126456052375714) (lf 126456052375714)) (node (lf 127007083520195) (lf 1130525562596212762) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600517712) (lf 8191147084731138834454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 8560262135479863541828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105564995961004) (lf 8486403096093294919738) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 1130514570432561222) (lf 112713566560397) (lf 112713566560397)) (node (lf 8781695141208057757862) (lf 7969741127546529169444) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 50031738707987) (lf 126456722931776) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 136352864600136) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569923) (lf 101166210138120) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8560181054193896308774) (lf 2023635) (lf 2023635))) (node (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 138001863180296) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029675162) (lf 828752500785184780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 972885284000301124) (lf 3318163) (lf 3318163))) (node (node (lf 3959791659) (lf 8486421102795223040044) (lf 3959791659) (lf 3959791659)) (node (lf 57730333745223) (lf 1130496975964553252) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441441) (lf 8560181045397803286550) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408193) (lf 8781650087062056714310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 5436465227) (lf 1130534363252768862) (lf 5436465227) (lf 5436465227)) (node (lf 128108608659657) (lf 999900283352629284) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356244535) (lf 9150611993433217990732) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832836821) (lf 882802288551657480) (lf 14832836821) (lf 14832836821)) (node (lf 2039929) (lf 7305766430581369323562) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 8265096193911231774748) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1130507969470382092) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305051) (lf 882806691430170636) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 999913478834339920) (lf 3293453) (lf 3293453))) (node (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 1130512369261789222) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007331) (lf 936849887898239002) (lf 15504007331) (lf 15504007331)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3178845) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 6107553867) (lf 909823889604427824) (lf 6107553867) (lf 6107553867)) (node (lf 1062975421309026468) (lf 8191147090228696973344) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1269907) (lf 112161729380396) (lf 1269907) (lf 1269907)) (node (lf 105015642742935) (lf 9150566950839874437184) (lf 105015642742935) (lf 105015642742935)) (node (lf 8781650092566125297862) (lf 101165404733448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893029) (lf 8560289139485441769508) (lf 893029) (lf 893029))) (node (node (lf 2214846491) (lf 7379472334386467536924) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327662) (lf 125358956118106) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526426865737) (lf 972881979022753800) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 8191210149419573297200) (lf 2056379) (lf 2056379))) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 1130534358420930582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926708908190) (lf 6272631657866327261206) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 8191327250706466537534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 42334217805837) (lf 3391851) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 1130512370872401982) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805324288199) (lf 7453376406470775062560) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 8486457146985404858440) (lf 34638710399027) (lf 34638710399027)) (node (lf 941365585509941392) (lf 792723697592205320) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040902862) (lf 1044936279760633894) (lf 16040902862) (lf 16040902862))) (node (node (lf 14966579355) (lf 9150404801462079504412) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 138002668888144) (lf 106115288670369) (lf 106115288670369)) (node (lf 50033349713947) (lf 1044949469739221000) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 8781695110963702595632) (lf 17249018081) (lf 17249018081))) (node (node (lf 2617548809) (lf 8486367059599694495788) (lf 2617548809) (lf 2617548809)) (node (lf 1035941177416278210) (lf 1130496975696117792) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 123710025212113) (lf 936849887629803542) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 7674755370644922777670) (lf 3522871) (lf 3522871)))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 8486421110491804434490) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724033677) (lf 1130531063107223622) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 7010528450110397169700) (lf 1908841) (lf 1908841))) (node (node (lf 10404369013426501148690) (lf 119860189937736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998078634) (lf 8486457149184428113996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51132995625029) (lf 972868784883023880) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 8560289140584953397286) (lf 2056371) (lf 2056371))) (node (node (lf 123708011454621) (lf 7822320292945868685340) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 138003205521416) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567))) (node (node (lf 102816082665643) (lf 8265096202707324796972) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 1130511269615927332) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191840) (lf 8781623039076013375510) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178821) (lf 8560262138778398425162) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (node (lf 1515685) (lf 8043681241621995257920) (lf 1515685) (lf 1515685)) (node (lf 5302214727) (lf 765688905285599240) (lf 5302214727) (lf 5302214727)) (node (lf 136355080093924) (lf 8191210142822503530532) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 51129505521691) (lf 136353669906516) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592311) (lf 8412697198885266473044) (lf 4362592311) (lf 4362592311)) (node (lf 6376071239) (lf 972874282441244680) (lf 6376071239) (lf 6376071239)) (node (lf 141303956300009) (lf 8560172049193664806954) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943859833552900) (lf 1130517865075179532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305045) (lf 972878683977744396) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 1044953873154637912) (lf 3244303) (lf 3244303))) (node (node (lf 97318390292621) (lf 7379535399074901999670) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 1130534359494672422) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930162274341) (lf 7674737332057157451802) (lf 59930162274341) (lf 59930162274341)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p43965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3c14f8b90a267006438e806b028210d4898c693173144b68968b8ca25f0a3c14050c78e521c7c0318087218d2f7e5ef8b4b079e2f82896cbbf18022e9c6078c0b0102088404b91138912444a3aac71f225d0c86395871f0eaa0c84873823d225a0844897c17f03d944b68739125187544ae0b9845f08aa3154634802906aa0032894c3290299449638f833522130a3c18f50e786422fa45ff81bf16c91e261948283063d0c863c48755040e30ac19090e717fd0c8611e8177064206ca880c127018143de0869108a1c3070c615478997061d54891910f17a601d41199125182a44a487b8145028204f463b8b9f177203ec04b90d921c2440c030822317fe06cc14180c10f0e44043c450f78eaa448c119871f21ed44a63aa912304661c7c89490f7a1ee0c8a894cb830eaa448c8878bd3002a43f45dc80fb224a3054395821502ee2ffc111801900ea438438e806b028a050421a8c77173e31a486c8097222714f4889512790c21e42892cb830eaa448c8878bd300ea438411981ef0e3e1c740fe81ed17d2005400c802521fa2ee407d80410ede1d243c79125064601ac0a28141086a31dc5cf8c69012e14f406d51258eaa43dc891c72b0e3e084c10b8239223d448610b911f82f207b288ec4950b4d446e42f87e6a23311e409580610ef61d243ff91178b1e129288ac8610ef9444e06d87910e9a44463be8060a21f04dc38f823306760c8a3aac755187544363ce814ea207025c881510b80c21fe43ce51098e3e1c74079510780c60952882c71f026e0cdc19151038ef61df4880c7490e9a1e743c8814f0b1e036a87fc1c317fd43f609e90bea1f702740614755a1f643fc159875521ea305438f832300c6095487e50fba1fe0a3c87d50ff8eaa43d460a871f063e0cd487ecc2b03e209fc5f447558e3e1d5487f8c3b056643f419350ff8eaa1c7c19190fd847a43ee1198bff1856439e0e18b648eab1c7487390f5182a018c0a28141027a04dc63b8b9f1772025c3aa90f998d241d42838c60a1ef0cd461d50f58e3e43aa879c455086143c643a883f90ce20fa877c08904b143b638f871d21bd43ae11c81e8a1cf43845e990e71772049c5cf8c3b21d31c7c1488337063d439e8708bd3023a439638f871d21c7042c07950e1823a1c7c38e811f02422ee45cf90df814a03da3fcc85f0ef51d565dc8bd321ba4364396871f0e3a14f44d481db124a036c08d87910f2a00ac02b874d0eaa10dc3be87f9084601841aa808318aa117c63850dd81f203ec5c190db8056014a86cc71d090a120486bcc6120ea31a286ad0cd17d1434e38f806321a3019419350cf847a43360bb81b2a19708f4864c1770369431e1a78322a18b1cec80486f8a1831cb436e90c0a187146444e50c1872613f285fc71f0e3a03da85ec4990b4d0c861478c3a863f0c84034831ea17701ac19150b9871e1efe2c284fc8ebf1d7c3df50b78302060c373508d8b12423285ac527216719e4389475d8eba216a3eac7d5065d42c63b08850a13f051485183228b771c9c2dd909f10c942be37882b50e2d42b63788741056e1c5a855d05d0035209e2dc86ed0992209c40584e2a1531f543b0c76110e21cf2853c179005a067a852c32f05161f543ddc8730f75428e03685a4a14316dc404909f90ce209284ec57b0e691e6e3cd880b90ae202a84dc08f069d4266018819e8f8b207441587c4a12f201c40ac873102942560af85e4902321cc40850938e3e0b84171827503cd424600a80170bf1423e2c4804902ba046a846c15b0092046a845c23703cd42262c286ab073211a2843c5250e7e1c4a842c6f9210716dc262c85510ae209a25dc4bb00ce1312840c6190e6613f283fc6ed0a221324270507d801e005c1d0507b82f605e4172507985c20b940bc90778472079a2e8c3630ba141d62498363086941ce57d866115f141be8378d3d07a634ca838c73f0e3541be8338d3f07ae34c2172c71f05c941b603180670b4541ae24c81430b3d41a6033806b02c9419e1f483d11a694196422878ca0c70efc830c6350c7e1b9a82fc269050120c6393883110ae21a282ec17b02fa1b9a82dc493077941665b09057892a10d282ac7130dde0f12829c49d00dd414605184daa09f1604237504d8e821c6a825c6ef0e31412604e80bc82db1604239416782da018c0b350478a521c6a822c6af0e69410e2e49041891e130a81fc6870d021bbc38b87290dcd40f6046903b867e097281cc85f0ffd40de11a86c68ba3124c21645c78bb2174439a45bf8b8e16fc39a503596b614f45b0503186ba40c22d0c48d07ee0d6c1df459d8b4201ac2ce50338272172424785a2a063113c245842ca05f1c9c196886510ce1f5a816c19d032a006a815c5890e6940a62b2841d0d42409e2a08727102a40964398862a04708ec0f4502182fe079280fc6e90df6180c80ec853105f219c417501b8dba406635790178b021cd280ac565083a151a809c5610a85404625884b900dd403e37486590cba197c359900d8df6402e39d900990a2401e4398870a00b02b407850038dc21b5c32c8653047e06ca800c5170a262c2237ec6e90df93ffe7ff82e705de253a7ffc95b05d6293a7feca9705da27927fdc2ef1ff30bc44e04ff792b60bb44964ff589a6135400d4ff384c60bdc17382ce9fe315842c78fef899e150237cc6e90df1) (q (ReplayFast.packedGroup 6 0x21c89a51b3848246be24886c4a3572e9c3498bb28ea3090c8d587550ea246ba8d5c751235646be5f881c316a540d681a8b46a3571c7c12091ab064e1d4414f86c10c9e2e448d691aea363165c4f851af986e141c61751ad893a1b128d5c2410ea2090c0358141028a04dc36491590c9e30bc8d4d145186d469e248806ea34b086c10e8beaa33f141c60447518ea2467c1478b4d039209fc5ea519f8ea2090c8c682410e3e43d687a8326a31f1214240918ea3331c7c0a08291064d465e0e48bd4a32b0904362517d813e43f289fc06321b5419623a86c48ea34194120875121eb01ac3624751a0ca090438f8750a1d3027c85f506580ba047419090f50e3e43a489b913f20ca01b43a8c751064d456e8be8b85023e2e1a89fc05d21d204748769199023e465a89bc11d177e047c0908ba721da2e32874c05d064243d4874910500da467c832c6930386047438e8b4516b6049c21a8b47002e42fa35ec7810f56018435e81a880bb090c02e475185660c8a02ec321231a070c02e8483090e464a02ec321231a01740e1808104421d548328b4f00c21dfc3a887a9227e465489b871d0db61b4c20b907523261974316915aa32b1c7436d86d30d262d6c83a865d229144fe0ba82210e3e07bc891869316b6464c879862d228e1e240d450658e3e08e40f491230406468a3a4c71d181641d4604405da31a0c848cb90fb04421c7409b9105066e0194036823902c603e402e90652246014487b84310e9244fc03e874d8d262d3a3a4cbb317322d6c04b807d0e99017638e805d08fa120c2448487232646543a4876f2312318c8198c66a3131c742189183086e007c02150658e3e0cdc18f8283220a08e41109065082e4624030877f0ea21ea40e18b4f232645fe0ba862d0351419683281c316b5419607c9105047201b409b90fb0442469487b869320c944fe0e18b45168e025c3a6c71d00c21df40e1874d168e169c3c8903501b541965c6906522fe44fa8d2c0f9026e08848d28693171a4194085913ea34b01f403b8b42a34706f40e18b4aa34306f45dd519f83862d3a8cec7a12337213c3b3519983862d1a8cbc1c316914656110877b00c2120c24381c323271c745ad907516b146368c690fb82820a4487d518d8eaa464c190871d1716463408e8121024e2ef45d29105217e01b411c801717d610d48cb519380fa2d328c6c75517160c848c882210e3a01843bd877f0e921d443ce878b23262fac8ca8bbd026e4414036918d17ee41d48cbc69317f146568c3871f0e3a0304141831f0652054c2d4859d0b262ff28c9c71f047207b40bc8bd503922d328c8c71d0906121c8c7cbf920ea2fda8c3c095012e461a8c6c71d0a0e169c5fe518b90e61f028c4c07d00ee45048798b42a30f43f45d2518580d60c9a8c1c71d20ea10c45bd845518b14606040807d169144fe38e913f174e01843be874d0f22036c29e85a7181d45fe87a807d169d45f60908127174145ee38f86df0da604dc88282ad064d45e65fc862d18ad45de4308770a2eb1c745d28bb30c5a41d45d850258da21c9c812884890e31cf4393902510e145ce62c916b18d945c60168052a2df21843d7516d82be0d3a8b5c49922ad456e38f915aa2d3047c07d80610086459e3bd885f0edd43ce24590f28fdf120c2438c568eb71fbc030875b0f0945963a891638efe01828b0c06107661dfc8afc84f0fd545760b781eca1e71c74879515b83ae29da8acc7290e3e1b7c36982ad069e0c7a8abc71d0b4d455631683b2a2a700540f651518e3a120c243914f984241d460e51498d6a27e2889c6b51229305e83a8c5c8eab1d5489190f50642444c60b8c02a1cb1e2c0605065812a025c87e8ba6982f0c843aa9113047a1ca438f8c1721ca0d3c18f832305060a7c08e8145027a4192872cc1706421d548899123047a1c7c09b8323064e0a7c8728b74a273021423e87b8a1cb2e4487281272271451e8a3847d16b944e603b81f50652089c89c806f08ea1ee289cc71d00ce05842d18c3713de16444f950e5a1ca2eaa60bc3210eaa444c60b512d891601ba889d12321ea08f4396871f0e3a0a3c8828327036601ac0a2813d003205dc08d843522262f045d48b7317b230046138c2101f614f40fb8924a227444c349913917c5444e396811b0e3a2dc45eb8ba7177e302c60781f901f614f44924755847a444c0bb912d06421ca438f8755023a05140a0813d026e0d3c18f8283229144ce8998060a29b213c3c5514b8d6a2aaa8a4d065182d45162838b90a2671e2c427877ea0cb2e445a9822100fa2eac89980970f0241940604755847a431c3aa83210e521c7c191832700de0ca41a7829f21ee44d40f79145182e088423a914900fa1ee28a4c475169e451c2459136a28f08848a087b980c21e0c12787578eae1ee28a2cb91024e2eaa8a1c12702562e728a0c08500fa2d7289fcba7024e2e3289ac11521b544be42f8786a227444c11e86df225e06ca3fcc0610ff21d8a899cc3709120182896c28f0365444e395823d0eaa0844190871d0022005400c90fd226a018c035811d028a04dc029843501f2444c0a0912ca227005487e82272266444c89c913d8d26308289dc8450f2944e60e491378d262d6a889cbd917462eec5f38be3012e02048895135847a1c7c193828f17b6305c0e48b52a26708f438f9133064e) (ReplayFast.packedGroup 6 0x1e743c580c124720254194832b01ea300407c8255241607bc02041d5a2520bf48f2813d023a075400091b90182089489941d5a25249dc17e91e5027a0474034871d0e3e075407a8015012a03043c688450f0201841128227036a312c3279240a25301cc89441d5826607548c0813d03aa49ec07c927702660474030877b2416217c93c879d03ea49245e0527b844a086c60c41d581f249dc09e811d00d601a40ea91292416018411282270d8a312a905c133023a1dec42f879d241649262c9814ea41746dc5b55129826601ac034807b00fe2f345b590f324922f2a0eac0f9240604cc09e811d0e5200f4039927903de07540fb80610ef6217c3ce920b225209fc1a5527980e649dc8f2813d023a01ac02092190ee20f1c430877d00c2141c1128227187e312c32783c2a4ef480c17e91e5026604fc09e811d00c601a438e871f188e2f44607807b044a49dc030877b0efe217c427876f0f3a1e2c91c80c106520cac04a8001184e03d412a80f9236e07bc0208b80a4ef04fc03580690e3a49d4633907518ba121c3628c76a4eb01ac034847f0906317463b92738c9e1b2217ec2fd027e0a0c35b8bfd24c62f9c9018c0f00d601a438e81cd036631d400c9245086a49c663b919f8d26319a17ec6b7026604f408e80690e3a1c7c8cf922317e62ef48c7926d24d22fac8e081ed03de00540bc80f517aa03e417e88610ee201045b7922903922fb217ec77d0f3e018417e814ca4d31adc035806924d22fe4349926f8d8a2ffa936c01f236e2dba935c02307ce00ea934c6b723ca1c7483a850717ed463e38e918ea33f01ac034919f24cf122436290d8a4cb08b460a52498d264922930c71d17c641d42838be0a33f467c93052438e3a490a930d203050604cc09e811d00d601a438e871f0366005400c80f5086a03e45e58c41181601ec11280610ef6217c3ce82ff0299467e901828323ca01a4930869324c62f5c0e681b91822190c8cf526380d24332930c28324c2479286ac28300d24352930c069036606e40bb850718be31845f48643039a31e262fc64f248a2f840e68c5ea4bf0f3c1d9525d8c4606d292dc5b10951491e194825ca48b01ac034863d0d911ade8f28133248e1adc8c0c07b23022f0235bd247248a43b409e86df0da606841588133027e04740358069038606fc60c8c2717821f4435b88450f1a1e8c92592572471496624490d8a4af1c7438f82fb140949565e590751791492e3d1878d023a1c7438f80c1012a163c07a80f9029d491e034806304ba04cc0df924f027e01ac0348329248e492c92a8be70d8a1cdc5f45255827e4874607921d00d601a436287371829494e42287cea4a32efc90e8bbaa49f018c034807b00e62eec5b5924d840e0962925d245026604fc08e806b00d21adc422878d0f4648e45e8873724931b145e95239823a1c7438f9238a48f4914099813f027a047403580690e3a1c7c5e28bdd00f6487460286b7108a1e343d192398182053404a9238a48b04fc09e806b00d21c748f28287188e070c0df8c1917ba487460286c518961a4c921cc4120ea49062838c3ea47f018c034825ca3cb43b409e8b9300d2479291ec32903de095291dc71d090212145cc9075172d48e607c80f4a46f30641438b8ea253047403180690e5608545dd912904a91ade11181750f021eac03081a90c461adc3649236a3e701c403d807317422da419f91f2a46f436463b511f8466470a88ac097024e0b2c1438bd981b248548a687929043003403091150e951ed641087b48fa31c7c5ec911f18011e0e0ba8783061a0b2c39b922517711e0e3e687d1109e20843d48783035201843118489206e4362918d231177148760bc921ca46b01b4261523382860312918c2cb182948be21a8c208fc7213c3f1522d843202249148beb044a2fcc915c33504b948a638f81ff03d1489e23a919117fe489611a86c4a2cf459c030503980c212a481c877aa44701ec0398bbd237e2dba910cc0105963062884c71f2211487e07c80fb22e22dd290ec71f03fa07aa90dc2cb01b1486603980410076485e8cd8772a42b025c060521385960772908c561099e483e2c78542a3f3023487686df0da6443c8fc82b0a41b04f415846fb8dd21bea905c23104aa018c87450e38e3a1c7c871520985da0924199520785ce0bec19650e38266438a902c22f03d9480e38f91f08f87219c3e1520180f604840a680c1229a1e828ffc2b3055547f6046825ca3f720143e987788eef1ed44108776a3f308c412e51f7974647d6044820704a945c6044820722e11f6642a87d8a3e7081c12f51f182fe08dc0f651e5a1da47928f7cb9d0e6e2e7a8f6c231036547ae37d91e98e4e214c4338864a217442c0a851e7846a46ba8f2c06b027e2e7439b91e38d8a2e7a3aec75d101d478611890cca3bf1c7c19a831ea3bb46345f651db90ea205e4338816a3b30ffc25f47d5813e03da3e0d1b50f8221cc3ea485590ae21528ebd10f224547568768baa9013219c40451d3886a31028e8c1ed1809473e5dc91cd8e6e2eda8e5c15f069947262c9873ca38f460c62051c59882120c62551c18e3e47028e1c13d064d47060f581e9002a01a485f51bf826643da8dec661203d46ee89a834ea1db04ec87651b78e3a1c7c8db51b98e3a1c7c00f8b77236f027c08880f4a36b098c18282d0a26b))) (q (ReplayFast.packedGroup 6 0x91e0d18bbd02722ff403480bf22f6069639b8bf28347091c17e81a3034a1e1c14191df17e11e1e0d2824705fa068c0a28bfd231e461c0ea8ba500f604740358069242a48043c680fb108a2dbc3c0922900c22fac113926e834b0bf412381a3029202fc035806917da4564362918c8347051403d81d5023a01ac38e8787145e31143d087a3109e21143a787812206070c0d281a31752309c04b8061001a12041a8922ea20701ec08e806b003e070c0d28c2700c2141c23d848123063082622c11d00f6054c51781450386164c6134bd983de44fa517c787050605148ef8c37145e06fc5ed4a2f83aa2eac03d811d00d6487490f8c03029a440c11187a300c2211423d8481090a1dd48c48c308f0f07540e1878717522eac19a91328f0f04740e1807b012e4854900878d01f203ec42291330f021eac0df8bd9066a2dd48b88bda85fb091c03d81d5023a0bf48fa81c3145e2eb460c8097242a48043c380f901f6217c6228b770ec600ec8b8802117b928be8fa82fd037e070c05f86df0da60ac412381d500d601a438e86db145e2ea45d1921d174e1b145dc91ab0d2641d48ba865d147928be08e82290e3a025c90a92010f16213c3e6830d01a628ba8fac2fd029202fc0ea8147048e04740348ba517e6025c90a91f524021e2c5b780f9109e1f3489f922d17d608945eac2cb06190bf60a480bf03aa051c123807b00d20bf45d28bf323ea2dbc91c80f9227e48b45ea8bf10e5609fc108524180d601a4362522da452080c9165239a3ea2dbc0ea8ba500f60474034871f17be0b2c5f581ed245205e4916d19717d947d60ea8ba5048e01ec08e80690e3e03ec0a68bdf0f460b2c4228beb0eea07a40f791d1803e01025eac11d00d601a4914917117d62f5411282cb02e644fc0f781dd0d8a1ebc5ff8861232244425efc09723ca036217ec14903aa01ec08e806b00d21cb43948287175a474404b82fd01f2046c5ef814d069a1e843d19229109e2114602874f0ece1e04111806123ea00ec00683c7075e0d441de8c3ea3eb018c0348021249a2f7217ec28723a202fc62291f4848f02fc38f8329048e0a0c18f82fd050e2f7c62291d123eb47d4916801f00422ddc5ee9171038648da916c1d5175a025c0a480bf028e01ec035872d0e3a1ca401d876310be1d1c0068351086a167462085e506aa0d5c61e8c3f24470fe41de51f5988a07545d68097029202fc0a3807b00d61c74911803b0ec6217c3a3800d06a210d42ce8c410b5247d2911c063003a007c0118b77241630f28fac1d5175a01ec08e803b0ec61d9c42f884f0e8e1e84006814f06aa48b461e51d180d21c7c0b7817523a131160a480bf03aa051c38e83c72446310c8fa8c3d07ca31142e0859ca3eb07540a480bf23ea051a916c06301f62ddc913c02b2417117c02a51f580d61c742ce85c1188a140c8fb8c3e97bf075438f8283063e0a1c0a480bf028e01ec08e806b0e3a03e48fa814f0f42213c3b38bdf078e16749118c430b82311428183e52415488e1e3806b07aa0f84905cc3f187a47de1ad83bca3eb05240ea871f05060c7c05f81470e3a44525efc72d0292075408d80f90e3e0a0c18f8287175a02fc0a3858d00f600ec01081c317be48da8f2c71d0f2221843cf9181829e44562d4859c85fb0ca438f824705060c7c17f8bf2848f0ca403d81d5023a018c03482fd22662e9490a87870f1a217c422876f0f024604030824717aa00840e48bed17e2095491681ef222a2dba123c1d5174a0ca403d806300d2091c5f6917104aa2dbc0f791b9803e44528c0d18f17fa05145f9832b244e2fb2899c1d500c601a40e1913304ba2ea2899c11d038601ec90a878d108a1e043d5923f037e2f62894c6230d91445607d8040a1cb305490e8be897b3047403580690fa205d411180610352454431186b78d9230aa17ec32905fa1cb40a481d5023604745ec9215037e070c3c5884f0f26025c07c80690d6e036c06c853d17be1f4461381d3028a48825efc069245247d45f38bd7028a44545ee4bd983aa01a40e181bf21c91ade07c807b03aa047438e86b7108a1e343d19215029e2ecc2d490750b3a2ec42838bb68d6f1cb40a481d5023603e403d80bf023a01a43b48bdf038606fc87286b7012e2f62872d1f717512f7e3c0872d0292075408d807b023a01ac034871d0e3e008c5ef9075086243cc22b8051189a313c0f48479180e088c0304bdf804201a45f181c317bd1ade39681d5023601a401d81c3037e1adc5f18bdfa3ea308235bc06b00d21c7438f90750862115c5ef805123ea07a413f915924410bf6396814903aa046c07c807b023a01ac38e8ba5012e48543c3878d0f16217c422884f0ec61e043c980d901b60bf45fc9075086243cc22b8bf717f62fd41ea864f804600ea17ec11d0a7a2ff40a28bf305f2107c03041d5823a01a438e86df0da61c7c876813d027e04cc35b91e505fa0754158922317e62ff45de926d24d22fac8e081ed03de005407a80f90c9e0cac92b8bed249648a44228b6f0eea0102327d26d244605343d188450eea46dc0208b6e83ab01ac034927724ce480c17e91e5026604f408e81d5180a2efc03d912900c21dfc327884f00024392894d20300d601a411686c51829193e8f2813324062efc03d813d180a49dc17e811d00c601a438e871f0ef61dfc42f884f0ede) (q (ReplayFast.packedGroup 6 0x490c5ca8b67170a49160119168a487075405f923b023a0894030877f109e1e2c3bd885f0ec601a49218baf00460f3c01d5243a42a0a0c0d9523ba4820eac05f920303aa0474243848508f21fbc5dc8c15064231dc63890f3189604e40a18b8305962f4c5cf80fb17bd48e638e83b306ae16748aa50398b6240e2917cba1188e04dc5e8522da24a30da8f9d125172143668cd88028d6f02fc035806921b21adc60c8141028a1d545c78c2724e6141c60e46b7a1b201ac03486b722a21b1461546b7817e480c86c8c0100d601a438e86b7183a41d4610927322eb1a4c6154c2985e24092210c2cb0012108406f46b7817e480c86c8c01044a0474030877f109e1fac035871d22ea30a41ed86b707660d441ab922e8d6f01ac03486230c4a1ada8bac77f109e1e2c0ea90d9175202fc9018c01059604743959245185645d45e08737184e050c5c7809701822f7c14180f901f62dcc9318211227d471e21a918d803206ca8bac13921f31cdc61350d980d601a436290d88f9b120c3e650d9817e480c3aa915922ea075408e871d231a471c5dc8bd3246204d409c8b9f18ee025c86c80610efa21843c880df0a7a43e28e3c0bf22ea1d549019159231a04748f986930f9a01843bf884f0fd61f34035871d0e6e1ad48aa8139179641d421a8bc906a20d741d983cf178d4556035871d18ce41d421a8c5d06a20d748aa47cd8e3a1f3424491c6a4570a1481251f58716187a8f9cbbf23c704e48e9c737181d471e2438139182d46e683a8c66a31b480c5d08bc518963014623813517261a4c9215189817e480c602806b0e3a00840b9800d06a21a4c8e951758e52052405f806b00d21b143aa834d2406075438e871f22ea092454e8a4f03ae30545d38c050e6e035c0698305181e050c9008b8ca2eb02fc901806b00d21b143aa91590e5205241a681d5023a1cb43959189065645d45d6803d01f6046c109892ca3131c7c3dc8a4f0d7248c4625517580d60cac625917508fa120c24391c6a2eb0cac0ea8bad017e047403081c90efe2f748ba884f24c62e4c3c5828324291fbe3f78c6108fe31a28c3c77b00c145ee8798c40a2eb2f74616829524c5456693d821f180902fe03580690d8a02fa517cc290c76307235ec2cb14d1068e38e8481090a310483a8c3e817f02fc0a081a3034b0694115822d17e506965ff82291895068e35e80bf026a05040d180690e3e06945ff8bd3189631dc5178c1503da05e40df8be8945f07545dc811d21b201843be88610f5e1e4403580630e3a0b2c0ba81dd03de437406c80dd000214f46349075086210d4630843706ba45a462a8b83079e43cc88c8c70834b1af40d1871d034a2ff45178483090e305e60b8c66945f28bc607811d00d61c74030877f109e1fac3498c6720ea10d462e835106ba18b48aad25f18a528be034871f03da285e0bc81bf17cd069605f8141145e285c0d28069038631160df87d0942f28bc0ea8a1717472e940e18ba8945f122435e81d5023a01ac38e8a2f174a2e8c5d391ab00c21a4c83a84350efe45d45d8835106ba213c5d787eb24bd2e8e0ea8b87a43a06fc5d14a2f817e04d40a08a2f0e6e2f12517c4890d7a04740308a170ef6217c3b780bf02821cdc034871f180a07a491481ef23722dda50bc4890d7a0474030877f109e1fac3bd885f0ede02fc09a814100d61c744999075086210d421b8351142e0d7425090f3145e31145c38b7b01f64622622cbf516de008c07d8042970f18b41d98037079e45a45bc4a2f977a2f245e3862d24bd285e035871d017e050409a8489023a0184499843506a241d43bf884f0fd6285c5de8bcd17920f548aa4a17817e1c740358141091204740308933086210dc83a877b10be1ffc39b8c43187e16c41ea84a492671cdc3f3c69318811af605f813500d201ec03e807300fe2f4c5e08b6b179a48a48798bbf048f1a4c5e540bf817e01a438f8b8b048e2e340f68179037e2e22123c0bf00d601a48f180bf1716088c0d18b9d247644c408e806b0e3a41d42188435172e10dc00b801306a20d743168b9500460f3c1d987e70fd6217c42787df0efe0dec03084dd00f601cc5c38b67022a02f20d1c0bf028649045cf86b5028602fc5c581c3171e49040ea8b85028a2e4c0df8b89243a2e34165871f14ee1c7436d86d3173e19743499075173102fe36f86d3017e068c1238a17188a0bd415886bc8f9b1c74241848724a91e0e0f781e88d7b0a1c11481d5023a01ac0e181bf0d7a28bc5d58ba9174648748f98783174d1af60df81c3050e08a408e806b00d224cc5e0924f24a205d4165830d0f9a1f3c42788450f521af40d4912917a524ce0df81c3050e04e44999159186e0cfc613493380d245ec16587d1230e0cfc17e80d30b2224cc0ab8a18a30f300c90e8bdaa2f71c7438f85971409311612381a322f62f140e18c2d18320cfc622517b80d202fc0d1824722f6018c03481c3178648ac5e04ba1827205145e24a17942e0ca412381a3017e018c03481c3188a45ec5d04c4580c601a412e8c189097219c42586d0942f0ca412381a3017e1b7c36982f50562285c622915980c601a40e1825d184d44ce0ba82cb220707bc0ee4c458272018c03481c3174309745e04a2f976e04e45d04a17850e165c92b478785fe495a123c06900d6091c93742fd8e3a1c7c50b8305148d) (ReplayFast.packedGroup 6 0x2eec3c4814517422f7c5c94789972a47bc91d9241023a1e2490580608f132eec5ca878897772e540688bba972b47bc5bc81492351033e06791ef16f248ec92081d5017e480c08e8b9523e6018491c9188a3e747bc5bc86b7017e04743be88610f22036c04b91f317252e5606791ef16f248ec92080bf240604745ca8061241648e60a2922f980a089c625520b817e480c0ea9189828e46241904b9596f2047438e877b10be1e743c4918117411e263bf884f0f161dec42f879d23de1adc05f81d5023a1c7c0a3912517862e540a6878924292e568f7923b017e01ac034871d173a14f45cc843524860d745ca51ef96f2490405f92030282301462587e7017e480c91d811d16f249046258c05044e018403580690e3a478e21a924306ba30f2067cb79019e2eec0a48135235304dc9178c6b8a0e2e4a5ddcbbb028a31aa8c4c22722ab2e342838c0e98d72eec0a086b7017e44948d44bbb81f22de491d92410d6e02fc901811d180a312c5e2822701f601845bb877d22e221845ee874b23112de691d92410d6e075405f9203023a0bd492280610efa21843c887af175e2eec09a8139189e2de463580d924be001c04b81dd03de482c89a8b8903ee2d9a635c0bf2406075491882cb23c5313e62780df012e47ba627d2310596474a5bcc0f9017e480c91d811d248249140308baf01a601a4031811d017e480c35b923b248249140308baf177604d409c925f247a45543be88610f5e0bd4035872d0e3a1cac9058c4f24ce471c9368c6b03de44fc5bc924708dd31ae0ee817317d22f9c3499260989f01a405f86b724820bd4901923b023a49140308baf177604d490580630e5600f410a8c4f02b20952627c069017e1adc92082f5240648ec08e924500c22ebc5dd813524161cac01e821500c604e492f923d22aa48e41e383d907aa31ac62784f90a5548e605f920324760474920924500c21e0442287cf0efe213c3f586b700c601a492b86230b2e48e292fd1d31829482e36f86d323c209fc1554bafa476490405f81d500d601a438e9251086a490c1ae8bae977702fc901923b023a490492280610efe213c3c5877b10be1e745dd920b182a49a45df520b977602fc901923b023a490492280610efa21843d787910d6e018c03482cb01b2001c0ee81ef04b12f1e21b843097772f1c07c9155017e480c91d811d248249140308781108a1f3c3be88610f5e1e4435b806324de0b2c90580df17760024003926703ba07bc029925f07aa2dfa937c0f922aa02fc901923b023a490492280610ef6217c3b186b7181a2efc1ea80fb16e245c45eb8bd9804200ea5e3c0f9017e480c91d811d248249140308781108a1f3c3be88610f5e1adc069920b17762f1c001802117ae2db45ec81dc978f4554394872d178e17840a185a9017e480c920924524760474030877d10c21ebc06986b70f0221143e7920b1776159c07c877b10be1ffc0319267238e14149378bcd16d60f5402a8437094949be8aa80bf240648ec08e9241248a01843bf884f0f161dec42f876301fa485401d83d518e2303459f868b0d2248aa5e3c71d0b3a2f1a8e3cb8d16ce2e2489f910382e6440a5ddc0fb177e2eec0b981f703b92f1e35b92412476075405f9203023a49140308781108a1f3c8aa80d32416034407c877d10c21ebc3a582f500d61cb438e872b0dba051c5e380fb013a499c8e3926d209213f41c48435003611bc0b7913f001a07bc1ab81dd1815471e8aa80bf00d601a4396871d0dbe1cac04e9267017a0a0427c926d052a471c234526d80d6018c38e843100aa2df429e8b80a4cf02fc9019241248a48ec35b811d00c601a4019802b16e248f45bc4bc7817e480c920924524761adc08e806b00c601a438e8bd3177e48f41238bc7248f0d7421a520b817e480c922811d00c601a40bb9246a2ab02fc901923b023a490492280610efe213c3c5877b10be1e748aa925124ce305460591e3177e492c9059269a492474a905c3570efa21843fa874b0ef6217c3ef923b0d6e02fc901806301f245c45eb802b0042482c02a8c07086e0f3c211837d01a206340065267a482455492880bf240648ec08e924500c21df443087af059649a40ee81ef24cd49a6920915524a20b2c05f92032476047492280610f0221143e786b700c601a40b79203248a491e0d98283248e0c32933c6b724cb018c931c06904b1497e05f920324760474920924500c21e0442287cf0efe213c3f586b700c601a41d9862324af06e412a828306520c3291ec0610f0221143e7877f109e1fac3be88610f5e0f3c1a983b30c4606d40dc816f0506077491e830ca4ab141c5cc5251817e480c0ea924fa3562ee2905c0632415493616482c3204949260ea80bf24062e9c08e9248a49702fc9018bbf03aa2e9c08e8b7101f61cdc607924982862e3490a8bdf05ee0532922c22524c9455691d9241017e480c08e806b00d21c7420b8431086a113c879843722aa3054603822d248601828aac3510026005c00c923b248202fc08e8069044a01848aa92430e6e3152921c77f109e1fac1a88019079e49741d95155817e48ec08e822500c21dfc42787eb00d2490c09c925d22a9490e0ea923b023a0894030877b10be1f7c396811b24862f1c01183cf06f6137405e5243844a48ec0ea924302862edc62992451701490e112923b03aa)))) (q (q (ReplayFast.packedGroup 6 0x4654602493380be1cb438e872b1266125c218917b086a30141ae8241233211cc0378089218d24ce6058c4104721ec68cc8c308f1314f438f82cb0f621e24901823b03da05e48bd8932a303022c10b517b8e3e08ec0f680190e3a125c21a4933817e2fe23d8c2cb0a7a034c06a805f0e3a12148bd89330942023c248912b18161ec42188073003e01bc21b80430432459a499c53d00be1cb438e872b0832125c2188435086e00641ae84731266021c5b4806f047630328bdc4850a7a1c7486b84a1092244ac6058bbf0f6210c403d801f086e45a410c86c4a257124488cc23b0d89435e29e805f0e5a1c74395871f0832125c2188435086e00641ae8473007a24cc5b487b1175f08ec0f64b6980fe0f5488c49338e3e086410f806f03da022460044198e3e302c901823b03ab07b45fc8179017f06fc5f1405f80d201ac0ea805f00e601fc05f8b69176a43cc3629250817f017c03f807300d601a420c813921ae460c36280bf24e202fc02f807300fe01ac86b9183083204dc4998baf0e3e1c74895806900d6017c03f86c5083204d45cf8c710a02164c63985d514d144ae05f806900d6017c03f90d70d8a01cc8c18419026e0b2c3f38c4a817f01a403580bf0d8a106409c813724062d9a86bc419027204dc09a805f00fe01cc05f920324822d9c895917b0d26435c5eb517b98ee141c5cf512b98d6311a5d7d241083204e409b805f00fe01cc3e690d7175e2f5a86bcbdf0e6e43565c090f318d92f7e5c190f318e12f5e8c48c68975f02fc901805f00e601fc20c81390f62490429e869318ed1f366238c4316ee14f48bd47b1981e2dc4606853d21e6302a20cc05f00f601cc5b5807f179a43cc5e580bf24062efc92080cf8d262f4a02fc0bf03aa01ac034871d019e017c5d8907524e6494202fc0cf017e480c08e806b00d2017c20c8135026e04e48c090d700c21df443087910f6249cc38e87b120ea2d9c91c86b7973e1adc62547b1972e302461f86b7812e0b2c06f441980be033c05f811d00d601a438e91ef028a050c8c0924108321ec483a86b70f9a1e44430877d00c246a48e282cb17be1ae45e947cd81b6037404b82cb17251ade034806b017e033c0a29181240604745d787cd00c1106692091ef0286051402f80cf017e0474035871d0e3e03e45eb86b718be41d48d491c5012e0b2c06f86b90f262f4c5ca884f01f611dc20c874f0f162e0c90a8c7114ba44ac86a4c5f98c22f243f7847d01f6460a35bc0f917ae4904034806b017e033c8f781452302050c02f86b7023a018c38e80610efa21843c887af21ba317c83a9239a262025c06f82cb0fcd48ae002803a98bf30fc1658c5e97af4904034806b017e033c8f781452302050c9018baf17ad47be05f920323de4904034806b019e460419082270d6e486e8928c02a3df490405f86b7019e435c02f9203023a01848f79125064248ac90d871d20ea1a4c618522f878e00ea915c0cf185d486e05f920ba406300a8f7c77d10c21ebc3c8811d0e3a47bc06e8b67059647ce61f91f3189547be08e80630e3a2d9c86e91ef187e47ce83a87e6a3df1c741658c5f20ea471a86ecbd31896437416581ef01be001c0ee4b67a4be30123c2c78500c1017e06780bf24061c7402f813702722de43c492410ece41d48e38b66a3cb025c06c51c78d26462639b8c6697432e7429e8b9896cf31dc29e8b948ecf318439b8c5c80bf033c05f811d00d601a438e8ba1028a050c02f918116ce46243d8907524e6471416591a917be1d9a8d4cb9f09062e623d8c143028a033c05f9203023a2f248f287b0a313480c6049273175d46068c08225044e30fc9398c4aa303480c6028c0924e649125b3c05f1742050c0a280cf017e480c08e806b00d21c74030877d10c21e443d8907524e61f345b380d9012e44c45cf4b679742017c3e6877b10be1e740a2811d0e3a0b2c8c08bc48f9b1dfc427878b0ef6217c3ce8145017e480c6029249177d1ec65cb8c09187e025c90d405f96ce490402f87678f9a2f4a02fc0bf2406033c5d7805f01a2034c07c86b700d603ec8c4847d0906460c5be8c5722e244fc5f181ef004205cc0ee87b1109e1d3c3b3800d00760d441e383bca313107c5ca4baf8e92120c60a4b679742051405f9203175e2d9c881d245245d2d9e5d0814502862ebc06980f9019e1adc08e871d00c21df43bf8861109e1ebc3c58bd718be41d45b38247848e2f4a5b3c56701a603e40a18145019e1adc05f9203023a03f407d8b67242a133c881868b0d221a4c6208b3d2455440e5a08c4b172a1a54346922a96cf2d9c8b891c698bf03e45e480fb16f645c489f910317c12f5e05f9203023a01843bf884f0f161dec42f879d019e1adc0348c0518122e3460a924b22e248545eb8283039a06e43218c10975f03e406786b7017e01ac03486c924e62f2407d8b7b22e2317a5d0c1d5017e480c06787891742051c8c483210e3a165c5d78c5ca3131adc05f81d5028e4494067806b00d249cc61750d780d601a438e86c524b2317493a91b8974302fc90180cf0f12050438e9241174231745ddcc77175f41d48cf4ba196f214f439b8b958e3a435a5bcc71d187e311c83a853d18811e263a4853d181d033e0ea80bf24060474920923b019e2ee45d38baf044e0182067c71d172a033c38f8a6d172a033c8f78b79023a) (q (ReplayFast.packedGroup 6 0x29da936c0d724ee49b46349279893a497a93bd27724da076293bc0d724da31d4634526d8f62089409480610ef6217c3ff80d724da1074870526d80be1c742d39115891e127463850e18e3a0f5488a84a48f63035c87087b0980f1c7424a843506ba017c2d18431082e0bd4066872d0e521d24603848708f20f3c60a8c0d21e6460c81984b316e2046c11a8bbf069a03ec600832b12a5438638e805f22391ec606b805f24a21ec48b587ee8f634384116812901ae017c38e80610ef6217c3ff87b1240649b4938d27124eb017c8ab5271a4061c742478c0d07aa2de62ce85a909511ec6870822d0252035c93780d116f2035c3d88be380be1c7485e8bf68f63017c38e90bd0f612de611681290837076402f871d08362fb43a58b6d80da169a3a5c71f03da05e48cb441b80c21dfc42787eb00be1c743168bf50b4e123c5bc40d180c2035c02f871f045e487491481e903da07bc0b780d122d6315c3be88610e961dec42f876f17c22dec010841a81a301843be88610e961dec42f876f16da00840df8bf916de0d5c0684b6d8efa21843a5877b10be1dbc5f18b6d06ae007c068c0d1008149be116812900c21dfc42787eb00be1c746058beb24ce49b685e8c08a4cf017c38e862d17ea3034930c48f0b4d438606b9251182a480c5ff90e121cb30549018bff037e4392928c49d24a2497e11f86c4a4a3127463a91192351492e9168c57181211dc8958c58a45b11fc23c8c0b2256318a86ac21f04522fb263ac49d2449035e06b8597249649445f38c4718a7497c9164be798a604a41658be698a701cc03f90d497cf31dc11392670e3a41d462e848700c21dfc42787a924c249b461386b500c21dfc42787eb0efa21843d783b3039e0724005835318ea2f9c0ee8c5302ee185401a81ef033d49b638e907524ce31dc62e8487044e01843bd885f0efe213c3f587a924c21ffc02f8231248631b493686b5174149b638e835124d310cc21b84a6a4c331dc1138c5d00be2ff40ba862d03520a0c14380c9173949462cb8c0f24062ff49309250a4cf1c7483a8c5d079e0f54629903118d949861178932a497035c2cb8c7718ce492c03e8073184e2e0492e9229845e48a2925c0d70b2e319c9258c4724c248b65fe922d0ea949862cb925fa4a21fb602f871f04661fb4191524b81ae165c63b924b24064972925c0d70b2e31dc925925d8d26303a925c59717fa035c63b8483025208b4030924b24a3070c613524b8efa21843a5877b10be1dbc2cb871f045e48a40f481ed170207bc0b7801f083746cc020841b01a30344006524983ea2f1c8d9524780ce09728eed1dd17e1491661f8323066a30ba921c48b2477024403752398a0e2e32900cbf303863062625c321189547be8708bfea367007c02241d580f601f40ea8bcaa313070c618833518411e3639b8c6881af035c3c6918923051e3606b9189235e035c3c69189846a08fc8b2cc271837070c5fe478d8f1a1b125fac47706ae2e861ea83b28f1b035c6338c6d0936317460d8c471266303c3c6918922851e3638f805f064e0f5406b8c6706ae11dc3c68bf48fdb0cd461b478d8506319c23b807f0fd61fb442788450efe1e34030822317fa0a7c90a8ba09837035c24d8c5d07aa0d5c23b807f025224cc607822500c21dfc42787eb17eb0ecc5b4c6230d8124ce38f92031265035e5b480d7047e08d410c806d0a7a04ac38e918120ea10c4879844f086a0d445b986bf0c461f34242916517e92dce03e807316e52fd63f583b3079e2fd40e18c1aa35330048ccc1c317d5460611f823503b1445e0f9902496d3035c11f8235043201b429e871d03b241d4218843716d144163ff84a696d32da486bcbfb16f3070c6114b6996d21f365fb87b1838630720eccc2103862fe206bc6c501ae14f424d849718ae1ec42838ba083ab443c61040d7a35e460c0ea82250f9a14f409580d71742318c04b807f08f601843bd877d0efe217c430884f0ffe1e443d787eb01b21b14631847b00fe019c24d8c5707aa1e240ec81dc8f9b46bc3e64a178e561c7c0f481ed00de05e48c047cd81ae075411291830d8a14f4631807f025611ec030877f109e1fac3be88610f5e1e443bd885f0ffe017c033849b18ae0f543c481dd03b2036404a80c48f1305bc0058175076649745fc41d981f21cb439581ef03b2014c02c802f08d10766631847b16fa00fc88b41d58a7a068c8bd90d70e91068e38f8c0b2406075206bc0d301ae07640d187890482285c6234789973a017c38f8a17188e0c9c1918283065248045e89105186d068e06980d50f122de425091a9043208d4120823b0f9a30140d18c1900e6007c0fa916700812de63c4872d0e3a1cac8cc8497086210d421b835d08e600f48d4821904821f345b48b78a353460c8ccc7890a7a076406b80d300be1c7c5d08c4104820c9c1918283065248045e59105186107660ec8a17188e09048c4d199186d285e38f82cb181e480c11d893383da285c5fe41d98f1207645bc8241231107663c4853d01ae034c06a871d090a24cc8d484a1092246cc3e68c4100e6007c2188435086e0d4402187730ee2213c430874f0efa00340ec8060a35314f43c4872d0e3a1cac3d88497086210d421b835d08e600f48c4821904822da43e651898a7a1ec48c1c4970d891ec662082410f6124ce49984912256) (ReplayFast.packedGroup 6 0x4a4030877f109e1ea43be88610f2203441a8800900160efc93b80de98771c7483a877d10c21e4409480d118e64a3416580dd01f2471c02f86bd189e30ea946c71d20ea4a1e3be88610fea034494390e4989f02346274c3d811a0592499c41901a21c7403684751266311c61f812b20ea126c62081a5189601843bd877d10be21843b787f517ba001461e928b8d26301261ec71f245207a45bb81ef087e01125eec6930846301421f922916ed2dee38e907518820344396872b06a200241aa80db187a071c0df80f918922f741fd8615006a45c423783a2926711d420c80d10e3a04a45bd81a500c21df443087f50ece41d49158933238e4a1e39b8c67181e108c914843f170124ce20c80d116f611d409481a500c21d9c3be88610f2249cc49983c70efe213c3d483510012002c06f83c124ef188c18281a8a4571df4430879102522e548728421245549ce5fe925d8e6e2ffa499c71d20ea31cc499922b8efa21843fa8791025211d403380d1172a439421182cb086e10e421f80dd18aa2e0c07c9133805e0152499c06d0e6e24cc92e8c6698e71dec42f87632455313e19f816296f704a423a806d0e3e125c24d8c5717ee08a4030877b0efa217c430876f0f221ebc3fa8bd7084600142108c09245207a45bd8be183de01125ebc22900ce10dc21c843f189a2dec914802f181244cc02b4b8b8252108460481bf243a2f8220cc47907aa106491281a51716311c09592729717106491281a508f20344066805f0e3a04a4030877d10c21e445c5808d17ae10d400b806f045e03146274bd78efe213c3f5877d10c21fd41d5847901a22f5c5d08c7322f218b42118c798d2610fc5b7cbeb24522dba639c77f109e1fac23c80d117ae2e843be88610fea0f5438e871f18ee31a45ff90e509fe108c31482cb18e610e463c8a55080e31525ebc35717ad2e2e912877f109e1fac3bd885f0ffe1d8c35e83d508f248ac5d0862d17fa496c5de46bd89421ca439685e101a21c7438f8c7717a643942d886bc88330f5423c8419188e2fcc0958b8b034a49ce030877b10be1ffc2c984a8971701b423c80d1092e31041ab8b8b24cf2da45fa4b8b8fd21fac430884f0fea1dfc2118061087e088c5c4cb772452301220cc479083206945c4805f03e52e2609480610efa21843c8806d01a203346278933243a141c5c481bf17151066094806d08f2017c38f841900c208941148bfd17d6141c0f68b8b002a031220cc49700da11e43be877f10c2213c3c887eb01ae2da45d041f3813a031206bc12901a200241ab80df05961062068c05f01ae07cc068807100f601f403f915b250a08cc8878bcd248b123c037521ba32a312a068c0d70e3a017c06885a6a2b71c746219033178944de362824124012f7e066871f023e456c5e28b79853e0c9a5b8c08925112dae38e9033221e310a06ac71d086903460f980d7093212740688c3f01aa30743aa8a5f83862fda06ac05f00da1c7c0f980d709324914068c1f301ae127424780d118860354611875503b3070c5fd40d580be01b438f81f301ae123c0688c4306460cd461940d183e6035c24e8c4b092a034406a81d90eaa1f9a0ecc0d7093a03540f98c4b01a2125434981d88ee31dec42f87ff07aa1c745bc40d583e6035c068849500da017c38f80d518820c8c19a8c3081ab035c24e81f30d26312a068c0d7093a07cc06880d524061d5460240d581ae127406881f31896125424c84750db61b4c32e91a90836035435a871f14ed106e20d8247844208ac5f640d183e60344901921b180903460f980d7093a312c24a8499091e11d436d86d30cba091c52f877101a248a46028beb221e08ac93391370eb503460f98b7701a2443c08f8b6a8ee31cb4395803d087e11bc3b84a5f8e3e49da3b8c71f0d6a297a123c1f301ae11d4036805f0e3e03540698771048e03449148c0506460cd460140d183e6035c24e8c4b092a11d45b880d116dd1dc60f980d7093a312c24a847518162fe4068c22b01a1091e00f843f00861dc4430880121c107ce06b805f0e3a07cc03d807f048e2f7c8198bc9a2d62f225efc58d22e5295e247849918b1091e06b81f300f601cc03f928700fa4a1494182cb00e2017c38e86db0da61c7c1d592730b464a24912824717be19748798431179a2fec22b85c50c5a31442068a56a51308c4037527381ae125493952878e3a2dfc8198b6a848f1c7491292872066091a943cc630d2631c2942c71d178240cc61152838e3a4a048198bbf24522daa940cb7f2452303293fcc1524522e0a939c1f300fe01cc03e80d7091e44546318c2316fe48a43498c0ca1af11f492f8b9494b31c7424a843506ba017c2d1843105961c7c91290d70b8212cc52c8c5187b20f3c62841f38e3a035c02f911d03e549b61f084a4a3031c7421a835d08621cac118924300de02240b641f381ae017c38e81f308ea169a3d8c23f24e51e261d5847f08f21fbc6319181235d07ce3d880d700be1c740f987890d2642f462b478983e61e2259ec2310d891e2638e80d700be1e242d34a2f8d7e070c0e38a2e8f13126424e8c6083e7035c02f871d0b4e1ec4112812900c21df443087af24da1a4c59e877f109e1fac3bd885f0ffe0b2c06b858d00da123c63183d50f1207740f7927d18421ad40f983b3094e0d64814527d80ce01b412c5277a2f2))) (q (ReplayFast.packedGroup 6 0x23403746bd8b1a1cdc35e4b3d8206076e59e800a8207002c118920300be1c7c08182f5221e0c9c8928bdf05060a7c0ed8a5517220c825c9d215172d2e46601822700c21dfc427878b242a2e4252ac49b185d076e081800b00be08c438f8327053e0c8c19482f5221e2f7c892871d03b60c848a28c53092a295411380610ef6217c3ce859d0b521a4c0a98bca94ab002c892920a83b7040c0059125093a30dc081800b00be08c438f8327053e1274250910f0e521cb42f082f517be480c068923914aa01840ed871d0e3e164c5344a55892e040c005805f04621c7c193829f24aa1dfc42787eb001608c4933410394aa040c0948307093230fa081ca550016480c081871d17262f6e8f98c049727002c90181032206018452a80d10e3a1c7c915873717262f0e1658a6c9727303c24c8c0894ab002c02f8a550252049c5e18b9294ab002c9018103220603440308a550efa21843fa8bdb188e312c24a8c4106ae2f725edc00b2406040c88180610f0221143e7877f109e1fac3be88610f5e1e4452a8067046203445e882cb01be00240038ba103ba188c0f7925697a3480c607877b10be1ffc9384a558206002c02f8a5518d62f0e5e18c2c94ab01843be88610f2212841d5858d093e0f54033800b0462034438e871f178a0b2c91e8a5501ba037c39b8c5501f202541ae843300660e3c05e4bc58e6e43925e1c29523da005406541038016480c068849d092e126c1838103187e2cec6048c5705960894030868d0d2a1df443087910f5e1fd406e80df084210662118573000e026c04c8c2903b90c1e094812b188d040e0818061060e10641128c2c8833002c90183071805040e24b8102860f125c24e8067001608c490183070206018481d8bc5044a2efa183c4a10016480c068872d0e5205242f0810300c20c1c2d88c47044a303a183c71d0e3e29a40ed83071809040e005823101af2da405fc77f109e1fac3be88610f222fd45d080d71881002e02f80bf001611d4081922504660c8492c8487090645cc92187ef22d6319a081c47508f2455c61d400b8206002c05f871f0466017c1918335247630ca081c00b017e017c88780d10e5a1c7439484a122ae17840818bbd17fa16c458c4103a21e040c11982f508322e0e3628c4a8fdb1ba4806462b8e3a18aa20ccb7500be08cc38f8323065210643f64b7580be08cc38f8323066a443c5e14419845601843bd885f0f3a16c40a9400b817e017c119871f06460cd4887800b023e2f0a005c00b017e0c8438f823300be0c8c19a841917e11fa635a8b168833017c05f82330e3e0c8c19a8329221e08ac030877b037e217c5e18bdb0f3a487c0a6400b80be02fc119871f06460cd42488c33017e443c24e810309361c7c119805f06460cd40058c2e820704ac08f8bd0801702fc38f823300be0c8c19a8bf1017e125c38f823300be0c8c19a800b04462da4618835717ea1c7c119805f06460cd406887e910c21fd4211843f180648a45ba400b80be08cc38f8327050601843bf884f0fd61ea40818ba1001606a2081c23316d102fe05f810318860244068805f0e3a2e0c9128c4b083230fc83a8c4100de08bc9454bf78ae6409220ccc4b17e61c7436d86d3075610625c1c0bf0206310c5f980d10e3a1b6c369848d092230fc32e862b1895040e02f871d020611d42d38b8297af1c7423a805f0b460344066872d0fde316421890f3206240cc2e084b30236313462f8c5b07ca25825c1c71d1706496463b8487090646e43b34b8388ea4892081c103017e49d4068871d0db61b4c2478499093a445452b8bfb083319743154103883248949398129017e106491281a500c21c7408183ab20ea2e0c8e3805f17171cdc6368c0f01221ada5c1c12900c21df443087f50f5e1e440688c7121ca2e5404882cb02ea108421180dd03ba10dc01f80f903de01645c14103834a02fc068871d0db61b4c32e8767020618ae3168b2282071df443087af0f2204a4068871d0e3e2d0463890e501220b2c0ba80dd01be077453590dd013602640f782f10d4618ac8128103226a2e0a20cc0bf083206945c58767091a31b439b8c7097171b6c36983ab0cba49cc09480610efe213c3d4806d01a21c7438f8b8b0c5a29ac16583050e6e303c8ae81a8971704a4030877d10c21fd43d7879101a231dc5a08c7121ca122c3c682cb02ea108406e80df03ba24ce211868d0d2a15cc04d80991851106605f805f0922126c6368c590a0e07cc5cd40bf926602fc5f9841900be1c742d380d10932127424a8c3f18963104316835717ea2f743f48b7b90c21fd205fc0bf126711d423c847d08ee48945ca40bf8832017c38e80bf0b4d1ade117806e817f04a420c8499093a12540d280610ef6217c3ff80bf17ee2fe45ff8c7921c102fe09480610efa21843fa87af0f221b4c24e86db0932197424a80d1017e315c5eb8b8b084502fe09480610efa21843c880d100be1c7438f80bf0596037c5358095012e18b40628b9e817f04a4030877f109e1fac872926f0c5a48745fa80be88331284068871d083224cc61d86b7188e2fcc61f812b20ea310491281a5189601843be88610f221fd45bd8bdc98771c7423d8477182d1ade4998419244a06943b392730e3a41d409480611876313c94391c7025203443be88610f220b2c06f809500be031435b4c4f878e) (q (ReplayFast.packedGroup 6 0x2fe0e191dc8017002c004809901361d5487387cd017e2fb21acd16b184d02fe05f8c010472311205fc71d20ea44f204dc0990016017c38e80bf0136480c24f83590e6e2e5a1acc0990136480c005849f019a0d6204dc09b0206026c005841b0e6e070c5f18bfc8837026487f809a817f026400580bf2406106c24fc71d17b5106e901809900160344066849f0932106a24fc71d0e3e2f0c60440bf8136040c068800b013202fc24c81c324e510ee39b8bfc88372cf439b8359a462127a05fc6db0da60d64630409b801202640058c19183a30ac04d927521f1026e004849921f10266005805f0e3e026412083270136497c1478a548137002404d841b2329026e60e849b23290266005800901a202fc348920324be456424e849709360c1c59d8c57187e302403082cb0efa218434686950f221ebc3fa842101be108c003809b013210ec88b81dc8d23002c05f841b00121a445178bf28d231dc400580bf08361b1411d91988837126c52f40bf8012307424d87b1145e2fb2005c00901a21b6c36983ab017e002c3aa90e706b3197420d400b8016017c38e86bd017e0d64901910300160f5438e80610ef6217c3ff86911896301434984a7178e3102348c0bf06b2480c88180610ef6217c3ff800b07aa017c34887718596127a348c71d182a12a439b85a90b46303a1acc009017e002c06883ab0da61b6c32e805f0e3a169c166841b21fd0b3660c90f9185502fe00591950012002c92f80bf025244da05fc0bf058b035c24f82478596040e0e18bf281af002493d80610efa21843c881d301a2017c91080df012a025c0628b8e817f002406b80bf21aa08745f940bf81ae002c030919922f608ec89480be81af002460c8c0122f608ec081400b8012091c901800b0eaa035c09483071896301424a87e681af0024123920300161d5488183d500c21dec3bf885f109e1ffc3f580d7093e0b2c16682c518962ce425484a70d221a2c35a856b17420d64812449f81a21c7438f8a6c81af301460a87370d6a303c5fa84951815002e123806d00be1c7c24e800b060e2de48a1400b892e1274123920300da002402f871f00160c9c147829f22aa127c10d80d6893f30dc5c1925481af309c2838b8e8017125c036800901ae125c123920300da00246028c01043e002a123c3ab01a21b6c369878b0cba091c0948c4b08371c7435a8b22848f00243c5824700da017c38f806108361dfc42787a9093e0c9c873828322fe477224fc0090f16091c20d81d300c2034424f8b4103861dc45fe4b4187561b4c36d865d0e3a1c7c5f69221185618b4535449f8012127c0e1925d17e5127e60c87371855091e0d2824721cd106e004806d0e3e12843c591a903da00641d580610ef6217c3ff8b4116d6127c20d90fe96d70f5438e92688f17002424e878b025645923c5c00916d6074c3c591a504462fb23c5c05f00da1c7c3c58323092e2e0c8c48bf8970701843bf884f0fd6499a5b5c71f00da00248d481ed02f22dac5c1821d232d2e0e036800916812dae036849700c21dfc42787eb16d61b0431181c317ea2fe25b5c06d168331145f6478b892e01b400492010207002486a800a81af49ec005c0d700c1002602f800b240608c4004847502061e2c362925900be2cf452bd16b17ad1e2e081847504620eac23f8485044e490c91287ee844f1c746368c632302168a081c4750e3a11e423e847718762e542d187b12302315a004c00b0462017c081800902522f7c8878b6b060d0026081800b0462480c02f871f0012295c1938283053e2e0c36283211722089c030877f109e1e2c91d8b409723017c91d8c0c97072e0c5c8822700c21dfc427878b168212345c94b41a42a2e6a52bc0090206002c118920300be295c3628bc516822eea5e2d23b1885295e52b8b3f17222f1439b8b3c978b310c2468c3e97232cfc638848d18c12e0e606848d18112cfe248849b18b1002602f871d00122cfc91283211722141c2d38c52967f0024005805f04621c7c193829f0206480c5c183211722141c629848f092a2cfc6064b918012002c02f82310e3e0c9c14f810324062e6c5c6924322612e0e24881db0833141c5cd40098206002c118920300be0024362841917ce002c118810300121b1402f8b418e6e01bc0488c708013040c00592030012076c88180611682310c2478c469683040c0ed800b24062f445ee848f092a445459fc69318c5076e24e849118d90026081800b0462480c068805f03b6440c0048419980a310c62592430fcd0026030877d10c21fd43d7879100ce040c005823101a21c745e282cb247a037c06e873718aa0024003809b01322d04638903103ba1e3417886a30d2a2fdc21141db892e12446318c43167e30341ab8225059601843be868d0d2a21843c887af0fea037c20c80dc8207002c118805f0e3a040c0ed812917be443c35ec5a7060d076e0ed800b00be08c438f8327053e0a0c89282f50206480c5c88b8283b7040c00581db0d7a497c5ddd20300be1c745cbc5a7167b1c7462e8bbb181d1af600581db24061c7459e86bd17b5076e081800b2406017c38e8b9703b62f9c6028c4b188e1a4c2d1918118812f9e005920300be1c742d38bdd98ee303c5f3919e972f040c005823124061c7459e910300c21af46028c4b0d26478c62046bd8206002c118805f0d7a) (ReplayFast.packedGroup 6 0xb1e16082c70875076e0f981a318ea026e36f86d30562002438e871f169a2d145aa9035013507663498b6480bf1fd43d787910a7a00245aa8b330596108402f80df126603720eac0091692020c5ae41a380122d3a068c23504b9017e0ee800702ea037c5fc853d17f90026068917d01a2068c02f871f047a0c9c14780091755068e19081db01a2002402f86df0da61c7c1198323064e0cd48ea82ac81a3002402f871d0e3e07540d180d108321c7483a84170012017c38f81d9172a2ec407b8017086a12541ac41d98e3a017c38f85370faa002402f871d170a076428385a7176d14de02f90ed03b2035400b80c48833125c92f41d9892a07620d1c1a308320346068832103b51066901832108310b361668b9e893f30848ba8c00887714ec29b902483470c840d1925f01a2076e0048ba28347034402f871d0e3e1f54004849d013212440d1849b08ea01b45d48bb3176a2ec410f8b8281a3002402f871d0e3e07540ed805f0e3a169c068805f21d2076220cc009249d0d6639b874883b7034402f871d0e3e1f540ed43218e3e1c7402f87d4859b1a4c5c6424780c21dec42f9104844f30543168bea83b700245dc81db2406089a0edc00917722e940ed8227a35612548e641db80122e1a0ecc009239d0346004805f0e3a1c7c06881d58faa2eb2068c23523ce068c06886c48347002402f807b00e601fc5e68b7f21ee2ed2068c009093a026424d849708ea034411291e7046a017c38e871f034607543ea8bb483ab002402f871d0e3e2e0c3ea8bb28347002402f871d0e3e1f545d840d1a3ce002402f871d0e3e034490187d5174d035e88d876281a348940ec82350012125c24e849b01ae03440d18099045207520ecc07300fe4a020eac475046a00245c18bb503b643b420c40d18012017c38e871f1762034460440d78012017c38e871f174a2fac068d15301ed02660968131173a43b45db400b8eb62fd2004c05f01a20024038807d00fe002c04c8b73184643cc0ea80bf0642127c3488c1c817f09048d340998016002403d8b74801702fc02f80d1001201f4039807f0016026406b8b77189643cc3f340d78ee202fe004807d00fe002c03d80bf250a0b3205fc00900e601fc005807b24fe4a0c5c480bf2406474a05fc00900e62dbc03d807f2506002c93f805f1716017c068800900fa01cc03f800b01321b6c369848d0cba18ac3b340998e3a1b6c369871f1846310c638928105961cdc63686930d6a318c5359075092a089c32e400b80161244912800900fa017c03f80d70ee23062005c00900fe01cc03e8c2318861dc49404009801202fc005809906421d5412381c32321026600580bf08ea4652005c0bf0012034438e87290e3e076404c9259048e10ec00582cb0d7231dc819834d17a6040e1958a46801702fc04c925900161c748e28c4b188e41d42438bd6813302fc04c823f20c9026604c81030e960d6404c81d90012034402f871d0e521c7c165878720660d34523832b17911e1e3c38c1b01311e1e05f80990386463a3a5c3590132076405f847500160344066805f0e5a1c7423f84850e96311c62085a322b640cc879903108621704259811b16ee314407d89608e9702fc242847f0016002406882cb0e9629643c4474b83a61c74395871f18ce43cc1098b810d7b07d44d4435983b202fc005805f0e3a310c1ac8c5920ea318c240917286b302fc23a925f001611fc2428c6314b231b204cc0bf08ea497c0048c1903b202fc02f86bd183a0264240835885fb1e1c17e46bd817e002c004847f090a308452c8c2683b302fc005800900be076492c82470d7a121c2418a570e931c7460b46bd982a480c87f443b817e4964005871d18e231b4243848317ae41d46314247a2a230aa0ecc0bf03b230141238749090249446074247890a48b46038c0e83b311d488c40d79846300411d8a16817f002406b81d9048e1d5405f441ba0ea1972123c1d90482002c02f871f064e106c8d78bfb053e497c5cd8b3f0a0e076a0ecc43b048e002c16280d700120764901915900c21dec42f876f0e3a1af46218c4b0d263104879848b24922dda35ec771087710ec0ec824700be480c38e85a716cd10ee0ec9203001630346028247182a123c39b8bdc848f002c16280d700120764901915900c21df443087af0f2208fc123843b18861244364863d039e312221dc23f0016034416580df01ba001c07c81dd03de07d40f891af16fe2f9492f803100ce014a123c23f2406303424886c90c7a073c60841d981ae040c12381d908362ffc5f1843a848f076406b83ab0d7a091c36986db0cba0024068871d0e3e29ac35a91ee8d7b035c08181d901ae106c5ff8beb0d7a49d421d46bd80da1d2a20dc1c301ad076600581d9058b04a408f915b060d076616280d703b244ac8cc41d981ae002c0ec40d780160024068805f1846035c20d8c2b093e307404c8691891a1a443498c008d2308e450b449f8eaa2fb4615871d0db61b4c395871f075618b432e8a6b037e127c0e9869303ae30844f690f30425127e60082390fa1106e06b82f50016002461186b30922486a06bc00901ae002c61182cd091e49d206bc009183204a40058c232256035c600400b8012017c005847508f211dc61d90d7013245ac23c8a5e81370b2c1438a0481331c748a7400b8012026404d87550016))))) (q (q (q (ReplayFast.packedGroup 6 0x17c38f8233066a0766191806304b9026e42f878e80bf017c04c406180ee07e4012804080bf017c871800916aa00245ad80610136480c394834d00be00245a88b49065600245a78b5116661c74395871f236e027c5a18213217e07d44dc813f13461a3434a82c716c1026e0308009169a2d4413f91a280c3018402f90ed0e3a1b7c369871f013604cc07b801523da0aac19f91f88137076c030805f00122d6c12680091692048c11892030e3a1c7c06191e70136092c31186c9036a01ac00a80f683ab1c7c902406180be438c030409980122d4a030c1db00be43b4004871f169a2d6c5a48b450452048c143806116ca1a4c5a7822f03da005485f813f05910186004871f046a479c5ae81d508ee01843bf884f0f5202640d4816f02ea07b45a74099846a2da202fc2c303b6107c16583070132017c90180090e3a1cac38f8b5103b210ec29c8a47049226a45a9821102ee14da29cc00924f240d221dc05f0e520d2429b80110875076600481d916b510ee901843b010e00245a8871d0e561c7c11f853702ee2d2c10881f100a626a40aa9053206914de00480c316b208fc0d98295235a2d142838b60887700245a88b5b0e5a1c74395871f04262d0c35e81f5206626a42378536883f017c90181a2860f026402f808d04620c1c12e4359826a01ba183c009067e2d4a04dc2310c7a1b0204cc00916aa1ca404c834d00be480c38f809b18422f2c605832b06b1026e02f80990e520d3404d42fd82ee067a166c0630207019c2d3409ba406040c93c843a8133026402f809b001209365b2800924061d3204dc09b00be08c48d6424b80122d3c0ea8b5d16b22d8c112847706ae0f4c8b0409b80122d54183805f2406479c04d40c389361ec204dc009169e0b2c29d405f8586076c02f809980122d6a02fc009169a04a404c90d500be030c38e824d20660b34210809b0e92092c241871d20664504030877f109e1fac17e808700121c748198b5d090604e48b58b5902d60d5c31683b30b8a0f445af42fd80122d74396872b0e3e2d0c237843f05f62982166c71d206604a4194842108761d24125c0090e3e2d348a381ef03d605e48d140cf89321972061c05f0132435409486df0da61ca438f834d049601a40618bf9184231a45e5832b01021e34633814305622e6414389fd05961ae460587830f71030e12580690e5202641a6805f0e3e09340a180cf03d2030c10182cd177a46845e042cd83de1b7c36982b105fa435409482cd0656020420f87b8859b1b7c36982b10e3e2fb459b8c2b246e0b3424fc2fb14190b3617e85390a7e1c7c3b340cf8dbe1b4c1588729069a435424f82cd019e2efa166c2fd0a7214fc094871f0656020420f82cd00c21e0442287cf0c561a4c3478689166a2fac143874a8c5704a45ff8c15050e2f52125c09900be4354094871d04962fe46108c6917960cac3bd878d18ce18ac6108bcb01021c745be80c301f601b42d186b90b52442a3bdcc2117960cac394834d0e3e302c1acc2cb149d092e3948099069a017c04d8749049a092c1ac877180122d223b3c68f0d121d2e92689fc86b3435438e832b06b2169c5ff86db0da6126432e914a86b30cac094871d06b218ae2d3871f00da123c0f481ef040644e40de8be486b31c742d3871f00da07a410181bd17d1093602f830684971c745b680c38e561c7c89081e8813710ec02fc09900be1d2438f823b03da05e400491a31699017e920800916b602641ac862b03461d24165871d2066026486a812900121c7c5a6809b206a2d840ba848100be21843be87cb00c2030c1268a4681870b2c094832917aa0a0c061809501be1e5442287b30496077235ec0090e3a1c7c81a86bd168518ae1ac84910e3a169c315474980122d42348c78100c118ae3948099069a040e004871d0e3e2d3c5a88b49206a0b2c081435981320d6229bc41d13490d6686a812900122d345ae8b4f16a2021423b82cb02ea01843be88610f5e07740f781f5168644d4165871d0a7612742d340998586076c0048b5b0c56069404c872d0dbe1b4c1ac82b10a6e04e4348921d2452046c004871d169a2d145b28b4916962d0c1438483004a03ec03a9169083a24e2348c43b0c57490404c453b8e521cb42f080090e3a1c7c81a8b6116ba2d242d88a688a6f02640359225060d10ee00481d983b22d3a210c00916c90d6604c806b244a050c183409981320b0e0048b46813302640edc00916a9026604c871f03b608bc0f481ef245248740948359083200241618b5a88330244246806e858700245b2848305850d6638f81db045e487491481e903de026409487ef00122d6c161830706430244922430780122d94164c73716c102660ed82c90936002404c8b54859308bc36240998132479c0ed822f0e3e07a40f79229243a074c925800916b60b0e0048b4d16ba2d2c5a18229004a10fc03c8227a2ce011204cc227175a31d404c422798ea0c1a0edc00903b6089c1618b550e3a07646348737217a319a161c00916aa1b4c0ed86db0cba089c92786df03e60ac438f82cb05862fe45cc8c6922f20a1c50542c3844e076c0ecc00903b1089e0ed924f0dbe1b4c0f982b10e3a30146058beb171a30541438227217a474a113cc15166a1c7436d86d30e3e302432e8227141628b416482c30a7e14e434786892049076e00481db168d) (q (ReplayFast.packedGroup 6 0x19845684c6b8bd6407a634d01d0df5319e176832e98c700d45234c618dfa0bb48f448419016210262fd1db0a850036126800c98bb375c6ec86271b55316e00f843f0085316629e84228eef07d43bb4c5783ea2e7a3bbc0410eee077262ac12723c9314e3f787b098a308e40374c4f847a06ca626c4631801312e05580f6989300d400d4c478bea311637986e69887187c35586ad00b531062438625076530fe09d80a501950ea624983a898771a6461bc2f51867074c16f4c318416097e044805684af097c0328256985f0d2c08b873498570c3c13782de98530c14613d0b10df9308e1198326984330741a74bb7a00e1ce2413c7250b26305441382f5176d307619085e4904f1c9428788269837132460cc50f09c530562648c14982f1fbc43d4c158a1e4724271880b10ed30463a08734981f15fc5d84c0d8afe13f23cdc09f01dd04263cd810898171b4c39a4c0989fa1b8430c4c0789a242e2602c2390649300e26884fc85a70b9c16943a986c60efa1cfc39f00260ea2600c08b00ad2ffe017845706ba0e825fec7130daa186a5fdc6e30c3d2fe63f287b097ef1cfc39a4bf58ac216e25f9c809105e180436684e085a70bec1694bed8b26145c2dc4beb8e86176a5f4c80b09c12f9e1cc861e97cb16342ab4be38e86057c1a54bdf85ea0b825eec57d17a92f6e404859317af20942db4bd581d2155a5e9c39321012f462f9801a979b16442a24bcb8fca216c37e4bc9899620645e3c80b09c518ae2bd862a978b17cc2f8801a978713442aa4bad8ac62eb23ecc7d9065d2f060ae815700dd2efe8f486f8977b09a416f4bbb82f2079a5dccbb510312ede0a4834a976b215437e4bb38bd61a6a5d8c7430e692eb62658546975708e416d91c29753021c0374ba7a11a01ba5d2c57b0ab52e8e1ad922297432e8c0938ba097472e8c6c9812f1bf92e8e0968129026236525d0c12b025237325cfc0770886009c11340d780460f3c1d980d700752e765ce8f3107ca3c925cec3cf07b23ca25cdc235173312443614b97827602940774b958d5e11c25c9c54f2009178e03380650d8917762f187310bb92e461198258971f02ac13480ee971b027c099810b01dd2e2e1ad89fc971303bc07980ad0aa92e1e12c8b8580da12fa5c1c13702d52e0604e8b7f828203125bec1450b492de6048825896ef123c2d24b7596ea11ec2428fbe96eb3f6c23c8fc096e7005c05080a3078a1916322864b0dcd2dbe29a85a696d70cfc0469135022a00ac105820700aa29542c28b5c96d30274919425b8466096a5b3c36706ca1b9a5b2d135022a00ac10588730b8e2d740b34b638b8e059a5b0c233066a2d4a5afc84307412d761a2873496b70ff41e1485f8416217a5acc3410e692d5e265854096ab099c1404b53812209725a8c49907892d3e1fd83be969b03ec0a64b4b88f61fc25a4c14100dd2d1e044825c968b17240b54b438c2a1a1a5a0c01f07c2112459fc03b167b485c0214b3ba25e443259cc23504a92cde11a8258966b01a40b14b33867608cc8fe4a6b88fa1fc2534c5850e69297e165812901b12966119825c94af0c4c0374321846605141904a2d828a28b252ac0bd01420a0205fc141017d291e42183a4945f12744334a2d8482414a50bc499078527f624c83bc93db112402149b9891a0ef24d4c5b5029d269624684bc92c3019403183229267083439a487381160464230805490df0d6c1d0486d80320e8a435d05d033d21a63f8910c90cf0904363486586b60f12431c3530765218624683c490bf118c02b48578fb61c9a427c241064521361ad83fb074921260a080c8908f022c22f8056908b0d6c1d2484386c20d7c373483d805a08342338056907704ac3f8483988fa129a419c08f09790abe3888684854f0a9c36c82ae801711fc005482b80fe49b2414c47b24b5207e32f906e903b1c7c83c481388f22e82407c0092069201603290c68ffb0fac83347fb8e3a4162272c6ed09c913a637684e889cf1bb427344e38dda138a270c6ed09c11fd67fd8ff68c0b1bac30246018dd61802301c6eb0c051fce42b88388f7b215c3de47ad90ae1eb23d7c8670f5d1ede43387b68f33219c3cc474f909e1d3a3f8c85f230d1d1e42f87468fbb217c3f947db8fba1f6a3e3c7dd0f8d1fbe41588288fd720ac40e47e79056204a3f2c82b101d1f8642388428fab211c41d47d3908e1ff23e8c8470fe11f3e42388328eb321cc3ac47cd90e620f23e5c7d310091f263e987e485e7211417947a3908a1e8a3dcc8610fc11c9e43787268f6321b439347af90ca1c9a3d4c8630e4d1e5643587268f2321a439346d1909a1b423acc8490da115d640f857485e71f24179400d8eb200323a9c75300191d3e3a7800c8e8f1d1c006478f812e44023c6c6ef21691e2e047904285c31c7c17045578e3a155a2acc71d0ab1156e38e855a8aab1c742aa42e38e3e0b8a16fc71f05bd157638e855c8f13105c125478788f230ea3c1c00923251e061b1905a8eff00245b0477d80122d7a3bdc00916b91d9e0048b588e9b00245ab474b80122d3235ec00916951a560048b448d1f00245a1468d80122d8a344c009166518ae35587348a7f04d4064453b8e8a1cd229cc09d018d14de3a1901688771abc108441f8d5e11a2183c1390b8a0592164c1390b4d0b1e04784be849b1f4c3fd424b8132) (ReplayFast.packedGroup 6 0x20a60418828a433007c90c52afa0e21672873c57f21cd4a962be92a4a52f060494b526f88ee49ba2d1c13f0b454ab609f9256a3e716248f952ab826a03128cbc0a5232d31ee03e8c7aa3670bfc39e4c1b8ad2306a42fc08b10bd201603991b28ff70224402400980121fea823c73f208d4aa638e871f01ea005c079806b086a04f402f4797827e1e5a5c9c13f172521ce0158872a04308dc81052a799f64a9c02b4bd5886210bc00c836917aa07aa953c0110026079c036842ea54b03a42ac4e6d81d2155c37282e499f7019403381e7003210ba664ccfb1992070c7364cfb837a06fc67d52a389322e8a950c5230bb54a7e0af9154a53b19d438a87130caa194c11e828f09322e8c866861ca537149438b5299846206e294bc28d036d4a560bb81b6a5271b8c32c529184d20b82947c08b00b14a367b88f870d263bca945c6a10d3e2bd2943c91111e20ddc47e52858de60f02910c3d51f5931b637985ef0ca5207e636881ea42f0b940fe881c8ffb31b469f87fd1a8531b69109216959f2b4c6368ace8f2f02b43cb528387d616d4254528182f2067a93fc4d10aad49ee09f879aa4ef01e423e8226a4eb1b9c42192738bee006a938c35b137149be1aa84390845462631d9188a11705fc845526d8c2a00d40cf8687040a1c2c924873508b612ea922c0ad0aa603da729ce53038649121a2c3450e5e47f412b822f04292cee0938b3b0f1d168e24a85a28d83050419246bf8d7e01b43605269805e014a933c097024e208292fc6a50c0149760de8c8aa4a3494437c525b8ac6132c270525190a6158c2659250a013402437e4cd199c6340c0de8cd0a4b314d42cf52578aa203c292ac5c10b49494640484e0a49f136c373524d8d5640aa925c5250d0d3bc67c28f6f0d263bc2924c5d30b9a1cd27d6cfad07c20f9c7e54fad9f520fb47d65245837e39aa656ccad19660f2465752438c261a1a91ec72f2435325e1e48c96a4270f4c909523b83f201123aec75d0df148e691c8d0b07ca3d4291cc3d90796342291bc3cf1ead48c60e18f10a45b0f5c1f18d24a4570f547ba522987d63d82912d2251f560fbc7d6522587ca0f9c7e85223879e0f6c1ec8fb6a4430f641ea83db1fc5487e85886faa43b34d41e58d2ca33306f467c50c781d2466271bc563218d38d671a83d51c6d2ede37c8bb710a1486e13f9200a42f485c1f583ed1fa1485e7e383ef1f95485637c875910a1484e1e68d26a41717ac34f8602a40717bc30d52018d0e1a142f7861e8cb717a430046578cb61b5432b4de38242378a8fcc3cf1ea9168e2a885a2a3e71abc0288472a3df0bec39e51e986ae108a8f3c5790e6947968ea8d0aa3c7202441291dd8ad216e28edc02300760df43dc87648c0b1a9c30251d587aa0f847a851d38de20adc8904eab8d5a1cd26cec5031b39035e1a980d69ca7394c0e48eaa9fdb06f40df8cfe9dc31ee41bd4ed59fda3b7c76a86251dc13fb67f68fd50c4e3f5a7f6c6290c5a3fb28e7cf650c5a3e128e6c2ff0e7a0cb443ec7db10f9471e22d8734a38b32940e28ca8a387071c0e78e0a84ab07f412a51b98afa1cd272ace55038e332a8d5cedb037e3a52733c1c3037e399a8d4c6ad03322fee5fd8280a34b06fc69f51a18bde1962852c127025242928cfc6e10dca06228ccc26f05c1465e09d80c4a327161c27e519188ee10e48c7c42306f61f8c3fb518989360efa8c3ce21038638428c0c06b00ce05aa364c06700ca1b228bfc35d08591ed6110807722c51e5e2a780f681b342dc0d94003859607d400180d90002001c3bb40038f2e44ec3da87752426000c020477784361dda8bdc33705bd45e61b586e6a2eb0d748b9c033003545ae2a885d0a2d300cc1d183a709f2104a5e0cbc122a9459e27c8472a2cb03141584897912e00fc440515d8e3e1cd28a9c6a522a5218620888610829456e29390b8a2b30dd48abc5eb0c0145562c185e0a2a70dcc3368600982b15a460a51518e66453e08d802b00ad445e2f79116a29715842c88540a28f1abc0288212a28b0e1c1cb801a98cf0bfc6335141805e016a89ecf5d1a2e0f3c7b4513999ae3acc1e78eb4a26f1ad431851319d463adc3498ec0a2531bbc890c7410e2936be6d78ea9050e3c1a88bc6770c31445630d86e3050118160c7860497d30dbc5f44c5398a616e2887c259069d443625985e4a217401c39d46d18da244163f284e0a20715bc86b51018fca1b4287fc58908dd43e642986f8a1ef202427150f38e4e1f1c8da4d758d5a35d2873c52309f9439628990d6a01b1ba4182900c9adf07dc0f88d6e9ab335640fa8e68a1c717ac30150e184b20d3286ec5690dd2147486bcbb50f21435620e8540a18f132c27150bf8e66046a319c6330dcd35d60cc82148ebf35d46f9428b85161bf43af885ca16b007c01d9217236541e63ae84e2978f2f1c3c84bf997f21382837c6e9177d35d66ba80fb1c45419e11b817f0369419611890c8a0b71a8c35a90598f5e21d439d4185830a061c37350538dce061c17250438b4a018c260503b8b8a169281ac09109812d3e1ad8b4ea04b023419f82549ff712043f84ff7839e3afa63dc077010231ea7dfc29d019537f609e82db01dd376609b806e9baf02346cac13900dd31e67ab83e11ee931de24d83c298eb123425f4c73802e311c7fa80bc98e319b456a4c6d8cce))) (q (ReplayFast.packedGroup 6 0x2c8a9e9c7a90f9a2b6458853d1872e18729e7c6d70ab54f362b78af0a79709248e653c98e5e0d3a9e3d36522a24f1603385a4a1270c9484953bf892a10ba9a2c2e505c208e49df505b82f24e4a61dc5ef0c392b6682d86b50bda30ea3e9d34515b11136265841d0a360dc425184e1089a1f4c40653c387be16da3a9d13b0ea5420e84186fca7831a8435189cea027132c8095015899640529dfc97703ce4ef6008801907412b669de856b0ac22b629decadb0aca2bf29ddd3b3103a186a622c5ef18894ee635086a313a1483e265920ea76f1a8435189d2a73b17cc2f8939ca76b1a8c4f2404d8b121aac009804d07364bfa3aec75d09c94ece37185f320ed4ec6124832ca75f12542d253a989922fe2585cb0b0a1e145c9d453aba4222c02963c569258d4b3e2b192cea5db4bb49ce5399a7320b7a975c18903c601ba585cb0b25d64eaa585cb0b0a322aea9d6c3bd0cad4eae2888acca4633aec9188d10a7474e8c23953a98a2a2b0a9d3c0c5054d2f5e908858f17ad15162b085b7104615129d2c72f0c314e8e21284c2a7431074366539fa7320b829ced3990036039483b4f9d8a322382717ce2f1f3a16d47194e2f8b5e16b4717539b9c623e6c2d88f9ea73309d413b801aa72f05ac08d53958f52205490852ffa5fe11c29c9c22f03cd4e461ae842ea71f1c7c13a85f30dcd4e3635086a313b11cee2f686b518761cea9c5c6a313f54e2635086a313b54e1e33a8718a70b1a8c4cf415b82b60d329c1c41d21e14cf630c933d0c414e0635189f2a6ff131c27e537d85ea4dd29bdc1af26f3196432a937789360ef29b2c069028a424a974c6ab25d11e5635593508d9b15843d488150f2a1f842c88bcd22960334366869b10e2074c9b253758de209bc8b2c2df05c2422c07080e522c94dce3d787d70665478e28791e29b473a142838da2a6e30d7421941078ada041a9b7c591269d4db637985f70dcd4dae0448052a6cf1b8436b9366a0ef0b9483b82e0a6d33ae40e18d0ea6cf06bc32e536585ea0b8a9b1c03307454d862b5898aa6bf1ba486b535d83c208524c7c26f06320b7a3ecc7d912e615ac4c747d98ae615b45794761a1520cba2d5c2ff0dfa1f6442885ab0ec125be9ae856b0ada25ba9aecaed0ae626229adc591103221dc5e68bdf8e7a03345ef5359849240ba9abc6b525721a5a8eec71f04de1bc43734977a3ba079a4bac9750ac2159c4bb497595fa15b44ba4c698d3e31a48ab50f18d2e43c49a751058d4e1eba41ac83522ad31c61ba8c71106b441441a53538ae24d4a984d3090df147762f991dca6ab1a941bb8bf8a6a7158c2b48980a6a31c7c815534f8d6a1ce29a6c4cb17f12fce1bb8bf2a697063c80f53498a3a31829a3c2ed0f614d162b1856f0ad22b929a1c08700a54d060e98bb2a63b4c7441a42b784de30ac18786f1056e422c15452d38b261ce249dc569127546f62f491bca5a30b8437e82f525a22142317c5ed0d6a18ba5e8c6210c360e6c5e847e78fde1f9c3f292d2a67f164c43852d38992164c969533d8dc6207299dc6f30559305e2c98c1697f31bb45fc533984760b7a99ac9cf13c61a8499a5337805a016a736c57d1cd945e61b49178a66b1e543f08696a6631a7c99846978bda1ad434b533384de0c3c17053318d461a844ea532f898e138a996c4970cb925a6996932f12d215ac4bb532f8ada15cc56d532d8ade15a42b8896ca65700b402a497f92fe15cc571532985fe0cba993c24304214c9624585daa647022c02a5321a4be4c7e80e86f8a63b1f94274531b89b203b42ab5319891610ba8f1c59323c6306a98bc71f04de311a98ac363092610ba989c6b50e754c463cc87d6a61f0da4056801aa61b1614227848b09fa134c2688434a6171464471530990a6205c7f853078dde1972982c06708694c0e0a58908a603165c43852ff886a122c23952fd80d60c92262c5b9098a1be23ecc2ff0fb14bee900862085ab1f1416a52d580d201ac96a4bd7902e2f5a97cc0cd02354bde25a806e97671a7c5d952f586d610d2979c4c3011e046a978c7e510694bbe24b823b25a94bb60c381790c352eb60698baca5ab07b400c8434977314745dc92d4a56b4ad443b52eb8a3e2b2a974c391222d4b9e09d80a501e1425e7f8909718354b9604784c29083210427152e386de139a970c0cd05c14b7e33a85ef25b92f2628d8bc925a94b763778652a5b71ad456a52d98d6a2ca296bc6b516214b56265914aa5a7138428483c90b6d207e82886e68ffb207c3fe52cf89964b3c5d652d1a00e4722967d09709c138ee70385ff1c754b360428246a597221c63ccc791a21208e40a8822a5932f2c27452c78a3a13a2962c06902d518be1d8862ea587164c2dc51dd82f2187a60bd1c9182e4772960c65d0caa19e41de52bf90b61be295ec4b30a52176a95dc3910c3d4ae63f088790e751f663ec86fca56f0e6c0cd861ea56b215437d52b3826601ba958c3b111ad4a0e117825c820f052c083523b88120ff432b51c382962ab2001c21f0005464603f9282967701ec59d518786aa46423bbc0770eed35be8e191869ab335bc6ac522580f6053a821c48f20852dce24d8b72801701fc005522189424882911c0252475484e1ed9212a2b3488c9124c718d3e4562330c66118e127b603c89eca07704e481d4bcd8ac22f325a0c0791681) (q (ReplayFast.packedGroup 6 0x29fa540c23f01b1273e28a88dc889b11340748269103a417c5408795139e1c3494883390e892ac628888e09503113405c826901d2207482f82e5252215f438f89c715021d1439a8a8726ca4f1c9e2816a950f15f42ac8bd5254e33ec035939695034a4413482e50472207482f82b517ae0c9433d8063026e45449dd4a7b8d464d1a4f4d00b0df9271e2be80e906260ce419b915d22a2019c67d85a5254923a62b184cb25c6187a411c5ef2539206e047816b101701ac26045218fae4822226c90d120a02e422689c311f91136482844d0a42202c0268b2b0d560e4433d86190be22b6a405c521165602e458484cb04d2113433d80b90fa6202c3a082b90e2a0a0482686ef103a042c28692d90696138c17a910b100d202e9db80b90fa61bb45788aa513e60bb412487a9205e205417a89e920291486290880b0f2a1d0448b480b922e148422680b90cf61d0413482b90502413440e810b0a1a03341a582f50ac2164439e8875102e29ec5e687e7883a23a2290c44d0a420e443ca86ab0e8a19ec99e86190c4203942f8902c8a4302e42c8852104ae4f0454b8ffd13ca2b84124841d27b6309460f8545892a10c2290c6ed0996164447888d9183222aa226c44d0a8a2c6405c8ac70ce62c042b485210df21f9c42d4545889a206c592451b891610c2226c81b0172113428d854516122b2c2b184cb0a3e19cc366d0790df11516355858904d215842c889c3158214844e7867315621be420b885110b6401c3f7873d0b6e0bd42509291022211ba28dc0b90a362c24565851f15e20dc492d87e50ce64afa28dc2690172270c28d852115c2107433989c68a3702e44e18ac0889b206c366844d165602e456b8b130ac21e54355858904d2146c4058545082e208c1b7861524b6417c4038339102a4a44066920e904716442b0920108d2207425080cd0b6e208c90745458ac22f22226c81b01721f4c5958269017211345718ac3083a2ac49d980cd0a8911369c48ad7089a2bea366c81b0d9a1d143ca49e9819a4a424e7c2690d564eec07280b5273a186430d838b2059270e2c885690a3a2ed440c887711eb483c39e8825819a0bd4948480b8a3615a413480b52776033490788191016496c1b793d68d9b02e43668b090d9a4edc05c87d3103620943768ac513d22a6447a8b1a904b1bb436693b701721f4c40d8acb104a197c4e18af31516274c28f8a809387197c1b88b2b0a3e4942412c0b9103609a43e986cd15961bb49db93b3019a20945798a8b13a623d628f8c60904b10741b88b0b259d1b3605c87d3103609a441289c3278223d432f86cd156210745438ae3139e1ba42908a809563197c5898521138f1be442a935a9387209432f80b90fa6206c4e193b90dda271c28d8bdb15122bac4e88a8185da2efa4e1c82501721f4c40d89c294ff207414049c38cbe16444e1851b214229ec4298ad894f7132c87b49c38cbe29fc55c8a7b1386147435182ed20dd29fe20e8a80904b02e43e9881b04d24ecc0668825278223d43668545150e2b8c4e786e90a4231822a2c591083a128c58585448d9b29f455789c51586107417686e90d99209605c881b1049271e3768ac9138e4d2453f48258fa609a49d980cd104a2ba43e98269276603344128bdb158d2096265938d0dda164490788190fd6205c42a880b0f622094558851b27c213842db83df15b31be457d4ab19502107453d82ed13852a065dc8ad690372ac440d87410e3e09a415c8281103a184c089873490372ac438f8269016a206c2c487950d561c3437f82810c16065430a881d02221b9c9878470903702e440d8b0910362c6440d8af1103602e45eb80cd1501206e55884bb017219d440d8b01271a1afc2c88ad925ae2b842518c6f1ffa4f6a56ccaaf27062afa40dc0b917ae03343e98269156219d43768ad901722ac433a87d317ae033440d907f15120bb44e8507f81722ac433a82690fa62f5c06686ed103641fc5edc37109462f6a83fc9c714fe0bb456c481b84d2206c9f0920f0fd621ec9b7481b9036483a5ebc269252220749a2905f056a4cd240dd38d0fd621ec40d87e10e762b52558cab1009a4f641c58adb8d564bb413482e501ca40b45e84ab197ae4f7c05c87d315624edc56d89d315ca2a2c13486ed09960bb49d987a9019a165c814c8150a852ac605c8bd711d202e43e98bd727be1bb48148a892772274455882ed0a361f9c3d8502997ae02e43e988db04d24ecc2ce852b019a146c2c8920f1fce206440b880b104a4f0c92d4bd7a7be02e421b8269276603345eb88f7086e4edc05c87d315022b144f48a9906e2144417693a895031bb42658a8106e2144420e92ce95032a044e4859718330bb48144bd7886e02e413493b3019a1f4c83f8c191582128c28a8bd6983302e421b82692766033483f84cb086e1f4c80a8819101630629f0c591214141fe05c88f511be10dc9dc80b927be1f4c1b8851b275227bc1768a9c97b7146c5ed907ea7bf02e43a082b927bb14ac38d50a186e2128c28d90a124b54f6e9d08b00a6df2ba49b78af8a7674ecc83b881d002200641d0861ca7b3013435593d7a73a18629ead08b27a70a3c16f5335980a018c09b915095b34e343d887eb266a2b649ea5335a7a64cd44e7841d13b930161728c0505c14f562b4920f13dd2b662b487a90f9a1ec43f58ad9241e) (ReplayFast.packedGroup 6 0x16341ba92bd158d240e5ed81fb0e3e160c5fb84590f6e2a7426489ef0dd629ec3f284e28f6f07ec2c1871f17ee1bac481937505ea0c6418d87b713d707ec074908f00de109c2cc92a49207116458048f591ea158c2b28ae291eb2c0c2b78aea91c70dd455c481586ea198c41a47eb95e62baa2d5c4b7095e01ba226c5970fd507ee63781fb089a2c9a0fdc269017207ec2268c6f18ca240c4e188f883f703a4172908b20ee16ac1708313184a1b8440e857d089a31bc0fd871f11ea0a04296908d066e0ce4975811b0e6a109c2338463254a126420686870ffa238a2d5c26918ca31bc22685ab102a1c842b089eb1f72145c37e885310a220fc803873b23922c7417a86f322c927ae637844d0a2e2bfc07492d0902b02e440a45ab81723194637844d0a2e20543928569152a16ac5144815889a31bc6328517102a1a8c4f089c3183e27aa40ac44d18de319428b86e921e243dc37e90d718c221445e6881513c143de54a89c3153543c66328c6f089a03a417082f521ee43c428b8c1f13c143de374933ea1e331bc22682ed0a2e307c54a50e38bea49ca3f5c4cf0f624c043f582f525c2150a850d36d0035407607482e098df4074637830911492f7e2cb8bdea1270dbc9bf5053806a0e8c00c819ea03b07ec6378b2aa0271b3c2a14bdf90a6214440b900717be150a549c1d3107e33ea4e3c69f031e2a4a184c5eb0d3e271a123c3090106091a804d00923913ee62688c2498df02e46328a3718dd2a7e17693ca950f1a7c54349f1953e0bb44f84c1f81d20b8417a86fd10a62144404900709c6307c39e4c6f8d3e319433788a1031e31aa4e3c66f269523d613480e925220b9440e89c720bd20562c88569200e205447a4c6583f6245a60fc58d098e2f7260dd1fb09492afe1b7846a95231f743b749dd8a3a15a436647b793ba1edc5484a938cde2a1e37c901d21c528de28e86fd10a6202460d47e18576417a0adc15b00dd07ee3f0844d03f62c9a420c2b50cf2412a412c6b122b907ee0fd88250e821f8415c8a7f019a02e4085834b05ea210458c89df899e165c62f873c904b02e40fd87e113be20944f949df84d211343789375056a0c6c56c828101ca00c487b48258fc207ec552882510832c642b18b08904b0bb434f86eb0f52401c51a8b190b2e46ca3dbc2ed26b107ee0748a7f017203a461286e520ee0044172908b103a2a1c26b86e10dae209434f87e1089a307c29583a520be0ad460281fb08b201ac5589351223231bc38692d91fd63a742fe8fb883f7277c549884104d21f5c17287b703a6063c0fd484193be2a4c94882f527612096074869f0fc21c94134929105ca41dc40e8239211600640c3905f01720ad44128c25150e307c84986d7156201ac63792d9108120964ef82ed15251f863f08a7f01d22094482487b84ee41da412c7e1057229fc06680b902161d041a582f50b22472443a881720264eaa3f0c44d0fc22afc99888250b3a2aa448182690b2623bc82986cb0e3e1074878914b18ca1fac219836906d621ec37391dd23661bbc51b5053889a1f8455f9331104a414c48193a111dd414e226882515520bb445341fb849207ea412c44d157e4cc482990a10dd620949d08c6785da22aa412c5910ac2227c1769395104a21c242bc2ed10ae319a850d05304d21bac2268abf26621f84475856b0b26428488588b6a1430bfc43882ed114541fe01882fca0a7414c55f8269119a41fc850510b8de24dd415a831b050200c405790f7818a0bf415650a18172233a83fc50f1769414e3f08a9c957f11345ed8abea017062c140484185ca30640e984c7108233ea5edc6a30d3e27d255fcabf019a1f842268bdb0b262aa458f92110fd621ec8d9873d26fa28e25edc8ab0dd62afc06687e111b2402c05c8bdaa0170bb43d488152422241255fc2692016162417082f520ee006440e871f089a414c37786f1180a01ac09b80b920be0f1408d87030e0e1c2439a846308ce10343fe8abea0a71f8405c8ad8a0171a7c2c482e120ee0b940c3900b23ba301409b811b00323064377806b078a0bd40e9881d20a61bbc38f858920be1c0c383873508c6119c20687fd25b641e695c8cfaa0a7402c60c881d0e120a02805c7e120ee006400a80b909b533ee2f5869898df446496047e18fc22a1a60cc71f20a641da3f0c0e918321b9417082f505ca422c0e9881d09ae134437086d7098e31bc2be844d0a56417c15a8c0508b2018c035936526a2130c1de85590e1a196420b87fd0fc22afe60a8abc8fc31a7c55f85690a1e138c40687e117652afe9ab8abe98df307c543cc250dca2a1a612c57d01d22f742ad9365275d2a1e07482e5103a2a1c82f9365056a301260fc0e9183e09bc40e82b520bd307e60f857d01d209a4948907705ca20746028019211608e40c3905f00d64d9409b86c50e061c3c386855902364b0422b8860983f15f438f84590e6930660748ba517ba109c9b285a488b315f40748269252230149b281370ab2116408d4bdb8ad215845804aff8ad2158457f4bd795522a0c54e8375099619c441a4631834e18c25e6ca9b05da27aa5e4c49722f210d25dcc4ad25ed139e27392f122ad2ed620e837724b64b3c40680cd0fc24d041724af386ee4ea256cc71f20ee0b9400a8ad895b72d9c1e24ad98032136c0c24ac986ee20d253fc2690572)))) (q (q (ReplayFast.packedGroup 6 0xbbc08352bd8b024af2579c05115e528a62c08a2891c715f44714cfb8d3e33ea94fc743253d25d69a98974a56f1abc95b51578d3e455a5f3c6ab17cd488e03b922281cf15f407352b58d5a4ad2601c57918054cf604e92aaa1fb1c7c87e5335a0ea017a639c01918e549b6202926ca14b09d416f4823823e4292236c6ef104511ae236873308d5193e1f0864ea20b1bac882530f84a6094403753018aca1e4297bc03320fa02f2978c5f507794bb629185dea5d700cc1d052e3811e469a970c2351bad16e60a5856d0b7142c685886f8a5b3085c10a825103d94b462c8873ca053456469490291a854b3e7f38fcf07b63502962c5f1071a1862001c07700054afe310861b0be20e82326c64d0dcd4ae63798658a56b17cc0c9861aa54f01949624b1b8b2e164c58d52a59d6206fc683529d8862017a072c01b01ca4e7a76ece9b1a8606fc76e527382163c7694881371809311e1338c4685a7075c1694a7b8a2629ea774c7510e9139861cc84729b0b3d047ac87371eb935c673e8f1d03f236126b5c14505c135866b08ee91ae207dc7374d619ac207c40fc8d6a9ac335840fa8e60a4a31d243a8805e82d702340b552098f02195a073c0e71525477611781e8a1d31cd4874811aa2cb0a4c170510780d2441a12dc96104b527b601389eca2a705e40f55151866e4a428a5c13d01ed452608d90fd013e45f4019805f221b0d7400d510b886617c41ae861ea20708e40f650fd8032005438e80f721fa01ac87bc0d500bd43c61568b7f0551435e17693b0a11b08f40da5079a75e156a82bc2e705f60cba827c42908d13cbe67e8f27079e3cba814c3cd1a653ee69df855a9f3b02bc8164a218de630943734a0f941e28824ffc2fb13fd399e1ad8c92979b2f346608e671ca13a7628b8f9c9d1f0ab4054c0a90dcd374e1e983ed1a15374630d85f10be63636057801a992709ac136801a98cb1be417a90b0984b09c46324847805e211a5e6cc25179931be7f58fa10e6e3f9a632c2730035318611f81b494a33af468981c31e252886528830514412bf62c98afc98bf1634564400b9eea3db475d8f491ec634447c08df9045618b4094800a984b07240de8cd6983f345478a81c31d7d30660cc821697d3014487f4bd78dca0aa257ec59715f92f562c985971201273e28789ce979b3aa47338cf2976b1bd43734b2380662c8c1d04a15948a0c1450a4a0f85fe0bec5074b7b81c6156a591c26710851ef63de8876963b160c5fb4b038142028c3734aff8272169252bca571d52071c6794af38b122e5256ccd4324323632564c57d0aa92afe2b29300952713642ab4a57838a073c66b49038dd2144c88148cfa56a1ce2188c31114ad1ede2c18bb08a17233c28888ca8207040c28581fb0b0614343a1815f0bbe1edc2f284af04d2240c2d3450b8172040c285830914fd142e2858a9302052a7624c8412952714340fd89170e7e42ba28fc8a10a3e2272547c5130a322b0253fc513114129ee28c8a7c93e3114c39a48f5980e23d2285c1030172142c4f849ef93de23fa4f8c8fd0a2223924f7c51111cd142e081850d03f612cc13481fb0b06142c2f285dd0e5e1edc60280e90b4e1254088904e8a1709a428581fa93d72eec5de49df9ba6324c1ea8dd0938f17ac8a948f58b060e3c25990b909a623d4397847308d2045482b85dc91eb160c2f285db022a415c235469b83a61a6a471c0e90ab520d636b84fc8d37105c34d482580ca018c19248199cc23a3c3498e9c902b0d6c1e041038172040a331c6631661201e76e8f3d0386350a081c103138e22aa3f5c6f30ca91ace580856515c111360c5810c820709a4081418786ee238a081c1fb02064cc440381870e86160c41241879626061c47a86b30dd62ed44ed8a8f05da1132359c9f10fd5061e07482e5102a301458982e52116074c83b818705c20bd440e82810526306426390790d661ad45988afb0caa15bc32f8ac8902b07ec2c1806b0b362f54952480783f6160c38f86b117ed040e08189168f6f03849b246d1a0521ea2226c5630899043615d8280820704344818a7f01c2040a142c2b90695040e08181fa821b0434142856311f90a160fd85830e3e2fdc14289048a17055c0858c0488b32dec40042b78dde2a4a142c0e908b20b8418c831b13d504360fd87b7021a057c2c18a290bd60adc5ed86eb11fa132c40c86ef102a0dd441a84e10da2198c4038a3d200e20442cb850b050a1cf240ad2db1029206629a89ee821b07ec5ed87b714f6277c37786f1021a20648a488149033132c3758abf06ea4d3441a82ed0cc62aaa086c4cb0a6a1cfc2c184b3257a28a42c68139180a169c066810d092a150c2358be91031277e0fd8bdb0f6e29ec265853515b203340708a9d15e627044ef82f505fe4dd44cf4af38a6a1bac55f8375269a0bb45eb4abf95060bb42264a9d8e7e160c29484b3257a28a438985a7021a197c24a8abf10692a4e39f8529216529ee3758ffd089920562cb88150e72033443a8a9305c920562cb84cf18be1ce23dbc1fb0b062f6c3db815f120627bc3778a2916022c8c56384c9102928a639f8529221927be0fd8ad901c2040e0af873f05720d2c1a7831116f20964081929e920703a41708311062627aa3dbc1fb0b062f6c3db890326ea0bd418c831b13d62a744f7873f0dd60bb4264887117f2) (q (ReplayFast.packedGroup 6 0x435aa2fc4c906ee15bc27053af9ad64eba9aed45f0d5e02ec00d819126b952be398872f08d211c4a56c08b00a52fa63578be89bdb1b8c36a82a89bd332846f681bf1bd152ae14080a10056046402a85850179529e23d81310fe137661208dd8a6ff115c9b84eeb813e4dfa738c081294d398e24f82ff060a23025a5cb4b1dd607dc7384b4b83f207d47314acf81062d2a330cacf0cc22b5aa54c177189115262a480f0a94b12fca5284c30d5e2ec212ac22f04a942de85b81b4a92708bca4954a78442458a431c4790792218aa44c35b2911529625f85810985528e0928ffaa34f02448d354a1886a10bc2bd8556a93f0b840f646518c921944373464d8c8e193281cc125207152761ff89b8a6cf09c49b3936ca34f08d48d3549b80f600ea414c7cb105152663e584a4876700ec00283b2a92f06140f654958c8606d2a49c1fd04b152460a080ca86b302341ac40a9814e02a281cc47b2071523e091821f0fe1495624892549893210c624548d810a12a22a6c4950a994e4622793908c73081c42346338c7218caa45c6770d5a4802a44c3fb2311521ea438d2907aa3ec2a43c3c9079e34f274dc281143b00c405e4a1b839e072474d4a099412286c1828a4a94130bfc17d8a089417287417f82fb1415286650c83051491353e03d814c9a97352c0fb81f11a9d352e6a581f51b4129be53788aca90b16242344c4186a6310285ac07321694eee21c93baa90701fc1f584a921b200eaa40d1fb094d39e607592909983330473c8ebf037e3452660d481038e070466054819ca2073466b51c585ca04f416f48af94ae307a24fc49f115d35be6b791c5197151fe0e081c719a551f666a8e4f9c02071c6514cd5839a07046524a0785f60bfc5034cd1815603ba65fccd119aa393ca3e8cd119aa393c65f49ff85fe27fa66accd1039607340e08cd4a8fb071465d494385de0b9c4a1491f85da0bbc48f547b87aa0f246965479802200641d2547787ee1862a3ac4c90a26138aa39c71d0aee1cd2a38c6af205551be36c86e30ca53eb632f83db1f59393e0e381cf039a393a640c6c50cad31fe63f946f18fa07c4640546f83ea07dc65f52938db24a4a673c0fb029d32f627c83a498ff31fc65e81f919cd2f463558bd0a8db1b64140546b8d561862a34c6a10ae61ebaa33c66d263d4f8600b84d7174a4f842aa531fa63e455aa32c56d0ad225e2a30d46128c707849cc5461803603b49cf545f871210a45ca545d884e16642aa545b842a51660448054a8af0bc42b687aea8ab0ddc8ab5453a5121952a28c1df05bd4c3e074933282b74c3c0ad544f88aa022c24584bea89b057c2ef544ba2361f7a327c07f0c9d51260a285dea88f147448554458de60ac2a21cebf1b8a0a1c7a65327826630f27f9c2e705ee3fcc19681d3264d5106173902ea87f08f4867818183660604140543d831e482aa1dc23d01b115361b4854d086950e615482ad02823a3c06254378316417aa1acba524f6155214dc6e70cba42dc14d486d802221b214dc23d053606caa19c02b00b550c68f691e1285f09ac140542d84ae4d66356819924054b86356861a9e530f847944eaf8b0a0e6427e4e97893a4b826b5c13f1ad5396e0d3935899a3334472d81c3037e39c272dce5b03923aba6cdc127023e04ac6cd4e8d8e5608449284e899d2e3a3423e8e889d2f11e42438e96a85716c40a8542980fa086c34851e78e3a479aa13c58f210950962bb858301e130060168c00a847080412b5421a1ee0d7402f541f806613f2a0ec30504c60b3aa0dc4cf21a9506624e9194a82f1aac3104a93813e2a4a971c23b25c52f5e36b8bd6943b29341828a1ca82b07dc22189d8a82712341e154118bb6023c2ef540f8dda15c43d7540da81a19a43378b2ca81b2cbc3328b30a81719c4597540984fe0d3a891c05f0ea31d248918750a80f06e40da8297216d501604b80daa80706140f25401892a15448bf53ff8f9612a29fec12126ad4fee29a80f0a7f31a4c7f5424f8436093a9fbc6f70d0d4fd61938065097d364e0918d92a5534aa416153f38e6a11749f8c091097d4fbe11487f0a7db0fdc93853eb86ae11fc1d953e9803e00ea9f3c06300d612fa9c8c48b27214f9620b8554a7bf003c9ef53e384c60b429f0c13f01dd4f7e00b83a2a7b703ec0128042a7371cfc2f249a9810626a2717ce2f27354f662f786750c3508de0bf823703654f5e249836307894f2e11a9247206d0abe20382aea78f0d749df53c5891211f42db53c3847e06e2992c599264a15529e0c311177a1adc1a44bf58b1e2fd29ddc477094d402628b90088d9b132428986cca7731254216532985de4ca2537c8a50a3a2282519ca6f060a28ca9dbc58508e54ece7fa84fca7630bac3d753ab8dd20bac2b991eaa7530acc5aa509d8e3a42725dfc6e90ae60bbc5df47c58e7e14a438945438f8a150a9d0c51325914e7631686271ecd4e5e09980eea72b1abc12b5383810a129a9bfc11101e14df685b81b6a52f4a5c1e28adb00320a5c0db537587ee2e2a59fc3e508862cfa2d7c5af024a48929b7c0a5255949fe2bc927ea6cb21f482b535b9e9e18b47a14c2785ea309a9acc26305114d5e03d814d233a00ea9a9c3cf1f6520c6418925ea69b335c3168d0aa6971324366534984c60bdc144534789de1b9a9a2c39318054cfe1c99116820f) (ReplayFast.packedGroup 6 0x176a6ccc4f320a1365e23291328a1f4004595850f16252c9e2c98b269b2704840604d9180ce53ea6c7cd8f023e049c6cb4d8f9bc63642094c129024e04840968de48253363c08f81291b31363e6c98d8eaa97144c47e552baa5625c42b68af099a3125c21742d9827a0b64668554980c601ac2614eff9f7a3bfc3498faeaa8f15cc2b7895eaa8b198433e8f7ea73b3e1c9ce8ebe92ff25fc2b8856f12e5550e17889a6916b22d428988beaa83134426c80bca59b11f4966553f8aee16642ac504f8706413aa9ec21b22c554ee04884c2a63b3a74473525f8ade0ddc98e925e9b9313fc2808dc8a4d31b64371865493ef11bc934846893b7276c57b86a913ed276e35386a513b554e6a3f865caa6f3abc3708be68f830bdc3e055358a3a38daa99c677240518c63508ae08bdb17b431842d18b220b42a98c1b520ce08c4107552f81f62ceaa3bc3ff28ed150e2a193e285a3034c2b382d0909b00d430a884c8ec30bfc3b0552d887e11dc1135411a822058c2ef552b8ad615cc4c6552980ea0112994c14b2651549e17b93e2a0af052c82b5525841e419c65f552380ee089aa90c69f1221089611482251d45547e48688d92a3b052c44a551b9a0e39d40e481bf1e0e4a6475851c39656470c4cc4be5819a2f92a8cc6d90dbe1b94a4b5491814e5242a8bc6e30db21b7c372818523e22ebc32a5397a4f64e5c2ee4dad9b5a156a284c4cf0b2e1422a8ac3052391339e08f8ce697e71a945f94dd9811e3762771c0231dc549560a29254a8f70f4ca3d53e188524f82a0dc5652835353e0908d4ea7b701d49ed4b4582722d12992c57726494e0e23e9382a2931c7c8a441038bf6040a47ac52311e9000e09480029fef070c7fb51e988fe47a2a26c7432899544e357909ca14f080c8534b3981222ce2a2ec57728b9544603993e8a57b1cfc95e4bc38af22f0a652c115194939660858e58a1bf04ec86f54878da61b6c35f865909361c7483a919500bd489e0459226a4db05e493650e58dda4392747c2731d1d4b0637792c0a09f15ec82749ef951e27ba907c563241d4db6138936c958b164c56252718f0249c423751d1810e44ca4d2c3f7134942ae01890aa99cf01d467350ef840e43ba22cc481087216c4937845910553eae0fa91d09f5304ec8084c51827a31422a4c13f013e044c2a4423b84762eea620c3cd188134ce699948707b20f441e58d269a6734cc7d483e507ba34c27d4cfa907d63492699cd331f5547968f28f60aa1f15fc292873f0bb5543636a86e30db619b2a85c5810d5612cca84c39108d153763a094dc8b6f08f40dc45418b6e150425084172909541e0fd93518d5e4d42a82c40123112fd690880fd17e9540e20a88650825540633c9128a9ff149c60354fda082123ca7dc0630b49531609c94c490fb052c43e52798bde468493c8652a9f306bc0c44bc78dda2f1a854c2fb2152481a610c7430b0630845f146d18ace034c36850958b0642529a2c523268953de3c0841ea9eb17bc5f354f38d0e1ff25f9c56f17e547ae37491eaa89b160ca2654f18d5e4572a77c5e90c6137662488dd89f8f0bbc3c8487da36621f49944d339a663f1aa76c71d09a200c443554eba82212fc2ed54e98d6a2cc289bc57b0d5610a41c584709b3f12442614d4d8bda44da558c6eb0dda2af24e7c6a928ad23de4e78ab111ed32f60198cbc9a97367c6a58d4ca9cf03a483b50b785560ab411e90b6a9cb08cc12c80631845538e11b8bbd05ca08f409e8324a9c30ad45aa54df8c221a02a6ec2b929b70a0436c8716a9b31b742788734a9af149483854d584c6212a60bc50f182d534e17d91c89d9f06fc0e68ecea787102425d4ca780ea01cc65350138242053a142c7410509250631e93c2923b0e44a0b42d18e7a21d43e1881720260b4248dc941123a0b9c48d494185da0ba44a049b385e20bac4d94dad81de03d409f85549b3f00f46a58d9f03f236b2a68c01f004a009c662547f96ce0ef2a23c011002a02f259ac06516694c8e00a8019277a2f441d251a5816a02bc871519d8066291a02cc08700b14286239857b086a11aa52fc74322b91d4e0b9875314bd3b8e1f285af233a526a62cc48118b1139e1bb84e69dbf099c76dcc4721413a7e5e2819929653a5604f80f09cbb00ac9914e59813e04cc0784ca5810e015601580548cdb2d9c1e0466789b2135c8164663992643dc37346618cc2198c33686671659198e3318b2e9947328c6528ca9037e382a652c1c9037a3292651ce031946070c700475b9882121c3ad4e55802a003c0cf4e4f85d64d7a672cbc50c39335666a8ee31d4206fc6a44cd5a8fe33940e68e5c999f3a5466a8e4f199e16c472a4ccf9cb2071c6674cd599aa07340e08ce10b62337274acedb1c123a7c2d88e949db73b6c8d281bf1c2216c476f51a5997216c46a34edba34a3b6a9e8c66f0d99497e1bb925e9b2b17bc33b93d09ae71cc42394d6d80624ea26b2d44711f52d2e24a8d9483e32d2c6b98d6503e235b2a67c72f06915336259816ca997164c58b54c98b262c62a63c5911651531683485a4a9871b5c37282aaa983075c1d88eeca97f01a40da54bd9a82351439b8d1e9a67521c1f08d32a977465c15554b98be22d9c1ad872b0c3d52de35784bea96b12645be54b38d5a187a5efc4cf17bd0b3e0eb8263060a0ba416754b185fe))) (q (ReplayFast.packedGroup 6 0x4a8c93c4b238cbe56e49ac95b90dee14c474e826716464dec0ca819d0efa3fd46224b238de656e42f7865f0dee2c8c0ce8267032a554474e85310efa3114a3b806d00ce096413f877d0de601ac054859d20a20eeca2581cf1a214dee2f786f30cbe186c61d872b073a0e349bd95ca964717bc379861b18761cac3558b22ab2b197c30c872b215551de379959528ed57b62f7839d2b9551de63695eb234114ce32f95b92bee17bc37b853325d251dc39584c10bc631b43f583b707fa0fdc30e902d033a572caf655f7891a1244636509ba06a426c26054778a6617bc379865f28ee31b48d084912bd706c436245338bde1bcc32f84bb0d5651ac9018399071640b42998b0b2bd5367e2f18d9eabc7003c1ce95f32bc557d604f82e0abe7197c96286190dc21b6c36a90aaa57f188401992beabe3197c9ac55cdab9a017a781cbd51e0557be32f9145178a18626f6c5f3036a37b2af6c50f0bde1bccaf5c77d160557a65ea8f7c94c7145c53155e7a7ae11aaaf2c8930296242a427c13d109d4cae9958212abc7197c310861b073a2f127f4c65f0c420e2c5e84fdd8be656c2781cfdd1e061a4c7f4416980ce01ac0b45091a1222c0aadfc2ed05de24a28a0d141082923ee28988fa95bf26f41748a4a949b15a42b58ade937f26fc1748a4c9347135c2ae491b923656fc17582f11345578600c8013033d577e2c99082962b165c58a55dda4fe1254aec55db8ade2c128a7d33d054d038e0aa857d01c6453a6b2c6691ac947fe13391feabb313442bc95d79b5a027c2ad55d5a0fe574e0f982acaba320740fd9402ab9f1c7426886e6ab9b092c3a855cb9fea2882ae4cafd0e71571e18c95c681d709bc075831b05c1571e18d806e96930aa41568319169126ae17689aa98e7004c63955c5a32e4a42ae1c05f051e0262ae0c13f0ab552ee13794bb05c156fe177891aab7b1234a3f55bb85d229daadcc66f122156de04f80f4ab6b145c48655b3a6da56c605d80b30035481e1249206ab5f0c3c1a5459b8aee17942ef859b202156b628988f8ab571b8432a55a9835e4ae2863c2f5218d2b762b5856915b927a617d89e8a94f087ca5355a789ae3b7aad2c09d0559568e95c83b90d89551e18b806e931351942b8898895770bbca074aaf813e02f24afcd431dba286c8f68f3c8aeb15d455d895e9047208caa38aaeab4308dc65f539986224e625eec0e904d255cc5ee814518090b46175830505a1567e09b90d102c9567638e857717612aee2ba856d1575566e1789104ab3316042f24ac58b2e2b129f1c0510b12046a8e5c305200e462c39e858d27c6033493f50f381a6159c8794c218e8a40aa520c743239528460af8c21289927fe4ff8a1113fe0c1452042d583ae0b52a93c18503d5151e97382b085ab107426780d305aa151a559c49928fd20b674a881c8f9b20b43e68cfa92c71ccc10b495d92ba15cc2b68ab292bb258c2b5895c970b01945c249439286549c5204d039a060cac65c4ad180ce01ac0b14ab595a21a7c55a4d7d9afa35ee6bd843f087235da6bdcf53089235ea6becd7d1ed6110c7aa45bb8b1e16eaa13c561284d54e6343940b1efd53c61088b47042926d605482b092a71b843729538923f247c4a982f11369040ea788102aa4f0b9c1758952904715c42b7895c8aeb15c42b48962865f2e242ac428b88f6129207fc2632a4e0bdc1458823065e025c07f80db013615d2acbc6af18215656133947ea1f32fcc87c41098ac6042471b4ad38d5e014410a4ad18d4a2b420c3cac3030e2b4aac9c14b11c12f7605a8bdc9cdb07842c480511cda0d7c1b48b949cdb028c00d4bdd9cda2f740f084d682db1aac0b655918266042c0b1558f87121efa079c2db01e5363605a8d8ca507023494147eb835e1faa054c0a9018956361e78ec8ab170d4c1bd558989922f1aac3c1990d5a4452ac2c6ab0a6d560e7b18ebb0c5a3e028b6c74322d956063438cbeaaff0bac368557d80424ff219cc3390e69542635595088cb7199432d525d991e49746464da5837e3692a3ed47d1c1232e40df8e10aaf7097413f8cbe885b14d42164dcd9f2a3732abcc36f180555de02886af042d305e17f8c169b6b141c6da48318d4a17a44185575824a053aab9c269203955c627c852eaadf1bbc38b556d8296305a90ac4c924294a862bf92a0aad715fc2ed55198ace4ec26efc5071bbd51be0e48cde9b973e546e5540389a240129a9c6e705ba500a910c56d20dd24be17482eb125d3f2e9108d3f26a63f2a540c6e30db21b7c3728659150251ba11cc2392a3155a60368326a4434884a3d8d349263266c1788930981319ec1c985270e261cbc3988c08aacf1c4c36a861caacb1b5436b852717a5558e2b89474aac32c0c27990aaaabf10fc4024f0d8d263c32a05d40b0cde19cc568540ba8162b5a7edc47d0912120c7ed555b874a0e843559202a897556c6da48638892009c1e4835310c6512c1be555d859a1772aadcf310a0e3cea5cfc121173d556658f941b15e9555e12489faa3f71bac3768b0ea2c311dc21f84a523f601127cfc59313193cce28185011e653e567ca85070a023e4a7cacf950a063e7a4f8c48722c1114622889f0aaab005c956555389fe36f2aa8c71d0dce135e26c84d70035553e1b48c46aa9b1abca6654fb88fa12a26f2cb5300da54ea6f1c5e50272) (q (ReplayFast.packedGroup 6 0x42dc47e533f8ce656e433496032be6252c289933eac0719a4adc8673015a426c9bdd00112964cfe37e885310121c9485bc4c909c5426eb0a92e90bde197c1c9933f216e1cbc0ca8ff52b6209fc1db836d2c3a10ac84d840e815b56e4054865f0dee0aecac386690fea02a437b95b90ce6197c52782690fc2207405a8f9d015e03a45e280ad26f60bb4b0140ada8ee0e1c05683b72c3a0db2964c7252591292e4be82ef152d26b635b82de929725f417889e4925324a44a582f1135924a617482eb125125664ac894b05de292a997d32f0dcd58960fd8a4e952b51d454a4adf83f62b7ab11d621129e0ba4496562185d6587e17889b092b30b9c1758958ac3b146c20749098a2e2422b0dc9090ada2242071c06301c557ce1c990e7216e43960598ac789a640b2526c563158d1a864f282cf14c919a635080b90cd128960748c048cd356e433995ff25d219a4800827321c9097e103825e8cd302a433995ff25d2197c3349359149a552c37e935f10ba1f6c512856f14562a5ca5889e4944b28944ec94b115192936aa586a10e86197c33995ff0cd20f1c88b8a4d26bd512e26484e4a22f160caf98bb1222e1b4c48e944b0ef957ce0ca93590c2e57ca056c0ad17a640b2af9c15f04fe50246c68be3046609641db8091081d2f4e00c83652005247694f840328991a86adc86a10ce60e4c85b8195033a3fd48738bd30cbe247428690e58cd24d7a5e9d52b0d5657ca48ecbd30be256c2350c8952b7219a447e857121c919a6339865f2c361a8433481991239586e9749359271958660648849026a0d2a368c5231806301c26893252bb20e1421744cf899e165c36856178cbe57b2b0ac19d1b2957b654083b71925578e0f08188884f15ec357847308d2013c025842706225182aedca350a3a28aaadfc56112d948eeaf6923aab570bac8794979a8ea25e2a65d4cb12fa15b458454cb8ad215c44c65451a8a201ba477c8910ae623ba91dcae10ae625f241ac657247619549f68834962b2ef48e28324937f164c58a49af937e0bb417389ae95bf578c56f54c7954215a454a50d5a98e532a576c4cb21a92b7656e95db15d9519698a9391082126f6adf89bd12b124ae9eb840e90f721ec49582eb135d21ee17882e9129903b6076887a905b417c134882ca51f04f43cd4a4985d22922513c657262a289a582c281016a324a513c5550dae56aa49dc93b144e15b449b48b380ca059244bc897116528761408e5514392626a32898916094506947914087370e6c6e853618ae64d82af9c0b32be52c5e2b2856b162d4cae9958210ac2701b41de561193960bc44b2560f8d5e29a2b06d60d12e215944c2560d8ae62ba62b38ae8a4270b342f04bcb8bde2f2a7d6c38d1a6309acad843d787ae346a692cfad242634941ef8d309ba7374c68783db1ec1582e7b183db1a21582604f8c04944715cc2b38a22937b0bc44de5607a4c2177a339c67311c9293e52795f985ce0bb44d84a4f93820ba4527509d8d564272afbc99f05d22832733ce67150157be4cf82f1127957b62b8856f12e10b5613182d493d701a418989ea927715c449d55e385ce0bb44d655c3a1c61952ad7cad10bb951de1c5946aa7cb0854108808900a94f3683395f8a7432c0c05e46698cd22c8a9bdc66915551a8633486a115f13fa63558fe8a4f30e34af64bcb873251aa583c5f109a64202526c8fd11ca15bc48e88f0920724342b488fc8a671a8c45544e1949a2bbc2b78b0684e709cc584856b15c109ce2b493cc815356e432f827309c202a429983930a46439c2698860815356e427085ef0cbe240c3958267188a134c05d84d52b9640b40d780a926f5240eadc85ef0de6197c99f92c52bc618649bc8c25073206bcae795c32bd9138613995b909c22f2c34e872f0d561ab43348b1113f22be448182ed05d20bc45558a77132e0acc0af95ae9797138429995b90cbe19a458888fb0dfa214c4049563132e02d46e88195015e57ba560c6970b1a4f92270c26704e656e437b865f0de61384395872f0e66311456080a9035e2f2c30b866724f20edc8285279836231b420784b10d892f2e2f7865f18763654421955120a12b0632f86f30a5e51dcafb85db093249e2270d5b91582197c901819d032a17bc30c86f325d2099caa8836f11fa13242898bcb24b61384563c56f15d12b0637995b90cbe480c0ca82670bde0674aa8861906de19cc5608ac70ac64e8260ec34b183a177a054c5ef0de6468432a83b90151581661d96050806480c399872f18761794a2585e0ac0b480c399872f187617942ef83f724f130663568c18ac0719a44fc56018fea1eba85bc65f0c3a3f762f88fdc9bdb51ac36a86e30db61b8485b809d018a01a40a08dec84e709ccaffc669122957f612b8cbeabf7019489955f9836a08c4108559584622de2591c6a313f12b56032806d098114ce339866915a909ceadc8533164657e499f872b0cbe17bc1c9861d0de6103c1dc83b72bf6195405486e504e65652afdcb232b7257e41c985330cbe103c1db85ef0c3a4cfc39581af033a572aafcc6f72b7214cc591852d200257e41cb8387184a17bc379865f0efa104c1dc95fb0caa02a63799241232a02a4a2255fb8de656e42f78b232bf20e5c1c381af0dee14b4800877d1606006aafcc53316461bdc32f852d0829570e21995c2a897) (ReplayFast.packedGroup 6 0x15942b98980924324842b9856512492486490856713a125164a285730aca25224a2ca5d0ace25124aac9571512159c4aa42f789a20bdc1ae855a92db159c2b2896c97cb2ecc67d83550906463a511c7210d2e4d3c20b8c5e92731ad451e4935944624d42b28938977f4f5c23449ab8a2643e2345d00d0d1650724abc5730aca255a226c44d05ce26aa574c065293d2aee6868d170d2633a22dcc5b917ca041a425c19923520a041c38397192509862f5882f1096482c130900a94934f5c20647598bd618048498758937709d40f088d585ca471474a4891a3f640b45e848858d564804a0b444d949226ea17bc4d11f7249fa07fc8bd1f8e0bdc07f844d0172221405686fb10a658e428686e9112250dca34948f114754dc8728eae912302b437d885310aa58e428686e90726300c45186a323d6157c27e80a309a6224481695369147143460180ad2c7221fc451856711a314cc8f548858172113417b80ff015a226c4428ff90d46143428c88cb0726300c99f88d0889b0bdc07f80ad01721fd422694c7286d113607f82f701721fd405686fb10a620bc286844d0d4647ac46a8abb0316482c4884abb81fe143485c86e50dee043246ac6fb10aa214c37488ef18d20dbc6018891912251a45744891911a4c04444444d8df6214c374887f114e51a434f889f23d6301caf842f7815a1bdc17b86ad0332236437d885310ba1f0c3ed8ff30899137e28c88e4889b2efc46342f7889a481405688d905ee548405686fb10a62aec47e42f78df6214c448869f05ed113637b84df11aa481407f80ad089a50dc17794c7a616143434f8c6923d60dbc2b38c030a32237a226c44d1221235646a80ff0a32232c226c5eb0d3e531c05686f70899531e37b84df240a03fc05694c70a1a242434f8c6906de300ca8c82ef23d615b42b38900aa33145c44754c78a2e234a26fc19929f63eb4086444d89be407c130844ca9630e4ca7d548f8a32236aa1bc519110d481605c8fc7aa9603fa61cc6f70fc12efe0cc87e089bf1bec42986e90bd631a4425836f09bd03fe07f88bc95bf324c14048cd8332251c8d440ff81fe02b437c885d0fb61bdc15d88d9119a52c445548cd91b21be442e87db10a61f0c356819920be3fcc46348c1832a0432441d57725062b4a07fc911110602b437c88530d3e03fc46c82f791fa2aec44a40ff815a1be4429882f2416062c34f888305ee16a437b82bb09ba230437c885d0fb6214c3e186e9112a417c1778bbf118e47aca8c80fe91831be4429882f22ae0dbc905818b0bd6215437b82bb0dd222140c7905f11363ffc460946911ca1a1c4668f7f1872523a441c911015a1be4429883f105e482c8ab80b9250e063cb1588aa89bf131c87342f7815a1be4429882f10aa1bdc15d86e909be548456f82f724162244b0d8fc685ef062c82f8fff23d60bdc441856d11892b7e44288d52c7a482ca1b8ffe93830854902821689bf02b44e095210172244437b86f910a620fc417885124160c240c5810d0fc2098456f962b114257e426f91ea95bf09cc83782e72c6e43e453049c1815a02e4b228bdb1382531c56f49c186122702b22caa901721be4429883f2c562a5c87c8a8c9a9b069c6a640b7a88e09a482f9077033a2aba058c0b701622f12b21d0cf046e2ef29a4c1c31e0d0cb68f9910d17d10bde37e885d0fb621443dd82f7269206f4196531385f64c4ab20c02b155d424684880bcac7f1a8c4e04adf815a2b7c8f5563da442234ab1dc3cf1a2958ae34f962a9ba31ab46e854d5a6020bd4a6a562b950e17ac98f818b06de1a6aa6aca652ae62c026e8c0b51ba1230605c8885105e482c34f915703160dbc82f8fff11821e44a6a856d098e439c46955bf8d46515aab2cff503c2467aaa1d38d1fbb3f745f3496bab7e25aaa7dc0b301763a7a962c6ad258a4ad4ad8530391224c0c46a549187820d9427e548f8d5e58aa59fc073167d040e2c48102810b0214a7d4fab80e63eaaa13c517284d3e760418f9c97a347ec5e850958e8642523f5c5f70fd503ce09e80f2a8ef19ecab24d9986be36629f0c57b27c12d160478b44a2931cb48a451fb8be251da16bc6e923f508e616b8238a86b0a74a4841d58e56085c0ea82148a8315842a044e78d4a139a9aec57b26b93a6e1338e9aa59b08849664b3f804e2cfa991c01126450206040948e959f0494567542b8af650d27cec125285529167ce8b048d372b4c34d8af2936f3d6c7b383c91ef1251e0198a549247248c17595429247251c174892292330bac48c49a7934e26dc1748a44934f0bb417389a69ff33fe4442563985da0bbc43f563794ca0b9c54b4fd58dae254a7ddc36d0dae19626a3cfbb1faa0f3c6a356359f2e348c1e78f8eac6712ec63c55ddabb210bc035879b2bb958c6652834eac5f143c7bf562d975e195a1d3c84300660e9ab15c585249211a43c08fcaac53124425f56278dce210c27992eaac3b445c8735467926a0dcca3344df8dd217ac63484df0eb11a863508a2aac07253c49e82cf125957fe4f98a35059e29c2802d005180957c62b388a2a67f159c8f552c98a1a17942875117870a56c284dc0ad23d519ce27e866989a656c2056d5ff2b7257c4aff86732b7202b4334865f267e426c3a180b92a96445c61d836f259223f284dc6732b7202b484d90010cd21bf442988090e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23844e788da816f18fca3f400b859e4fdc37b86850bde14bc4f7877d119a31c405b800b05022954a8686e50db209b400980332402221439787331f8e378c2f28161272e2fac9df855b16da533c8c283bd24bd3f1e39782810db21b943be8fc7299e50ec9184fc7a4c60d2c1198fc7077a0cf669988e480170b3c9fb86f70d0a17bc29789ef0efa31c4005833d0e860d2486786f721a314bc4f79230867b0cf400582cf27ee511c37b86850bde14bc4f7877d18e23c0c0d992309e070194965433d80160b3c9fb819d288e233405b81eb0dee1a142f7852f13de1df4638834f068e1cc43a1928f1a8a461498080bd002e028c54994a11e0505668c2954921a2130a005c2cf27ee06743098615119a02dc37b86850bde14bc4f7877d18e202b48b8943119964a4c3a19585176215dc19e833b011a056412c8b370f3601b4218800b0c7e4e8219ec77d067a0d2a949d26325254b2e0348164a5271bdc29789ef0efa4b2c19e834b0e6211cc4b4938d2c4241ba19ecc71067a2972934c89109753c0613495509dff1a3437a86bf1da2349492486b108a633be6778eff079e3c021ddd26925260eec36253ad80da08d49d655a18bea195c8c1836ca0b707f482d558d833e096400c80670bc64eb2ab4c2670de60aa418b82670de6574a5b6cb6d04b1498e046926302c9543614086d90dbe1b942f78a55119a004c01989b917f622143978b87069e0d246ec829aa1eb18fc768cb6700353b1e31f8b6699971a1c0cc8b79170e01b4a9d95850a5e27bc3be4cc5970e17541a74cbb998e334c63e8cbb1996331431688629a7334e466e4d45848243d269cccd90792336a644c741141a0cec52e4c87990e0f841ea8ec6990f56347684c85990a32241e48c8699db33b46a286931a713f2e67b83c919f1375603d81529a4b34947e54d3b87c20f3c6ea4cef9a7633bc3498d48a43b456490e4e858a1a0f941ec8b9d03923a128fccc0d0dc21b7436b91f91a654fce3a1833f27e653f624785de97172fac5c587fca1a70acc2bf87430d0e0e643088bb123ce45749b8805f066e434c8c284bf0bc953b68ac8d14a98f32fc2db834c9e7b350c50dca1b1e795306a748cd4a5c71d0c97184910b4e177a5c3c091170d529616782d1122d46ae1f091aaa6d71ac49b5846aa8f71ac4ad0820e9fcb0acc3a18a172a1a55ac37a93469f870f547f24f019fb23f0c3498f00a3f315fc13d934728fe479624c8bea99d333a48f283ed07be34228f2cd1507c23d6a6e9c597164122ce6e988b2a3ab47948ea91f91a1d48a628a890e9ddf3dec7b586931ddd36166c28d0f07a2342a6c2c3d92451317e1cc84ba98471aac5344ae788ba29a2168c2b90e820b4428694dd0e2e413436b86d30dde2b9c47286810332185475784bb1a660f0c4dbc06d1f8d0b466c282d111c90a1615c86ef267e44a433a87410bc649040b28285069e26dc62f8c22a21f141c7b44fc780ce41a48874d858572149461a8ae685a31d0415c82d129ba1c5c82686d70db21b547e3903e916734547bc83d51ecd0b46168874105720a141a49069298a0234a9d8165248204cc93f8bd51a263ddc1ea83e11eca2e8c6c242d185720b44377809911664cfe1348f5595124d1a459c6ef057244a433a89b71166317e9d4826718e627ae0c895b091670ae494786ef0e824c048c2927f232a22cc09b8a89069e4cfc3c0947f04722f5477848b398460c9c459834e936f1d0415c89eb18be26da4f5d3a904ce0c5caea49b7ab3e2972168c2b9141a0b44577868122421b4c36c8281219e13dc6088209115d0b4650682b905a21c7c134905f103a27ac05d84ef016613dc27c8e95182226dc3098891097633a4a3d91e50f02285c2aa49b78d0226dc7aa86b0941b0ae49d482670de20c5418b90c92ba50b46875928f2602461493f83c3141a225448688c705a22412a0ec6e306d92a262fa85f72b6128365068a3d2982267a167ca890e860b3c28689ef215e537415c85390e2e1bbc35f8031017a005c1e0941d25b6371c2818f68a83b5294a0e8d16a94b144496b518fa94a0962638ce9b0de62c0a526d18f1ead0b3e48b88e5149a23f426482b9112a22f42b894ed18e2531c4888837119a1f0c05b88ab059e231aa76c65f0cd653968948914a98f1324638862f1222245433a912895132a2415c89169513245c47b852b0e821c5ca6d904d0dde1afc54492db1f0119f6330867d1f0d279e0eb89e6a8d3128c57d541d87ca0f647ae88151ed14cfe32e829b23c21b9414051d5a3aa0f24684518580da4612980c1452ad22df292fd419053548de140920580624122872c649055920b682f82691d2a439441651ff872619dc13f8c3aa31f34441e78f62904f13244138bc6a1cb0814172509395de1a1a805c6ab17613fe639a86130d013fce83492e49f8f185475796329f734a5445749b7833e00641e08dd3136d3d5622994fd178533a67bc8d0f07ce3d5262fc26920be20744f580b329da03c258bc69d14d24e32577c4f923512b9e15c87410e2e1bbc36b904d0afe3034a6f8734951300c405e801707823d8c3408d110c2a48da52ec34f29ca0d2a526c2b904ce1bc474d91d3288e028c04e809923fe0ab43738637211917a62f4925e91a302b446849d19602159c4be49578e3a15f475546b3949a1aca4a4cb1715ce158457749258ad6) (q (ReplayFast.packedGroup 6 0x6440cc800b0d021fec41689470a8a198440a8dd924c61ff26ecd31d0d7e4b6c7f5482d801614c41428f0d23a6533c09b94c52b3e2f0c4164545928e19842a242858a620a1436991208ff7002c0cc82130d020644104824b050a251c3308545102a497c25d87fd263a55122a2cc0308de48a4077446fa63a2b142ce8fe6850b3ec429842138016084c3c08285032e0644ad8801706ba3fd460685250e860664849940b0d1a303c76f8209299e0b3c90482412b410a16109800b032256c41ae846f22e20a12237c00b0322065cad8835d1fea11bc8c2872b0e661fea237cc0309fa1efc218873120d20d3a142c25304a208240c881971fea2a243c0819904fa56c48c18285097611bc81f86530cae1bcc8f0446f882e14c427b87411822479c3c1874d0ef615141e48ac50efd0a162c293a2842711bc0cb81910332002c10991d70e561cbc35794cf069e4f7c1d18ff51dbe0d6c167828509f248e434386571bb209048d6956a850b11bc10991d70e5e002c395819703321abc9ef81911fea3b7c167828524724a3e34388ae850b11bc10991d70d5e1cbc005872b032e06649ef81911fea3b7c16783a306b62a242988285260d128e25188f0a3af0644005928f0e86303c1a7834923ae497c8e8528f83220664005918524721a1c93181970322066492f928e842711bc0cb81910332002c109872b0e661fec9658ff518194b2e005872f069e14942ea868719d223923fdc19703222a247fa827d09fa1b9c3778530842711bc0c8800b04261d0c2bf8c0f069e0d2452f86dd23ae1fec8818c0d26561754234421388de065c0c8800b230a084c7fa84fd0f7e1cc4b184213833248e4343940b0d1a09f405981970322084c7fa8edb252708dc45752398e8255ba8c2c00b0a621d0478686ef06923c0c83481371752084c8eb933f22053fce0058ff309763c342c28531276511be0c88199001608248b891852252502c3468c0f0a6248e49318209032e066427d846f251f0e8c1ad8f28a4c712ec92fc3892b6148e60059129247148a674e9228a47314c4601940b0b3a2f547c1522b98e656c28f2c58508e14616005820903321a1c3a086ef0e2e092c7d8c4f718213da655782e49d931b5c1b64cdd8b3a3ec2526d239149918a666e86270c523da266eceb50c4a3b02248cf791eb611246c04419897e4f9c20c84910cad336666c8cdd07ca3b2266cc3eb07ba33628bdd40b12bd43ee3208ccc9fdb3d8c9158d109fbf3ad41ea8eb89f8f43ecae24fb1958a3df2794c7fd11c93c3615c8741069d34a67db8fb107da34a2782c2b91d5b51b48904e6f98f2239272bd1ed189e0d32666ce571fda33340e18e6e9caf3ab4a378e569d2300cc9d04e8b999a3a441ea8e8a9db300cc1d24ecb877a47948344ec78db228726cbcf291e71337e6cb8cde9b87504c763949c9b3f00c482e86e7215617c40cf4d979d960f8476c4d39961631e2643ce511ace07dc7514abb990e070c55d4c879dca3c3478b4c719e163c241e78cf2984f3d2c6e182871d792fae111822b04523bf25b6cc871a71251e15c904c91b711cc21842cfa3c2433c1a440ef9f6e350c81483e128263f8a017c3a109760d6c3fe400b91b6511c16786f713de02b4297800b0efa03bc9d48c2717d603bc16780ad0dee14bc4f7800b11b6511c9d48c27128e00bc5c481eb11ca2db47824c27987606dc76e4bebab0a4bda5b6cb6d0ffa1e047ef869306b64ddc7f54b6da722367c9fc8fde91b7236c00582cf0dee14bc4f7877d11ca2db41cf85370b0211745c54b6d859e1bdc29780ad13de002c7db8d4316da239246dc2cf0dee27bc056852f0016350c47288db1f6e2db681483e11fc626e44c4c017002602f246dc6f910a620241b7931f131213a447c489987c226e47f140ef84fe002c16786f713de14bc02cc0ad1efd002e16793f70dee14bc4f7877d01de56145b6800b0d0a511c05686e90df2215402c826925ee4804a45869d20ee027c05e8013113205848bd81e700da12fc1de8d33104658443c848998dee480439987430bca177c5c3858d184e0d3202cc2cf015a1bdc4f7800b05661be442a93f70a5e1df407795850e862db434285ef288e1ba446d938d03d6016430887350abe588c3c84059a71a1bdc29792010e66248c19f805924761bdc4f7852f1ac221fc727889892471d0c2f285df170e4f9c24793f50699236ea5986ad17624b642bb91d1244e55746cb40ef859e4fdc37b868500162db4077944711b6248c5c4c26920ee00cc5574923859e1bdc4f7800b11b64fdc3428b6d01de02b437c885310120dbc49189a38e4213a49da49238df20dbc37494cb10a6202442a84e9124525a613d932e9247248c3c848db859e1bdc5b693f7110a480434e8685001603bc2f7944713de14bc05686e90df2214c4d1826920ee027c05e802b101225a425d877d11b634cc31f947f0dce01b403384c703ce09642718d611141268e37b89ef015a25a4232d62320dd03be2f794b3005f0dbc35682cf0dee14bc4f7877d01de0ce45ac8c19042200bc5ff8465155e4a42232c6f713de02b437c88531012511c0f6806900da16945c4855912ea13a447e40ef8d5a511c0778033017a005c04f907d273e119419a8c1881df4b6401784651b2e2ffc83e858b00c6364407789a296db09fc00549cf9c9e587a46dc887113a) (ReplayFast.packedGroup 6 0x2ef4ad084190df20eac3c085e110a236b42c688110f4e14242e283c923563b3c7434509926a519c727850914091e9e28686f910a6205caac475398761ac22e2ce811d8a06fc69143f18ae6566a1e4cc99050e338a0d4c00b09fa1ccc0d4437f801619a40a8816d057219f461d940b0d1a002c159827b03521cbc39984fd06fe395c65f437f8a6230eca05868d0baa3494186c651197d06a60b682b9001605c46068947097620ca0b8c16d0572002c29884f717610546472816d05721a1400586870cfa4804399827b0e56181c05d8ff50dce190427e85310a1a02cc87a95b106da18cc1a88fdd2916016c397869d0c4617ec32f82b3018e1374a5283f116da05d40a88171066e17140d48787190a0f24143889683530cdc06381750352346469587371a5d06a60d48287038606fc44b8d548353070c78c4171869a178417a858d216105460ba8b6d0b520ca419f8335272617845f592ad02521d4c4168c85197632b4a68817100ea0f2414381a90f4e1eac3dc87a324a60dfc0a893ab06190f2668d83c91a39277e44b8287216120b61e783e11f22362c6ff8e41050e54ba3a9cb6d17d620b46428d19194233ac65d8cad29a2025c07d8752905b38d403d8dd50f3a1fc40df8e8887e314342508b870a3617542e08557069a2eac1f8878718fe22aa3c3c3cf1ca50fc637c88590fa20fd41f88f2b03863b321f8c6f910b21f441f88da30a0e36c40de8da88cfb09fc0b64545a4260962251d197054d0eee2ce821317aa3f82142cd851fd9084e251890c82db05b4005821305020eec7d682850afe1b7c5d8826b2b620e2435843bb82da15141dd8bcc8a8b084c142816d2752417c00582810dca30342a285250dc61b7c2bf874314ba2dac33e861d105919f6109828502da4ea43a1905f14ba002c14086e5181a17145c6927f0a4a1a1c7ee865f0dbe14342bf8bb10d3a588cb06906f122d15163a185d514b90eee142816d05021b9436f86d927521d0ca18943b06910b3e7ef8cd684473b2c2f2417593be34ec2a2416d801605b4577821302ea002c142816d006a13e43a182cf033e09f4279817d207e535ca05868d20ba1bd41dd88ae82eb05b400580b302ea0e3481641758016084c142816d09f21d0c85786870afe414c83f940b2ad21a3440a86bf176211743fe867c82db002c14280b302da3034269902d181a134c36b86e10e861c5c2bf86dd176205d492182cf26f20f04a0594ed11c905d660686d709a61b8436e827d016602eca1c8177003505b6111800b0f0e05d4142857f09de14941098743160e09f4167882d032a05b46748b790d1a2ec43068bb482db084c1428743181e002c2bf882d02da17bc30c872b0dce33a455c864b192a460c11a8241069132561b695b0957348249468eef1af602b455c4c0f83ce07ac032806900da4f02416d40b0d1a2ec4358846b0f02208669288e48f0f05d4005828509de1494109874304fa088c3c38821105a303c1e1806d00ce09644574c0f8d7e349496d8f8716f302b456b482da19641941a448218bde311439586188f0f1494af0907f2ad20f0435f8d250cfb4b6c33e4223842620b4142417580160a1429282130e8615fc58380b3105a2de429c924b032a184c1678a5f1762479c8a980f514ba0b0c3a6877b0d1e1a543a581a32b6217148a1802700f21e1c04b822302ea0d444104b798d0e17ec30986851762188cab4874d0ef61a3c43186430ecd2c1e8b891ba905b1d0c2ea834f069608cc5bc428580160a14140826b2b6220b427c835b1f5a0e24a6e88e5097653ca416c285105a5374005894705021b943df84bb1cdd20ce900940b1a52350c1f08fe28a8b325c64a43a3806a0e8a168d06910650a16416800b05a20a14342854515de251caa245458a8a065458395b08ff71fec9b54285801620b491c8947050a2bbc91c9538928f48a498e4285850a20b4109800b0176303c0ca85ef128e20b41098285181e065400580bb1cce016c13e80b324723fcc6ec8fb11a664c749184fb18f02448c87a4e679fea1efa6ecc5ef0c861904699931d0efa3fd43734c0f801602ec91c8be78d0e0bf44574285905a48e4109800b050a00d41dd8aef832a11be1c695b087771a1c0cf82fd00324eb4ac642858016084c5449171105a48e4601846f01760a145c383bb032a251e7fa908088df20b40058213247245c405d828518062e1c1dd819504fa02cc2378d33263a3372237c781049643d21ddd40b0d0e067c17e846f1a4a0064b09958c850b300c2c287bf0dae1b8426992ff0d561a1c17e93788427002c10993a905021b7c1358285036e0eec3a1857f1d561a0466043bb850209acad883bb29ba1a14ac3854511ca20541c484bb0ff90eee57785310d023c12142c00b042602ec140826b0dbe417c9d482850e8615fc80c8eab128e1494849951707760d3c652820e87771b8c36c825123da0eec9bc42858016084c05d8281050a1ccc356882d128f1b949d494dd09fa1a1c733482d8a620b46168800a850b0a0413586d90dbe1b9482f92d9050a084411c94971e060d1a142c28104d602ecad886e30dbe4ea4128825323da5164a5583bb17ce565c343421380160a1410981990d02535c330868d181e0824a6790cb115d1fee3c08d24850b084c0c8819900161a043fd95b106ba1514298828523a608247dc47fb8426))) (q (ReplayFast.packedGroup 6 0x31c3be87b706521cd42be80f9022e2b142ce81a91d31016e0058687017201644f786150d0a016c1a0877d02b302d413d90fb16bd016e0058687017227bc3be80590c221cd42be87b709760eea02cc05b02b2002c05c89ef043a2844522801724d2054c02c8ad6843b002c02d815904fe07c630e81758be617c46c64159801602e44f7877d00b605640ba93a91ada099c0ca80af0d0a43d419e417591ca002c0ba81590172425469c4175a47a05d447241a98b3a2b146a08ddb2afa392a0bac05b0d0a17bc00580b902b24254585877d1a66190c31f81751d561cd40fd8613015e02d413d947f1da201b40f4818882eb02e458586851a66190c66f863f0c761df43999201033209e40fd947f00da019c035849904b20c9ca5e81c31b2d056602d800b017205640af85830e862844a2682b3091e27bc3be95851d564f9c25f808b02df046ca26858302be169c074892282b3002c05c8b0b0efa12ec2c4805b0d5605d4aa48159275235b41598199015e332c34280c51dbe188cab481b10cce530c0fd859d22962e9c5ea84751e7635047e78fb500fa035a0acc00b017212ec02d86ab2436002c25d86ab0b1246a45fd8a45199607ec0ac816f068e05b608a847080b71a1c00580b900b61d0c585816d001602e402d874316161a1c397873102ea40a4472417589761e0424684710092130a0b8c48d098505beaa484bb002e10a4a27842501ee4bca02dc00b017227bc3be816f0b1240ac02d815f1422513484a848f08c612dc343940b023609fc09f8f3d25123b7202dc00b017227bc343816d02e21a1c005816f017227bc3be8589208a502caf0805b11c905c600580b913de1a1c4729029091a54eca058f3c82df002c05c89ef02de057ca269095091e12fc343940b0122350ca048a1a82df002c05c89ef09761a1c0b6c8e502a734a40a983df07c2350a0a9cd3d07ce3f8a0a8c5870b120e7a005c00b11c900de17891ea801705b413f800b02da054415c803709f613e40a9816f02e221b4a05845d0d1a14dc5ac89471e7905c601b816f02a6002c0a884f9256a0e645c394a506fe146479e416f82a6002c0b68151006e13e427d84f304d60ae45c587fd128e20543be865102de502c76e416f82a209ac01b800b02da006427c81530ffa205427982b909f62e2c4a3877d0ca20ef4033806d256a096465f4153801605b40a8803709f213ec27982b90d0e1a143088153128e00e20a9c2b921a500e6135801500221df493a8b5921f500de0a88019002a00440b682b9001600dc672940b0072016c4a3921d0afe26e43a182230ff9016e7db90291132350a01cc03702da0ae40a88011002a3394a05868d00160064159826b0a6213bc0b887430072054c1e084190baa1704a638d47066a4a645cd805a82a71abc3468011002a339400c816f08c626e40a9817f2b2a07c4455416f9a4a1fec18641538bee195c8958188807300dc0b682b902a2004400a8ce528161a3400c85310e860acc01c83c1083217542e093e71a8e531c19a9299234e016e3a985c4807300dc0b682b902a2004400a8ce528161a3400581710d3a13bc135803902fe19446928e5d0d62083ca528335177a231c44a93ab11e100e60a8826b006e05b415c8011002a3394a05868d0bee00640b88189197e08041178259170e019c1de8d24806f054400c801102da0ae4159800b0d0e1a14a458fdd00b6529401b8c03086600e40bf8643128234cc5c381531d0a31fc861415399da2e740e48818807305b415c92010e66002c01b84fd02a200643438fdd18061a14a45860704d6062401c89b9077a47e4036806704b2251c66640398dae34cc32e93e725c612ea01bc16d05721a1ca52800b1fba054400886852916016c90087330e5e1cac31186070bf6197c00c82b3002a031c135816f0a1a14c427793470c66190431f86f9031221643e88037067e2e1c11785e116da05d412c858d00e200e44ef8c84807306fc4ef8e891aba035c6ad40378b52143419481a9094217542e09319069a43ac16d803707ea0fcc1a9925d0072141c6704039999211fc01c85071a0100e663d81bd043a31f464e94d124cd00de6518e53006e00e41e788ab1bd20ebc1d68d9b02a61e843ce874f0fe2025c1228db083532db40d48e530f0e070c1ea8f2683532db46428cbb037a3cbc67b886319f10546472816d04fe002c05d867d001605b4059815103520ae41e4940b0d1a0acc00d835b07121ff491384bb09f64fcca3d8bb08cfb002c27c81508793002c237815086ff02b4a5241a9857211bc343415191ca05440b682b9001619f405983c928161a34159837f036e19a40d4827b0f7e02ec0b885310d5e32fc9c98efe835305440b682b9001619f405983c928161a34159837f036e19a40d4853108324f9ca0985c11a8e14248d383352c6a1d4e39b8cd48a1306dc65f441982da002c13d82b91fca34921e4c0bb19c90dfe005816d0cfa19a40a882b3057230eca05868d11ca0dfc13d87bf0a621d0c1e48cbf1cae19442ea8d248793002c0b682b3057219f40a88c3b11ca0dfca05868d0cd21efc28694a50df2214c3e181710d5e56c419a9393177a4f84b119603120a159c468437f82a205b415c867d1876502c346800b0cd20acc05980c703521434298837f0e8615fc19f91ed066a2d6434e95b10ea608041288253294a) (q (ReplayFast.packedGroup 6 0x25244b7416382c602348e8820e8213034c08442799e5e09e47e54ac98b12135c2148ba515922dec0888b7721fd304e8bc8470964b3d9cb1d8f5a953b2a74a8147d38dda1f4c60943718afe3254ab5418786e2061a57dd5dd22f257624fdd44712b92666a09837e85ab2bec51f89fb1332583459282d514f1332e6528e5d0bc9332613d96268427084c4724cc5a5fe00aca56805308d2019c97a43c9995a0b341e48a429977210c9274cada9d601aca084ca1805602f257bc0a30aee2bda40fc5f9103d128e25182e0993b14b4b174c9985f6255264bc0b30176006c4218672992b0b345214c8590a2401c6424c89a95a11a2642c9e90ae2253c989899693d34b5c4f48a6493a327442b8856313092926524846894c7144c5314c7f8cd21b9a63eca610ade299250cd5b526bd281e5038a1887530ea450b8bc292bb41dc6078e94923f247c4ae935e98f70e3c9db4c0f80d2079c8e24bfb8ade2bd24a4d1bd1291050661f8c0502820b825f5c6fd1aca1bea2a4cd6b0a9230125dac56f26a92eae8f8962c974f01441c1954c9717552c48b4b8789f22c120ddc06d03752de64dc837e96db49242e084530aa92c3e334958f2b612c1eb1a8b071a320f6c7c44b0787ce0f3468d4b0593123b6257bca93277e575a521cde302c61792509c0bb12f5236e5218a1311b5290e7c48d1907b23e2a509c3e50796346a500ca01060a0bfc5214a0194020bec5094aef89ae155a4a8ccab12a23892434c12110d107de77a8e7b03ee360a572c06d232a4ce2571d5891625299e58985631649279e03692fc8fa7279c53344e189c2288c3e94abb8bea3b243294ab98dae1b541b64a758dca507250dc71d237128562fa8fba8233085408c8734941b004c00c95510861280ea2d821086e328341b88b0e86eb285417d82ff14050dc61b8837515ed28361b9837515c52816398871693c715dc98d49df8dd61bb447c49dd9142305445249b38bfa4c0a4bdcff52c39257e77d8f2103ea361a349cf991df21a4c7d14951879e389a49ac56d15c924beac988ca909330fc42482e09247579446b48db9a3e0f3c7c948d1878a10321a3c2df27260d1a44cd3e10035225ea748f849127453c1a3486fa0f2155a431cb0d1c6e2c7a2f4cafb165e2cc42f48b12906725ec17889e2905b038440cc3132521204647e8c1512191feea4b820e8fa32c140c88d8c8f571cb438e872b00be508446d43438d0e0d0a3d3c92f136625423cac995164229d4ad58a3a8f0f2aec89847538c2a1a0a3a7cfd91f86352233ec267274248dc87245459b7e3d1c1438eb888cb54ac232446d8d0a22ba212ccd919bd106620c842507ca0fac793442599fa0f7467b44199b2e33fa1fac15f0ee20fcc38f8a410e92351402e43f3823e048416190ed0d290fa605780b504f62f1437343df8bca177c04883c9891e12fa1d7c66b16610eb696d839b8d7e33521c4c4f925ed036611880d8843b1ff44378153843a054c1f783e307d2349a1bfd02922b248b490e4343a8161a32186c1a7112509e61f083d51e4908760a9821d07ca0f7469f421d9a5a0fac7d941a99a5a3a1c0e48f2c82df005c1d2415989fa1ccc30f405b837232fa01cc86d0a1100be0058039057200bc3a0805b017214ac5f1916d015e05640b7819911221e5433a8c8882df002c017803900b60ae405c852b02b22f8c8b6823321de002c017803900b61d0415c80b90a5602d40ac916d0b122f8c119827d015e057c08d813d22fa16ac80c85e102de44a450b88b311c905be3828a471b3e1534235415985722f8c8b6823327522c1482f801922062b4c88f908f04b1016e00580390e820ae4017805b02be160c8b68be3046602d40b781590332097c662811b0bc250642368a0d035229720acc0b5275205620b7c00b00720ae402d916d005e02bc05a821d2752099c8e9825f02de438c340421d801602d401c802f00b60ae45f1916d0466160c0af874102b2097c08d813d21d2082419381a981d233142a2416f8a4a1d043828be322da160c0af811b027a45f487486e704123314af085e10a9e136a0acc2b917c645b40af905f05021b7c58e8c31223e42fa02dc00b005e016605c852a8073002c0178035817214ba017c00b005e0ae43a0904d29ba1c5c50886d3017223dc01a8613182215f42ce95e8806b00bc15c92390d024132017c00b00b200bc0ac80350716291201ac05900b600d4005815901720e941ae835b06be28444a3803911ca1ff4aa48b77259e2b245ea415984fe016e0058059007200bc02d86ab0735016e00580b913de016401c9323275245ea017c05b04fe002c02c8159007237449d4802f02be160ca269095091e211c9f3816e805f002c02c80b9275227bc01c80b9277a02d40178ad7015a257a0acc0b9073d00e602c800b00720564343861507162c120acc03900b7002c50884bb128e23941098f748073239400580590d0e184405c89ef0efa1edc02d85890c2a2d64abb838b1b1a07ec15980af249a0d0c342865f035200e46cc821d17fe09e411b864312823a2c0ac8cff1e720f5479842798172088e4f78ccc843b162487f8553023506a6abb858913de211c227954902362ddc07b8ac9098e333411b8d61114a22844ee88ac82b30724676405b80b21a1c308800b017227bc3be86150d0a41f402d81a9068205620d4c00b0566) (ReplayFast.packedGroup 6 0x33321ddc15927521bdc1ce891b151e0eec4428726877702b40ac839d06260eec1b793a912361bcc37c88531012350c4d1871d13a24d7a1ddd3a90f290c4e1ce81592752099c37b80ad0f4e1c7ca23831313f641dc557802b0a761ec435583ba8f631fd426747a9a0ce4f4a3d3c39d2a960e740ac93a9015a14cc37c891b23d6321454b857112b51e5648d8727a4764e349af46cb999a47740c4453b873a05649d480ad0dee095c3428464899f48ec9c691ea88cb14bc4f78f3c877715eca66853a873b05649d482671fba0e7423286f30bde30ec33b95cf0c3e550c395872f0e664d1c1e48e9d09760eec48f446582b24ea43fa80ad1fba0e74232954323d6355426890e72a5511961ce80bb01661bdc5e28464873b05649d486f707260e341ce84cf0e3e417c23784f30be64e3c51082970c83095c301c685197d133e05686fb10ba1f6c0ac93a912363f741c6954323d657744aa84cf21ae2482267cc9912891196342861c85af017c12d925082b302b40ac871f04d2417c16b8c39005e511c83b8aaf1b2a06dc37d88590faa119426795850a85133e0ac826920be30e416b944708ca02b437d88590faa00bc83b8aaf1b2a06dc4fd8cbf099e181cace85438dee0cdc2968ccc899f056482f82d7187200bc134944720ee2abc6ca938d015a48ec8f5894b0e3e1bec42c87d510a6202437b86f5066e25a2232d393066a0b7a19bc6f7116a353447d4313a88e2e2216bc15920be09a438f86f7015a1f8405980bb005e2f141c991ff0c3e1cbc39986f5268e573c64b88d503c60b5c17a8313066e24a41a6cbd5243d0b5e69c929082b31bdc056800b1fba03fc01792e91a561b6cac281591232576c49d938526bd056637d88590faa05641368d4d10f62c8c86e426d8df6214c3e195fe82b34b5c8068a64807f585439593a08017056401f826d0016232437287a705ae276c4bf87b10fca1c9c3e384cf11fe22fc18291b510e2244c066858d11e60d34287945e869b15dc2ab426d807e0564005826b0dca09b4017961d13b61e9c4a487d90f52232426791cb117d09b601f8159141e0c7c15d8e751226063c456403f82b200fc4bf87a7001609ac3ca802f19c24e240f594e90d7e1f4c53c8a3f060a416201fc159001600fc3ca415982b2150c136800b02b203fc01786e504d6587405d96170df611944289007069a246417582e92a2a249a1a6d331120d09b6005815904d606dc13d867f1981056600580ff0c0600fe371826d04d600bc8a2861f0e5e18743728159142609ecad88401136e29741b694c5171a49fc218400b801600fc1a6897f0f4e005c58b8af70a1e2b8a1a6c603007f02cc005c03f069a190405e800b13b625fc3d388ff17165622005cd9500161e52320c34d007e02f4086802f2c2a150e91d93312c46552c9af434d807e150c1a68641127e23244ed87a70f2a1b2c3ec8a3f23961ea44a4c6eb165d1e5618f82bb04ae1e5249fc03f0a860d343209331021a1b2c23289070e4a0bac1749519139d241ea958a1888cb4cc46728a730cde1192365c7431929190632086ca8f2b2ab45078f068c8319dc0058257057619045e646cb98760e34aee4543929226843d389db1192133e57584cf132a261c49f89730dd60c1455f44cf8a861bac36584cf14611b2e87989068a871e5451d8b211ba61b2c18280d30a8526864a4962326625834adc91ea929300fc086802f23fe0a020ebd2a51ce900fe37a803f069a511c0f581b7271a1afc30187a712fe53a43e987a920b2462c53c88630596075c8da89a090c73a9c73281bf19e1180e9c680ad247617a6b1191ea869b1c7457d42d59dce397c0de8ea4807f0b5401f933112925034b1191eb19bd0b5601f86f5162e02ec0868bc5005e0e4c30f872b0e5e1b9c5d68ff5233e07a48ee90eb069900fe16a810d005e2dec05e89890066414437a867f281a2184346850d0dce179c2f4940d26621be401f8853105e2024431860296f7043416a857f0cfe503434686b117610b5616a8b1796f6337a16ac10d0e8600bcaf9852321822c5cb1182d51aab58348f5480b80c6202a6a3cb530aa62fa2139c27323d535161089067199925264b78949031e2482574c6ad288e2ba49f28d41a20608bca4f4ae9a88e30646a0805522062ba269fcd3f0dcd350e35585ef1d22187a6a0c211041e1ab40159090958f3abc56395369a571aac695861a9a7f06247fa4cd999b222b2630cad516a519363268c609a7b241c20e88f29a77112421c8d5e99b7394c8cc8cda9a733a5472c806321c12ab6aab8aac9a5f0bbcac44d2ba5761a123e6c7cd241534a6134895c9a4f40442ee48c184d62302680ce5b1151097e016825e9263212c3429586923324c4174891899fb52c434292c495d72bac4c3856512e52bae2b9856715d533b633b935899d7445c6014ce58a2e2312671ca7105d62632670d6150cee57b258fc8f111fa43e448848cd857623324f5c1b7252a50ba494d0110bc920c61bb88308f8327ac140410982961f0201fc9292b5a2bd45868b1f13ea264c539803f02112b8e9c48ae299bf1e9c16a4cd98a2e22924e7c9cf10fd325635891e6975b4a640dc823d0699218e4318b01031e38dc4f2434d9e060d325bdcb8b015a1be44298809102e2dec5808e370fcd2dee47e8905118e2eb444a4b019602558c4c249498fb2)))) (q (q (ReplayFast.packedGroup 6 0xac025850d1d3e1034afa84932b8d0c6e37b87452a260c6c17a834c8637151c17042d7807e038c05686fb10a6202413686f729661b8ca7d88cd02b21ab431092010bde1b84aa6802b00963a7cafa82f52b8e1fb4a2e92d71c6e2c02136c6f7007e038ca5985f30be21b8ca7d88cd02b21ab42f793cd0c4248048d486d5015a0b5c286850f04da0bd418c831b243e40442c685dd15a2234216bc03f01c61bdca7d88cd007e038c8d480ad0df6214c40494fb296617bc91d81590be61b8c35693cd0daa09b417a87ed216e4b5a136cfc70561056601f80e3296617cc37186f70d5a17bc36a86db29f6056496c802b155e2ba4ac29001015a1bdc01f80e329f61ab4a5986d50bde46a437185f30db6056496c802b1d3e2abc574958504da4ea45f58853101238dc1c682d708760d0484e94c8871b233c4638c2912710b5e37b803f01c653eca5986db0dc61b542f785f302b21ab496c802b155e3504574958527522fac42c87d5279a02b42a1426da5ae233c2c68afd0af62a4a0acc6ad279a23341368ae902b20ac404e80bd005630646a0821484db2e5c906879a81c700fc35680ad06de038c01794b119da212c1cb8391070e324c05e8aaf014609b438f82e122a248ec17a83350672085c899887300ce10bc1c6850d0df6487c3f6839d10a6163496b88090bba157428e88e90fd109b601f80e3005e52c4a2386ad072e0e4450192d92bf607b2071c6f706de00fc056803301c61c7c134905f18720b5c05e8aaf04da0b842f782f5073a0e444f786f910a6202485887ed0b1a4b5c92d84e90abe15c498d8984873b17bc37b923b17160e3637c8853101213a496b87ec85af33f423784f326d909b638f8033155e459474840e38dee00fc01986ad01c61b6c37186d50bde2f142f98cfd013a027c07f93cd15d20ac40acc9612206296421d40e38dee00fc97080e30cee05647ee8fad071a13ccaee80ff26e2311402f824b12c201543a84159919a511c97b86f31a8607545ff805f2206092c21d40e3807e4b8437b80330d5a34ac3428cfd1262280c2039447155e09ec833954b1a82333201fc03f01721bdc05680e304d205d40ac861d0c3e1a74355826d0cee00bc0868a8f005e0af437c885310ba20243ed82d728ea15bc54686b313b2431c86b42d7805e1be442e87db10aa1ba454b8ffd13ca2b84a6a90d684db02b401f80e302ea056430f869d04d21bec4298851107e401c39d8914847b1cec57c4159807e038c0ba82690e3e02e40ac826d0a1a08f437988431b1a2a3c33b82d684db038c01f815903f605d40578269015a09b433b92e9228a0b5c61c882d02be2474b02858d278e1b5c47185a724fa319452042d78fd606bc57295a284db1bdc01f80e302b209a438f80b9005e043412b86f3108636340d7852f1999056637b803f01c605d4057905f04d202e405681590a1a08f49d487a903f619048a2818903c6144c28692d7119e1fb42c682f5252203840858d26847b00fc05780b5187200bc4168387228a07ec2c1874302be425449484b90962078c9cc415986de00fc07180af20be05d413480ad02b21ea437c8853101208f48a2818903c6512c01f81fb0b0602b437c8851200e05d405c92d70e7243142c682f52522038408590110bc2177439784070c3508f637b80e304d2417c0ac87a9275219020acc6f7007e038c0ba8d2b06de02e40568c390df200bc429880903f624742c693c702b213a427284c711c61aca0acd2d7119d038e01f80b90dee02b407185ef02b24ea45aa86f305ae30ec30f86770d3a1cac35589ef0df2214c42e88090fb609b411e896885af0b5c28980ad007e02e40ac93a905ae1bec42e87db073a0e4453d851f240e231a1cec03f02b202b405c82d70df621743ed85332752269c8f58a7f152e481c63e42d786de00fc0ac8267015e038c9d48257016a02e4056839d0eba131c62282d70e9244348d181af0e950e7637c885d0fb62a5c4f2920714c909b637c885d0fb6269c8378a9718fa481c4f2415981c6056461d80ff0cee00ba0acc03f01721bdc0568b8b06de1be442987c30d4213243ae40e38dee00fc05c80ad01c64ea4136954b02b109b60ba8d2a82b31be442e87db07d2056411ec56f151a31f490389d882b34e34527906e81c700fc05c86f702ea34acaa58159007e02e4056861f0e5e038c11e86e50df2214c428883f200e138407f815f04f6297211ed38d0df2216442887d50f7641bcafb823d05d20c14680423d9a9a29da071c6f70dea00fc0ac80ff0172187c14080b5015a1be442988090f861a841ce80e30e56554437389690ad209b411e8a4123ba4a648cf423da1d60c9c11e919e873b1cac37b86b30dea25a20acc03f0172552c0ac93a9073a0e441dd871d26e20b5a1ddc36f007e056413380ad27522d5437c8853101202e41f484e5098e0e7405a80af04ae2f14373829707750fa64f48a96877745143658407197d0e7601f80b90dee1a140ac80ad2752095c2324159807e02e4aa5803f01fe00bc1c38a4507220dbc05c80ad0df2214c3e188090d424b1c136891d278e056407f80ad0dee00fc05c802f070e291437c88530f861a84404836f09ca131c37a83e886271bd465d415987ea477c02f403f862617bc0ac86f3073a0eec01f9532877705649d482570dee0e7413383bb20be14ee29789ef27aa) (q (ReplayFast.packedGroup 6 0x17ac54183730a324c82272c23d00163ffa220c23d09c202a400589ab149505660ac89c0869b21448038853107e145c2c98bdf239242148c382f518662eca11ec23d07421384054952b23d508f6272834d017602cc38f83a109c2099c22080a90df647ac289823d0de6438c76f95cf137619a211ec851200e214c41f823c8a2702a437d8851200e214c41f882f0a261bcc87195cf06122482289d43d0e76275a1a6c3a109ca138422080a90df647ac42c87d5016622242b388eb04ce02ec054871d09a20cdc76d85230699139627083a1015248ec8f544418a3e138413386a5015213942a189250df61c742688853107e31a405980bb08823b6c34b936089cb138428f85130aca15cc05486fb10a620bc63489c706de139228fc51f09c1150e28984e08a3f48ec289c6a509d302a48f544e7815231a2272c9650a46300c4c244e1801603fa249c5350ba1119633294ee883b15f457743f5924a25aa17bc57905ed0fc633a948a84e317dc13843e98ac225b21ddc1991ba10d06269958e866b51dc60442f3873237b2160c6e52ba10afe8e09352855f0f343ad4277810640e2130c2772be905ce2b784e6820b1ba4289921480170eec33783bb001602e401f86fb10a620bc15f400b807e0eec94593a904c2002c27080b30df6214c41f952b055e47ac268857919c636b420b8bb30b26487c16088c680170eec130800b007e1bdc2328173020907766b585a482e709a405d905f0e3e00bc9d48341066a0b845de8201046e07848ae91e72aca445c27b8e9500d640d420a840d20c219fa082c00b04d20eec23280bb01661c7c01f928b0df621448038853107e20bc01791570e760dbc48a90e3020a23544dd833f18fd041600582690776119405d80b304c21bec429882f007e4a2c41f8851200e1cec48a90e322ae0dbc905952b23d60af43cc802f03de0ca426885792b9e0cfc1078bbd05ca00f402a82f5019a01c46c8921f0fda155435d86b9082e2ecc0b981dd0f6645bc1799111024a041219fc1d303c22eccad88417076e2ae215fd28722ad098601f928b083a0fa4272802f0a461d0c368857f0df6214c40b882f10a21ba4b0683f123d61d643678261067e4bb42c6921f057e506c53643e980161074129803f00aa0fa41fa441d8e861bec4298851005e4ea4005849309ca15fc36885231996083c0e9803f251620fc41786e92c1a0fc43ac8bb3083a22dc1318a6c89cb00fc270d28b0df6214c41786e924760fc427093ab28aa2992270d45512f9124e3a1802f001611942bf852319960fa2232c03f07eb1bdc5c58b1e855f1bec428900710a61ba4a9591eb19c6231c9d8893d055e26121f8c971276229821f4c02f0176417c509801913760784a308335041d0eee01f8910874300fc945400ba75202b41d083e9017202cc37b800b07761ba437d885311561a9c1f894572a322224a19856b0df6214c417818f0c0a164c804908305ea112469d9291255a358a1f8c8ed07e2223a1ddc03f07750fa61d083e90df6214c1fa882f0c0a00fc94343f593ca1bdc53790f913a615a49e843e9807e2c341d0803f15ba1b321d0c03f0dee0fa42bf83a087d323f401f83e907ea063c23286bd0d621eda232c6fb10a620bc30283772476566c44443f5807e23e401f8bfb0d990fa61f489e5113e29fc87c43e9807e27844ea856f0d990eee998896f23d627d41788992874302e400586b114bd0e7603385e312a50e5e5e295ce871b01e48b0434d956e18bc57c4345a9fa17920acc02b02b10ce603690ba866f5764601835d2bb908b6116807f024654b2138c27129f10c6e379908b03d2408ca93806d12a50c4e885805e85af050c93f42af860a4b42139c9ff0762282a136c22b24ed00fe37b803f01c602e46e88175296609b40178407080a4254287803f01c637440ba826d296600bc4258ced080e1ab43be82730afa2d646a2427381c602e437b803f02ea52cc13693a9005e33b46e88407109602bc13d877d062509b637b803f01c603fc139826d0172552a139c267016a2d540ba94b3015e374405c871f04e619dc3798edf16be39b45694273a9661a143d495e3228909b601f80ff04ce2d5407180b502ea52cc37b80af1ba202e413682730cee1bcc9de8b5f0742443402f94b905ea0a3c80742738dee00fc07180ff04da02b45aa81750df2214c40494b306de374405c82af0efa0b5c3a28eab0abe13a4318963704e50b5e37b80e3007e05d4a598dd101fe2d5415786850efa101405680b906de1ab42c1873505ae16342ee8115068a306216bc6f910a62024467944b25ad09b605a8175296602bc2c480512aee34ac56988832292046c1178b5304ba3b7c5f4806324890566501805500ca07b2071c03f015a038ca7d94b30bde09b49d481590df621643ea833682b300fc35680e329f646a4a5986db0dc6056413683390abe02b42f7831b05ae15ec9a586fb10a2401c96b95c885af00fc35680e329f646a4a5986db0dc6056413683390abe02b437d8853107e20242f785e728ea4b5c16b8c3721890ce65ac8339042e5904170431b807e038c05686fb10a620fca5986e302b209b435685ef0db6179ca7d8bb12b3a56142af88d503a64d2c16bd2d70c621a62136c159007e038ca5985f30dc61ab42f793cd0dee188490086d529f602b4466826d06365534a8584b305ae) (ReplayFast.packedGroup 6 0x18769f384bb24c253ac2ef89e7021620b2230c6bf1a664b6c4e5846103f623dc18f89ff1f45118696d82570d7e4e6c6f1810b180a0c7c4ff8fa31e46092428541e784fe00bc15d81e70e221c24310861d0d5a1b8412b833da6fa32fa0f3c02f057609fc303827b03ce0cf4a0984bb2a923f7435594470e6a11842bd8e95180a19043f688e48c0f1cbc3868620867b09fc13d802f0576559c383866d0679079e13f827b005e0aec39f95670e0e1f4c1b881e71cba1ab460c8215045e2d4a0f3c73f2ace0dc49f3802f0fca19b412b81e70fda15dca398cad0c0e123c37384bf0a9e2094416cc050f8d1fb64fd87e9863e1f1e73188da83cf1cfc1b886bf25b6079c4e543718d56405a0f3d44728664f9c3e3857728e632b4303848f0dce12fc2a78065104a30140f383708fcb15fc6118c0307911f4e01782bb04fe1cfcab3827b02122624a2383c11a661f4c3568eab20320564a39854911aa17740ef8ca5207a30623e9c02f05761cfc3ec827f04f61c1c3e947d9a26a5664a1947d3939600bc12b92db0d7e511c0db873f0f8e15dc9cd8a43166a20940f38863162a27fc6ac47c7931241444fd9527063e0dc64ff8d591df90426601837081a7237c443810901a6230a288c51111f91ece66d8e6a821322c447088cb1186042444347a79af2320c1e78d768f2b12242438f648ebb102423544e58dae13923adc6bf0b3a2c6c44b40cf893a033a3acceb5090a3af23aac59d0d7e4b6c5628f848e7302a455647278cea1c52392c24913e91b465a991468d9f46bc20746cb83322d5228cc6f104ce14640ca8b548d77099c3788543016615ac5aa46b98d7e1082350c52721591a66032806d09861ff2320c6ad138118c6833908d05bd18be95a801b03362f42302c67b23a5109e82e842686f30b341bc45f38de21cfc38a45f1a7ae2f0a2b7c6f10add179e97484b32a160e44495457180ce436a2a0c36f0a8113262c486ab21d105ce26481728adf1cfc94d454384ce150c28c819116a9150e13385470a8515ae87890cb21920aac03480c48a8f099c5aa80b5015e0bf48784543a88e146628c908d0a3f5694878451985560aa4a5f81f28a2716745ea82131d25139e00a800f002e572c2954433a2f210ca220c59d163612ec22089470a623f82272c6e10dca50e216bd19705ae0fa2270c6eb0ade20c2266c02d295911c63c0927108e10fa62bc83e888832caca348ad6884f061450143f58b0a32248f243a1924a0e821f4c4d110dd0e861fa83e912690de688e89f686e7019c25a88d086db09bc76d433f8e3a569a188c6af041203aa14dc1e12149076637982671d3648dc051933b055606c431e86430c6e0a6c38f81d90ea90bbe057832c8017002c07f410381720032005c66f001a040c00582ef0622143413f8a108623040c005818b150d0bbeada800d0172040c37c885311fa28dc17741038dee0034081833f0172143c19f80b906210cfe02886af005e1d0c80c815f22925332188c02f078e14b43be805103de03e41888d11243235fa081c00d0b1200bc37b833f0e86057c05c84b325921be4429882f287a0cfc006802f09664a7c2c687430206487c4cf830513610cfe00680b9067d0d3632e84010ca90cfe00681fb0df6214c3e186a1146e57fa188c6af0b122d6413f957685df2bc45f98b08801b003407f423d85761f02006c66f0019063620b9340820b12cc2c0838f2542148c87385e50a9a44d4235400d847a1bec4298851107e401c18c869f18d20dbc017800d016602ec082871f04d20c4439d88d513762454ad88ff5067e438c5b3917906d9041611e831918d20dbc017800d020a1bec429882f241600a40c5869f107e1bac44a818d05de0d320c6c6af0b0a137401783c7086e14d438e93e117ca34c40e9828116b20842082c7432036439a006c23d06321bec429882f241631a4014836f107e1abc2f5869f101210dc08283730e3e09a4188853711aa25d480081d30d322ecc35c835511fa138c71b84cd0846063400643738df6214c34f86eb06e6532c1a64373ab3a27441a6d3b1118d041611e831918d20dbc37d88530d5e17ac404893d12fa04144a7871f062214dc4c29535131904164be826302090c4601786af069a09a401784ad096a0c4473c9450869b413c2134319861222aa177c2ef0ac2159c4c642ef963215b44c2423d8bf619bc075818b251631aa075c03f01d62bd40b1c163001600fc07583a10e4a256438f826901fe02b437d885310a2202441f900706320bbc4bc8bdf0e7602cc05d8983047a264218cc0ad0df621448038853107e202407f82690e3e2a545ef873b016602ec54d8aa7047b550476f4163807e03ac11e800b02c603fa11ec5731325058e05483a123d503ae075823d00162a34177897081d7002c270823d01d611040598267017613943fa871f09ba0bbc392872301521bec4298851107e401c18c83c706e631a439d837917be0d344c0816313150dce2918a13137655e4273431989c208f405486fb01d60bbc429882f138e2592075c00b09c202a411e80eb04ce110426e84e506e60f1c38f80bb01661c9439186fb18d2214c4288379107e401c39d8bdf069a2a8c54c816389a23b6a075c37309ca08f427084410176002c291857f142600643fa89bb03c251840758c031406058c18c872f12510dce27080a90016))) (q (ReplayFast.packedGroup 6 0x32fa0f1c02f0aea0ef46928109249104a613f86211875042612b8b530122218a077cb870a562624a23802f021203bc0b789cb2bfa08dc62781b3047e2ef4032806900da086459a89ff21b61e6c1de8d5903ee257c0948d691dee3bf465382ae81df208c286802f01dd0426295850d005e095c0b7882301df2ad446588dd1a5e221a067c27f04f600bc15d80390dde033c389872f0e621cfc90180ef1512325c37395cf003213cc9bc823711aa034c32040ef84fe00e401782bb0dde1c4c39792030e7e09ec4c4919d08c2034e5bc8152819f00bc15d80390a7209fc13d86ef0cea1c3406780b30176438c37395cf0cd213cc26994d901a603bc08489bb0d62078caa4900483c734cc3c083bd0ae211aa084c02f0dde02cc05d90e30dce13cc26986990dde02cc05d90e32b9e00bc373866909e6536408484d31a66106432183bd1a7e109403681e32c1e07a20f1c1bd0a2504266f294231a66190c8cf40ef805e0aec01c827b04fe14e433a870d019e1bbc05980bb21c61b9cae7866901a6536426984f301de23544dd823703c61ac42cc85ab1372490498340ef816602ec87186e709a613c4279802f01de1a642f240ef95a20ef43f440d3805e03bc06988d5200a08dc03592411fa9034e4a180d281df536426984f109e602ec01783c90212583c9ca89b9095e52b44e580ef11aa08dc88c8fd481df27fc18f80ef0c0e177a077cb35168a07a47ca8d4a819f00bc15d870d007219d413f827b0dde511c4c4919d01de033c47b850b0e1237946668237189e2ef2285c02f08c1033e01782bb007209ec13f870d11ca03bc33a86ef288e00bc067858102de095c607907728222e4c37386370a223332067d19d131200bc06789b927ce301404f9425195a2d142478b9307be12fc37388250c6e236c666850b05fe22f2067c02f1a6609cc3218635077a033c65646078b1a181a139c5770a92177472c8f1c81df19d4377919d131200bc13988f701de1a64384cd330c860ef4666857580da491a077c8f702ce27fc4a18ab10aea0c7c7188e7d15063e2c68f9303039203ba139c6750dde46744c4802f11ca09cc2c090450b321a664dc87e88b3334cc3ec878108d509ce8ce8989005e0c7c13983c9195a16641de87c684e72624a2387330aee414483081590fd900e601780390e3e0c7c02f841703b609cc3c1446191c2221c46e88b111960bfcab6430d9c72390c1e78cb4858f45e498c41e7861a22020a8ce7f1a4206fc76140ef8bfe40ba01cc27f0072079c07781510d0200bc15d827b017246741cf93230e06302c0db882c81df00e40f3827f01dd05ae0b5806923f903be01782bb0d0202e416383ad01de2c7413d869908c21c243368d250fca06e4032886380da52da3f2c6811a4a222418f867081df23dc29580ee8d330b1c340802f057609ec23087090cda21c411b85b7036e4294338ce63160d0b1e13d8681005e1afc96d8cd5046e4a642db82df13fe0b1c7d3432f846e4a6410742c79d06072c791403984fe079c4728039065d05be39f901880b7003c0b74039902a1a0401782bb160a2e1c27d87fd244e0b1c01c805b0d3212ec5a9845d042d016e340873f2c1e1f9201cc8150d022e1c58284fb04ae00e434c805a8073095c40a86810ffa2fdc22e8038858f059c56885c708ba0b1a197c27f065d142616f823316290cbe284886303ce0cba1d6c66b0ce22cb2197c52b005e0aec384870f0d0209ec4c494470cda06dc1d68d250b821734924887120324f9c2fc93190dce41441978889997e508c5a9887b84660b7a438c681005e57f2431c27f10c5190618f859d02ce2b144ff86411cfe3e344d98fa490c700bc15d85090a4a1c2438781e70d0209ec27784f70cda4df439a83ad1a4a12ec416d395197d11864cc84608a13079c13f85090d0226241e0837f288e06dc1d647fb863e27fc7d08e7d039a347a1d6c68107591f961ef95248a13079c284827f04f61a0401782bb18061f94398873f0e06325c2ce866d13760dfc18f89ff158a39fc7d281cd1a411f9660180bb0a1209fc13d8681005e0aec389960f0dae303427e81670b3a12ec3998461140608dc6678aca8a1309fc13d8681005e0aec2848c030fca1b5c336908706fe2b14303450984ae1a04a2385088fcb09ec60684fd0b0a12ec23088e48c83381c65b81cd1c99181e44e88b1153e232a19ed18125c9079e19e80b903ce00bc15d827f0c820eec30347d383f6539c60790770216581c9cd4641806609ec383870d249a2d7a19ec1e7005e0aec19e870f0c41181e12b86068c4313e41c483710a5518760318b8e8c3723dc6664607a646142219ec6bf03ce205401782bb04f609fc019833d0d5a181ca238aaf017a06dc051861b17fa1cfc3818cd525b61ff434c92272a922d4c3fd8325293e2c5230dc0330c41181e96284fb0e1a3aaa19ec1e704fe00bc15d8257067a181c39f870d24d2005428446078c0e4bdc35591c68c0f00bc12b839909f612ec39a8cad29be123c30384be867b00bc12b827f03ce0aec30e872f0e1a1c0c30d86e106791876019827f005e0aec30e92f70d562ff4310c7070c124e8230ec81509f61cd4a6f8f288c0f019402d446182a634cc383866c83cf00bc15d827b04fe181c0f380b9249a02bc0f880b502ea1c1c3888e9f0c3e19b4399846127ce239430e8a250fd1) (q (ReplayFast.packedGroup 6 0x1a4c0268bc529660e2c00d81e101ed1a4eabb822f103e4f8c0ba87290c3e03a46a3949682eb207c9f1809f0d262f4437f817481ef48fc07b46939046207c9f1809f00a2066c1c5913715e61a4c96a80f68d27207c9f1809f033647ec37f8051226e208c30f80e10d261d12411c6d5256e1b6440f93e3013e187c0288ad3228e064c0cd923f065a44dc5a9887b01ed207e30f81991105187e1dd81750cf600ba0bac0510d5a066405783bb18322b4c0ba861f016a0e441c5802f0d0a006c4418575118205fc88c91491faa2882408c199257d1fee94e87348fdb0c3c61582b32752419c82d88928d430ad4378802f2a021a842a147e9889e21b49ef91748fcb3e148878dc68fb3187c39586e68fa73d2c7a184ff1e911f1e30a839e8c7b09a458a450984d2142211fc63d047e43220a8c151199906de0db8dca8f7b15449dc47b386aa110c62c8a9100851e5e5e2946a8e7b1e7c893809701b61c9e29a859c8e4b03ec6c047098dde4e1a34cc6ab178a47d4072469383be078402685ab065919c638b86ef0d011906377872685130a243de873c8c434d94a69461b833200fa303c2b5007117e61828e5a8b371bcc38f927904de2d7a2ccc82514b115c627f85071bb9145e3928aa885f70bec52d419b8336064c00d4513959a2a1452d8593215114466838eb1038e3d32285cd51050e359a270c16f1e61136e76985011b550aee01782ba89631cbc6b940cf856a033a230c72f04ae48fc35b821486db1c7c1b6441b9792106a212cd0d0833344c29e8c9e87bf07ec8a9432f8a2e4c2217fc6ab25750b5618f805e841b300410685be858f18ec63b42af80d6018c0348b530812463a03bc0772a7907ae23b84391055078e011803b0c9e01ec707417382de3cea0aec1eb02ba226a0b7cf331b6e13fc6d9415182a205bc0b981bd19b6140c6464173998e140c645416f9ca607240e18d9c82bb0924455412993ca092454b411991720bfc46940cf819e09fc13d87110e1a1c1c01c867b0cf20ae409481192a0e197c0b94119a9c62624a23815d02ce04620aec2570aea2b6c0f19513103d04a6067827b0e221c3415c80390252160c939939b0bbe12c46b58a250b4d04a615c827b019e538c29c827f0e221c3438380390cf619e432f8989288e04a425983ff1cba12e40fb82af02de1fd40ae8ccd03d605420b7c20f0bf2077c58186e70b36136a094c27302de511c4c48128855f095c5b0825d03be2ef20fbd5911e3907ae12488d882a31ecc2818da11b4a323a067c0cf0a7209fc13d87110e1a1c1c01c82b91cc6054440841e3874e318420641518cf619e432f858303d6054451488fd11e2244448a88d9118e0b9c270417391fa23c40b9891082a3398c18f81e302a107ae1fd8b67293a05ba0a8c1150292398c18f8151115607ac6e48d7083d7293c45e876111b1054608a858328e20cbc1d38ccd02de2d140a841e3963a4a649e58575272a508c56d83a7081a2d14163869302a337240a841b79b9237320b7c40d0bb6126456d415d9152229c45084e1113d033e29c827f0e221c3438380390cf619e415c94471312033c094c5f91d21033e067831f288e06dc4c481671cc624340ae83ff025105762068b511c5d04a6a2381290e6a0574822939508c607ac0b789dc82bb410c63081511b923332094c15d0af604a20aec59d17aa0542094c16718c20466a8f8ca2819f262432f80cf16a20f14a4e95ae819f1034259923b1ffe277c47e88f1122220c448a4039805e0aec01c86ef019e1c7c36d831f00be1e0408c871125ba196424b823f231a035208cc02f019e1c7c18f805f082e14e434a87830a061df2077c20904ad036606c8e811e42072469140d9825233d40e68e6881a7054cade837e81a32704108808914b1033e01782bb007209ec13f80cf01a21c4438780b501721bbc8d286e717a6556c2958c3b0dde034c8d280d92b7a4b7411f91ae81b300bc37780b5163a034ca7180d9017246748d286e717a641440ae92dd023208fc8c186c501de11aa0aec78128fe1264a9f8b8d22a9046605c8bd320a2469411b8b1d25ba08fc08c86b08253072c0e78cc28233083c8c186c501df0444a9f40d9a72a03641188c3104ba019c0ae809102522f02069d1a50dce2f4c9bc40d1819e02e413f827b005e0aec01c86ef01a21c4c397873f240623dc8ce91a50dce2f4c9bc94e301a61fea068c02f057600e4067827f04f619d438680d111ca03bc32186ef0172467401794e30fd103be47280b90cea186c05c86ef233a00bc2c181e32b7a0464257947101de1f4c3f441198dde02e48ce85830232078e6998ab30bb503be00c85f701de06220b7cd5905a90466ade811882531e5c85f41198dde4694373865d073a58a2077d1192581034606780b9005e0aec01c86ef04f619d48ce870d04ae15d4a38947f01a24fc469940d1819e00e4017827f234a0aec386825728e215d405c827b01a208dc8f68941035a2c5408c8019207a27fc18f8733085e0f7c47b869281a31bbc373802f0aea51fc983839d01a1033e29c827f04f600bc15d80390dde033c388870f02523d545c3802f288e262429580ef03c607dc4dc85c10b9a492480182af02de2db46948cbf189e19c2157c6ef288e26244dc9003005e4f9c72e86b1058e083c2aa8bab1d2a30120fbc989288e34941de806d0366) (ReplayFast.packedGroup 6 0x12c03b807117e219142a68eb708ee12942d48d90858f0e2c401423980962fc403380b7048622ba05bc401016e285a025c0451d72019c5f88ebd009616c42d68e0d1d76023466b8ea904723ad47fb8401058e0f0c7ea9060847710041b183bc8473018c0328067008a3ae475e85b11c1a2ea46b38cd7011a3aa42d68ebb04723adc11d843708923acc1ae8ff7179a185420383a28477018c0328067008a3ae42d88e0d1752359c0468ea900ee0d5c0f781f903ea3944751823b1d821654966435780c6019403380451d7216c47068ba91ace335c23d807700e252044024239808a3ae42d88e0d011a3aa4031806500ce2ea46b38cd708f60d5c21f82392abe1dbc3ee858f084508e603283b280973af402582391d69108699e8da6871701dc8cd95108473018c1c5404b9d7a08e42108eb706c6121c6b380891d52088410d8ec11d463344025823b1799121e75e8cd7008a3ae423d807700e2121c9ff876c899303ec6f5448780ee5442210c0451d7211ec03b83f31006466c3f184871d5202242108d66890f088410d824319ae22bc7608077008a3ae432f94891d66008c21c835506fa07243e643f380ee011475c8071094a10fc6b38089291a3aa211cc0451d723af423d82391ace02240438ea907e638340228eb9159e1ffa1f9c077008a523475c4239808a3ae475e847b00ee01c403382391b4e04bc3f887ff094a1124759850106b32e8c75d4239808a3ae475e847b00e2019c03282391c1a0d6466b8ea907e611ce41d91971bd50fce03b80451d7201c43ff84a5010a3fdc2248ec129123aca11cc0451d723af45678238876707bc0fc81f51ca22eec751423980ee01c43b193e919ad01de0228eb900ce0f1c03b8ebb07ba0f4475991f71d69029632c8eb680ef01dc03380a517463aca052c0451d72022e1f08cd680ef011416740618472153431986c8808b01c45f880910116023c7548d671c1a335c00f80a51d8201140e4803b1ca20f1c23984871fee48c40308eb522720fcc30a926d22ee3a8c3f4821b1d6e11fc8884061814a3b040488ea919ae022c6b380451fee007c038803b078e0b1a022c0a51d82335c0478e0d0116359c0488ea900e2019c03287630eca466c8bb83b308e6121c75d804500c24fb475983e71d7e18ec3614061878e335c00f8eb522721d641ed84f90066020403b8ebf1d623a8c2648e512446018421b80f901f641f46fe8dea89931f1c30a843717c24a02022ccd7090e3aec00f85c109923ad489c83db00663afc9e184372446011472881ef03ea18549408ea28993121c75d83c725463acc16383e71d7d121e1f283ef07b23acc75f94891d6911ce09284731d7a3aec1f283d91d664dd475a43b387663aec3b29177014a3b0466b808b1ace007c0478e0d01223aa403880630992121c75a84ff1d7a196402080611f5607bc2d5465981f203ec6f5809f24ad187e85a922303de07d42d5ce510a8708ec7514487814a3b040488363090e02442a144c981223adc2648eb511ca150e1ff88ae89930ecc75d876322360294760808f1c1a0244754847f27d6020427f86231d6228bc75e4487a31222ba1d9c08f1c1a0294760847307660ff44724473824a048c75e92551d610ece75a87690f460294760808f1c1a022c6b380911d5201c403183b308fe1d6475b85c124aa168c7588deb06562d321d9c76301023ac492a8ebd0717141c0f98da6814b029475d838b011e3834092808b1ace335c24480911d52029475d83b30f6a466c0e78ebf0812108489c8bcd17e25274a09836504fa4182210d51119ad02961d98eb301223aa41108cd70116359c00f808f1c1a01c41f2949b0ec6029475e8489024a1fc2052c0710122022c6b3808f1c1a0ecc7598cd7003e0f94a4d8bcd0eca45dc7548065014a37ac07d8fab00823a8c0f78bba814b1d948bb876307663acc0488ea90442335c0458d67003e023c7068071084202043f88eb10242369c052847308863adc2a8936f21be03e47d582db1d4511ce022804303ea03e46fe8ea28843018c032848709063ad475b916b0aa216ac83643b381223aa41108cd70116359c00f808f1c1a01c49f68eb5090e0ecc75d83d929361d8c3f8811f024237ac8cb8da687674fb475a848701223aa41108cd70116359c0388403076644448bb8bcd07e7007c7fb8615197a57840f78045086e13e43e343b3811e3834092838b9d7a17046c842dda19e311c86542c58ffe4642136c47900fe1294401915f23360eca0ffc2b92a0200ba0f6c6550cb2126c88c41a582862dda071d02d01c5066e8168429295d064e2af872115824d3a0bac6f1056a150a012c6ef0e25002636d800903324b82004c72d0e3e013421b86ad03de05d48f88009032607f430a820322062ebc5ca8473034a105c25087830e9a4aa43a4868f0842121c01382c52a45002638f817523e2013438e86df0db61b4c36e84370d5a07bc3ec838b25521af43a5819b042e1a3c1258025089e4bbc004877b084204ac136419b8e3e47c43a581ff037a1d220bac6db256e1c7402686ad03320854621843b26fe092a07bc3f30ee10136028861f103e4f8c04f804d26a251c44ab84c9229643f4034806b0f5607b4368404d809a0664569404d82ea1ca440f93e3013e0144026819b071644dc579917905ba4b54625404d903e4f8c04f861f2aee))))) (q (q (q (ReplayFast.packedGroup 6 0x335c75980ab80f602ac05b8171227102de03d80ab004600ec3b287b92b160dec75a8351137102ae01183c707fa00ec75a87650f72562a052c43709ba02941e3838f1d664cf46d380ab08120ff466b8ebf1d6a008cac587df2236141c6208ebd039e3b0474b8ea88157301c81980a797aa3af2052c585014a13e42278ebb1d6e1e2c27985551d7a39646f5853d1202145446f40a58e5e4b94245816d20d1021e2ce8ebc810b0454706407787da2392038d33d1c190186224877310062014911938303de07d472885431d81012e83083c0809311f423d8ec11d2e3af2023c0c70a5a1bc41544021804203746b34045843609da010c0471d7a008470680451d7216c423d807700e20124252880122ee012c021801f19ad012e01081e51c1901260228eb908923acc02480451d72019c21b843f22fe3ada010c02104fa02345e640498a6a01240258deb00c2359c07d8e0d011a02140188bcc810b008429a80490096011c93f80f90dc61b645f893a080c3011c01086e50a6a012c2ab857b0e66012407c943304fa09a413581588097008402480f90c3901260228eb9008e3af423d802100e201246b3804b1c1a023466b8ea9003e02140308da7012650146f580a5010e010475894a70edd024e00f913b0eea1a441228040810f008408582d8810b011c75e8021025604bc0988deb1b4e3ac414e8c3e80c3029c955404b8092359c0228eb9008e3af423d802100ee01c403185b100c23ac40258da7010a3acc0238ebd00ce141c28083591d6902162248c1b13d901860238ebd0e6e178c7604049808a3ae40238ebd08f6008403880630112021c7548e0d0092012c758832b043e3e74239879c8097029c7df4049808a3ae40238ebd010e38342d880891d52335c03b807100ce369c80987a10f4a466c28387cb03c6012c75a80851d662d3c31d8ec0808f008403b80451d7201c40648e0d02f6024c7598cd703c6008c3b187650ed2026c8bb87a3008e37ac02489ed26ae053c6b385a9011241b475485350656036c75880970195012616680491ace0324015802101263acc0308077008a335c0f187630fba3ae429a926f1d6e0d8c649404781263acc03b80450192335c0f187630fba011c0108eb900c602ac07892ad016d01260498eb300ee01140648cd703c61d8c3ee80471c1a008475c806301f619646f58eb7015603c429a926e808f011c6f580f901263acc01080c91c1a05ec03b80451d7201c466b81e300462d043b1876926ae359c04d87a30112053c75485a9065641b47588535286a036c04b8da6808f03e40498eb300420324706817b0dc61b643728077008a3ae4038806519ae078c5a0919b1ace0224030804700923aa415f916b1d463adc23b953c8127024c66b41e58042018c07c80fb171e37aa0bdc12302423ac4065d4351b4d024e0648e0d008a3ae403380630196369c09080931d7616d42818eb506b60ef41fd804b0ed21db43d187cb244a05ec75b8659058d05ee0228eb908ee0fca049c0c91c1a4a8c75a809301bb0224010827d1799032e0108063014e099c06540c981923acc03380651bae3aa40318ba91ace335c0228eb901ba10dc21f93c71d6d037603b95110eca45dc0108065216a488c0f781f51ca23a8c0bd826903c9032603380651bae3aa40318ba91ace335c01086d90dca01dc0228eb900e22fc422490b503de07e472880a1006242ac43583510bf6476a05bc535016d029601086e30db21b9403281ef03ea029205bd26f1d6d029615f8ea28097335c03b9511058d008606e8eb3016e3aec66b80a51ace021c70680451d7216d40448ea9009601dc038806317e208e475a847907163b0411080850a06520c3ff8da7004202043f880c91ca23ac408f809d054637ac42190ab0a9e3baa1c5c0451d7208e475a8479014a359c05b8ebb19ae021c70680891d52012c16294191d610b1604082c48473037475980a51ace0224033835b077a0fec45740dd816e3aec66b80a51ace021c70680451d7216d40448ea9009601dc1b7806103c61db43e5808503d63b0475b83630f022d4431d8414814b0374033804b00ca02947068dd71d52335c03b83b32169053623b8eb681bb012c0228eb9086e10fc2248eb7278e3aca052ccd7003e02dc75d804b00ee011475c85b529361d943b4876d22ee1e8c3e58ce71bd6037475980a5086e10fc0a640a580ee011475c807100c6010c25284770149037666b80b71d76007c03b949b0eda1f2c3b29177008a3ae42da804b00c627b40f580a4816f08e405b8eb50096019c049903b1c19024e6b38cd7003e011475c847900ee01c40a4838b01261dcc3c987a10fee200c12195110ec60d5c75980dd094a339c21b843f074737ac0a6d4011d6d03760228eb908f201c45f785a90b6641b429a83a3087e112c75b85511bd603ec08f814d01ba1fc417c9440874701c4031804323d202921abc4790892129a11cc04b016e01847598089115e01dc20388e480c3335c75a807700e2008c11c803b0ec61db48cd87cb008a3ae40438e0d01123aa423c807700e22fc49dd84a91d6e16a42d18deb023e0204738953d1d623b040308ea284730dbc0228077081e239205bc04b00ce2fc405b8239058f359c04488ae8473019c02592a31d6601dc0228eb900e2112411c8ea919ae0b1c41c8ec1206e3acc0228eb90892) (q (ReplayFast.packedGroup 6 0x383499e8da7008e3aec0648eb90002011c75d85b51c1a02dc0558ebc8003000499e8da7016e3af400080471d76140c75a80ab89322bfa000ceb91c1a02dc75e80ab1d6600cc0238ebb014e0f1c66b800102da03046b3416d8106008486d8055086e115c75b8477094a200c8cd8bd91ca245c410191311d5228b41628eb08003335c75c8e0d016e3af40558eb3008e3aec05383c701f204c46b381111bd6047c4d480010e7a369a098c083003e54443b2876922ee1e8c0218c5b19ce10dc1d1400181f2335c05b8ebd008e3aec75c80a7078e04446f5811f13521e843cf919b224e526c00080db0a6a41ac09840b7808e3aec75c80a7016e03e466b816d03c638320b6c16d0841078e1e385af10521e920b6c0470267140475d40b7808e3aec0558eb30066021c82480b68183021c55784c9111d02ae0238ebb1d7202ac75e85ad08f603047068cd70c9e3b8c3b680f90f9605c441540c181563af40238ebb1d7202dc0108135018102ae01080ab1c1a04e475c80c199ae05b40b240ab86de011c05380ab1b4e050c20684990b4902ae66b8eb9008e3aec2da8083014e0f1c32787690eda1e8c3e5901301f205c425540059d7e0eac66b915f2336544401d8d67000a22bc66088130c5208d487740479d7204cc66b80471d66383404180a7078e193c3b687cb03c605c40558ebd0b620a2a055c0c1015505c60108437089201546b340c182423acc327876d0f96020c28680a7078e008406081e51ace01540b8843709550796327876d0f96020c1e3835701f63ad46f58499027e16920b8c14b010e2624759864f0ed61d5c04180210056436c64981ef23520a0485391711d46093c75440c18c9e1d943dc8763013644bc01180a7078e021c0108bef1116223c5a08d670056015405e8aaf086e02546f580c101b605c484b41e3808e3acc327876d0f961da43d187630136383404180a7078e021c07c8b411ace04446f5811f029e16c475e8b691b4e501447e93bb212d011e70680a7010e101c0f281e31b4e0274660827d1702011a0f1c0a707f23ad423c8cd7080e020c1e381210a0e3af40f1859d0a6a048407c913b0f4650146a78deb0652027c09f80e9213e4e9c7318eb083cb029c1fc8eb508f2101c0198e0d01060f1c0438021017a2abc04a80a3013a37ac6c78da70a0e3af42ce853503ca44ec06d80fb1ace44cc22b8ba483cb335c0f1c7690d220864a888d67115e06968778cc082673ae405383c7010e00840998eb300660fe42038eb5034a0c1c8248ebd0a0e369a0d2ceb919ae01fc07c81151ace007ca88876522ee010c62d84371d6e0d7452291688267335c010807f0c9e1d8c897809b02da0c1c0b381651d7a047409a8133026e11ec6d38deb10323ac404b878f10760c0c462858f01bd05b607c811502d905ee497888682e31f741aa926f06fa0dec3a385eb099638dc132910082db2d046b340a7814e021c47b8eba814f021c295404b814602841ad8bf10095022e019808b108902963ba807b086e0084728932327b60724a448d671d523b0422f8bff04b23f6c10c869081170d6c649902d0501021e0438eb901163aec053816d014a23820acc50102e102960ac8eb5014a0d6c0438eb901163aec05385ad02e327f475e40a599ae021c75c808b1d76029c0ac8eb51d66300c052864f0eda1f2c0f580f082db0fac66b4159811604ae0958eba814f022c75d80871d72029c0ac8eb3180604c466b864f0eda1f2c05281eb1d6e4f5c2e8863b086e3b0423e882a82b3029c0458ebb07f604c2053c08b1d76021c75c8159014e05b41dc81710b6a16b47068aff1d7905c6ada890e82db3aeca818a9d00d63af40f980b6814f412c0538a9d0be105660458ebb02633ad4095c4ff0a063af4055cb691b4d02962da85ad1c1a3af409c84990b3d022e0438eb909ba13e42778eb30156029421b8cd701162fc403f80230c9e1d943b687b90f96562c1bd83811d6a0d441aa84011d6e3afc9eb88390bfa3b047288b730c9642aa055c0871d7204ac21b80aa8257021c75c84f91d66022c26e8cd70046193c3b287b92b160dec75a835501e31e0475b40ab89f23acc01084491ace02e402a40a589f23acc0438eb909ba02ac1e380f11d6a0d4c0958cd700460294327412b89f23acc0788eb5078e008422284490872111c6b38ca500aa383407c81111bd6335c08f808317de008c32793570ec61da404d87a3029e16c475e8b691b4e141462a940505ce409a078c4f91d6623c421c80cba62a3ada055c08704263ae2052cee10ec9021e05580871806029a043c08709de13dc05380a51785021e04380bf804202fa053c59d014d02fe24584c08157021c01089a51d6a13e475d84ff1d7a123c26040a5ab822dda043cbf1014a02ac0658eb515ce12341a0858500422fc43df8c030dae1b8437287172b7a0f14a4e92e9106a021c83580bf1d7a2f5c58d800b137d032e0558ebb0196037627f81a51d79032e0558ebb018f140c6d340b78a02369a055c43709ba2fc427c8cd71d66008c05580b71d6a44e4ac587c90eda544401d8d6700fa2d9475440b787fa123497240ab9d66335c01080ab1c19029621b8021014a383405b8ebb018e0e3c06581711d69032e01084ff20823af2063cbf10f7e300c05184e5018e021e6d38ebb0a02021a064c5031d6902de26e802109f2) (ReplayFast.packedGroup 6 0x45470681111bd6047c00080f90b5200845f88cd7004601ec0a787a1233600ec1e383e522723aec24684bf08c64922021c0271ace045470681111bd6047c01580f900020084021845f010e335c75a85a917e201ec0a787a10f46466c0408e5117b207241ec8ea91d76217c9244081908e117c5f88639040608347548ea30eb250a2021c0271ace045470681111bd6047c07c80010b523ae4041814f0f4a1f2c0218eb508f20b3c254404399ae009c6b381151c1a04446f5811f000216a407c8eb90106053c3d287cb0f42466c2c1802117e2010c5ec8e51107a2fdc038825f115e0fec5a14071886e115c0a684a480870d6c0138d67022a38340888deb023e00042d480f91d72020c0a787a300560f1c04083ed07d63afc75d84f90b864bac426804b27c6029400d4027800203e42d480271d66335c0388e0d00863ae404283c7059e0fac1ad8ebb148a32f2042c0732a2204c43b48ebd0f4655d2021c0851bd601c47068cd7004e3acc0008bf100863aec27c8403249211741cf86110c2e3302021c07301f216a40108043010e3ad41ec95110eca1da48bb87a3029e16bc0918ebd1d62123c62883211d463eac754408787ee31d2021c01f00e62fc421b845d008616fc3ba8ebd0f4616ba042c071007a00042c192f88103160c2f2915525460b3a038c0271d6603e4000810b02ae057c6f5842100e217242ea81331d7901c666b80730b523ae40238ebf010201c423c84771d6a3adc1fd878081033ae466b80730ede1d8c62d95111d6e0f1c3c082ce80e3049c897809b0fe21e3c62a821906060a0c15e831d1d61011e093801f00e60fb405b9511086e10fc3b1876d1d6e026c3e594050a6a45fc23a84a8804f009c0398cd6804f00040238ebb0102369c013836f01f216a40108cd716823ae42ea8e0d00e2404a040c0471d76009c1b7800101f216a4010809d24663af466b8b411d7217547068125029e01c63d0879f233645dca88926b008644e475f8437091a4762023c0811b4e011c66b8deb000216a41f295110ed21e8c6738070808f03e40858e0d008e3ad41e580bf086e11242218eb91d6e335c7718ebd0aa2146a023c10b1c1a02046d3802701f200042d48047086e010c3ba87a3029e048c5c08eb0808f042c706802701f200042d48021008e010c3ba87a3029e04940918ebd1d6212648b58c51145a44c2023c443008e3ada040c02701f200042d485030a023ad475e808102163834809879f22ee010c21b844322d63ada040c499004e03e400085a91bd6049c04b8081086e0212040cdeb012e049c24c8001004e03e42d48081010b010c3b7877501361e8c06d90130a6a0b2470640818886032a023c0f922d6042c75e8e0d1dc6335a000c0a7078e00040238eb30102021407c8087086e11546b380bf804e335c05bd51100e62cf2043c001017e0202042c08100020084042845500a9021666b8d670002020424580471d66029c1e38021010a197c1ff8eb506a602dc26080310316029c1e395110eca45dc03980471d66009c043890317de10dc85a804323b607bc17885fb0d4e4a0475181f503a21eb43c840b780e6008472884c1086e42d40c791da810b029c6b380010102122c05b8085013e37ac0078015014e0f1ca88876522ee01cc0238eb3004e0004040848b00421304060843708a63aa485a804303ea07bc07d8ea3033e383478189768183027c6f580a7078e54443b2917700e6011c7598027000202042458021098210dc85a804303de03ec93281651c1902de04380c0810b0f1c6b395110eca45dc0108e51098210dc85a922303de321c75492650d6d020600080a7010e020404e80851d76102405b80c1818202f205bc0471d66335c0118eb7014e0f1c07c80b71ace54440398443167902de040809d24663af475b800110e604446f585590a7a2412042c0471d66335c01180a7078e02dc0638d670192526c04280aa8193031c6b380210102335c0238eb31d6e0d543b187690fba1e8c0648143026a04ec75e8e0d1bd616bc62c80f9086e0152064c0c71ace021c04080c9016e0004023850d014e104424680c71ace335c75980f9022a383477185a51d7903260159048818f02dc75f80870102011c0538cd71d663adc1aa83c7167e01cc22180f923b617f49028e50816f020466b80471d663adc1aa8001014e0f1c1ff8eb508fe02dc6b3951108861d8c27f87dd1d7a108c247814324b102de75b80a700020ffc75a847f008e3acc010808119ae008c1e380b701f204540888e0d1bd601eca4d8ee3023e1d8c75e87f1091e050c10c806e816f00ac0439049010300040538da7010210241ff80c91d7502066d38eb7010202dc75d40c180623302040c001014e0ff475a847f19ae3afc0238eb3078e141c75e848f010203e40608aff1c19030624780231d6a008403d812127fa49ac06b87630c52026c3f8925504323ac403782f9027e31546f540818002029c1fe8eb508fe3afc1e3802101561d8c88d93eb0c4618a492a8eb1060e38340408b9b1d5102de6d38001010e14042818ebd1d6a123c05b850d1312143c82583c4816f335c2868eb7008e3acc000808701f22cfc6b388730222143c95793cf0e3102ae66b9511115e33048b88d66808f0004053840307ee3aec75a80c7014e00041fb8eb50806037475d40019d72011c75d80010b6a))) (q (ReplayFast.packedGroup 6 0x9fc7ab802f031602940c38ac3159a27348f9817b23c5029648186fd10a620bc4049475157a19bc90540a19a2e070c78b409ba69a345a04bc9eb0009022e1fd8814810f417c8168085813e41da041c083010a35240e48ea0810b073c0e58cd281073cfc68281cd1ce501ee01f94e9073501c64b082b080971cbc9e48b91069501260cc8256808f019411a9452808b04e42e48b768087541c25d403b87ca01ec3fc804a804f116c25e857f073d008629a9030800b00040138005008a3acc0238eb50076369c04e80211d7205c40218cd7009232846b3404398064cf42ee81432179008601080451d66001475d8cd707ca012c0438e0c8043011c75a848d00420ef40238eb5008a0014013800106ca30344c440218eca1ee40238eb5008a3acc0028027000200841e384b307fe335c02a8ebf20e2008c6b3804306a20d8c1db8eb7088641cc1be4043808e3ad41ff803b1b4e02745f880430dca1b648558cc08087011c75a8cd70042009c00084b300aa359c03987690f461d8c246803b1b4e16a499e8e0d19ce37ac9738b971f5208640388ebd0086528c2a98eb680e330fc5a886f31691010e01d8da70002027409d9425004e4b9c00280471d6a0ffc25994650aa900ee0238eb5000a3aec01380010b5200845f88071002e0284051809f1bd600ec0218eb9010602ac3b487a30a02056475e84b30b9201547068ce71acd020e24683ff20c5010e66b8071008e3ad40228eb317e2010c23e8b731d8100ee05180a1002e011c75a80451d66001475d8bf1078e0f741f1803a80e3011475980051d7601c41f28cd680e301c46f5808319ae38340228eb3000a009c00085a90042012c3b487a319ce359c01590db00aa02f41a08d310f81020e0228eb3004e00040108bf101063af42e585c91d7205c466b8049010a359a043c0451d66009c000802117e2193ca888eb91ace1764042d0db20320152038c0711d7a020e002813280e30114002802700022e4c93d8c0d00c302f4018905e8097008ca4d4045808a3ad4023c0050255011666b804527da3ae2022c0471ace01140248437087e032a024c0051d760faca88876d0f961da43d1876522ee01cc01380010b52129423d847d08ee3af47608eb7255a187c6f58ea919ce01247064047800a3aec013802121b6015491384571d72335c03f83eb0096200c8cd8bd91ca245c410188af29121e1a022c35b000a3aec01380010b52008404e809f1b4e37ac09380451ace01549138eb9008e0562025c027244e3ae40108055000a3aec00085a900fe0fac038404788ae3adc23b83c707f6335c75f807f00e21ffc3f88219034a295a022c09d1b4e027c6f5812706b6001475d80010b5200845f88045078e0fec1fb8cd71d7e3ae40399511008e1d8c07d8e0d0a023af409c849916e601bc760821914d5011604e8da7000a056475d403b9d723afc2469062800b0004002804500c200ec759803309f20d6c42292eb0b021aac238403b809600840008cd7008a359c00f8073000a16a45f880831d7217542e0848d1c1a3af4092803b1d6e12041aa8443010a37ac0458dd5012e1fdc126919b0ef2021c3c2409786523adc01384230a6a3a5409e8eb10656441c754408b80e6007c221812500422fc43d0879f0f3a466c8bb8ffb010f49aca948219048a3afc03782af1d51021607d87b2807700040418eb90b823af4002848d00c2012c66b8363005e0214760848900760f9c11d8ebe807700042e08ebd0baa383409280610096008466b80451ace007c039803b113a232c3b182490fe23aa410c8258810b541459c88ae810701840028cd7008611dc0784061809600840138cd7008a359c00f8073000a0f1c1fe83f900763ae4759876d233605c43e5806110723aa459b8ec0809701146b3800519ae07bc0418eb900960f1c1fc90b508923aca025c04b1d6e1e04002404b81063ae40f7800119ae01146b3801f000a16a423b838d00860f1c1f68eb31d7e13e4025808a81070084000800517e212341fe94b7249101160108001004e2fc486d80550d5e01149248eb8808b0004010802700aa160486d80050942011429184f929ed01160008021004e01542c090db19ae2fc40228eb3008611ec75e85c320890116022802b000a0d6c1fc808b102a012caad40458002008401380550b02436c357800519ae2fc48b88203012e24cc7548ea324923af42eb8eb908f6383402180451d660fb427c884d1d7d00160008cd70b522fc475a8083010a3ae4167847900fe010c75984f9010e10dc13684a50c46200c8cd80052a222f646b38e5108ce160430a8bf70d05025e2de85c31265021e0218eb300fe009c00085a9004244cc9758d6706ba544475b876d087e5262042c083010a3acc01392271ace13e401980010b823af42ea8e0d0b9a0e2455780bd089e37ac5498eb701f614f444640858002175470685c11d7a049466b807b0eb23ad42d483cf004600ec3b4919b0a0e1e8c6d38dd517023ac4180916281073ad40008cd701063ae42ea84030b8210247068eb30eb23afc03d80d70c461afc314408380020f1c66b85a908f201fc0218eb3080e001440184a88103212c12c4043804e00042d481710c9e43644154027800216a407c80271ace04540888e0d1bd6047c0218eb301023ae4041814f0f42466c3278cd68103010c75980271ace) (q (ReplayFast.packedGroup 6 0x2abc91b80951bf6371409380df22761dd440280410922048409140f38d0e001c044801701e60cfc0da88ae827f09fc134871f177a0b9404f801b05ba22ba003c269000e04fc15d86f302ae1a1c0b1871f188a028c2f78cbb02c6001c13f81570d0e00fc09f871f057609a43798089005e0fc44428aad086627bc2978d3d1e6d058e003827f02ae1a1c01f813f0e3e0aec1348c45005e02e4a7a84f309de13c422092fb0e5e0f220abc13f000e09fc15d808904d21c7c65f81af02ae02e49154157827e0224003827f197e09a415d828f05be422c9ac940b03de0b8437982610e3e053c8ce815901f204444f7852f02ae2b620acc0eb122d055e29780d2829f1abcabb8ca1042d04fe00382bb04fe029604482690d0a1ea465f40938112180a003c0a50126417c003817904d203cc0cc895c81e709a401794e301124a3a052c143011209a4052933b08d90296049905f000e05e4018808904d21c7c01786310c461bcc63982ab2b6203cc0ec867d274217bc323940b148e3e1c78a8d151b8a3d6c7b38b251bf6088403e8353024e27c2049d05f000e05e404482690e3e0af407c80b9015e363409f8143014a396408a82e1029a18c4150954f16ce27bc2978f6d1ec637e46bf8f111a22370423f812718aa01cc049414d811209a4017933b0d0a27bc2978f112a8a3dfc36587388287050c1348b810945050e14f82a529750296141905f02f209a438f90d10c621bcc62482ab13de14bc05282db1bf238a46888dc10b522cea09fc0b9005e09a4a71808921a1001e0448269005e471417288d51dd6396405c800713de14bc0ae8f10800f03e45de905f01120af40178199228e1a1ca05839f1de63c5468a8d811c5a3d6c7d5801f030e1dcc3bb88af01fe4534003829f0506364c6e2408984d200bc12b923f0112417c10381fd03320b942848687281604ec68a8d811ef204fc0a18e9501f202e41cf8b411eb5050e82f80310322027c074833f00c21afc1d48f8711664b6a09fc26905ca027c82f819100620cb4030935d11a9022613f802f04ae09a491f8575057604fc04481431aea1a1c16f828f05260b940328215013e1b140a680b901760c44ae194c0829b00bc2ba8269247e0aec09f806504ae02243628143042a1abc172809f1aea1a1c16f828f052604ec1cf891701d602d40b495c31a4a058c1df4143857600bc12b82690e3e08040fe81e102860b8404f814d0d0e480434292790066166c34c80bc829b00bc12b820103fa09a40a182e1013e05342ba923f057604fc03286c503c20224046813b03de053c0ab8159073e05c46c6801b085e03ac00e81871f663e3c71e8d891a5a3ef41168fae82e300bc12b820103fa09a40a182e1013e053c2ba82bb027648fc09f808903c2055c0ac839f00ca1b1438f801313124074218816302d20a5c318816d96ce2aea0b4ccd525b61bccae14163802614bc10e4159805e095c2ba813b04d248fc09f8089040207f40f0809f029e055c0a680650d8a02e433495b11d2a03ac98b83a929d21d3c473415782ae16148b38b0e82af055c009832d1311055e76c90a0829f4b1440891fb0c5d053632f940b1fd24b144084143805e15d4134923f057604fc03282570d8a07f41008293051e050c0178575029a19549788656829b444c1cd414384d21c7c34392010c121a141ce86e6827f571c4d6413b8aea48fc0488b530d6e263a09ac57527e1048638f802f0b8e1d1497284bb205605a2081cd6d27520acc7fa817709c902de15a86f104ce02648ce402983fe0c7c331400d801a149c48b400d8a1a04d40068029122202b437c885310b61e643f78103117a02e444a80b7120a2254137871f0a1a13bc27b8c450b721fb446c40b78df2216c3f78853102e02dca138ff117ea23c421e92208207143409a8029122202b437c885b0fde215437483c7017200fc0cc88951156164c5db90b10ada0bc40909085098a4f1418582468053143409a813b0df2214c41f8817105e00341e384dd020604fc615933303a603348ab920b242200a40c5890517ca4c3c21b8162827f143409a813b0df2216c3f7852301722254a8f856d258504ee0548102801b02e446381350a1a2254175813b122200340549521244104ee463889505d604d42b6850d015a41bc01f81990a6504d6291890c826702e407540258cea0092098c131090212247e241319f82120c7eb41259af23d7c7138f651dda3c2c7a88481024a315a095c6d70dca13542b541239bf61c9471641218ae61aa43c8411f823e0fbc1ec8f96823f0f5c69140fba692341a078c06b00c601a409c92b3294103b600a80ec81bb18a49ce40db91220e9206bcf351dae070c69a40cb805e15fc29190c11761032605d8a130032064456f40c7aaaa1ef2060c0ad18d102fe97f8053260a0fd205bc0ad284e0cbc2508417211102ae0d38004814f095428440a59616240c13e827f014a12840558cdd014e1bf4429880928ea577c58440ab9a2230d47ab8a4d07ce504c4dc836520c23dfa053c02f15862b3454291e3182a052c17a80ab05f5029613f8b0b1eae3444011802f04fa3dd463c8cdd014a029c5618acd150a09248f18c150a26052c17a80abaae6259a053ccdd0a6a240c37e885310a220248039475161229f48c3859329a63db47be93af14a5029605281991392273451b89c4814b) (ReplayFast.packedGroup 6 0x3d9c68a83d91efe174c2984085912212fa02ec0a9075d003e06980f7018a003c1ad808500ba4a1413380331da1003e1ad808500ba4a141b78267005e003c8fb881526ee27f4036833905620aac32494950ca20ad4aa895cb098e0e944f7852f26b231bc054938b14ce293c5fc8b1280bb4a14133802f0132061c158833900b90316069809d018903de069801501ee03168fb806b0189049e15a852e81ef47dc042835b250a099c0178339056206bc1e0408586b6099c07b8127010a45ca093c12723ee126c1ad87eb0781036e00a801101b64ef2093c35b0e3e4a1400394e102fa558442640f786b6001c13382b5031e1f443e08b0481a7034c00c801704ce0d94009836301ee017c76d83c300da06d403593a700ce00bcabd80d304ce0d8c07b805f04522d9a07bc0d306ca004c00b826701ee02645b38edb282608a467440f786c60064133829316ce1c7c125910304fe3a32069c0d300d60ef2069c25101a600bc15a83bd00da001c19140d3a50a099c3c083bd0782017c03580f701a6190c31a89b481ef0ef403581f304a20ad4297878100be0f049428267056213bc32840d5922e32fc071868680bb0eac06a878321ee1e24ae682910e921a5407b82c3024e465402e40f78e3e46fc42780f700b909464dc83c119d20264942826720c218d43218e8f17ae2dfc99d42298de218fc342420da52a08320c0d0cd0301002635680090625081e4f38b7c82cb0c7c41280a682b7417c82d8bbc81cb088c072412d857207fc04b40f181e2122423d8fcc81e33f2423e8fd680e74c342174041889e4baa00fd12923a6007c0208741069e245494c80050c4e071c35f8d168083474c8948741018222bc3a09129028644843698ead04122d742e7804127ba29a48f384f5097633a43aa40418e8244840a18253003e3ab410486d316ba173c02091d322520cec06086d70286149c2e780050e8230bc4c481f502ca03c42ae8bd5038e344a020c59d14360c1a00fd1d322521d0413b80c1003e0cec457401f803e1d0489491d301820d241038cc0803f1d0489491d301820014a728d1504ee58646e2814303de360400f8073115e094c128833b1e9a08a4096802f208e0a0c07c81550082056c3b7847527dd0a0e6c0830720d23e0c36380dd1f0e0fe41fe84890922089a13bd12923a61d041a79299000a5394137c1a711790816102928084db470c0b38aad04ae387a132c069062e4324153411f9a9a20dc3ea883f10f21cea06bc80701ae239408f83d91a064ac2130c6f31606553c00d425f87ca2392086c10d028509562ce90d51f05093e00b87c11ca9093613494e2848f00346034245862a551a11dc71f05a908e614288e4845b52c433f4223853607ea10fc9150cca24420fec1fd13f9087666a92990105086e0dc806d252d08461ff95e6841b08dc94c821083fb12645a8867920a906ee032923482870ae40a1419f8c2a318a0a9c7fd102a054a0a1d0ad2472050c055c9eb015622f20b0c3c1078600640dd4001800239dc0df8d12828748e448a40c18b6e4a641a4403783fa02b437b954b0286030448480b90c36546466c86a3006d03060cf954b02c200fc06080b90c36065413e895d2c45067e286954b02c207f405691eb09be0e4c60684d50c362b1c9c641619222050e2f5869f0016552c060850d015a050c80f818b01724ea43fa80eb1ffe26ec58741438d3e07f484d40c1aa96137c286820d18060bdc04f803309a215e40fe80ad070a0e4c00d80c1121202e40cf80eb032209fc5ed928123d626f43a1814302c24c949cc40c18a1a300c1b780c0841b552c2868c0709bd07f6aa580b903fa22542b3890483fb07f4286820d01820dbc6018a8e841b07f4547850d180650dc2b9948f07324c2a0fec50d2a96300c603836f0726030447741f9856a1f1401c41f5813e2e34085806083d7066414041e583fe19d4a1641e38a4e181a0efc24913e5070628c8174837b077c0de8e0b039638420dec1c1037a38820efce031c020714704414b90fe226c0a588a483b3190c94a41d18dde42ca0e6c7490012095a0d4c57f034b445c339419f89a242e419b418f833253820c3c71d22124cd20bdc73f0a4a181c38b4175856a1aea0b8c02f0c0a1a820b4c56515d9058e2b18b5682af17dcad4414d80322b220a1cc1d069d04fe5e582f282471b747ea4121851a1ea2086c529005d03ce38a82b5056e00e206fc0a90df5029637882b50a8d02560ec81748127070c0024089871e12cc8738523020a12c426890db226a557203ec5d50679001e0448269005e001c03e80b9203a025482f810d051e024a04ac00700fa03a4134901d016a02e438f802f04fe20740c88bdd0fa2135c0a182dd029901f6044807d001e02ec0198031005602540a78c1901d6061c343940b0351025603e800f0176018415d8031011209a429d40938a5e088a03ec02f00fa03fc48b407d800e550403e80ed012609fc04482690e3e3b7c3428095003218c44574095800e01f40769541012609fc044902d17cd024e134871f005e025476d87e080fb001caa0807d20be0aec04a93170125025682f80a50575024e03e905f0576001caa0808904d21c7ca30828f01263114ac0407d83de001caa08535011209a415e827f03320644343940b1a2a3c5403e813f214e08140ef8d81003e03ccad8801b1db2)))) (q (q (ReplayFast.packedGroup 6 0xd407540338d7e1a14a748082800f00bc0848453203200cc003807d204232fa03ec6bf19dd01d60178041004e013401e805b249204242e9827f056a00240078075095e114c1b890190066001c18d940b00f633bc3238cbe80f71bcc95c95eb0ca501d63798041004e013401e805b249209fc15a800f04ce001c03a93470a5d01d601781090bee17d42f786b10d0e2eac6c68e5d041d016e013827f056a00240078d25005e1a1c900803f0d5a2ab412b827880b31214078404d804e002415a8041001e34cc1bf804d00b609fc900802f0e5e1ccc084805919ed016e004800f06fe34cc0208027056a00bc13f92010e5e1ccc0848b9d00b31a1c01f8eab15590136004800f004e0ad4026837f1a6600bc13f803324021a1c09a86ad007e2ab45ce8cf8809b0024007837f1a66009c15a83cf079609fc019802f24021a1c09a86ad007e2ab467f40418e56009c15a8009001e1d9c3a683cd24361a3201ec027056a14c401382b5007a251c3be403d804e0ad40178041007a059c4a3951f009900f60208009001e009c01e8d33056a12ec1bf802f0d0e184c610404d8012003c186403d808200240078d33004e0ad40208009001e00f41bf4041804e0ad4298403d897600ce4428686804f0024007802f23aa2934013807d12a1009e5aa80310012003c52691d5013200cc3d38873007a009c02c84cc804f2d5404c8009001e475452680330f4e01040188873007a01440dd8026808300c443984bb007b174c9248933189900ce019805b00820024007802f23aa02645268b5500b649240848c71009a00f40a48583023617042d480af017203e403a803104ce08148cb852f0de217cc052817521e207bc0c891a504c208fc89e82210f2a049403d8d0919222e7c686407b879e21a46dd405b809a02e4004800f0a562932026c033004f009c017951e804f009c020c009001e47548d78040804f003c004802f004e1bc42f9817b0129010604c8009001e47545268b552492184c59285f318da0172019c009001e29348ea809900ca01b401981bb249252dc25f8009001e29348ea85d30132099c1b88a1d0ade009a019c06d00ca002400791d5098601b40328009001e29348ea8099249252dc25f8009001e29348ea85d30132493405280278d0e502c59240098012003c13380270de600cc2f78041056a0a4414a91a100f618546228843000e589c2798e91009a363418d8270808317bc379826701323114133884309e629147484033804e1bcc004826700820264019809d233a13cc76d404180b6010203dc6db28424cb402f405b856a1a1a020c0270082003c0ab86f304ce0d0c06940418de6099c15a80b7209602642768a890dcd009e0138175004e1a041d6868d0012003c1338041054a0a544218f671a2a32f40624041804e1a041d6800f00823d9c68a83d92ae25512020c009004e1a041d6868d001e099c017829904fe210c8ce8cbd26c602e43fe845d14d2489c3a284af096e118465f40278012009c020805b052a09fc03d405b801e009c004804100ba3d9c68a83d92ae23dfa020c00f056a17cc459809d24d1009e342861529c1002601382b500821a14020805b004e0ad400782670de6035406b9445035e18dc00440d39086034a004c03304ce1a1c237955100122c0c65d40d7856a00bc379828f000e1a1c19c85ef232a197206ac02f04ae003c013805b00820354057826700661bcc15a80d71086001c6c69367204609c206bc2670dba1c7c77480d72889035601986f3056a00bc06a80db160a4bdc05e803f0bde2c0c55681cc81b700cc3798267016613cc1b680d705623ba476d40d78de6099c0d790210c6e443474686e681ab00bc12b4085a386052c18493028083016c007826700821bcc0ab80850d1a210c01995b12ab5034ead8919c810b003c020815700b6009c133808526b200cc0698b87160a1ff405984f3244e075476d40d380664d640ab86f304ce02e405791a5148e0e7c88692b900be44940a7408581520104379805b004e0ad4017940b04ae2ab490185ef0e921aac6644041808213e40208127004d010602d8027056a003c13387fd00820a4c1478121010a02e437086db06c200cc05995b1030a2f140598361244e00bc9b1845d042a001c12d80d4810b02e491395cf206257346cc86e68083003c3fe805b004e0ad4133804105621b4c36a80f7002a006406d80d701720194036808501a503de07b812193de04843308edc824300fc59886bf29d219ac7f540f781722c3c0ac40d78032036c0c480b901a64ad400381e881a7489c017866126c611745b18a6901ae15d404884608083003c3fe802704ce0a5c02081b50032060c06d84f32b9e1b9c818805e8083419c0138121052e00cc00787fd00b60ad4133806900da08c40d5942110863634ad8801b244e1e6c76c8b5f13de01040519531174a00fc6b085a723624b3a02dc27f004f099c04c80270de64cec0d78281295203dc069805b033e183c38485f309cd03de0d786f30132003c13394a901a6067c4f7852f2c163dfa069c26724f2093a013c267004e0aac378946d0ea655c448b80a9006e3dfa013c0270d0a099c069402784ce009c069c6f1055a432ca70402784ce009c14040c587b23dfa013c00704ce432c007802f12c20ce4013825b115d009e459809903d652dc33080270e6a) (q (ReplayFast.packedGroup 6 0x1461828a388017002c488404f8a3a1bf442988092a69004e0ce803e8017002c37d8853105e013c009920b031604ca005c0a90015013e0058013015217ec94580df10a620bc2f592870c01004e18c800b0152034c013804f0dee17ec00989890706009c5d38af304fe0264aa780f68027004c00b8019004e1abc9d4814f13120bbc028813b1381013e00580d3004e099c18c80df10a620fc404882f01521abc2fd86f70d3e17ac8ab920b06de062c34d944701062704027801b01460274082942b120a03440e991f1220633eca2292d7006e38da068c267013a1abc4e093a9004e10ec0688b470aea08c4a22867f078a2184081852c820b099c04e86af0d3e17ac34d8027288e27049d485fb082e2ecc0e9843b01a22d1c2ba823121ee511433f810481071bdc00580a901be214c417920b03164ea418c869f0dd2034c013883f22ae0dbc04189030f5e20243a29513120a041c8008e36820f002c05480df10a620bc905818b275220fc34f83190bd6455c1b7869b01a6009c5254083a7521abc2c084b308d206340414105804e4f5c08187450a5a114420541038966103a07ec5551209030e93f8904817f009c069408996ea11fc0984085815a233a041c98f29e101d62798ed880e33d647a9853d1be9011e699840d11c900d69a7894c804f0e3c0138071066a53fc8ad8527120a131c2698143017201d495e808303a219e4397904b006a09fc04486eb010a011c5388bd52afe223a023c02700e20cd4a7f8527028602e403a92bd071e456c269808303a21cbc01a80891ffe011a044c31f02ce26fc9818a091c65011e03894ff120a16440388527028601d495e94ff120a1584375838f0172020c33c904b04fe02140b380270a72456c26981d10e5e00d4adb831f028e161433486e10dae131c813841708d212b45dc81ad008e32fa042c16717aa547c71d4083804e01c419a94ff0a4e050c05c8075257a0e3c8ad84d30a72020c01a86af0dca235436b872f0e2602ec102939529c60dcc86d821102a1020e48280850b220c7c73181670105021618f8167140e2f54041d51f1c6501d603880b90a4e050ca7f85850b3a0b3439f84b3148501c601389170016244403882470b3a02e4013838f25d21aac67e8fdd0dea06540ce95b11fea0fd41b5827d17aa1dfc373407180e21cbc357810480e30e3c87386e50dba148c1a080b9004e14dc11e8088806b02ec2c295b1137602fa015c79b07d1009e12380b900ea00d4092802b096600d403880b9018601d404281670ee2020c01b8026818716740d54083816602ec20484ef1dbe1674a06818680eb00ac03a827f010502c67038de10a7a3812041c38f2a6e1024a0b4075a5d200ac1c78585027e102427e812b2a6d01c601a802b095a12d41c780bb01664ea415980710f2e10244514071a0fe09149d39265112500d601584b3071e161405c80bb016652c4038803527520acc083818b0322049c04c86690ce6226476f84090b3a50343ad811b1f0646f44df4071a962149c0788174806b059c3a2960f2a3e1dc2015c02b0d5e0e3c2c280351492063c2078527045900d601586af18f6013c2c2838f083e47cc9748035024201d4293807080eb41d420640718b3a02cc133890509de3b6c8db80990e9a0b0c344877f04fe0acc0b38b1b137e3e7c35e877101be17fc07e808310a500d601586af0e3a134482795b28057091c0dd8585005600d4a84843500ce01c401680b900a501c6355838f0b0a0bfc0588cc4805706ec0da802b03120e3c0389075086a103c035867f03e601d48c080b9010a1dc49b395b080eb099c6b693a905660bf499d4071837606d41c7858508d201d439581a9018656cc0c4810304ae02e40b380850cd200440d7805300e2018c1608ca280e31bcc03884e481870e3c03a81bb036a19fc20783c500ce030a0ddc00d068106d619a8527071e105433c817480570e3c2c2802b22b6149c37886dd0dca2f24234872f03a21afa015c02b071e16140da8c7b006a11ac395867f092e553c21a41b58bc6030e05c90da80570e3c20a840f09de41d40618075290e00ac5b98edf0d7d06ae58d826c80e300ac029913f03e60acc03841a9805630920c7c38f0b0a0ff45df418991ea02220c3cbd51c99060e2bd890482fb24dcadf899c82b300bc07f41578de21c520a5cf67038e342a09ad1d511c903ce377873f01e5049e15987ed061e1bcca5d4125856a1aec13382b501e2149c50e4039800e00e2090c00709661bcc133852303522a2485c838f035e1b7420d841e823719fc12a410980822452083d3a90332548207bc67f193903c6420800681d70f7447240dba6524c4408340d78e3e2c740fd40d584d2417c54491a5006208147b440d3805e001c07f40c5899616442a0925a816f1a8c4d840a584264da47874095a70214749da40838ace1eba03ec843182501d61c7846a80bb184c7bf405b89fe377a026c1a70511010601f800704fe00ca01ec6e90f5d00d63558e6080672d542f78677006a186439586f3007a01041db8032808306c433b86cf18d900f633b85ef006a18643958b550de63a3c8d083b7205900d63798b5501320e1c2f78033960640b2013cbd50b3a392a007cdef1dca0b2c7834009815e15aa003c8e5001e002401382b5007a0104026827f00b649242e9807500ba001c01781090066) (ReplayFast.packedGroup 6 0x1761fe8dc280b7122c039405786be01d2029c48d16b5014619a8002809f15a4413404b8ac216ea020c36b141900fe7d085031b9d00f601f8041007a3172020c6250ae100fe02d8c5d0a023f4a01ec4db0a02189c7e840379e3637c429e8f1e806b054c47240038006245a016c0e7120900ae35a8b2c80271344482400b80a229ca001c00b000600d400980d3056600ca009c013017200d400187ed006e00d40098003005a002c01f82b305ae09940154037802600b4025803701a6009c0204037806a1fb400140358016186c00980b90016004c0ac8027007e00d401686f7006e00f4020c3a1015a4e342f4403d8e3a57640ca827d2b621bd48bc4037806a002c009803f0dee00dc07680310dea09a41cb4037801600fc0ca8d28806b002c0098159005a02b433b803507260034601403597aa16748ff8f828027002c30d80d3005a00d40fd800b00264ba49bd8082806b00d40168903015a00dc8f586fb10a61f0c35189b10d164e1201bc02d006e29c451b8a64806f0ba405686fb10a2401c01a802d2bee54544f94013805a240c0568013006e012c59191eb2b7627e201bc013006a00b4005861b015a1bec42c88510faa1eec01b803d0bf2267a01bc0ad0df621643ea89030d4600dc8f5403d9a9a266a01bcd4d2bed004e005861b006e00d4016800b015a1bec429803d008207ec1348723015a57bc08f8013165101060fd89030dd21ebc9c080138e3e034c01f801313860e44482862b01da066a01ec0ad0df6214c0fd8903271a00f405686fb10b21f54af78d4d13f20bc44cb4037806a00b448180ad0dd22c2437d885310b21f5402581fb02fa4b5c9da87af0bda20ca01ac02d0dee037c42d87ef10a6205c40489030006002c05686e901a6186c15980330d7e1fb401a80370f5e01042968f810d9a4b5a020c6f714de0ba453140378026186c34e938d270202549da80c5148a053448240358006034c00582b300661fb401f81950026186c01680df10a6202448186e92c461ebc9c68095276a38dc2718905098e15ec44c809f013a09944374003805a002c001869d0d5600dc05691eb120602e4a9540038006002c01680350abe186c07f938d09d200de005802d0c365894005861b0fe900d62af861b01a603fc06f88530dd2009c2c4857b120a58049c0804f2769000e005861b01a603fc06f885d0fb6214c37b802d0dd2000c01a802712061d148ae891b0f5e4e04b1f80b720ae481c49640358006002c30d802d0dee03fc3a2938d0e6a457438e891b074213a2001c02d006a002c30d81fb0dee000c03389610e8a286c3fd4003805a00d400580b90c3600fc1ef801300ae00b448181fb01f203fc06f8853102e1bdc374874504ae4e3450d87350f5e24143a481a30ea21a3c22689a7241e000c0ed4035801602e4069802d015a1bdc01a8c210d1a4004204877c806b03fc06f88530c3607ec37480b9120620fc06992e90722521420b80350f5e034c974861b0dee1a8c45492e90d6a1ae461040358e461a5c4d7402d815a01040258037006a00b49c6960d00b900b601a804b001601043558581017e034c1c894cd09665424013802d00a6019c4c48434806b002c01f803700960104005806301a619dc0ca80870fea020c01a86670fea02b437d8851200e214c41f853323d6503c0c98b10810702b42674063806e012c020800b01a64d1405685e70f6101763fa91ea806f002c01f804b006e02a4ace86130082020c04280ad01a6004c031938d23d64cdc13f8d8102022abc6fd4037801600fc06980ad0196148c01b827f00b902a6482800b0082012c04280ad01a6004c031938d23d600fc0ca86fb10a6205cb11826920ee033405482f113b240544f240a992e240544be40638e861aac2c0909d072253342598053268617840318378810b00fc0ca80d30e86021491d960d010f148c6754085804e42744e8404b8c36002a020c00b0c3603e400580b901a6012c48280412a164ba420b8597015a1bec4298817010a058c96b4041920a002c05c803f032a034c05686fb10a2401c429881710124e3435991eb010e1d0c0af8037018e02a433b80411cae03442c68e370fce3fba068d44d253e24741fe851b142a3632063c597269d02a657c8b110b2e05a2043c00b015a1bec428900710a620fc07f8a4f04ce1cec084404b801602e401f8195002602b437d8851200e214c41f87c3006a4e3402580ff04ce0104a738a4f23d631f4043858d083a199c0668a2315560b4c4fc4087a69e47bc555404b8e3a002c01f80d3015a1edc025929f0b1a487c17a827f17c5012e0af84b904fe012a041c00b006a4e3401f857701061c7405686fb10a2401c429883f2b3a183430b8613247647acb1180d30026065433382691e0203b483b873b01c6265c62383b71572590c21580c7144e44648ca8bbc806b15dc005871d0d5600d45d880fe806b002c069950b08521aac1c894cd017e00b461292e90aee1c7405686fb10ba1f6c805902d006a233c2c689e301ce24b44ad9207129d00d6005819504fe02b437d885d0fb62144803800b010e291449680a912b6481c39b8034817f00fc00540a992b602b437d885d0fb6435c4964083817e002c30d80b901a6002c01f84d10726439c13e803f015a1bec42d87ef032a09fc9c6952b23d626343fa962320122fb417a8149068d))) (q (q (ReplayFast.packedGroup 6 0x3e4a04ac0d301ea347a03acf8b1a3203a47c4405d821a000a015c0030122020c39f805d02ca433c18f882513ce09a402580310a520adc823871710ce19ec36b808b145200140508097080a303404a858300ea15245578989020601c447892d706ee00aa04ac00300621c7c39f8735020a08141728095155d025e001804b0a5209a4048873f04e61792045c26903ed0176001809101061cfc04591e10132025c052852504fa000c28887051a0e067c7a080f501ce3d0c02e8f46814b000c38b86ef1a0e3d24074825f1e8620547a040978006020c048808b01321cfc29482b7247e15d4077825701922c7439a8f49131201d41e28b6f1e8613fc7a5409180061cfc8578529000d022e041808b03320242045c00301161cfc61690190006020c13e8c2d01f6001404b90cd0dde03cc15b8b8502f60e9c0ec813481230574783408b810642640bb80fb0009020e001873f010614a4a6d4083a0be00bc0038e630006001c39f80830dde1c5c29280f30c82417c017831f03ae018c321823123da2d4ca3c81348107001c017905f1cc600bc003905f063e546a031cd071cea07247834055877607ea025c003000e020c30386ef012e018c02a804b005e09340a588af01c60244053408380c6000c02a804b005e001c126827f0e2a1cfc002814b115e379407140638072417a02ac03900a9015e085816680ab000c13482810062012c0178007049a015437783c300ce029c45740558e3e2d9c336947f26ee01acb0495c28097000c13480550e220a04018871f0e0a012c017800700ae022c04186e720c22a240318135155e4924aa48c048117000c02b867500aa1c4438f826905021c14385802f000e093405c91a50dce022c39a81210c7a2ef403682410245015e00180550e2209a4140870b0e3e015c05c8ff90117160c295405780aa015c34040838dc213bc9d04057800609a4388828100621c14385871f0c26182c8ae86e709d64e8202ac03901160154001805704d20a0438f8681207e1bbc544819e80ab000c045805504d200bc003824d000a1c7c91880830386342407580d31a164da424686810dde51fa045c269050200bc003824d0332185412b815d2462020e679825f1e1101561348281005e001c0b2815a809713e40cf40358006385415a8f0d13ce209418f824d1ade19e40018e15098635bc6548e1b0e22034470e402580061cc40a185850afe161c041800f0e261b5c3788727027e009425080552662547c001814302ce1fd42cb8035179e012c55240358b2e2f3c3b0804b14690096398800f027613ec20a400f80061cc401a87170dae04fc0018731006a1c5c37880830286161c012833529b602cc05d9099250204ac062831f001d00de001814302b900d600184fb0afe009439881d10b0a1cb4278827f027e00d4023880b15aa07cca03814e806b000c2c280830926161c01284f1027e050c12b87070e5a09fc2bf873103a2538413d80b30e4e2b6c03589e727f60b84731815d006d009601c800302a615fc2c280550e6200940a187170dae1bc40458035008e095c0b080a48117000c0a987310afe161402a8025011608e20a9c0030e6200e4338414f8006050c12b8150827f13ec01ac00309fa1ccc60687bf2326050c01a8e5d027e31840a6c27f042d051e0b3947d043a1ad4491413f8006397404187310e66050c38b86d90dde1bc410680b3000a079c0b3880b15aa4fec1928c051cc61d7a02ac003066a12ea01ac00309fa020c39887bf232600d409f871700061bbc3789295008e000c0a18493000a23c46be805522e2080c41280fb177a398a09fc27f006b000c27e8731027e1c4c3778415006904fe00184fd0e6204fc01c94da827f000c27e87bf23261cb439881d1028e01540338047078a0d9c09f8002828f000c27e873103a21cb40a189630aea011c1e28367027f536c13d87070dcd04ee00187130dde00d2099c131169503f600980fc826301a48514105a892047a07fc0850e69003e12b815d001e231a071c10501c603fc6874105820a3452056c0ad277e02fa095c01504ea41ec0bc91c527f5049e213801a824300c4102411f8bbe0d145b740df81be3daa08dc11b1c8239240718cb28237046c07680ff1971046e65780771c8d037e7bb853d1bed008632f80df00061bbc843811b0172008400180df07ee009c32f86ef210e2b548d78a8925b90086010848f0cbe000c06f86ef210e55242d24021a7da197c00180df0dde421c08f80c302420084168858508ba30440b34121a722203a010c021005e197c00180df0dde421ca8f4021823e030c0108121024e038c71f853d1bcd049e64d853d1961047e32f800301be1bbc8439549023e049604f93fa824332dc0718e44823f197c00180df0dde421caa494030fd22ddc07ec08301f9046e1c98c5e81bf245406f8393043d042651e86651471041e2e4808f2b22030a082c0ed1ef1040e245842c82030f1c25340ff87a6239207bc3d111c903d61e788e481db0f5447240e987b22392073c3e111c9038e1ed88e481bf19ac47240d587ce2392069c3cb11c903461f588e481970ec447240c78a6a162a062c53501e902fe2ab8904816f156448240ad8ab62412054c55d120902762a58904812b03a4482408789b22412042c57d1209020e2bc890480eb15dc48240738e3a2412031c5ef01a9) (ReplayFast.packedGroup 6 0x7e00f8033005e007431181b9000a00240118f4f0c4e3d3434081d7009203ea011c6230046126c36340238012341c3118f4301da2e647a3401f8006188c00e80090046050c00f86c713ce127424d87d2803f000c0118143003a188c0dc8005001200ac00f93d70096081c24c85a515fe3d3c7a48f4510ca0474711822b09063d0401d8d068097000c3118023003e4f5c0a1801d0012012c61f86c11be63d147a5853d015202dc36b8a048097008c00f86230012012c0298f491b7214047a54053800600740dc800504564f5c0a189e7064a0f14432811d027a04dc1b280a900e2165c7be8f6f1c56120c01d84188097371c7c285011f01007e0018143003a188c0dc8005001200ac9ad86c1040e007a011c01d0c4606e4002802b00aa14e4029804b01ba101c204809b00b21c9c5be8475092a008c7ae8f7b1ee601fc21c926f0fba1ffc08040238c5a3d847a88f5f00fe008c93787f7233648ba02cc01d0c4606e400291cf0fca1224115862d1b7a3d847a8812f00fe458c8cd864e8097014c01594b50095014e00280091e9e4d6c31380530095015631186be80a7002401594b508023d32025c62327ae001400483f90802014c02580551e9e189c7a64055800a01543138e2d166622ba02ac0551f0d012e025862700ab071c68b404b9f063d6c7b88d151ef2165c22c401f800a560c8e785012aa50076001801f006650fc0028233005604c400e826f115e19e40274033805e012c18f401f803e01b40328009005601546838033000a08c47838063039e4a547a6864309863d0c0768f468067000c017807300da0194004802b00b203ec261803304ae3d1c7a4821303061c2c822405d81da3d0a02ac0030012015433c8f4d00b200141188f07039e341a02cc1a10a210156004802b02623d2c055804f8b26242a019c06d00ca002401584c31a0e03447a3402d81ce3d1a00fc06900da00ac92c8597003b00247a5943f04662942004c00300560bd4004874103fe0d2c1a4808d001e00749eb8133003e00b42cb8033046a04b48e788ba8067000c015800903fe1d0417a834b001e00741a4808d0266007c01688bb0b2e4f5c09691cf092e1b1a016c003005600243a082f506960d24046801d0266007c007961903fe03042cb8c26803f000c0048741005e050c17a834b0a4e007c042802d0dca07d405f402d8006007c03980090e8203fc34e8085005a03e400e800f005e050cb0c802b0a4e240c17a834906960234286828100aa062ca49810b022a09641718ba1017e086411a84c70dae0da4890902d0cbe101c204804f1456138c40687cf2416000c004800f028614343a0802b0065013e001800903fe00749eb8741001e586406082f50a16309c02c812d0a8a0a1c03c8dbb0fe21dbc4f64033809e28ca00fc00300121d0417a8349069602340158f0304b2000c004874105ea0d2c1a4802b20d207fc00e93d7001e586406090370066007c0004033800600243a082f5069201cc00e820918220274001802b00120bd43a08349069600bc0a19069003a4c9c29389892941007e39b87e4803b000c004874105ea0d2401781430a4e0d2c015805d1e0653149938033003a02a43728087050228740cb80bc803b000c004874105ea0d2402f805d005e050c293802b00c2031c39a834b1e06023400f82590412295400e820b040207bc20094c520d207fc81b84090112003c2038c3d023a4c9c060812d044a109406f8d7d00fe089c0df8d56803f000c004802f02861d0417a834b00563c0c01985272242007c76340618006002401781430e820bd41a5802b00ba3c0c019805f0692149c5b5944700c23c1400f909880c3101c3ae401f8006007c004405d80ba0184042405d800600243a082f5069600bc0a1852703ea00ac02e8131016e0186001800900560174098874105ea0d2411a822f0b2e3bc202ec00300121d0417a834b02aa00bc1a4808d00de01741da87d104b1017600180090e820bd41a58349011a096400182f500be002401781430fa2015436c8a75080e448202ac00300121d0417a834906960a041048117182100ce00180090e820bd41a4834b011a0204017400f82e2000a004c00305ea003c3788267000e0aa4155800901e206bc33c852729c248dc01881f3015e3634871806b076e01ea004c003001e099c17a86f10556000c0ba8003000e099c37880330cf60cd40ab872f222a002491b400f9cc6000c17a802b0e3e4a445de905f04d2012c04f823702f200c400d800f0282149c03081f50222044c070805502b6081487487010e162d9c6249179142a01740848c1e80bb0174a2140558006012c33d8054801f000c82f803105ea2ef40bc9291013e012c00791450cf62f149d2871a801f09a4424800305ea2ef411b800520be00c410290a70e3e4a4404f81790036003c398826901061bfc03e8c4916ce012c33c86bf02b600ac02392312086024405081c30e6e3c4a048cc910a06342a041c2f5177a056c949405d800a07146d7400f80060bd45de905f02f200c41029291013e006c38d915d001e044c4c4402b80061cfc041802b05ea025429490470cf61c5c369805d25222ef404f8179006225ec00d8205163a262202ec003012a024404182b7252a00ac02e8a0b000a069c24f409580560174048804b1cc500ae02e802a80eb01d404a8d1b04be)) (q (ReplayFast.packedGroup 6 0x1ca401d872f016613cc0934011800200bc03f802b0821000603f802b0022025c00780d50e52000402b4011805e0ee41db8009004e003c394807f00fa00ec015801100b22a24031801504d61b9c0098727085a13cc05c91410066019411b8035018a0124058806d0396385c70c8d53282a384a036c7270b2e3932032c059001201240de4063805e1cc401581a4802300bc1db8027001e01fc01d872f01722a24ad880110322280c11b81ec80bb00cc0a84057806632fa014c385001200a41e285a116a202ac04a400184360002029c0e700010116064800080833f1c000403d80f6000201dc079000100e602b80008057014c0004029805e0e142798029004e0094056810b171a00ec00fc00f003d00a60178027070a01440149169004e00ac0398045011e4cf400486bf0172022c05481b9007900ae04d80de8053101405c8061005602aa004c00900ba00ba00cc4e102e605bc6da4009801e006400485d501ba0ff404a80f5190206cc36285f70111006603280090a1a05240018061008200642af85870b120214087800f00724a4405e933113be00a43d7808d09961f5c06080ff00da2ed4031408da66216446294019801e0062014c06f01a64dca00cc00100820024001809501ea014c286807101d600e404680350366433400880190bee43dc01487350d3a00042638903007203d481280d9012602f45e3408d8006025403080f50d8a01c48d286548083000400480eb000200240018061012a03d4032805300e2003c01c808d0082028407183a7022a1b140b68001000601840388095016a03d406d86c504fe02bc6c6820f02fe570a071c27b00010286038842f06c62a048bc40418dbe0104071408da3e65084a384041808243da032c00900ca000c07a8095005e003c2f780710d8a0d3404690cd07f207c2032c00100e2039c030400980020024038808100fa1cbc03080db022a0532004c00900e2020403e802381720182004c02300e2020403e80a11206052403289e505da0024586406580e2020403e80e9001e240c0a48c6700e2020403e80a100ca305c4cf406584920ccc3eb9105164e0192050c0010e5e09fc05040e980e2020403e800f1206052458486ed01d228d44f98071010201f49c0885681d301c4040807d00a9011e000804700ae2082070c001008e015c207406581c228e48e6806481af01f42ef4039813200e201ec0670079034607480d701a203dc68d40e99a3a3e440748f9a81af347c0768f92807b06dc053803d1da9027600c801128c6035c11186b1096e027203fc07f000103fe0ef833081f7126404bc025078a219426984fc800f001c04b408b800e022a079c007028d000e079800281af035c00140f9800e248a07ac007254d03c60fe800281df079400140eb83c6000a073c1f90005038e003823a805300a400140e1800e145a06fc00710350376003833c81b7001c0b540d5800e15d2069c0070251033e0038118819b001c91f40c9819e000a063c0070a11030e00389e68183001c50340bf800e280205ec007149d02de00392828157543c00140a9800e2cd2053c007141502960038e628147001c9e540a1a7b2000a04ed39b0005026e3e280028133001c4124095800e4602049c00706e902460038c04811b4b7c0014089a5ba000a043c00716a5020e3c6800281031c4c001407f8e1a000a03ec73f000501ee383800280f31c0c00140738de2000a038c6ef000501be0038a9680db001c5454067800e0c7a032c0071551018e0038aa080c3001c0b3405f800e235a02ec67900050166003825680af1c440014055800e2a92029c70f0005013e29280028097001c2cc4049800e547a01dc00700ad00e60038b82806b001c007824c806709fc000400580d6019c036848f000900c60018527005f00e4000402d804a2054a48402b800e2b4409c8b6e802f003c00b8023800e236200fc003000e1cfc2938025066a009c8ae8a130d6206440f08ccb003d00760038a1e802f22f400b8003066a00748d988770fe6243400182b7122a24448898464803b165c001858d0a4e0074486401f8a12083a00ec003000e009439f956b020e177a00bc87d0b1a164406180cd01b5003e00182b5000100268828520800f000c15c8000800b44b407e400180020014015890c80032d540004005800600040e080030002003c00382670de2002433c800505563d3468381f3039e48fc7834005800600040038679000a05dc01881b10132099c378801721c652a400d8261076e1b3c55d401780060004003867902ae003c00281770e6206c404c82670056005c04f80af01461944326801d213e2eac19c8961017e528412e8425003e073c2c98f12803f000c00080070cf24a3200ec0030002003c015800702ce19e413392172a3e38b401a81cf19550016001800104ce1bc428f40018006008c00f801d0056001482f831f064e1d040ff80c1028a013c00040058006008c002801d219a00b40ff867902ca22ba011c023005b007c48a40238006001400e80090cf206042884005803a060401980091a0e00bc00e800500463d0407d8b530aea3d1c8fb805c8047008c01980091a0e00bc00e80f501ce03547a18f471e9a2d4c32180931e0d008e00480331a0e00b40118f42805b00740dc800500660024683802f01da3d1c5a980fa80472054a09802d1e81) (ReplayFast.packedGroup 5 0x1e000c0028067014a076c00040058e3e000c000c0010089000e0078007006a029403380050002003c01a80a5118e08dc12180d5019a016494c91e116e2000c07782151206277c34e944100de305402a4007801e015c06a80cd009600240528bbd001602dc11786b7010e001c0678d91199d002602b800d001e012c06680d50066171410f80710012000ca3e85a5121a012466780b5015e469cae1400d80b2003c0cc80ef25c20eec05186d500a603ca005c00f20b6031a002c03301b100060008005010600ba002c02f0172001400f800a800b00bc00280130022002c000800d004a020427e941f00e60e1400a80172a050056009800d004a13f41c2800100220204039941f000a002c00a801780d6030c072812500220034000808100e6030c948800a802b005400680010022020436c8073004e002c4058090802b004c006802509fa0e140008011010201cca0f802700a2001400a800b013e006c40584c127f6026404e40058022001407e93d7005e0034208838500b6104a002c0b9002a004400b8499000a127400c811b01f2032c35a8fd91f9a01dc69b40198022003454e4017801609a40ee4015801600040048015002e013c006809500860f0c27c8046802f00542c38013003100560098015002e006627e8029005d005e0278060802b15fc03040138002004436b80310101004600884f30072002c38f803d005e00cc1c283fb001e00d402095b1030a031c0a840118072009427e802f004e014400580010066457401a80bb2aca1ac2005c00f002216a401180110b5200040178051010600340138025002a1c9c00984fd06de005c00580a7017e1a9435a92d310ea20bc32d4017805e00542c680010106005c463801d00be098c02640178022231c31080b92a390056017801100ce029400685a9002e38ba008c0a500ce004400a802f002f14e4013800d002e0ffc82181b6802f0034012800101021b5c27e83f7004200fc7cb401580ce15fc027801501ae005c00c802100561014017402b809e3e5c29c803e8033013c2bf8067002a035c00b8001181a14e4009811f00d2021c00c81b900b900660278001010601d200bc04f00024fb407884d31819005602780090b9214fc0db848d012d00460088015009e00242bf80010bb603ec017802901c1005600880670062002429f8015005200b40684015804a002427e8013012a1c9c04b81b68023004401780b9002e223a008c0010afe013c2f24001805601f403f802f004e00040089043082500460078011005614e40008059006e0062008c011005e0e141ca80b9004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43965 : (runProg 6 (evenMask 217) (s43965,get4 s43965 0) p43965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43965 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z5420,Z1106,Z1106⟩,⟨Z1852,Z6452,Z1852,Z1852⟩,⟨Z2581,Z7398,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4736 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5591,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u7 Z1992 7),(R Z6720 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7537,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z660,(R (R Z4876 u12 12) u76 76),Z660,Z660⟩,⟨(R u63 Z1562 63),(R (R Z5765 u56 56) u120 120),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u43 Z2196 43),(R Z6836 u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3103,Z7671,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z6092,Z1738,Z1738⟩,⟨(R u126 Z2388 126),(R Z6999 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7765 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z5441,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u53 Z1888 53),Z6512,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2612 u122 122),Z7442,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4774 u12 12) u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1385,Z5632,Z1385,Z1385⟩,⟨Z2030,(R Z6771 u68 68),Z2030,Z2030⟩,⟨(R u62 (R u53 Z2780 53) 62),Z7566,(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1602 u127 127),Z5826,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2259,(R Z6853 u68 68),Z2259,Z2259⟩,⟨(R u62 Z3191 62),Z7703,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z917,Z5220,Z917,Z917⟩,⟨Z1760,Z6236,Z1760,Z1760⟩,⟨(R (R Z2450 u107 107) u127 127),Z7204,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3471,Z7792,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3805,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1175 71),Z5509,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1929,Z6580,Z1929,Z1929⟩,⟨Z2648,Z7469,Z2648,Z2648⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4813 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1449,(R (R Z5669 u56 56) u120 120),Z1449,Z1449⟩,⟨(R Z2080 u120 120),(R (R Z6796 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7596 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4966,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,Z5950,Z1650,Z1650⟩,⟨(R Z2316 u61 61),(R Z6878 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7733 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5244 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6308,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2485,(R Z7253 u28 28),Z2485,Z2485⟩,⟨Z3589,Z7820,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3868,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1235,(R (R Z5539 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1965,Z6652,Z1965,Z1965⟩,⟨Z2668,Z7508,Z2668,Z2668⟩⟩,⟨⟨Z628,(R (R Z4842 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1496 u94 94),(R (R Z5714 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2157,(R Z6815 u68 68),Z2157,Z2157⟩,⟨(R u121 Z2961 121),Z7631,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z804,Z4994,Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z6020 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),Z6955,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R Z7749 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z1054,Z5271,Z1054,Z1054⟩,⟨Z1831,Z6376,Z1831,Z1831⟩,⟨Z2504,Z7293,Z2504,Z2504⟩,⟨Z3633,Z7843,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5425,Z1115,Z1115⟩,⟨Z1861,Z6468,Z1861,Z1861⟩,⟨Z2589,Z7409,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4740 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5600,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u7 Z1997 7),(R Z6726 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u53 Z2722 53),Z7547,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4883 u12 12) u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u63 Z1571 63),(R (R Z5771 u56 56) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u43 Z2210 43) u59 59),(R (R Z6840 u28 28) u68 68),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3107,(R Z7689 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z859,Z5036,Z859,Z859⟩,⟨Z1743,Z6180,Z1743,Z1743⟩,⟨(R u126 Z2394 126),Z7014,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1902,Z6528,Z1902,Z1902⟩,⟨Z2623,(R Z7449 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4779 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5640 u56 56) u120 120),Z1389,Z1389⟩,⟨(R Z2055 u56 56),(R Z6782 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z2792 62),(R Z7578 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5844 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2285,(R Z6859 u68 68),Z2285,Z2285⟩,⟨(R u126 Z3195 126),Z7708,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z943 u3 3),Z5227,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1764,Z6252,Z1764,Z1764⟩,⟨Z2454,Z7219,Z2454,Z2454⟩,⟨Z3501,Z7798,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z288,Z3833,Z288,Z288⟩,⟨(R u20 Z1193 20),Z5514,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1937,Z6596,Z1937,Z1937⟩,⟨Z2655,Z7481,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z4824 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1459,Z5685,Z1459,Z1459⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6800 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7607,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z758,Z4971,Z758,Z758⟩,⟨(R Z1654 u94 94),(R Z5972 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2325,(R Z6883 u68 68),Z2325,Z2325⟩,⟨Z3318,(R Z7737 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z982 20),Z5251,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1819,Z6324,Z1819,Z1819⟩,⟨Z2489,Z7258,Z2489,Z2489⟩,⟨Z3602,Z7824,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3876,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5559,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1971,Z6672,Z1971,Z1971⟩,⟨(R u20 Z2675 20),Z7513,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z635,(R (R Z4849 u12 12) u76 76),Z635,Z635⟩,⟨(R u62 Z1509 62),(R (R Z5729 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2162 u10 10),(R (R Z6819 u28 28) u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7639,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z808,Z5002,Z808,Z808⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),Z6973,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z5285,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1835,Z6400,Z1835,Z1835⟩,⟨(R u57 Z2509 57),Z7312,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7850,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u94 94),Z5431,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1868 u68 68),Z6488,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2598,Z7421,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4745 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5609,Z1373,Z1373⟩,⟨(R u71 Z2013 71),(R (R Z6754 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u53 Z2732 53),Z7557,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1581,(R (R Z5780 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u43 Z2244 43),(R (R Z6844 u28 28) u68 68),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3117,(R Z7693 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u90 Z895 90),Z5042,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1750,(R Z6196 u28 28),Z1750,Z1750⟩,⟨(R u63 Z2404 63),Z7175,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,Z7777,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3778,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6548 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2635 u59 59),Z7457,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4801 u12 12) u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1393,Z5655,Z1393,Z1393⟩,⟨Z2061,(R Z6787 u68 68),Z2061,Z2061⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7588 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z725 7),Z4952,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5866 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6864 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3202 126),Z7714,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z961,(R (R Z5232 u56 56) u120 120),Z961,Z961⟩,⟨(R u43 Z1773 43),Z6268,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2463,Z7240,Z2463,Z2463⟩,⟨Z3521,Z7808,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z293,Z3858,Z293,Z293⟩,⟨Z1210,Z5519,Z1210,Z1210⟩,⟨Z1952,Z6616,Z1952,Z1952⟩,⟨Z2659,(R Z7491 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z606,(R (R Z4830 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1470 u61 61),(R (R Z5695 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 Z2115 121),(R Z6804 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7613,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z782,Z4977,Z782,Z782⟩,⟨Z1659,(R Z5988 u68 68),Z1659,Z1659⟩,⟨Z2336,(R Z6907 u28 28),Z2336,Z2336⟩,⟨Z3322,(R Z7741 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5260,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1823,Z6340,Z1823,Z1823⟩,⟨Z2495,Z7265,Z2495,Z2495⟩,⟨Z3611,Z7828,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1975,Z6688,Z1975,Z1975⟩,⟨(R u20 Z2682 20),Z7520,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u62 Z1520 62),(R (R Z5735 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u74 Z2169 74),(R Z6828 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z3048 121),(R Z7649 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5009 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z6056,Z1723,Z1723⟩,⟨(R u62 Z2367 62),Z6988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7757 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z1077,Z5290,Z1077,Z1077⟩,⟨Z1839,(R Z6412 u28 28),Z1839,Z1839⟩,⟨(R u121 Z2541 121),Z7344,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨(R u53 Z1874 53),Z6500,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2607 u122 122),Z7438,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4770 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,Z5625,Z1377,Z1377⟩,⟨(R u71 Z2021 71),(R Z6762 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u53 Z2741 53) u61 61),Z7561,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R u74 Z696 74),Z4922,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1590,(R (R Z5820 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u43 Z2250 43),(R Z6848 u68 68),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3121 u122 122),Z7697,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5054 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1755,Z6212,Z1755,Z1755⟩,⟨Z2429,Z7193,Z2429,Z2429⟩,⟨Z3452,Z7783,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3787,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1169 71),(R (R Z5496 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1925,(R Z6564 u28 28),Z1925,Z1925⟩,⟨Z2644,Z7464,Z2644,Z2644⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4806 u12 12) u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u90 Z1433 90),Z5661,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2074,(R Z6791 u68 68),Z2074,Z2074⟩,⟨(R u63 (R u53 Z2839 53) 63),(R Z7592 u28 28),(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩⟩,⟨⟨(R u71 Z740 71),Z4958,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,Z5918,Z1639,Z1639⟩,⟨Z2304,(R Z6870 u68 68),Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7723,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5239,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1797,Z6292,Z1797,Z1797⟩,⟨(R Z2477 u64 64),(R Z7248 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z7814,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5529 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1960,Z6636,Z1960,Z1960⟩,⟨Z2663,Z7498,Z2663,Z2663⟩⟩,⟨⟨(R Z620 u5 5),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1485,Z5709,Z1485,Z1485⟩,⟨(R u121 Z2128 121),(R Z6810 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z7623,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z794,Z4985,Z794,Z794⟩,⟨(R u1 Z1674 1),(R Z6004 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2345,Z6950,Z2345,Z2345⟩,⟨Z3327,(R Z7745 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z1034,(R (R Z5265 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1827,Z6360,Z1827,Z1827⟩,⟨Z2500,Z7277,Z2500,Z2500⟩,⟨Z3616,Z7832,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3884,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1316 90),(R (R Z5584 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u7 Z1984 7),Z6712,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2700,(R Z7529 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z652,(R (R Z4862 u12 12) u76 76),Z652,Z652⟩,⟨Z1555,(R (R Z5744 u56 56) u120 120),Z1555,Z1555⟩,⟨(R u74 Z2177 74),(R Z6832 u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7656,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,Z6072,Z1731,Z1731⟩,⟨(R u126 Z2380 126),(R Z6994 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7761 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z1088,(R (R Z5304 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1846,Z6428,Z1846,Z1846⟩,⟨(R Z2556 u117 117),(R Z7358 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,Z5421,Z1108,Z1108⟩,⟨Z1855,(R Z6456 u28 28),Z1855,Z1855⟩,⟨Z2582,Z7400,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4737 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5595 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u7 Z1993 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2716 u84 84),Z7538,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z661,(R (R Z4877 u12 12) u76 76),Z661,Z661⟩,⟨Z1564,Z5766,Z1564,Z1564⟩,⟨(R u43 Z2198 43),(R Z6837 u68 68),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3104,Z7682,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z853 65),Z5030,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,Z6100,Z1739,Z1739⟩,⟨(R u126 Z2390 126),Z7001,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z7766 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5456,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1893 u5 5),Z6516,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2613,(R Z7444 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4776 u12 12) u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1386,Z5633,Z1386,Z1386⟩,⟨Z2041,(R Z6779 u68 68),Z2041,Z2041⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7568 u28 28),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1603 u127 127),(R (R Z5829 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2279,(R Z6854 u68 68),Z2279,Z2279⟩,⟨(R u62 Z3192 62),Z7704,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u20 Z919 20),Z5222,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1761,Z6240,Z1761,Z1761⟩,⟨(R Z2451 u127 127),Z7207,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z7793,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3806,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1182,Z5510,Z1182,Z1182⟩,⟨Z1931,Z6584,Z1931,Z1931⟩,⟨Z2649,Z7470,Z2649,Z2649⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4814 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1450,Z5670,Z1450,Z1450⟩,⟨(R Z2081 u120 120),(R Z6797 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7602,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z749 71),Z4967,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R Z5956 u68 68),Z1651,Z1651⟩,⟨(R Z2318 u61 61),(R Z6879 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3306 126),(R Z7734 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u20 Z976 20),Z5247,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6312 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2486,(R Z7254 u28 28),Z2486,Z2486⟩,⟨Z3591,Z7821,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5544,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1966,Z6656,Z1966,Z1966⟩,⟨Z2669,Z7510,Z2669,Z2669⟩⟩,⟨⟨Z629,(R (R Z4843 u12 12) u76 76),Z629,Z629⟩,⟨(R Z1497 u94 94),Z5715,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2159 u10 10),(R Z6816 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2962 121),Z7632,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z805 u76 76),Z4995,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z6024 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z6956,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z1060,Z5272,Z1060,Z1060⟩,⟨Z1832,Z6380,Z1832,Z1832⟩,⟨Z2505,Z7294,Z2505,Z2505⟩,⟨Z3635,Z7844,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,Z5426,Z1118,Z1118⟩,⟨Z1865,Z6472,Z1865,Z1865⟩,⟨Z2590,Z7412,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4741 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5601,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u71 Z2007 71),(R Z6750 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u53 Z2723 53),Z7548,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4884 u12 12) u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u63 Z1572 63),Z5772,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R u43 Z2212 43) u59 59),(R (R Z6841 u28 28) u68 68),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3114,(R Z7690 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z864,Z5037,Z864,Z864⟩,⟨Z1744,Z6184,Z1744,Z1744⟩,⟨Z2396,Z7017,Z2396,Z2396⟩,⟨Z3425,Z7772,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1148 7),(R (R Z5470 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1908,Z6532,Z1908,Z1908⟩,⟨Z2629,(R Z7450 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5644 u56 56) u120 120),Z1390,Z1390⟩,⟨(R Z2056 u56 56),(R (R Z6783 u28 28) u68 68),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z2815 126),Z7581,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4932,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R (R Z5850 u56 56) u120 120),Z1614,Z1614⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6860 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3197 126),Z7709,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z954,Z5228,Z954,Z954⟩,⟨Z1765,(R Z6256 u28 28),Z1765,Z1765⟩,⟨Z2458,Z7220,Z2458,Z2458⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z289,Z3835,Z289,Z289⟩,⟨(R u20 Z1194 20),Z5515,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1940,Z6600,Z1940,Z1940⟩,⟨Z2656,Z7483,Z2656,Z2656⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4826 u12 12) u76 76),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1461,(R (R Z5690 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u57 Z2089 57),(R Z6801 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),Z7608,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z774,Z4973,Z774,Z774⟩,⟨(R Z1655 u94 94),(R Z5976 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2326,Z6903,Z2326,Z2326⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z5255 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1820,Z6328,Z1820,Z1820⟩,⟨Z2490,Z7261,Z2490,Z2490⟩,⟨Z3608,Z7825,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3877,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5561,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1972,Z6676,Z1972,Z1972⟩,⟨(R u20 Z2676 20),Z7515,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z641,(R (R Z4851 u12 12) u76 76),Z641,Z641⟩,⟨(R u62 Z1510 62),Z5730,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2163,(R Z6821 u68 68),Z2163,Z2163⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7641,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z809 u76 76),Z5004,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),Z6978,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5286,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1836,Z6404,Z1836,Z1836⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7322 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3645,Z7851,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),Z5432,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1869 u68 68),Z6489,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2599,Z7423,Z2599,Z2599⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4746 u12 12) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1374,Z5610,Z1374,Z1374⟩,⟨(R u71 Z2016 71),(R Z6756 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u53 Z2735 53),Z7558,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z4892 u12 12) u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1582,(R (R Z5786 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u43 Z2245 43),(R (R Z6845 u28 28) u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3118 u122 122),(R Z7694 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z897,(R (R Z5044 u56 56) u120 120),Z897,Z897⟩,⟨Z1752,Z6200,Z1752,Z1752⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7179,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3445,Z7778,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3780,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1163 71),Z5488,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6552 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2640,Z7458,Z2640,Z2640⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4802 u12 12) u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 Z1421 90),Z5656,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2067,(R Z6788 u68 68),Z2067,Z2067⟩,⟨Z2825,(R Z7589 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z733 71),Z4953,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5874 u68 68),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2294 u76 76),(R Z6865 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3207 126),Z7715,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5233,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1788 u3 3),Z6272,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2469,Z7241,Z2469,Z2469⟩,⟨Z3522,Z7810,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3859,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1222,Z5522,Z1222,Z1222⟩,⟨Z1953,Z6620,Z1953,Z1953⟩,⟨Z2660,Z7494,Z2660,Z2660⟩⟩,⟨⟨Z609,(R (R Z4831 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1471 u61 61),Z5696,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 Z2117 121),(R Z6805 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z7614,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4979,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5992 u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z6935,Z2339,Z2339⟩,⟨Z3323,(R Z7742 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1824,Z6348,Z1824,Z1824⟩,⟨Z2497,Z7267,Z2497,Z2497⟩,⟨Z3613,Z7829,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1976,Z6700,Z1976,Z1976⟩,⟨(R u20 Z2686 20),Z7521,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4857 u12 12) u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1521 u26 26),Z5736,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u74 Z2171 74),(R (R Z6829 u28 28) u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z3059 121),(R Z7650 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z6060,Z1724,Z1724⟩,⟨(R u62 Z2368 62),Z6990,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z7758 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z1078,(R (R Z5295 u56 56) u120 120),Z1078,Z1078⟩,⟨Z1843,Z6416,Z1843,Z1843⟩,⟨(R u121 Z2542 121),(R Z7353 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3738,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1876,Z6504,Z1876,Z1876⟩,⟨(R Z2608 u122 122),Z7439,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4771 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1378,Z5626,Z1378,Z1378⟩,⟨(R u71 Z2022 71),(R Z6764 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u53 Z2744 53) u61 61),Z7562,(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨(R Z702 u94 94),Z4923,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1591,Z5821,Z1591,Z1591⟩,⟨Z2253,(R Z6849 u68 68),Z2253,Z2253⟩,⟨(R Z3123 u122 122),Z7699,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z909,Z5208,Z909,Z909⟩,⟨Z1757,Z6216,Z1757,Z1757⟩,⟨Z2431,Z7199,Z2431,Z2431⟩,⟨Z3454,Z7787,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3789,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1171 71),Z5497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1926,(R Z6568 u28 28),Z1926,Z1926⟩,⟨Z2645,Z7465,Z2645,Z2645⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4808 u12 12) u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5665,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2077 u120 120),(R Z6793 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u53 Z2840 53) 63),(R Z7593 u28 28),(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5926,Z1640,Z1640⟩,⟨Z2306,(R Z6872 u68 68),Z2306,Z2306⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7727,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z969 u67 67),Z5240,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1803,Z6296,Z1803,Z1803⟩,⟨(R Z2478 u64 64),(R Z7249 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z7815,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1232 u120 120),Z5530,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1961,Z6640,Z1961,Z1961⟩,⟨Z2664,Z7499,Z2664,Z2664⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4838 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1487,Z5710,Z1487,Z1487⟩,⟨(R Z2131 u107 107),(R Z6811 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2958 121),Z7625,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z798,(R (R Z4988 u56 56) u120 120),Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z6008 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2346,Z6951,Z2346,Z2346⟩,⟨Z3328,(R Z7746 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u53 Z1038 53),Z5266,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1828,(R Z6364 u28 28),Z1828,Z1828⟩,⟨Z2501,Z7287,Z2501,Z2501⟩,⟨Z3619,Z7834,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5587,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u7 Z1986 7),(R Z6716 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2706,Z7531,Z2706,Z2706⟩⟩,⟨⟨Z654,(R (R Z4863 u12 12) u76 76),Z654,Z654⟩,⟨(R u63 Z1557 63),(R (R Z5750 u56 56) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u74 Z2180 74),(R Z6833 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7658,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z6076,Z1734,Z1734⟩,⟨(R u126 Z2382 126),(R Z6995 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7762 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z1098,(R (R Z5310 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1847,Z6432,Z1847,Z1847⟩,⟨Z2560,(R Z7360 u28 28),Z2560,Z2560⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,Z5423,Z1109,Z1109⟩,⟨Z1856,Z6460,Z1856,Z1856⟩,⟨Z2586,Z7405,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4738 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R u7 Z1995 7),(R Z6723 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7539,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z674 u10 10),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u63 Z1566 63),Z5768,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u43 Z2204 43),(R Z6838 u68 68),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3105,Z7683,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5033 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z6172,Z1740,Z1740⟩,⟨(R u126 Z2391 126),Z7005,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R Z7767 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1898,Z6521,Z1898,Z1898⟩,⟨Z2619,(R Z7445 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4777 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z5635 u56 56) u120 120),Z1387,Z1387⟩,⟨Z2052,(R Z6780 u68 68),Z2052,Z2052⟩,⟨(R u62 Z2789 62),Z7569,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4929,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),(R (R Z5835 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2280,(R Z6856 u68 68),Z2280,Z2280⟩,⟨(R u62 Z3193 62),Z7705,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u20 Z922 20),Z5224,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1762,Z6244,Z1762,Z1762⟩,⟨(R (R Z2452 u107 107) u127 127),Z7216,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3475,Z7794,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3823,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u20 Z1183 20),Z5511,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1935,Z6588,Z1935,Z1935⟩,⟨Z2651,Z7471,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4819 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1455,Z5680,Z1455,Z1455⟩,⟨(R Z2082 u120 120),(R Z6798 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7603,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4968,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R Z5964 u68 68),Z1652,Z1652⟩,⟨(R Z2319 u61 61),(R Z6880 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7735 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u20 Z977 20),Z5248,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6316,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2487,(R Z7255 u28 28),Z2487,Z2487⟩,⟨Z3595,Z7822,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R (R Z5548 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1968,Z6661,Z1968,Z1968⟩,⟨(R u20 Z2670 20),Z7511,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z631,(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),Z631,Z631⟩,⟨(R Z1498 u94 94),Z5725,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2160 u10 10),(R Z6817 u68 68),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2963 121),(R Z7633 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4999 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z6028 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z6957,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z1070 u69 69),(R (R Z5274 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1833,Z6384,Z1833,Z1833⟩,⟨Z2506,Z7298,Z2506,Z2506⟩,⟨Z3641,Z7848,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3712,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1121,(R (R Z5428 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z1866 u68 68),Z6476,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2593,(R Z7413 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4743 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5605 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u71 Z2010 71),(R Z6751 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u53 Z2729 53),Z7551,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z680,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),Z680,Z680⟩,⟨Z1574,(R (R Z5776 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2242,(R (R Z6842 u28 28) u68 68),Z2242,Z2242⟩,⟨Z3115,(R Z7691 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5039 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1746,Z6188,Z1746,Z1746⟩,⟨Z2401,Z7032,Z2401,Z2401⟩,⟨Z3427,Z7773,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1919 u69 69),(R Z6536 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2632,(R Z7451 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4782 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5650 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2057,(R Z6785 u68 68),Z2057,Z2057⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4934 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5854 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6861 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3198 126),Z7710,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z956,Z5229,Z956,Z956⟩,⟨(R u43 Z1767 43),Z6260,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2459,Z7227,Z2459,Z2459⟩,⟨Z3510,Z7801,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z291,Z3840,Z291,Z291⟩,⟨(R u20 Z1199 20),Z5516,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1945,Z6604,Z1945,Z1945⟩,⟨Z2657,Z7486,Z2657,Z2657⟩⟩,⟨⟨Z599,(R (R Z4827 u12 12) u76 76),Z599,Z599⟩,⟨Z1464,Z5691,Z1464,Z1464⟩,⟨(R u57 Z2093 57),(R Z6802 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z7609,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4974,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u94 94),(R Z5980 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2332,Z6905,Z2332,Z2332⟩,⟨Z3320,(R Z7739 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z986 20),Z5256,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1821,Z6332,Z1821,Z1821⟩,⟨Z2491,Z7262,Z2491,Z2491⟩,⟨Z3609,Z7826,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3878,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5563 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1973,Z6680,Z1973,Z1973⟩,⟨Z2680,Z7516,Z2680,Z2680⟩⟩,⟨⟨Z644,(R (R Z4852 u12 12) u76 76),Z644,Z644⟩,⟨(R u62 Z1515 62),Z5732,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2164,(R Z6825 u68 68),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7645 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z810 u76 76),Z5005,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,Z6048,Z1706,Z1706⟩,⟨(R u62 Z2364 62),Z6980,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R Z7755 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5287,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1837,Z6408,Z1837,Z1837⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7324,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,Z7852,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),Z5433,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1870 u68 68),Z6492,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2602,(R Z7434 u28 28),Z2602,Z2602⟩⟩,⟨⟨Z387,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),Z387,Z387⟩,⟨Z1375,Z5611,Z1375,Z1375⟩,⟨(R u71 Z2018 71),(R Z6757 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u53 Z2738 53),Z7559,(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u74 Z689 74),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1584,Z5817,Z1584,Z1584⟩,⟨(R u43 Z2247 43),(R (R Z6846 u28 28) u68 68),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3119 u122 122),(R Z7695 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z899 90),Z5045,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1753,Z6204,Z1753,Z1753⟩,⟨(R u63 Z2411 63),Z7185,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3446,Z7779,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z5491 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6556 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2642,Z7461,Z2642,Z2642⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4803 u12 12) u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u90 Z1424 90),Z5657,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2069,(R Z6789 u68 68),Z2069,Z2069⟩,⟨(R u63 (R u53 Z2836 53) 63),(R Z7590 u28 28),(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩⟩,⟨⟨(R u71 Z736 71),Z4955,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5906,Z1637,Z1637⟩,⟨Z2295,(R Z6867 u68 68),Z2295,Z2295⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7716,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5235,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1792,Z6276,Z1792,Z1792⟩,⟨Z2472,Z7244,Z2472,Z2472⟩,⟨Z3524,Z7812,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3860,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1229 u84 84),Z5524,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1954,Z6628,Z1954,Z1954⟩,⟨Z2661,Z7496,Z2661,Z2661⟩⟩,⟨⟨Z615,(R (R Z4832 u12 12) u76 76),Z615,Z615⟩,⟨(R Z1472 u61 61),(R (R Z5699 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2119 121),(R Z6807 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7615,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z787,Z4980,Z787,Z787⟩,⟨(R u1 Z1666 1),(R Z5996 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2342,Z6948,Z2342,Z2342⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u53 Z1027 53),Z5262,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1825,Z6352,Z1825,Z1825⟩,⟨Z2498,Z7273,Z2498,Z2498⟩,⟨Z3614,Z7830,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3882,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z6704,Z1977,Z1977⟩,⟨Z2694,(R Z7522 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4860 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,(R (R Z5740 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2173,(R Z6830 u68 68),Z2173,Z2173⟩,⟨(R (R Z3069 u107 107) u127 127),Z7652,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z823 1),Z5013,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z6064 u28 28),Z1726,Z1726⟩,⟨Z2370,(R Z6992 u28 28),Z2370,Z2370⟩,⟨Z3376,(R Z7759 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z1079,(R (R Z5300 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1844,Z6420,Z1844,Z1844⟩,⟨(R u121 Z2547 121),(R Z7354 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R u7 Z1135 7),Z5438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u53 Z1879 53),Z6508,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2610 u122 122),Z7440,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4772 u12 12) u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1379,(R (R Z5629 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u71 Z2023 71),(R Z6765 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2772,Z7563,Z2772,Z2772⟩⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨Z1600,Z5823,Z1600,Z1600⟩,⟨Z2254,(R Z6851 u68 68),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7701,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 Z910 90),Z5212,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨(R (R Z2448 u107 107) u127 127),Z7202,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3469,Z7788,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z247,Z3801,Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5500 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1927,Z6572,Z1927,Z1927⟩,⟨Z2646,Z7466,Z2646,Z2646⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1447,Z5666,Z1447,Z1447⟩,⟨Z2078,(R Z6794 u68 68),Z2078,Z2078⟩,⟨(R u63 Z2842 63),(R Z7594 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4963 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z5930,Z1641,Z1641⟩,⟨Z2310,(R Z6874 u68 68),Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7728,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u20 Z971 20),Z5241,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6300,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2481,(R Z7250 u28 28),Z2481,Z2481⟩,⟨Z3575,Z7817,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5534,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1962,Z6644,Z1962,Z1962⟩,⟨Z2665,Z7500,Z2665,Z2665⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4839 u12 12) u76 76),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1490,Z5711,Z1490,Z1490⟩,⟨Z2136,(R Z6813 u68 68),Z2136,Z2136⟩,⟨(R u121 Z2959 121),Z7628,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z799,Z4991,Z799,Z799⟩,⟨(R u65 Z1692 65),(R Z6012 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2347,Z6952,Z2347,Z2347⟩,⟨Z3337,(R Z7747 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z1044 u5 5),Z5269,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1829,Z6368,Z1829,Z1829⟩,⟨Z2502,Z7288,Z2502,Z2502⟩,⟨Z3620,Z7837,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3886,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5588,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u7 Z1987 7),(R Z6717 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2713 u120 120),Z7535,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z655,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),Z655,Z655⟩,⟨Z1558,Z5761,Z1558,Z1558⟩,⟨(R Z2183 u122 122),(R Z6834 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7659,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5018 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨(R u126 Z2384 126),(R Z6996 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z7763 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z1103,Z5418,Z1103,Z1103⟩,⟨Z1849,Z6440,Z1849,Z1849⟩,⟨Z2576,Z7367,Z2576,Z2576⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z1858,Z6464,Z1858,Z1858⟩,⟨Z2587,Z7408,Z2587,Z2587⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4739 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R u7 Z1996 7),(R Z6724 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7544,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4881 u12 12) u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u63 Z1568 63),Z5769,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u43 Z2207 43),(R (R Z6839 u28 28) u68 68),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3106,(R Z7688 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨(R u126 Z2393 126),Z7007,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R Z7768 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1899,Z6524,Z1899,Z1899⟩,⟨Z2620,(R Z7446 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4778 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5638,Z1388,Z1388⟩,⟨(R Z2053 u56 56),(R Z6781 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z2790 62),Z7577,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4930,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R (R Z5840 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2282,(R Z6858 u68 68),Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7707,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z926 20),Z5225,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3500,Z7796,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,⟨(R u20 Z1187 20),Z5513,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1936,Z6592,Z1936,Z1936⟩,⟨Z2652,Z7472,Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1458,(R (R Z5684 u56 56) u120 120),Z1458,Z1458⟩,⟨Z2083,(R Z6799 u68 68),Z2083,Z2083⟩,⟨(R (R Z2876 u120 120) u127 127),Z7605,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z754,Z4969,Z754,Z754⟩,⟨(R Z1653 u94 94),(R Z5968 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2320 u61 61),(R Z6881 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3317,(R Z7736 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z980 20),Z5250,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1818,Z6320,Z1818,Z1818⟩,⟨Z2488,(R Z7256 u28 28),Z2488,Z2488⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5549,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1969,Z6664,Z1969,Z1969⟩,⟨Z2674,(R Z7512 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z632,(R (R Z4847 u12 12) u76 76),Z632,Z632⟩,⟨(R u62 Z1504 62),Z5727,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2161 u10 10),(R Z6818 u68 68),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7634,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z807 u76 76),Z5000,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z6961 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R Z7752 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5275,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1834,Z6392,Z1834,Z1834⟩,⟨Z2507,Z7300,Z2507,Z2507⟩,⟨Z3642,Z7849,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),Z5429,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1867 u68 68),Z6484,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2596,Z7418,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4744 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,Z5606,Z1372,Z1372⟩,⟨(R u71 Z2012 71),(R Z6753 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u53 Z2731 53),Z7553,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z682,(R (R Z4887 u12 12) u76 76),Z682,Z682⟩,⟨Z1580,Z5777,Z1580,Z1580⟩,⟨(R u43 Z2243 43),(R (R Z6843 u28 28) u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3116,(R Z7692 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u20 Z877 20),Z5040,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1749,Z6192,Z1749,Z1749⟩,⟨(R u43 Z2402 43),Z7173,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3441,Z7774,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R Z5485 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6544 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2634 u59 59),Z7456,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4800 u12 12) u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1392,Z5653,Z1392,Z1392⟩,⟨Z2058,(R Z6786 u68 68),Z2058,Z2058⟩,⟨(R u126 Z2818 126),Z7586,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5860 u56 56) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6862 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),Z7713,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z958,Z5230,Z958,Z958⟩,⟨(R u43 Z1770 43),Z6264,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2461,(R Z7238 u28 28),Z2461,Z2461⟩,⟨Z3519,Z7806,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R Z1206 u56 56),(R (R Z5518 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1951,Z6612,Z1951,Z1951⟩,⟨Z2658,Z7490,Z2658,Z2658⟩⟩,⟨⟨Z605,(R (R Z4828 u12 12) u76 76),Z605,Z605⟩,⟨(R Z1469 u61 61),Z5693,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6803 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2947 57),Z7610,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4976 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1658 u94 94),(R Z5984 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2334,Z6906,Z2334,Z2334⟩,⟨Z3321,(R Z7740 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z989 20),Z5258,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1822,Z6337,Z1822,Z1822⟩,⟨Z2493,Z7263,Z2493,Z2493⟩,⟨Z3610,Z7827,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3879,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1274 121),Z5566,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1974,Z6685,Z1974,Z1974⟩,⟨(R u20 Z2681 20),Z7518,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4853 u12 12) u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1516 62),Z5733,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u74 Z2166 74),(R Z6827 u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z3046 121),(R Z7647 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u62 Z2365 62),Z6983,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z7756 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z1076,(R (R Z5289 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1838,(R Z6409 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2535 121),(R Z7343 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),Z5435,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1871,(R Z6496 u28 28),Z1871,Z1871⟩,⟨Z2605,Z7436,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4769 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5614 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u71 Z2019 71),(R Z6759 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u53 Z2740 53) u61 61),Z7560,(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u74 Z691 74),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1585,Z5818,Z1585,Z1585⟩,⟨(R u43 Z2248 43),(R (R Z6847 u28 28) u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3120 u122 122),(R Z7696 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5048 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1754,Z6208,Z1754,Z1754⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7189,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3447,Z7780,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3786,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1167 71),Z5494,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1924,(R Z6560 u28 28),Z1924,Z1924⟩,⟨Z2643,Z7463,Z2643,Z2643⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4805 u12 12) u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1427,(R (R Z5660 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2071,(R Z6790 u68 68),Z2071,Z2071⟩,⟨(R u53 Z2837 53),(R Z7591 u28 28),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R u71 Z739 71),Z4956,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5910,Z1638,Z1638⟩,⟨Z2297,(R Z6868 u68 68),Z2297,Z2297⟩,⟨(R u63 Z3231 63),Z7719,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5237,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1794,Z6284,Z1794,Z1794⟩,⟨(R Z2475 u64 64),Z7245,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z7813,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5527,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1957,Z6632,Z1957,Z1957⟩,⟨Z2662,Z7497,Z2662,Z2662⟩⟩,⟨⟨Z618,(R (R Z4833 u12 12) u76 76),Z618,Z618⟩,⟨Z1484,(R (R Z5705 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u121 Z2126 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z7616,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z788,Z4983,Z788,Z788⟩,⟨(R u1 Z1672 1),(R Z6000 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2344,(R Z6949 u28 28),Z2344,Z2344⟩,⟨Z3326,(R Z7744 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u53 Z1032 53),Z5263,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1826,Z6356,Z1826,Z1826⟩,⟨Z2499,Z7276,Z2499,Z2499⟩,⟨Z3615,Z7831,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5578 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1981 7),Z6708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2695,(R Z7528 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4861 u12 12) u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1554,Z5741,Z1554,Z1554⟩,⟨(R u74 Z2175 74),(R Z6831 u68 68),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3071,Z7653,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z840 65),Z5014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6068,Z1729,Z1729⟩,⟨(R u126 Z2377 126),(R Z6993 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7760 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z1082,Z5301,Z1082,Z1082⟩,⟨Z1845,Z6424,Z1845,Z1845⟩,⟨(R u121 Z2548 121),(R Z7357 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3742,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u53 Z1885 53),Z6509,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2611 u122 122),Z7441,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4773 u12 12) u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1384,Z5630,Z1384,Z1384⟩,⟨Z2024,(R (R Z6769 u28 28) u68 68),Z2024,Z2024⟩,⟨(R u62 (R u53 Z2777 53) 62),Z7564,(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4925,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1601 u127 127),(R (R Z5825 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2256,(R Z6852 u68 68),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7702,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5219 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1759,Z6232,Z1759,Z1759⟩,⟨(R Z2449 u107 107),Z7203,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3470,Z7791,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z267,Z3803,Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R Z5506 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,Z6576,Z1928,Z1928⟩,⟨Z2647,Z7468,Z2647,Z2647⟩⟩,⟨⟨Z493,(R (R Z4811 u12 12) u76 76),Z493,Z493⟩,⟨Z1448,Z5667,Z1448,Z1448⟩,⟨(R Z2079 u120 120),(R Z6795 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7595 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4964,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5934,Z1649,Z1649⟩,⟨Z2313,(R Z6876 u68 68),Z2313,Z2313⟩,⟨(R u126 Z3302 126),Z7732,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u20 Z973 20),Z5242,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1814 u67 67),Z6304,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2482,(R Z7252 u28 28),Z2482,Z2482⟩,⟨Z3579,Z7818,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5537,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1963,Z6648,Z1963,Z1963⟩,⟨Z2666,Z7503,Z2666,Z2666⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4841 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1495 u94 94),Z5712,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2141,(R Z6814 u68 68),Z2141,Z2141⟩,⟨(R u121 Z2960 121),Z7630,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z800,Z4992,Z800,Z800⟩,⟨(R u65 Z1694 65),(R Z6016 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z6953,Z2348,Z2348⟩,⟨Z3339,(R Z7748 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z1051,Z5270,Z1051,Z1051⟩,⟨Z1830,Z6372,Z1830,Z1830⟩,⟨Z2503,Z7289,Z2503,Z2503⟩,⟨Z3632,Z7838,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4734 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5590,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u7 Z1990 7),(R Z6719 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7536,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z656,(R (R Z4866 u12 12) u76 76),Z656,Z656⟩,⟨(R u63 Z1560 63),Z5762,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u43 Z2194 43),(R Z6835 u68 68),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3102,Z7665,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1737,Z6084,Z1737,Z1737⟩,⟨(R u126 Z2386 126),(R Z6997 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z7764 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z1105,Z5419,Z1105,Z1105⟩,⟨Z1850,Z6448,Z1850,Z1850⟩,⟨Z2579,Z7378,Z2579,Z2579⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43965 ok43965)
