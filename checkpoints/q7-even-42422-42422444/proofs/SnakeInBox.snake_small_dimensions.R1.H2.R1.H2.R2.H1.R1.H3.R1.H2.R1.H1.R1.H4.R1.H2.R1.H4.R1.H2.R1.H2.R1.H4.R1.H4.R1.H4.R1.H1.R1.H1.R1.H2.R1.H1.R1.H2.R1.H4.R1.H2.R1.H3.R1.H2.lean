import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s31502 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740897712504843) (lf 90117) (lf 90117)) (node (lf 162730942472230) (lf 954857685043019820) (lf 162730942472230) (lf 162730942472230)) (node (lf 8707854109071898083468) (lf 8191264170624869285896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906480301)) (node (node (lf 1400971) (lf 1053952273028038728) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 8633977051981774651456) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 891803990382395412) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 8634040108973627719756) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 7969930276531855818784) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309863)) (node (node (lf 4228112411) (lf 105559156588584) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 720650709317615624) (lf 48933703852103) (lf 48933703852103)) (lf 15906676933) (lf 3359067))) (node (node (node (lf 1597575) (lf 117656804573224) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 9150611975841031946284) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 936825693675880460) (lf 13893198023) (lf 13893198023)) (lf 16040960177)) (node (node (lf 7527046280383705464964) (lf 1053958868151468039) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322647) (lf 8412679173491640680512) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 936859778536783892) (lf 122609976631495) (lf 122609976631495)) (lf 1941725)) (node (node (lf 963857191810515078) (lf 8412580074508629049372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505183301) (lf 1026937269984641108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 7305793455477668479024) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 2214846493) (lf 116554273030184) (lf 2214846493) (lf 2214846493)) (node (lf 14027399365) (lf 7305586267904576503816) (lf 14027399365) (lf 14027399365)) (lf 15503777959) (lf 3457381))) (node (node (node (lf 13221568645) (lf 1116987273641295883) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 8486403093894271664182) (lf 3288719399) (lf 3288719399)) (node (lf 14027448521) (lf 7453205258689818394636) (lf 14027448521) (lf 14027448521)) (lf 958547)) (node (node (lf 1433735) (lf 126450683035659) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 8486421118188385828936) (lf 1564735) (lf 1564735)) (node (lf 5973401685) (lf 8191102048734865047574) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 1261056276323008520) (lf 9150503880653881835548) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 117111747289221) (lf 9150611998930776129622) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376103969) (lf 7969885260326791331908) (lf 6376103969) (lf 6376103969)) (lf 3227973)) (node (node (lf 1335331) (lf 1117021358502264872) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 7969714090555602108424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136354878750920) (lf 3482023))) (node (node (node (lf 2751602697) (lf 105562176700480) (lf 2751602697) (lf 2751602697)) (node (lf 12819226791) (lf 9150548930943806783542) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 891795194289242132) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 1441187619047702576) (lf 1053952271081750600) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 119311441764553) (lf 7231844337501482516506) (lf 119311441764553) (lf 119311441764553)) (lf 3293463)) (node (node (lf 85837127663781805736230924) (lf 8634103132980131954716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986883) (lf 972859990736568342) (lf 113812943986883) (lf 113812943986883)) (lf 15369789635) (lf 3457357)) (node (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 8191147077034557440008) (lf 130306155323595) (lf 130306155323595)) (lf 1071985919098699946) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 1026906486007955484) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8781623031379431981064) (lf 6376005711) (lf 6376005711)) (lf 7449960495)) (node (node (lf 42334217805837) (lf 963882476215304203) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 918839883140268096) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 909820588183601172) (lf 65426780905495) (lf 65426780905495)) (lf 206716307144792)) (node (node (lf 115459056910483) (lf 8633850931400998748188) (lf 115459056910483) (lf 115459056910483)) (node (lf 13624713411) (lf 1053954470105006156) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 7231889380094826070054) (lf 6241869901) (lf 6241869901)) (lf 3424553)) (node (node (lf 6375858207) (lf 954873077803057192) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 891787497707831304) (lf 44535120437257) (lf 44535120437257)) (lf 1892455) (lf 3490139))) (node (node (node (lf 1335443) (lf 125353386082344) (lf 1335443) (lf 1335443)) (node (lf 11068532865974057410602) (lf 7527136373262611120182) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714439) (lf 6124994649384040972300) (lf 16040714439) (lf 16040714439)) (lf 17248936145)) (node (node (lf 647199) (lf 1117009263874179083) (lf 647199) (lf 647199)) (node (lf 16711688375) (lf 1026926274868363328) (lf 16711688375) (lf 16711688375)) (node (lf 122609976533143) (lf 999917870841004052) (lf 122609976533143) (lf 122609976533143)) (lf 210014640652350)) (node (node (lf 2214780949) (lf 7527172387765978988572) (lf 2214780949) (lf 2214780949)) (node (lf 97926681079912863791333380) (lf 8486529211176512684116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 7674737344151785357360) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 4362346525) (lf 117653784674344) (lf 4362346525) (lf 4362346525)) (node (lf 14564335817) (lf 8191029983444245594120) (lf 14564335817) (lf 14564335817)) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 1105927) (lf 963870384875814966) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 918834385582129206) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 7674737324360576057356) (lf 14027399313) (lf 14027399313)) (lf 811091)) (node (node (lf 1695919) (lf 136348502523994) (lf 1695919) (lf 1695919)) (node (lf 4228309039) (lf 954873078205808712) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 7453367393773962166294) (lf 5973401673) (lf 5973401673)) (lf 3227913)) (node (node (lf 10671595675) (lf 8486457122796149047324) (lf 10671595675) (lf 10671595675)) (node (lf 8412634141899923931268) (lf 1035953265466703962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 5973352481) (lf 7674755370644922777670) (lf 5973352481) (lf 5973352481)) (lf 3260743)) (node (node (lf 1368227) (lf 819749696221659180) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 7231871349203642138632) (lf 1679437) (lf 1679437)) (lf 13355938164705535475786) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 1053947873035026443) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 1116992771199811638) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 747682203089190932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974935)) (node (node (lf 14026940557) (lf 900805692213231644) (lf 14026940557) (lf 14026940557)) (node (lf 1441187618913386528) (lf 9150611991234194735176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1117012018962530504) (lf 7453232291282698944544) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162395)) (node (node (lf 121506840682637) (lf 9150638988642703196188) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 630578715964833800) (lf 127008023060679) (lf 127008023060679)) (lf 15504007331) (lf 3293521)) (node (node (lf 88858040197222780681601030) (lf 900814489514475564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 7969849198544423469064) (lf 112713566560397) (lf 112713566560397)) (lf 7315742765) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8634040091381441675308) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 720652908340871180) (lf 7449731147) (lf 7449731147)) (lf 16040943847)) (node (node (lf 112710479126669) (lf 1053954470104891399) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578646) (lf 9150503900445091135552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 891820483057057812) (lf 119311441748167) (lf 119311441748167)) (lf 17249018073)) (node (node (lf 3691175955) (lf 819740900128636956) (lf 3691175955) (lf 3691175955)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 761885) (lf 7305793449980110340134) (lf 761885) (lf 761885)) (lf 3195179)) (node (node (lf 14966595743) (lf 1053952271081603112) (lf 14966595743) (lf 14966595743)) (node (lf 114912455614661) (lf 999873890375335944) (lf 114912455614661) (lf 114912455614661)) (lf 16040911075) (lf 3408225))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 8412580088802280210486) (lf 11879686315) (lf 11879686315)) (node (lf 5436465229) (lf 6125012663782550487052) (lf 5436465229) (lf 5436465229)) (lf 15906513073)) (node (node (lf 1187975) (lf 1035945568885194763) (lf 1187975) (lf 1187975)) (node (lf 1556650) (lf 8486529200181396406336) (lf 1556650) (lf 1556650)) (node (lf 9076798002144061571222) (lf 7231844335302459260950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018049)) (node (node (lf 5972959255) (lf 8412616103305648078876) (lf 5972959255) (lf 5972959255)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087631) (lf 8781623053369664536624) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 106113677910173) (lf 125351037190184) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 8191047997842755108872) (lf 1663051) (lf 1663051)) (lf 16711999717) (lf 3441003))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 954863182601158710) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8191264172823892541452) (lf 6107603027) (lf 6107603027)) (lf 2023635)) (node (node (lf 2214731789) (lf 1053967666190827620) (lf 2214731789) (lf 2214731789)) (node (lf 12953575599) (lf 9150539933640156676168) (lf 12953575599) (lf 12953575599)) (node (lf 729173) (lf 7969885235038023893014) (lf 729173) (lf 729173)) (lf 3211535)) (node (node (lf 1286173) (lf 8412679153700431380508) (lf 1286173) (lf 1286173)) (node (lf 47833655337027) (lf 1117019159478976602) (lf 47833655337027) (lf 47833655337027)) (node (lf 1585318751787155488) (lf 8781623065464292442182) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3457353)) (node (node (lf 15235080355) (lf 7379562415175108132908) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 7969741112153366380552) (lf 44535388872717) (lf 44535388872717)) (lf 131407411962059) (lf 3473785))) (node (node (node (lf 109960827576454) (lf 954873081225707592) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737416572945) (lf 9150620988537844842550) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785989) (lf 792721498568917012) (lf 121510330785989) (lf 121510330785989)) (lf 7986667575)) (node (node (lf 11879587985) (lf 1026906483658653724) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 954875277229064268) (lf 106115691323553) (lf 106115691323553)) (node (lf 136354006221000) (lf 7969849211738563002400) (lf 136354006221000) (lf 136354006221000)) (lf 3375389)) (node (node (lf 120956816408716) (lf 1026915279751708712) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486430125394151096454) (lf 6124949611188743929864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876069) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 9150485875051465343020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301325) (lf 7674728314962298044424) (lf 121510062301325) (lf 121510062301325)) (lf 1941739) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 109960223064104) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 1053936877918961708) (lf 15772016811) (lf 15772016811)) (node (lf 14027448523) (lf 855760899175251980) (lf 14027448523) (lf 14027448523)) (lf 16040911023)) (node (node (lf 112711552835717) (lf 116554273030155) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282290327) (lf 8486457142587358347328) (lf 12282290327) (lf 12282290327)) (node (lf 122610110881943) (lf 1071964470836232212) (lf 122610110881943) (lf 122610110881943)) (lf 761917)) (node (node (lf 84023517546408279781031942) (lf 7527136358968959959068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 963886874530332756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 7674737338654227218470) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 12819095703) (lf 112156226453544) (lf 12819095703) (lf 12819095703)) (node (lf 14027399367) (lf 6124994647185017716744) (lf 14027399367) (lf 14027399367)) (lf 16040911047) (lf 3539297))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 7527172402059630149686) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 6125039685380314759180) (lf 5436416017) (lf 5436416017)) (lf 17248690353)) (node (node (lf 1302667) (lf 125351037190151) (lf 1302667) (lf 1302667)) (node (lf 12752076954) (lf 9150639008433912496192) (lf 12752076954) (lf 12752076954)) (node (lf 1777753) (lf 7969714098252183502870) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 5972860937) (lf 918820091930968092) (lf 5972860937) (lf 5972860937)) (node (lf 112713432342661) (lf 1053959967663145046) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966964382) (lf 7674737351848366751806) (lf 14966964382) (lf 14966964382)) (lf 3473729)) (node (node (lf 105563922088092) (lf 1035953265466703912) (lf 105563922088092) (lf 105563922088092)) (node (lf 129206509478091) (lf 7231844327605877866504) (lf 129206509478091) (lf 129206509478091)) (lf 2040037) (lf 3244399))) (node (node (node (lf 1630343) (lf 918839882200645639) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 963870381855916086) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 720658405899026452) (lf 14430150867) (lf 14430150867)) (lf 958565)) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 8634040106774604464200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120901705) (lf 8191327228716233981974) (lf 8120901705) (lf 8120901705)) (lf 3326223)) (node (node (lf 18143888187405) (lf 1035913683048022044) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 9150639028225121796196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7181475939) (lf 3293515)) (node (node (lf 1417349) (lf 864785692495446060) (lf 1417349) (lf 1417349)) (node (lf 100344827939109294114947084) (lf 8191120055436793167880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1071986469458690250) (lf 3219847))) (node (node (node (lf 352267) (lf 1026930675263766600) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 7896107289032050409536) (lf 11879702701) (lf 11879702701)) (node (lf 118761551708356) (lf 936836688792256532) (lf 118761551708356) (lf 118761551708356)) (lf 16577781975)) (node (node (lf 1204243) (lf 6715389547731715719196) (lf 1204243) (lf 1204243)) (node (lf 17248559265) (lf 9150539935839179931724) (lf 17248559265) (lf 17248559265)) (node (lf 12765570287955625001034) (lf 7674737335355692335136) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162407)) (node (node (lf 2214846487) (lf 100061598367784) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (lf 1603345246266892356) (lf 3359063)) (node (node (lf 1035927981061849222) (lf 8412634126500250615852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 7969885227341442498568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941733) (lf 116557292929035))))) (node (node (node (node (node (lf 286725) (lf 864776894657298443) (lf 286725) (lf 286725)) (node (lf 162730472685576) (lf 8412670155297269645356) (lf 162730472685576) (lf 162730472685576)) (node (lf 1695823) (lf 7969930263337716285448) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 1663115) (lf 1053952273296474184) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 9150485886046581620800) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 936839987327189012) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264583256)) (node (node (lf 10403111059) (lf 774704903854850076) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 9150548943038434689100) (lf 5033746499) (lf 5033746499)) (node (lf 1810525) (lf 8781587015776552484896) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 6375596059) (lf 1026926274868150312) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 747672307484491784) (lf 44535120453641) (lf 44535120453641)) (lf 1941733) (lf 3391835))) (node (node (node (lf 1204363) (lf 9060433960) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 9150620983040286703660) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 972854491231715340) (lf 14966972619) (lf 14966972619)) (lf 2105583)) (node (node (lf 7527046286980775231620) (lf 1053958868151468043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220062870) (lf 8486466149786613104704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631447) (lf 999910174259494932) (lf 122609976631447) (lf 122609976631447)) (lf 17181802716)) (node (node (lf 963870385950048390) (lf 8486367050803601473564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042054213) (lf 1035944469373599828) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 7674728336952530599984) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 270367) (lf 1026937269984591912) (lf 270367) (lf 270367)) (node (lf 14564270277) (lf 7453160220494521352200) (lf 14564270277) (lf 14564270277)) (lf 131407143526599) (lf 3506533))) (node (node (node (lf 1155205) (lf 1116987274916986924) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 8633977046484216512566) (lf 4228259887) (lf 4228259887)) (node (lf 14027432137) (lf 7453250294686092181516) (lf 14027432137) (lf 14027432137)) (lf 958515)) (node (node (lf 1695879) (lf 128649974726663) (lf 1695879) (lf 1695879)) (node (lf 4362592311) (lf 8633995070778330677320) (lf 4362592311) (lf 4362592311)) (node (lf 5973401673) (lf 7969786155846221561878) (lf 5973401673) (lf 5973401673)) (lf 3383707)) (node (node (lf 1269787) (lf 7896161312436369653788) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 8634112172065223917654) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376071249) (lf 7969930296323065118788) (lf 6376071249) (lf 6376071249)) (lf 3162439)) (node (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576194228362) (lf 8191075019440519381000) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1925227) (lf 3359091))) (node (node (node (lf 4899086345) (lf 105559156588555) (lf 4899086345) (lf 4899086345)) (node (lf 16040452263) (lf 1026920777310224438) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 936831191234035732) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147479)) (node (node (lf 9731940489) (lf 1117021359509012586) (lf 9731940489) (lf 9731940489)) (node (lf 1441187619047702560) (lf 1117002666804461640) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762043093) (lf 7305631313796454940698) (lf 136903762043093) (lf 136903762043093)) (lf 3424537)) (node (node (lf 88521223397517) (lf 9150611967044938924060) (lf 88521223397517) (lf 88521223397517)) (node (lf 118210990497987) (lf 972874284387729456) (lf 118210990497987) (lf 118210990497987)) (lf 15369789603) (lf 3178833)) (node (node (lf 56627600613411) (lf 7527172396562072010796) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082829) (lf 7231979435594699227144) (lf 114912724082829) (lf 114912724082829)) (lf 1941613) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 1026906483658555403) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 963864884297777196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 8781650052977196253192) (lf 7449747535) (lf 7449747535)) (lf 7449927759)) (node (node (lf 81000833945388945089052676) (lf 112156226453515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307680279) (lf 8412634137495366893632) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 882802288551657492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2040055)) (node (node (lf 5704491029) (lf 9150359765465805717532) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 1117004865827717196) (lf 14161584323) (lf 14161584323)) (node (lf 6241869853) (lf 7305676356389798494246) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 10805829787) (lf 963880277192015912) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 909801896485748744) (lf 48933166948361) (lf 48933166948361)) (lf 56631493189671) (lf 3539291))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 7822284278442500816950) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 7231799293808627335180) (lf 16040845519) (lf 16040845519)) (lf 17248936113)) (node (node (lf 647215) (lf 117656804606038) (lf 647215) (lf 647215)) (node (lf 2040001) (lf 1035933474257322048) (lf 2040001) (lf 2040001)) (node (lf 135804653068439) (lf 1071975465952673812) (lf 135804653068439) (lf 135804653068439)) (lf 210014640521278)) (node (node (lf 1543675913) (lf 7822320292945868685340) (lf 1543675913) (lf 1543675913)) (node (lf 112713432342723) (lf 8634103163766457532500) (lf 112713432342723) (lf 112713432342723)) (node (lf 778319) (lf 7969885249331675054128) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 270353) (lf 1035945568885194792) (lf 270353) (lf 270353)) (node (lf 14027399305) (lf 8781325793804024987656) (lf 14027399305) (lf 14027399305)) (lf 135805189808295) (lf 3457383))) (node (node (node (lf 73735) (lf 100064618561590) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 7969885229540465754124) (lf 941365585509941392) (lf 941365585509941392)) (lf 679987)) (node (node (lf 7600842271574581133446) (lf 136347495645195) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309023) (lf 8412670170690432434248) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 7674728322658879438870) (lf 8120901719) (lf 8120901719)) (lf 3326217)) (node (node (lf 10537361555) (lf 8634031075386093895708) (lf 10537361555) (lf 10537361555)) (node (lf 8412670170696942895236) (lf 1053967664244621402) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585318752055656528) (lf 8191264204709729747014) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3293511)) (node (node (lf 1400995) (lf 8412535047308448284716) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 7305658325498614562824) (lf 44535388921925) (lf 44535388921925)) (lf 13355938164705535475754) (lf 3408249))) (node (node (node (lf 900799099506311300) (lf 1116998268757737479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622121) (lf 8486529194683838267446) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726246480931749908) (lf 882790193923571732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 974903)) (node (node (lf 10805715081) (lf 918820090991149084) (lf 10805715081) (lf 10805715081)) (node (lf 12953575601) (lf 9150620998433449492552) (lf 12953575601) (lf 12953575601)) (node (lf 119311374647496) (lf 7969741125347505913888) (lf 119311374647496) (lf 119311374647496)) (lf 3195163)) (node (node (lf 87971467575436) (lf 900814488306286632) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023044291) (lf 5534653800828964536328) (lf 127008023044291) (lf 127008023044291)) (lf 15772442819) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 8412616112101741101100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 8191210127429340741640) (lf 121509793849485) (lf 121509793849485)) (lf 7315693645) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 100064618266664) (lf 1106053) (lf 1106053)) (node (lf 11611234467) (lf 9150548925446248644652) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 747674506507747340) (lf 6375989319) (lf 6375989319)) (lf 16040943823)) (node (node (lf 112711552868493) (lf 1053954470104891403) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 7896161332227578953792) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748119) (lf 909834881834975252) (lf 119311441748119) (lf 119311441748119)) (lf 2040025)) (node (node (lf 3691241495) (lf 8412535038512355262492) (lf 3691241495) (lf 3691241495)) (node (lf 15235342531) (lf 8634112166567665778764) (lf 15235342531) (lf 15235342531)) (node (lf 6241820749) (lf 7674728331454972461094) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 10671579287) (lf 1117002666804314152) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125765) (lf 1071931485487005704) (lf 119310502125765) (lf 119310502125765)) (lf 15504007367) (lf 3440993))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 8486367065097252634678) (lf 11611234445) (lf 11611234445)) (node (lf 5436465225) (lf 7231817308207136849932) (lf 5436465225) (lf 5436465225)) (lf 2105553)) (node (node (lf 1302673) (lf 1117010363385823239) (lf 1302673) (lf 1302673)) (node (lf 1556634) (lf 8634103152771341254720) (lf 1556634) (lf 1556634)) (node (lf 9076770979996205891734) (lf 7305631311597431685142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105537)) (node (node (lf 5972877321) (lf 8486403079600620503068) (lf 5972877321) (lf 5972877321)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967029966) (lf 7305793463174249873470) (lf 14967029966) (lf 14967029966)) (lf 3375425)) (node (node (lf 106113677893777) (lf 126450683035688) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 6125039683181291503624) (lf 58829979623499) (lf 58829979623499)) (lf 2040039) (lf 3457387))) (node (node (node (lf 1122439) (lf 1035927976698888203) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 8412670160794827784246) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 8781559983183671934988) (lf 5704933395) (lf 5704933395)) (lf 1859795)) (node (node (lf 3288473613) (lf 1053967664244621323) (lf 3288473613) (lf 3288473613)) (node (lf 12953575583) (lf 963880277460566088) (lf 12953575583) (lf 12953575583)) (node (lf 66526426865737) (lf 7674755344256643710998) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 18143888236565) (lf 8486466129995403804700) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1117021358502264922) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585317652275527712) (lf 8191291228506517274698) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3490121)) (node (node (lf 15235113123) (lf 7527136367765052981292) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162573) (lf 8191102041038283653128) (lf 59928820162573) (lf 59928820162573)) (lf 131407411962027) (lf 3506553))) (node (node (node (lf 1138699) (lf 963880280480464968) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 9150639002936354357302) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 882793492458504212) (lf 121510599237829) (lf 121510599237829)) (lf 16712130791)) (node (node (lf 14027071633) (lf 1035913683047612444) (lf 14027071633) (lf 14027071633)) (node (lf 141300197744801) (lf 8412670172889455689804) (lf 141300197744801) (lf 141300197744801)) (node (lf 136354006204616) (lf 7305793446681575456800) (lf 136354006204616) (lf 136354006204616)) (lf 3391773)) (node (node (lf 120957017759884) (lf 1116987273641295912) (lf 120957017759884) (lf 120957017759884)) (node (lf 8486466154191170060422) (lf 7231754255613330292744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13134604257418382426180) (lf 3473749)) (node (node (lf 127005338427555) (lf 7822338316140471222316) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 7969876220142187741192) (lf 121509793800333) (lf 121509793800333)) (lf 15906726117) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 112159246352424) (lf 1597573) (lf 1597573)) (node (lf 15771984035) (lf 1116987273641672748) (lf 15771984035) (lf 15771984035)) (node (lf 14027448519) (lf 882782497342128140) (lf 14027448519) (lf 14027448519)) (lf 131407411994831)) (node (node (lf 112711552966797) (lf 1026937269984591883) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577388711) (lf 8634031095177303195712) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 936857579513495572) (lf 135804250415303) (lf 135804250415303)) (lf 1711431637323710524)) (node (node (lf 118208171532435) (lf 7822284264148849655836) (lf 118208171532435) (lf 118208171532435)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 7969885243834116915238) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 14966579351) (lf 1026932871938015272) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 6272568599774962565128) (lf 14564270279) (lf 14564270279)) (lf 16040911015) (lf 3375461))) (node (node (node (lf 4630683653) (lf 94564040146951) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 7822320307239519846454) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396576851988690042896) (lf 6493974566855176880140) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153052362329948336)) (node (node (lf 1433739) (lf 125353386082394) (lf 1433739) (lf 1433739)) (node (lf 4362575917) (lf 7822338331533634011208) (lf 4362575917) (lf 4362575917)) (node (lf 5973401685) (lf 8191075027137100775446) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 5972959241) (lf 8412634117704157593628) (lf 5972959241) (lf 5972959241)) (node (lf 125908377215173) (lf 1117010363385856086) (lf 125908377215173) (lf 125908377215173)) (node (lf 122609909481630) (lf 7969885257028256448574) (lf 122609909481630) (lf 122609909481630)) (lf 3506497)) (node (node (lf 864779649745649808) (lf 1053967664244621352) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 129206375243971) (lf 7305631303900850290696) (lf 129206375243971) (lf 129206375243971)) (lf 1876169) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 918839886428602432) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745452199) (lf 8412679167994082541622) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 747680004065902612) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 5435957257) (lf 1117019159478976519) (lf 5435957257) (lf 5435957257)) (node (lf 1581121) (lf 9150548940839411433544) (lf 1581121) (lf 1581121)) (node (lf 729161) (lf 8781623039076013375510) (lf 729161) (lf 729161)) (lf 3195157)) (node (node (lf 51129505521677) (lf 1053928081825939484) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821732469624815622) (lf 9150639029324633423974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7181492323) (lf 3342667)) (node (node (lf 1876141) (lf 8412580083304722071596) (lf 1876141) (lf 1876141)) (node (lf 100344827939107644646129676) (lf 7231916385199915925512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1071986469458690218) (lf 3375485))) (node (node (node (lf 614411) (lf 1026930672914726923) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 900825484630753344) (lf 12953460911) (lf 12953460911)) (node (lf 120960574963908) (lf 972865486348091412) (lf 120960574963908) (lf 120960574963908)) (lf 16577781943)) (node (node (lf 1543675923) (lf 7084324429206577840156) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231053472) (lf 963882476483821644) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12765570287955625000986) (lf 7969885240535582031904) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211559)) (node (node (lf 4228128799) (lf 1116992771199516712) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 7969624018563054534664) (lf 44535120453701) (lf 44535120453701)) (lf 15369789637) (lf 3408215)) (node (node (lf 1035927981531652230) (lf 8486421102795223040044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 8191246156226359771144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941709) (lf 85770966990876))))) (node (node (node (node (node (lf 548869) (lf 900805696441352220) (lf 548869) (lf 548869)) (node (lf 1333091880732508168) (lf 8486457131592242069548) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465227) (lf 8191291192222633558024) (lf 5436465227) (lf 5436465227)) (lf 7449960551)) (node (node (lf 1155085) (lf 1117002666804314119) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 7822338327135587500096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1071947978161569812) (lf 48934106488855) (lf 48934106488855)) (lf 206716307161204)) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 6644359235) (lf 1026932871938129996) (lf 6644359235) (lf 6644359235)) (node (lf 761947) (lf 8191327234213792120864) (lf 761947) (lf 761947)) (lf 3375401)) (node (node (lf 4228112407) (lf 1116998268757737512) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 792708304429285384) (lf 48933166964745) (lf 48933166964745)) (lf 1876165) (lf 3440987))) (node (node (node (lf 1335435) (lf 6040125451) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 9150638997438796218412) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 999876089398591500) (lf 16040714443) (lf 16040714443)) (lf 1958097)) (node (node (lf 253969) (lf 1117009263874179079) (lf 253969) (lf 253969)) (node (lf 1581239) (lf 8634040102376557953088) (lf 1581239) (lf 1581239)) (node (lf 118211661586583) (lf 972891874627551252) (lf 118211661586583) (lf 118211661586583)) (lf 7449862207)) (node (node (lf 963870386419851398) (lf 8633941003393546321948) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042086981) (lf 1053958868151517268) (lf 55531042086981) (lf 55531042086981)) (node (lf 778331) (lf 7969876242132420296752) (lf 778331) (lf 778331)) (lf 3211569)) (node (node (lf 4362346525) (lf 1053958868151468072) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 7674521149379438624776) (lf 119310502109321) (lf 119310502109321)) (lf 127008828350631) (lf 3539301))) (node (node (node (lf 13221601413) (lf 864791188308672523) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 7453277316283856453644) (lf 114912724066449) (lf 114912724066449)) (lf 974947)) (node (node (lf 1433759) (lf 128651921014874) (lf 1433759) (lf 1433759)) (node (lf 4362592303) (lf 9150503904843137646664) (lf 4362592303) (lf 4362592303)) (node (lf 8120901719) (lf 7969849206241004863510) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 10404098780955983101962) (lf 954848888949997596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670172896167502018) (lf 9150621006130030886998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376005665) (lf 8191327254005001420868) (lf 6376005665) (lf 6376005665)) (lf 3211591)) (node (node (lf 3422871587) (lf 7527091331768779194412) (lf 3422871587) (lf 3422871587)) (node (lf 1053954476615417994) (lf 8781370829800298774536) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 61030211084363) (lf 3424627))) (node (node (node (lf 4899282953) (lf 1026926274868150283) (lf 4899282953) (lf 4899282953)) (node (lf 16040583343) (lf 1035927976699183158) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 972859988789870612) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 10805715085) (lf 774704900767809564) (lf 10805715085) (lf 10805715085)) (node (lf 11806208975238779502624) (lf 8486529204579442917448) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136903762043081) (lf 6272640670563140157472) (lf 136903762043081) (lf 136903762043081)) (lf 3490073)) (node (node (lf 121506840682651) (lf 8634112140179386712092) (lf 121506840682651) (lf 121506840682651)) (node (lf 118211393167559) (lf 1071953476190060592) (lf 118211393167559) (lf 118211393167559)) (lf 15772475619) (lf 3211601)) (node (node (lf 56628540153895) (lf 7822320301741961707564) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 7305766411889671651336) (lf 121509793849541) (lf 121509793849541)) (lf 7315742821) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 1035913685262712860) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8412679162496524402732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 675616911396077580) (lf 5302214727) (lf 5302214727)) (lf 7449927727)) (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 8486421113790339317824) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 891809487940616212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130777)) (node (node (lf 10182981046450943836164) (lf 7379517370382741323804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 761941) (lf 8781442903887011250214) (lf 761941) (lf 761941)) (lf 3506473)) (node (node (lf 10805829783) (lf 109957203165224) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852041) (lf 936823494652624904) (lf 48933703852041) (lf 48933703852041)) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 1597603) (lf 1597603)) (node (lf 11068532865973856059404) (lf 7896071254737473241142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8781650092566125297862) (lf 7453160222693544607756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941713)) (node (node (lf 81605370723245044590002182) (lf 1026938369496236043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571318) (lf 1053947873035239488) (lf 16644571318) (lf 16644571318)) (node (lf 9076798002144061571270) (lf 6125039690877872898070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014103650366)) (node (node (lf 5972877333) (lf 7896107269240841109532) (lf 5972877333) (lf 5972877333)) (node (lf 117111478853827) (lf 9150611997831264501844) (lf 117111478853827) (lf 117111478853827)) (node (lf 778271) (lf 7969903263730184568880) (lf 778271) (lf 778271)) (lf 3522871)) (node (node (lf 532513) (lf 1053959967663112232) (lf 532513) (lf 532513)) (node (lf 14564270217) (lf 5903651732698609958920) (lf 14564270217) (lf 14564270217)) (lf 9076870067985174806694) (lf 3359083))) (node (node (node (lf 188423) (lf 100061598367755) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7674755338759085572108) (lf 1728595) (lf 1728595)) (lf 13651122103079349665842)) (node (node (lf 1187857) (lf 136348770959450) (lf 1187857) (lf 1187857)) (node (lf 11732417495893667069982) (lf 8486457146985404858440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 5973385289) (lf 7969876227838769135638) (lf 5973385289) (lf 5973385289)) (lf 3178765)) (node (node (lf 10671579283) (lf 9150539909450900865052) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167501956) (lf 1117018059967332442) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585318752055656480) (lf 7969930297422576746566) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3342663)) (node (node (lf 1859747) (lf 8633895976193365557292) (lf 1859747) (lf 1859747)) (node (lf 44535388921869) (lf 7453232278088559411208) (lf 44535388921869) (lf 44535388921869)) (lf 13355929156955920744490) (lf 3424633))) (node (node (node (lf 900799099506311300) (lf 1116998268757737483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 8634103147273783115830) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 891797393312530452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798679)) (node (node (lf 11879456905) (lf 954848888546983964) (lf 11879456905) (lf 11879456905)) (node (lf 12953575585) (lf 9150639012831959007304) (lf 12953575585) (lf 12953575585)) (node (lf 136354006221012) (lf 8781397864592202580000) (lf 136354006221012) (lf 136354006221012)) (lf 3277083)) (node (node (lf 120957017759898) (lf 918828887084204072) (lf 120957017759898) (lf 120957017759898)) (node (lf 127008023109831) (lf 5682227753418909384712) (lf 127008023109831) (lf 127008023109831)) (lf 15772442787) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 8486403088396713525292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 7305793433487435923464) (lf 121510062301381) (lf 121510062301381)) (lf 7315693613) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 100059182333963) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 1026915279752085548) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 765688905285664780) (lf 7449731143) (lf 7449731143)) (lf 16040943791)) (node (node (lf 95118293049477) (lf 1053954472319729740) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292311) (lf 954868680159297600) (lf 12819292311) (lf 12819292311)) (node (lf 122610110881991) (lf 936856480001851412) (lf 122610110881991) (lf 122610110881991)) (lf 893021)) (node (node (lf 5838725143) (lf 9150404801462079504412) (lf 5838725143) (lf 5838725143)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 6241820701) (lf 7969876236634862157862) (lf 6241820701) (lf 6241820701)) (lf 3309867)) (node (node (lf 12819095707) (lf 954875276826345512) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 5682272789415183171592) (lf 13490512069) (lf 13490512069)) (lf 15504007335) (lf 3490145))) (node (node (node (lf 1409359877) (lf 900814492534374444) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 8633941017687197483062) (lf 15906218155) (lf 15906218155)) (node (lf 5436448841) (lf 7305604284502109274124) (lf 5436448841) (lf 5436448841)) (lf 2105521)) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 12752076954) (lf 9150611986836148224064) (lf 12752076954) (lf 12752076954)) (node (lf 9076798002144061472918) (lf 7453205264187376533526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 2214764553) (lf 8633977032190565351452) (lf 2214764553) (lf 2214764553)) (node (lf 117111747322053) (lf 1026938369496268886) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609909481630) (lf 7674728344649111994430) (lf 122609909481630) (lf 122609909481630)) (lf 3408193)) (node (node (lf 864779649745649808) (lf 128649974726696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291179273090748661770) (lf 6272613635771236352008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1892553) (lf 3506539))) (node (node (node (lf 1237127) (lf 1116992771199516683) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7969930265536739541004) (lf 6107619411) (lf 6107619411)) (lf 16510632146)) (node (node (lf 5435957261) (lf 1053967666459263076) (lf 5435957261) (lf 5435957261)) (node (lf 12819292335) (lf 8412679177889687191624) (lf 12819292335) (lf 12819292335)) (node (lf 5973385289) (lf 8191264178321450680342) (lf 5973385289) (lf 5973385289)) (lf 3260687)) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 8634112179761805312100) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 8191327257303536304202) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 1417379) (lf 7822284272944942678060) (lf 1417379) (lf 1417379)) (node (lf 51132458639373) (lf 8781397851398063046664) (lf 51132458639373) (lf 51132458639373)) (lf 131407411765419) (lf 3539321))) (node (node (node (lf 106507) (lf 109960223211592) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 7527172407557188288576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 891800691847462932) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712130775)) (node (node (lf 14027202705) (lf 1053928081825529884) (lf 14027202705) (lf 14027202705)) (node (lf 12953460897) (lf 8486457149184428113996) (lf 12953460897) (lf 12953460897)) (node (lf 52232909905995) (lf 7674728328156437577760) (lf 52232909905995) (lf 52232909905995)) (lf 3490077)) (node (node (lf 1302559) (lf 900819985864507432) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 7305541231908302716936) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1603345246266892386) (lf 3490133)) (node (node (lf 819750800901554310) (lf 7896125292435443646508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 8191237149027105013768) (lf 130305886822541) (lf 130305886822541)) (lf 15906726093) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8486529189186280128556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 891789696731086860) (lf 14966989007) (lf 14966989007)) (lf 1076488969238724782)) (node (node (lf 6346382602072256233604) (lf 1035944471588290644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577388695) (lf 9150539929242110165056) (lf 16577388695) (lf 16577388695)) (node (lf 119311441649815) (lf 972886377069330452) (lf 119311441649815) (lf 119311441649815)) (lf 2105581)) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021443) (lf 8486466160781729382484) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 7969903258232626429990) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 14966841503) (lf 1053954470104891432) (lf 14966841503) (lf 14966841503)) (node (lf 119310502125705) (lf 6493929528659879837704) (lf 119310502125705) (lf 119310502125705)) (lf 16577781959) (lf 3391845))) (node (node (node (lf 9463472261) (lf 94564040146955) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 900819987072614454) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 7231844329804901122060) (lf 114912858317001) (lf 114912858317001)) (lf 974965)) (node (node (lf 1695883) (lf 125351037190155) (lf 1695883) (lf 1695883)) (node (lf 4362575901) (lf 918844281186779208) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 7305658333195195957270) (lf 48934106603593) (lf 48934106603593)) (lf 3449251)) (node (node (lf 1261056276323024916) (lf 8486421093999130017820) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111478853765) (lf 8486529212276024311894) (lf 117111478853765) (lf 117111478853765)) (node (lf 122609909481630) (lf 8191327250706466537534) (lf 122609909481630) (lf 122609909481630)) (lf 3522881)) (node (node (lf 105563922088080) (lf 1117018059967332392) (lf 105563922088080) (lf 105563922088080)) (node (lf 129206509461699) (lf 7453205256490795139080) (lf 129206509461699) (lf 129206509461699)) (lf 16711983305) (lf 3309935))) (node (node (node (lf 2751537157) (lf 963875882433953856) (lf 2751537157) (lf 2751537157)) (node (lf 12819226795) (lf 8486466144289054965814) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 792716001010696212) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 35738356260897) (lf 1026930672914874440) (lf 35738356260897) (lf 35738356260897)) (node (lf 991321) (lf 6125039693076896153626) (lf 991321) (lf 991321)) (lf 3227927)) (node (node (lf 85837127663781805736280084) (lf 1116978477548650524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848774) (lf 630578722474393608) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15504023779) (lf 3375437)) (node (node (lf 1876101) (lf 8486367059599694495788) (lf 1876101) (lf 1876101)) (node (lf 114912724082885) (lf 7305703361494888349704) (lf 114912724082885) (lf 114912724082885)) (lf 1071986469458493610) (lf 3391869))) (node (node (node (lf 1155211) (lf 1026930675532202056) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 8412616123096857378880) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960776315076) (lf 999887084514967572) (lf 120960776315076) (lf 120960776315076)) (lf 16577650871)) (node (node (lf 1812111379) (lf 7379472334386467536924) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 8412679180088710447180) (lf 1597507) (lf 1597507)) (node (lf 12765570287955624935450) (lf 7674755349754201849888) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227943)) (node (node (lf 6375612447) (lf 900825483422728232) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 675614712372822024) (lf 48933166964805) (lf 48933166964805)) (lf 1876195) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 8633995055385167888428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 7674755336560062316552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941677) (lf 85764591550475))))) (node (node (node (node (node (lf 155659) (lf 85767946993675) (lf 155659) (lf 155659)) (node (lf 162730942472200) (lf 8634031084182186917932) (lf 162730942472200) (lf 162730942472200)) (node (lf 5436465223) (lf 8191327221019652587528) (lf 5436465223) (lf 5436465223)) (lf 7449960527)) (node (node (lf 42333143932933) (lf 1117002667811340360) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 7896125303430559924288) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 882798990016725012) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264583256)) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1035940071327088716) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 8781623044573571514400) (lf 6241869909) (lf 6241869909)) (lf 3408169)) (node (node (lf 6375596055) (lf 918844280247222312) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 882780298318872584) (lf 48933703852101) (lf 48933703852101)) (lf 15906676933) (lf 3473755))) (node (node (node (lf 1597579) (lf 125351036780551) (lf 1597579) (lf 1597579)) (node (lf 11068316686594672508940) (lf 7379562420672666271798) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972615) (lf 1071933684510261260) (lf 14966972615) (lf 14966972615)) (lf 1958065)) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 2039991) (lf 9150548936441364922432) (lf 2039991) (lf 2039991)) (node (lf 135804653068487) (lf 1071971067906097172) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652382)) (node (node (lf 7896026205551422750854) (lf 9150449837458353291292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042021381) (lf 1117009263874228308) (lf 55531042021381) (lf 55531042021381)) (node (lf 778327) (lf 8191237171017337569328) (lf 778327) (lf 778327)) (lf 3309873)) (node (node (lf 270365) (lf 1117009263874179112) (lf 270365) (lf 270365)) (node (lf 13490495625) (lf 7969669054559328321544) (lf 13490495625) (lf 13490495625)) (lf 135805726941383) (lf 3359079))) (node (node (node (lf 1613957) (lf 900819990092513334) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 7453340366678639755276) (lf 14027432081) (lf 14027432081)) (lf 974931)) (node (node (lf 1695903) (lf 128649974726667) (lf 1695903) (lf 1695903)) (node (lf 4362592287) (lf 7896161336625625464904) (lf 4362592287) (lf 4362592287)) (node (lf 729175) (lf 7305793441184017317910) (lf 729175) (lf 729175)) (lf 3211529)) (node (node (lf 10404368998033136959498) (lf 8412670146501176623132) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7822338331541218279556) (lf 9150639020528540401750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241853473) (lf 8781623064364780814404) (lf 6241853473) (lf 6241853473)) (lf 3227975)) (node (node (lf 6644097059) (lf 7822239236948668891180) (lf 6644097059) (lf 6644097059)) (node (lf 1053955576127045770) (lf 6272640657369000624136) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 61030076604459) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 1035933474257109003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 1053942375477100598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 999881586956746772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974951)) (node (node (lf 11879456909) (lf 864776894657396764) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047604256) (lf 8634103157169387765832) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136903762026697) (lf 7305658338692754096160) (lf 136903762026697) (lf 136903762026697)) (lf 3522841)) (node (node (lf 121506572230797) (lf 9150620974244193681436) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 999910175803162698) (lf 127007486189767) (lf 127007486189767)) (lf 15504007363) (lf 3244369)) (node (node (lf 56628540137507) (lf 7896107278036934131756) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886871749) (lf 7674701293364533772296) (lf 130305886871749) (lf 130305886871749)) (lf 7315742797) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 1053928081825431563) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 8486466138791496826924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 693631310173995020) (lf 6375989323) (lf 6375989323)) (lf 13503516619794991923246)) (node (node (lf 95118293082253) (lf 1035940071326973963) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 8633995066380284166208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110882003) (lf 936845484885409812) (lf 122610110882003) (lf 122610110882003)) (lf 2105593)) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (node (lf 761933) (lf 7231979452087373643814) (lf 761933) (lf 761933)) (lf 3522857)) (node (node (lf 12819112095) (lf 1026930672914726952) (lf 12819112095) (lf 12819112095)) (node (lf 12101460473106039078920) (lf 972852292208459784) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 13208400242012121219110) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 136347495235595) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865974057410572) (lf 864791190053584950) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1712209) (lf 7674521151578461880332) (lf 1712209) (lf 1712209)) (lf 1941681)) (node (node (lf 1187979) (lf 1035945571099918422) (lf 1187979) (lf 1187979)) (node (lf 12819194011) (lf 1116998268757950528) (lf 12819194011) (lf 12819194011)) (node (lf 8191327264458147414166) (lf 6493974572352735019030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 2214780937) (lf 900805693421453340) (lf 2214780937) (lf 2214780937)) (node (lf 117111747289283) (lf 8634112170965712289876) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087639) (lf 8191327243009885143088) (lf 6376087639) (lf 6376087639)) (lf 3309887)) (node (node (lf 4362346513) (lf 1117010363385823272) (lf 4362346513) (lf 4362346513)) (node (lf 7969930299079227113608) (lf 7305604282303086018568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1892581) (lf 3391851))) (node (node (node (lf 319495) (lf 1026920777309929483) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 7969903243938975268876) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 1140957193) (lf 1035953265466703883) (lf 1140957193) (lf 1140957193)) (node (lf 12953575607) (lf 8634031099575349706824) (lf 12953575607) (lf 12953575607)) (node (lf 8120901717) (lf 7674737329858134196246) (lf 8120901717) (lf 8120901717)) (lf 3162383)) (node (node (lf 711654513434574986) (lf 963856088204754972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 1053968763756265562) (lf 1630279) (lf 1630279)) (node (lf 1585318752055590944) (lf 8191327255104513048646) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3408201)) (node (node (lf 11476983971) (lf 9150404810258172526636) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (lf 13355938164155175485482) (lf 3449251))) (node (node (node (lf 109960357789828) (lf 918844284206678088) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055115281) (lf 9150611981338590085174) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530437) (lf 747685501624123412) (lf 119311307530437) (lf 119311307530437)) (lf 7986798647)) (node (node (lf 14026940553) (lf 85767947091996) (lf 14026940553) (lf 14026940553)) (node (lf 17248559295) (lf 7896161338824648720460) (lf 17248559295) (lf 17248559295)) (node (lf 1117012018962530504) (lf 7674611234566125731872) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3326235)) (node (node (lf 990879889489084556) (lf 94564040146984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7896134315035445444742) (lf 5903588682303826657288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8634112179769926238370) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 8633977040986658373676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 7453367386077380771848) (lf 114912724033677) (lf 114912724033677)) (lf 7315497005) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 105562176487464) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1035922479141044268) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 792710503452540940) (lf 7449862223) (lf 7449862223)) (lf 16040911055)) (node (node (lf 112710479093893) (lf 116557292978260) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577454263) (lf 8412670166292385923136) (lf 16577454263) (lf 16577454263)) (node (lf 135804653084887) (lf 972885277557686292) (lf 135804653084887) (lf 135804653084887)) (lf 892989)) (node (node (lf 5838921751) (lf 7379562406379015110684) (lf 5838921751) (lf 5838921751)) (node (lf 15235375299) (lf 9150639015030982262860) (lf 15235375299) (lf 15235375299)) (node (lf 6241755165) (lf 8191237165519779430438) (lf 6241755165) (lf 6241755165)) (lf 3326251)) (node (node (lf 14966579355) (lf 963882476215304232) (lf 14966579355) (lf 14966579355)) (node (lf 119311039013063) (lf 5903633718300100444168) (lf 119311039013063) (lf 119311039013063)) (lf 16577847527) (lf 3514795))) (node (node (node (lf 4630585349) (lf 918828887084204039) (lf 4630585349) (lf 4630585349)) (node (lf 11879686285) (lf 9150449851752004452406) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 7453178237092054122508) (lf 5436448785) (lf 5436448785)) (lf 1712305)) (node (node (lf 1695889) (lf 1117010363385823243) (lf 1695889) (lf 1695889)) (node (lf 1392794) (lf 9150620994035402981440) (lf 1392794) (lf 1392794)) (node (lf 9076798001593970114710) (lf 7674566193072293806102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 5972959253) (lf 9150485866255372320796) (lf 5972959253) (lf 5972959253)) (node (lf 125907840344261) (lf 1035945568885227606) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967029918) (lf 7969876249829001691198) (lf 14967029918) (lf 14967029918)) (lf 3440961)) (node (node (lf 88521290514576) (lf 136347495645224) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385788735498) (lf 6493974564656153624584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16711999689) (lf 3162479))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 8191327223218675843084) (lf 6107586627) (lf 6107586627)) (lf 991349)) (node (node (lf 2214731785) (lf 1117018060974129252) (lf 2214731785) (lf 2214731785)) (node (lf 12819292319) (lf 8486466154184659615816) (lf 12819292319) (lf 12819292319)) (node (lf 8120901717) (lf 7969930271034297679894) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 15944730714125) (lf 1026906483659063324) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 9150621013826612281444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 8191327260602071187536) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 1876131) (lf 7896071249239915102252) (lf 1876131) (lf 1876131)) (node (lf 100344827939109294114947140) (lf 6494019600652427411464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 129207851638955) (lf 3187075))) (node (node (node (lf 221195) (lf 1026930672914726919) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 7822320312737077985344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960776315090) (lf 909815090625380372) (lf 120960776315090) (lf 120960776315090)) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 1116978477548240924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17248559281) (lf 8634031101774372962380) (lf 17248559281) (lf 17248559281)) (node (lf 52232909840411) (lf 7969876233336327274528) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 2214846491) (lf 918834384642424872) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 7453115184498247565320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1603345245797105732) (lf 3539285)) (node (node (lf 1035923583015338118) (lf 918828888023990316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 7674737322161552801800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726061) (lf 9060024331)))) (node (node (node (node (lf 1335431) (lf 116553870016523) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 909804095509004300) (lf 16040730831) (lf 16040730831)) (lf 1958125)) (node (node (lf 7526974222789667537028) (lf 1035944469373550603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 963875879414054976) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 999907975236206612) (lf 135804250415255) (lf 135804250415255)) (lf 2105565)) (node (node (lf 819742003734659206) (lf 864776896402423836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412161093) (lf 9150548947436481200212) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510263619740) (lf 8191327237512327004198) (lf 121510263619740) (lf 121510263619740)) (lf 3506477)) (node (node (lf 1318945) (lf 1117004865827602472) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 7231799291609604079624) (lf 13490512009) (lf 13490512009)) (lf 16577781927) (lf 3424613))) (node (node (node (lf 1122437) (lf 1053936877918584843) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 8412616117599299239990) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 7305631306099873546252) (lf 14027448525) (lf 14027448525)) (lf 958563)) (node (node (lf 1302663) (lf 126452897726554) (lf 1302663) (lf 1302663)) (node (lf 4094009373) (lf 8412634141893413404744) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 7969741119849947774998) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 1261056276323024904) (lf 8633995046589074866204) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125908377247941) (lf 8634103164865969160278) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376104025) (lf 7674737355146901635140) (lf 6376104025) (lf 6376104025)) (lf 3547567)) (node (node (lf 105563922071696) (lf 1117019159478976552) (lf 105563922071696) (lf 105563922071696)) (node (lf 927853687049044106) (lf 7674566185375712411656) (lf 927853687049044106) (lf 927853687049044106)) (lf 2040009) (lf 3342703))) (node (node (node (lf 4899020805) (lf 963875882702389312) (lf 4899020805) (lf 4899020805)) (node (lf 16040452267) (lf 8634040096878999814198) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 882787994900283412) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 5436088337) (lf 1117019159478976523) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 1035937872303833160) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120901705) (lf 6493974574551758274586) (lf 8120901705) (lf 8120901705)) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 8486529180390187106332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 76973665845260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772459235) (lf 3391821)) (node (node (lf 125355869618308) (lf 8633941012189639344172) (lf 125355869618308) (lf 125355869618308)) (node (lf 121510062301387) (lf 7674638242969750470664) (lf 121510062301387) (lf 121510062301387)) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 1269899) (lf 1035937872303685643) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 8486403099391829803072) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 882796790993436692) (lf 1761367) (lf 1761367)) (lf 1117028512710705334)) (node (node (lf 3422724115) (lf 7527046286976412385308) (lf 3422724115) (lf 3422724115)) (node (lf 4765294659) (lf 8486466156383682871372) (lf 4765294659) (lf 4765294659)) (node (lf 12765561280206010400794) (lf 8191264183819008819232) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260711)) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 693629111150739464) (lf 40136939708425) (lf 40136939708425)) (lf 15369789637) (lf 3490135)) (node (node (lf 26940786663433) (lf 9150503889449974857772) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 7969903241739952013320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941) (lf 774704900767711243))))))
set_option maxRecDepth 524288 in
private def p31502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272091c0550245048602a812080db014c0364d6980fe35a20a7c07f029d0dce02c837286eb01641ba436f80b20dba6cec30f1b39363601f8d8c80d701040354ea580ee03f40a981449d4715ac017471d8f821c72750c6230d453a7e02a818d023d03ae02a818d01d50dde02c83769d3b17dc11d472f8f1a1cba74dc52714151d6e398875a9d33110c1fb46e98fae1ba274bc07f032e3a2a744c0571d113a560c680ca9d2707240ef4e9186d212ca36ac053007e01b2056c6d5015901a601e805300d10e9601f83a49d1f00fc6db4e8d873e01b2745c0f50d771074065408d8d760232075c11f002e03aa744c59b03ed3a1e16d81bc9d0b01e47144e678e861b12367c0ad1cce1b3a741c04b00f61ae47344e818dd61d126d8c04b1b6139fe23f853c9cfb015c1cc85a106e91cb632b872c8e031c040564e11848e384273dc0f51cf11d563ec87549cf3020412980ca8787020c1e14e77809602b436787d70d8a019c0018e129ceb0a0406543c781060f1a739c05704aa032a738c18100ee39c23d7c7af0fbe1fb43534e71820239be1468e289ccb39941e34e6d806602326d8c1ff1b6139a6202804b060639a2735c04b1cd30e0c1ac4db19b623842369c6d30159399e3eb87630875399601080ca8da71b4c36480668db31b640564e638d9e02b2709ce1303d536c66d882769cc30b7c13b4d71818a02fc6b847018e0207ba72fc21f0509387e00880ad1c3e1ada38ac78d0e291f1e02a819b093204823a0c7c70e811d36398874c8d771aec05646d18da202b272ece5105d1396e0e487ba9cb3141422a852309f5392602b8e48841701e41054e579c8a080438587d09c8b195c7224e55857609b417446bd8d7a1c22729c0e7046e0a12711c07d01ce08dc7114e518f9a1cda727c25503e939363428e4b8d361f2c3ef87dc8e171f0438546878cae114426b85070d0d392612a8d709c8f370c2a64e458cbe1a12721c7ed0f071f7c3c14dfd9bfa35ca3e6c7cf0f991b5e36b80ac8edf1f7c3b74e418cd2149c3554e3f885614e270ac0550332385271ec03f1b6901c602980ef075601c271dc1c30b1a07c237ec7c70df91b263e386c880d3038c0344e3185b609da714c04d015a38a408c4e2781e606f26bfce0f04e51fa6355869b1afe1fa2711c04301391c463ec87108e03389c37e46f9809e38c235dc6cf0fae1b3235cc74d015a1aec36c46b58df21c0435a86b90d8a1d2c7114e398da602b2711ce2300cd38de17f8e35815a0d6436987478f8e1d1a719c7010f1a1d2a718c1c303d538be181848706bd38b601f8d8e9c57020c20c80ca8dbb1f1c36e4e298dba389e3e386d29c4b02b436b82750e4f1ae43934e23800a0d623ddc26100ae0a4c0fa46ed8f761bb270ece1d0df138863eb86f88dd71f6437547438fae1d0a70fc7d90da11bfe05982848dbf1b7c3dd86fe9c3b1f5c36246db8fb21b6a6cdc0831b35386e35c87009c331fb470bc7df0f5d385614a811e9c271c0405686b90dad38460e181e89c1f02b439187d70d9d383602b82611ae307240fa406f80a601ba6b7c65f0d5235bc34140eb81d601a2396c65f1ae111d619a851908e91b06360872c9c17074432a46bf822e079465f468788d21dd434386bf0fa5382628881a70a99381e04884009c0b198434146c38f921b0c3f48e038cbe1aaa700c26905c137fe33683530915376e34d854f1bb61f726fec6470d5537ee3ca86bf0e760b8a6fcc1ad0a9937de34c82e29beb367c0174df3835a131c2a64df18e6637be36187e91bd137b60e5804303bd37ae22c84e308ed37a633586aa9bcf11646f2c51b08ed378e17186990a99378639987298fd61ca26efc54b1bbb1dbc6edc7df0f211af635e87369b07195c6c14dd98a3a375e2fd86a28f8b1f1432647718f9e1dc2372c6bf0dc937563b687818fd61e026e9c7810fd61f226e8c0f105091de63f587789b9f0bec141c28304f6032a6e6c61f0d45372e014802b0add372633884c7022e12326e3c25b04393716341854b1b871f343e787929b8319ac161828e897b196c25e844f08cd36fe0e582b69b7b0acc15b8dbb8102072c12e821c9b7312a425081089b6f014c07680689b6b014c1d6806e896b0c3c25a4db38106108418783c69b631be43eb87229b5f02cc05b85389b5b02dc06381b69b571d246d4c7bb0dbd369e1b8859d8b26167432a4da581020ada6d1c0bd018600ba6d0c69b0f3e1f3c3f04d9f839a19526cec05908420dba6cdc423078d366634984f29b2f10ac0654d95832214d26c9c5250a9d36460c681b6874b03ac0dfc05300d101ae0758053074a01aa0dcc1bf016606e26c7c053075601b26c6c05301da01b21d3c053074e01b225ac08308420efa257c4b50ca212ba6c4c191036d14de04183091b110e4620d805907220c1c1b845338a6e031c2994d8b883a14e26c4c3dd08320efa6c3c69b05c21f743ef87349b0b07740eb802e9b07199426e86869b0314743514d7f8fd61f6a6bec6570d0a15d46bdc7cb0f3b1f7c3ce4d79845235de34d871d0f821f8a6bac509076613fa6b9c50509f535c634286a91adf1f246b6c7eb0fd135ae32b866309961a1a6b4c107029d359e32b84d90d11359632b86650d0d358e22d845d005d35862828d5f8a46115427c4d5d898a136453c4d5b954e130c5414d5983ca0802341c6570d05) (ReplayFast.packedGroup 6 0x3cfe16782b08a6314c430386a691bf35b435348cf8aae15d2460c44f097611a2458c7a70f35227e2a6888f8f2a1fca43fc7710fdd1ac635886a290cf0b04720485390a6223c7a385bf11bd214e4608f4711be01dc03d8f7b10ce14142928f450f0a1df443f889f09c622c422a8dc90552214a43fc5250972141403d80771e8a1e0c3c8854d0f0a1df43b88f4711be114479f84671efe22c427288cf10fd3dfe25c86691efb04a42464f7b897201dc03d85050a4a3d143c187911bf13de612e82d89eef17c43514f75861e0dc27b4c5fd0d450d363cf87b0868b0d1400d834c9ec31abc3514c5781d20282447c87f111e227c03b807b18ae3d826aac7750fc1315e447889f11823d1c46f88cf0a0e11443c2877109aa119a467c323119d223e7a388df00ee01ec03a88c118ae140c28c888f086a3d143c3876107b217ac467c5b9119d315e460807b00ea11f423b84591ed222c43c1852f0f22132429985050a96355462b843507d2223a7b9c5251ee314142a64f479e8e3dbe3e58e449e4b17947924f6d8ede1e742b9864908cd3dae289832507b53da603b807b089a116446088b11ecf14bc2804f658bf21a8a7b1c1a702bd3d1e3c18f469ec33c544604f4780ee01ec7a3850511813d7e19f847a9ebb19f425b4f5b88b211e27acc7c30f6617327abc45908ed3d563e586889ea7085c15b4f518abe17627a7c2c105653d3637a87e09e971dbc2938f498f22152a7a3c8c11e8b149427e4f439e321e4a7a0c7d30d053cfe03b807b1e2a11443c28f3d8ee211a279dc7cb0d053ce635986a29e6f1e443c9876f0f9a11a432386829e6b06b42a94f218a223c82799c7ad0fb53cc6217854a9e5f133c233831b02e610040cf842f0aa539d613c8e749e2b141c78a4f2d9ca20b8a795c2170bb5392e72586829e53085c1584f2783960872792c07b00f23c5a791c7cd0f613c8603b80751e3f0af478ec1a902bd3c6e72c87851e331f343414f178ab2173278ac45109fd3c4e027874b0e8e386c71c800903d53c4603d84110f2d3c3e03e80e501953c36183839306dd3c2e1ac8e679cce019a784c19101e61aea6d5c04d090e1f646d581189e0f15942ec4d2b84860b7c36b872f059934966928d2b07163482692c37f070a3492782c03d013d3c0e30083fe874f03b402083a69d47064c08f4e2d807e0eb403646218c421a8a6a9c0ed1c59352e2b68ea29a93352c20484131a91352e6a984071a953c062b786549dff01f40b84efd8a361a8a77dc3130622195277cc74d06ad3bde388820e9c3b38740f54ef588360dc2779c2f70d453bc612b80f105e20a12777c45109f13bb670e81e89dd70e541b84ee980aa06640654ee78336047a772c6350d453b8e2fa85de9d8b17c47624ee18c26177276fce15002e06fa76ec5050d6d3b6e20586ce9d2b015474a46318c7218c43514ed98192112a76bc5190d453b560c081449da70b4c0654ed184ae06747454d97833a365a23ac4e108b211d2767c2ff06ad3b3630980ca9d9711fc0904ec98c1e1cc43814ec79b620d2a6cbc2651b2d3b162af85de9d8717c42ef4ec1833a14f26c7c0ef1b1d3afe28c84769d7b1a4c1564ebb88360dba75cc41b08953ade319862d0d453ad618383469d6700b41a44eaf8f2e1b64362874d1d5d3ac66cf81de9d5f019c756c00506ad3aae24381189d1b12640924e83860e0dda738c6c900cd39b6214830706e139ae01f81be9cc70bfc1ac4e618e7a1a6a71dc585069538be07981b69c271a6c39e82e29b630c3418586549b4f099416c4da581e6112a6aece3306b1023603a808c9ab7013c7094701809e1c023f5c0591b4d1f9e2068e828fcb09046d846b580a21ad23f1c2431cc11f7e1268e708fbb014471d47d9881e38ba3ebc07f1b491f3e6ae8d5a8f8b016474647c1880e39aa3dfc0751cd9019e02580668aef19642bb414580ee05120f4c04f03d1083603c820c828f01dc0a3435b80a20d6a1acc05106b10ed603d83b486af01441ab435f80a20d7a1aec05106b907b602781ec83e3013c0f841eb809e07aa0f7c04f03dd04660268118811701d4045446d8cb611b2235c65b08d511a632d8468841f01e410743b780f60eda342c6570d091a2632b868888cf196c23345798cb215e22b9c6590ae515d632c85748f7b1f3c3e2477d8f9e1df2395c7cf0e551c263e787088dc71f3c371479f8f9e1e7a3dbc7df0fb91d7e3ef875e8e331f7c38c46f38fbe1bca3cbc7d71cc51cfe3eb87b68e7b1cfc39e47218e7e1c82387c73f0e1d1bde39f86f68dcf1cfc37347958f2e1e523c4c7970f111dfe3cb877e8eeb1e5c3ba47538f2e1d4a37ac7970de91ece3e087b28f571f043d547618f821d823a8c7c10ea11e863e087a08c9b1fac32647ad8fd61eb23d3c7eb0f4d1cc639887be8ed71cc43b5478d8f1a1ef2008c7d900211a6e3f3869a8fc31f9434d47dd8fba1a6a3edc7db0d351f0e3f1869a8d6f1f8434d464d8f861932008c6b700213aa60c08249059938460278e109d4b05dc7524e7d883639f2727c0571c9d3a9e28d8dea9b8f02046e343bf81060efa051c07d0145028603e80a083eb015c0fa43c181060f021e2c083078907f602b81fc83f3015c0fc41f780ae07da0fdc05703f50876040821c86e301641b8411f80aa047a092c0550249049e02a8126813f01f404f409d80fa)) (q (ReplayFast.packedGroup 6 0x18cc3128057186a31fc64c8c8b01b207fc6438c3f1925321e02b8c7f0b1a093c20a805518be030c058844b0792418406080bf0092007400f807b06061d642e185c7190e087410f8d7f0d4605fc28e814f18d530fe1ef8eb6986b0fb475b4c0b8c66413a247c021002638ea237c46f19c6055c61f446f82b2054c61a44338866302c1c683790552030c05f84f10a7641aa219cc0b07120e342198379055202fc058805900aa3e0484481b7037a0be4247812b19a2331c279846f20d9123e2198c0b00aa0e347c09089017e02c40de82f9036e0de4154805920e6327c64e848f09e641b6836851b0b0316043514f81826a04bc7c0508980b201546599085825631d2836c0bf0162008400981b7037a146c17c847b20cb1a8c2fd83489ebf116428c8f5ea08f197c3534c0b8866014c02c906517f52fae300809b08012ec617681bc88730be43514433887210cc1c0838320da1acc31183790d3a2ec25ecc46f09d12ec615480c3017e015c02a80530092008429c8c0717a62ea4605824f0b1a2f645d8807702fe1b643a687310c1e170c1e38c011f8611fc2784bd9818602fc29c82a909e2014c02b8bd31816163402c805517b22fac82384b70cfa19e4428504780b2015c02a86510ca616b4151885097b302fc029805717a6302c2c6824f0186030402c805500420abc16c8bd9050e19f40e19023096e1bec32990470bb60f1c600506d86f60e0c06180bf00a641b429c8bf4a107146c23d506d86f2420c842906ca10f02fc00e8d81029d421615484f2a0db0e048365083870241b41bc907da0fe41f2840cb6d17022da45bfc15516fd2db65b68b6f02ae2eb25b6c15902a62db283fc021002617ec2c08348a0fb11cc351507b8a1a153283cc00f00063c2a83bc5ed0af141d61c48cc6a0e70164839838307123242839c05900a641c65c4837b170d387e28287e88223044c0888e1ea0df1b143a18356a0db4194835c05900a6301c1c18d4e9983113c23342a9a0ca0aa2457c2c10545217626384db10e5212602c805508b212ca154c2ab0d26217402a8cd90552212405f80b1037a04bc682485d898e0aa2424c05900aa014c6038ba9090a2fea154c0550d2601642578053198222bc60382a910ba02fc0588053035a06f45e142a980aa014c5d482a9109204c45f582ed178522be3498cc100aa0164257906b0552208442481e50b6622ba835c0550d260164257885d20d602fc0588055035a06f465d506b80aa1a4c02c84af10ba02fc05881bd035a04cc6824cc180aa015c0298d1f17a604cc660506983e21b7c08c5067974a04a45c65065818602fc29c50638be60f02830c0c3016217ec225505f80aa014c5c8cba9178604a45c84beb80aa014c5d4828d17d5205e0d68816a0bb0aac0de505b91be1e3a82cc2c31bd2415e17090558e7a1fd2829c1ad10ad4146097813518c5413e1f686a2a09b1a8c28d851d068d412e1188284a093208408b8812a08f1c44822c5c7041d410e1208d5aa0831ad40f5501f849e07aa738ce710ecd00f601e901ea07f006c0108027005a358c23c47418e821d5a81ecda306e140ee2148370a07316847e25037818e02dc0de5035816e02d430e503386120efa818c24501a638e23acc3b50c1e1e343ac502f813a3604050502d89ee051a080c17f02020462815c04d030e1b5a814c2ed0561409e22f9025862e1952811c24703e140860c28118a03f038c036426f80a2163403d85c7038609bc76481ea84df09bc38bc20d0e2e1cc4307426f84de3fbe7f7860ea03b06b480dcf2d0d1140663b887368ba310942e883170781405e3d98786a02b0484151501380ae07dc01280caa0231f2c3ce8572a01f1164806c67d0ca9402e2f583210ae540260c78f948f5f1ebc2e4500786463db2802c5050a4a13e2801c601013608ea800c5ed057609b41174fff8c0a163a70ece1d00cd30be28a810b118130ae7ff8c2f079630aa7ffc3cd079e332a7fecf970a993fee3ba84669ff314741fe4ff78c061aa27fac07d010209fc7ee4ff38d4208ea7f8c07d00fe146c0b84e918cf23a427f7c78d0dad3fb62ac85749fd71adc7f4c7cd0d113f9e1d984f89fcb11442344fe388a213442344fe1876617327efc5910ca93f762fe823a9e671ecc2e546c19e66172a148c66505221a0c36087d49fb7149427d4f3d9e7a1ada6aacd5508cd3f6632b8e4a9faf096c0e781f69fab09547e24fd3808a02827e8c4270fd53f3e2f486050f6e1fb47dd4fcd83a619527e5c65503a60ada7e4c7830f2215327e3c079047e1b5a7e2c1c903ed3bae1838eea9f871044181858d06bd3f062c6835c9f7f01ec20787969f7b034c06e8b6e9f77199c3544fb981e2063c0654fb781e206440654fb588520dd27d9c5591af93ec615d82e29f3f01547cf4faf8ab215ca7d6c0471d8d3eae7ca80cb00fe0ada7d4c3cd0796306a7d3c18f03793e96611813318193e8e72184fa9f4317842fa83be9f3f01642574f9d81e603946104c858482091464245a98b5207f27cdc25705b13e6639e878a9f2f1e543f04f95810209740654f939b6612d47c8c5f50bb53e3e13081f49f1b011c0174f8b8ace3e2633d865484fb09f43008f87812608ea7c2c1930206049a7c1c495084e0dd27bac4211ee93e066328c67092a31827bfc5cb1ef70b047a3c209056108e611c80e70141) (ReplayFast.packedGroup 6 0x22e019811100aa014c5c58b6b02b200e41bc83c901161b343748433174a418475b869f210e2e5407e8177028930d628e81729717014c0888055171630162198ba497170de406180b10d72112a348c05517160dfc1c18cca8873146423d4111806604ac0888439006604a43484baf86f63012348c69306f213c41bc80c3017e02c434984f308b211ec28d8519036e112c61a4111806604a408843e78b5e0d2a088c4390d260de408884f31fca41f2088c43902220f9c01943f58a0e114423343e78d260de4029812b177e13cc2398eb6822300cc09481c7080e0e0c1bc843900ae014c009801f07ce123c5d98b6f0d262ebc64c84f109e62edc120811107920fa41fa8f5f177a0c0c0ef85c10d4608cc2c48623176a2f142e387588223008400981108b0311cc2c043e7887241ac1f384731f2e0214217837920fe0ff21f3c4390066071c835847306f203ec1f38f97067e03540428075080e0e0c1bc805700aa014c009801f0d461a44278847f1fca2ecc64c8bb704821acc75e81df050e19f411d8e29054605fc1578bac9fcb0be46434f9780260de4010811087cf030c010801307ce418c1a44e0f9f3213ea6cccf970aa5082e10587151f8d334617582d8887300cc095843899373f9406180bf00b201547074439806604b421c4c818f2a1cea21cc053038e00cc1bc80bf016204a45e08c8117e60dec6018439037932462ff8d8088730be406180bf0162112c83084389903014c019812917820de405f80b10042004c0db81bd05f241341bc907e975f008400983f3175d071e6408033038e04ac02c805502723342640c37919363244247c0210026123c2c28473069217ec6404c9b838e00cc6488c9b025636627a0c2871d79366602c805520ea333a64dc62d0c66326a653c0c3017e02c483081b7089614746404c9b86f2030c05f80b10d46112c28e81b69923071c8448033026a071a5d7c473068d2176331848b0efe3d0235cc3f11d6d071e02c8053006601545d086b910ba071a219c5450865022e0ac808a81a301e40e1801081170344045485d80b2014c02a8ba101f60de406180b110ba321c17c8baf17ee112c8308d80975f321c029805900aa2e841768be5030a015c5e582f517ba0904146885d01c2324471487df00ea2ebc0b18b749923014c02c80c3017e102429c8bfa90bb02fc05881b68d7300cc23f805300b201545d08379017e02c442e8bf909e204a482e8bba838f04a45dd40338d7200cc0e38379018602c4647c44b0d26320e27984f10a32318e22c847a986b0164029827397722efc1bd8bba838f071c019827297af01d412080d30db1079e12081e6971701540298b9f07df0dec5d2427380a641cc5c641e7848e2f5a0e3c1e704e6071c1bc83ef00b231d406180b10c66112c05f84399b0206da1f7c1c700b201540978c6083cf079c1c481c700b2326a154c679096d09ce0f38389038e01643168c9a83cf071c01980591921071e1c1827280670de40108013006604462c28348818304bc60840338872014c0e3837906360aa402a8033090e2df461a8c62806710e415481c708260de418d86b900ae01541f78c3518c6320c0c3803318420fcc1f483f519420c0c7728c8f00f609040ff80d9009238e402f874702220d7c00681e71c5100ce1bc831b186a0f2401980cf1716323c3178d991de6015c64180c1016201241428627043e329c127808c9b3311cc6cc4b8b819e00cc02b8c830092004c00f8241011a087c2c281de87df014c2098055171a2df483283dd07de061c5c58b6900a6015c5c180490c4a18dc5c98b851f861d1c81844398d7210e419f906b86f23662832c07500f62da41f48b8a88731ae4010801306f20d2c23981c700a60e0c15480bf016215142fd8b81087206f20e3c3790d720aa405f80b100b2008400981c71936151463a81bd1b320be42398f6520c9413e02c80550ca6193c25b41c786f241fc06180b108960fb402c805518c2014c5c48c81038d327633186828d731ae482782a90a423e7c1bc80c30162112c1f6885d00b2014c5c78c9d06fe325a827ceb70d713f961bc885c8d73016435c8fe5193a0e3464d4fe5870a0e0c65246b980b2014c35c8b889f032f042a28c029c77070c6ad46f9848e1be267ac6c31c892ff65fe83cf16f133ce2838fe4990b33cc1c18cf491bf1a0c46f87c8987f19f415141c7825e31d20e2c1c7038a193235ccb8f07022e32154c053086630fc1548e3b171a2e3c1bc80c30162112c830805300ae2e0c02a8b7d00b22e2402484f309e2146423f8459190211ec5c083dd07de05e45c58b6900f6103406886370c4a2e145c98c850d723f0a71dc2a9018602fc02c80550972136426188b51c1f14e42574ce38ab217942ba4c9f8ca6193c2594c998c5e3b92088c24100921b5c70d811103d132362ab8572909319e44244c819e72321a61fc43306f20aa406180b100b230fc64d844b190212e426c84cd0986229c45a8c8b8a323d5a640c05700b2320464d8637191a07fc41686890fa61e542a585031d6d30fe219827386f2015c02a80490042004c00f837f070a30d46318c83192a329461f84730b0a0d240ef821f0c021a8c35986350c46321c6478ca718f203640ff824104e610540bc87f71c1d321e05f8c7f816206f261fc37906fe30d42478c94986b030c058844b0c6e))) (q (q (ReplayFast.packedGroup 6 0x149c70451998a22143c49f5197834e3ff28cac7850efa3722874c45921d1464e3be8784a3231444282895aa31f35b443350ab8a2242aa8c6c9610bda242287ec52521f9462e2878505160943a627190e8a31314142878b0aa30f29a41618aaea30b19ec2b48654a30714145a651818a0a14444ae517d8a3245f28bfc2c30fd145f604b8341080145ee15b82b304ba08728bcc50514c545de2fd85191e7145d621a854aa2e714142878a88856b0b0415a51718cae3faa8a1c6790ca942ee2f285e9120937c62f291428a8f0b54158453f858615042a3853f1bdf37c417145418586359485d87c90a8237ba49dc50f0a2224ea8b7c50f0a2224628b6c04708f545ae29287850fde42848b4ce0322cf050c7a751658586361a897c26d1b0d3866302912f1c323eea8b1c6770ca945862828a00a2bf17948a550b58bfa42d24a2c5050a2225128aec19f1f61456e8978e1922a145662f687b6a2af0c8c7fdcfaf1ff61e8a8aac44f1675381e28e8e06a213442434151538f3e1cda8a0c7831c2e3c548a085cea2a3181433386a6a29f11443bb514d864a3db28a5c55922931a243e5879d0ae9451e2678e4b8cbe0aec725514585761f828a0c2092281450e2f489daa283050c15b513f84123c5a89ec7a70f9144ee2ab86611af944e60d68d98a1871cf472a4d558a4e430a3bbc65b1aa91b9e3bb86e7028144de16082b0a26b19843425133885e180c31d51318086028a812c31520492b962d985bf15c944b62f2912ca257032405b912aa25f156c30285c8961f1e7c83e49fd961e17b42f589fc961f287c2f78b0ea25b17a42f389f8a2570a1488e51299aee08b204fc043013d449e0d48e129e3b0b0c17142e58dee1cf40d482bd056e0ac40a182c11e3a0b940428269047544962f385e51621448e074809ea2430fb46bd8688a23f3db47aa511d8832109431d511b89762d0288cc5271ff9445e0a782b6a22b17943db511385ae0ac2888c65f0cce2d5a887c2b1032a053a886c5590bca442e6d08574a2131f2c3c18d60a20f19e42d651058cd214bc3f45103878e10642005101834e248287fc0c705b13d0e7a1854ca1fb149c59a50fb8a320d0423d50f98f621e7c7d750f78066221a42bc03310ad42ee16190ba910300cc44050a38cc6428a7a4c7831e9143d6077806ca1e718145a450f185820a3a19bc33717d543be22280caa1db0b043554e5d9cba1a0a78bc5e51e2d43ae33582c30d513cbe28e87cb0fa61dbc3ca8f2ea1d319d4256509b8eea1e8a31fd09b0c7e19042e6901709fd426e3ed8f590f02426a85cd0b90fdd439e329864f095943960c98103029d425632f90950f61438e0a182b2963314942938b18a04f19d481350e1898a136456350df88a240126e9c451200a197c6e950dd805e436e23086549bab114478a8dd508cd436630284d911bd435e30288dea1ab118408e8f5ca1a7149467a50d19d6e1002867c52516a5433607086cea1971e043c7468782161a1a6e9cdd30d09432606281bca18f370c34446c38d861a0a2e7c55b0c0a173a862c5270a99430e720888f20f543060238400a17f0ce420050bd8f661fc435450bb9e5a359285cc7cd1c8942de0c580caa16b09fc80f50b38f6e3dba858c559215942be26684cf15d942b632f8d7c900b00cc4024871806621c2852c659214942ae0d4815ca153133426784bb15b542962f290a4a14f31ec6528545195142962ac8f58a1471314725475988221d62137c23f04dd407626e901c9f2f10947cb4dab830e36aa3f3c0db0fcd1f9606c87e4a0fb179483e4bd7809e2f5a068c04f01a13f8e2838fe2a05b060c8164fc1882a3f027dcc2571f713d9e22a8f66a14314147a247e381ba1f8a3eec24b0fb91f6602887d89b2714146c95065808e419266bc19719ad2fae28e8beaa13f17947d74fbd81b23ef22d4c2630b513b7e1618de8918314344604ea382063a8a3dfc0ed1dbd033e06787be9ea317cc7a84ba58b2a2e9284ec58d2081426e32484fea133109c24a8f0ca12f0abc17d50958f9a1a12849c1c903e942463cf8574a11f17b446747078bda080c467879d0e0d42360e481f89f433e842ed508b81b24102844c19f0aa13e9e1768fa6a10f0bd46055041a0f2410283fc42b033a14e2811c1c3204541f61928faea0eb19f433d8372a0e71e143c4879f0fe615d432286aaa0db0adc1188dbca0d72cc41928b149e0b038c782506584621614831c1cb03bd418606a840b0119417632a8db1209b15a401748df8cbe237a818c3071d75407e359863aa023166481d4f978baa0f1a6e3c1cf1b8d335e2118538999b040c70a4ca78bea15ac1dd85d8993705940a74c0b81e206f2602c19905b12e9632786531c162e2e12a81f68d23011404e458181da38b2247c6d500de02dc219c01b06dd0fb62f58572838f19842ab90110d0904462f58d7c8117163480f4033818602c402a8379038e0444019808b070a0dfc1c18ccd19ae41fc605844a81fb04d465c408b80aa014c64d8ba6806701540298111038e0de4019808b172e329c2478690811701541bc80c30162008400983830116112c3488cb7068e0d247f2858081170de41bf8383011602fc05880550a3a03f40db8cb681fb015465383ed1961022e75b837907060154348848f196d00ce019813502220de406180b100aa014c045844b1809) (ReplayFast.packedGroup 6 0x1f6c6c387810582438c6ba48df8a0a3d223a8c2bb09a23d2a2ffc2bb0b0f06b4861869a856b16ec15a44bd9902395215ac5870b720ad425e88df15922c944da90af0cbe1a0c3e887510bfe2b848ed8b09086a01941c74ac991be12f415a85870a0a149455d8acf09b21a243e986b30f2a32442a5843515ed237e25e82b50b72161c5998aed16a614342ff85251fb112f615a84bd15de17fc2c38ac909b247748d788df235e2b2426c865f0d061f2c3e48e171ada46dc5b285af160d2d9626c865f0d061f4c3ca87d10ea21f2c3b7831f086a4812564cac9099e27a42f4865f0d061f2c3e48e171ada46dc2d78ade95df12f42dc82b515c6161c59384cd136e077435985f90d4636f40b2814b02920a94279806f023e01945d38b8f02522f022b1c45f0ca912f615a84bd0bfe161c8ee865f03ba47342c385251576478c5b284d91b7a050c43886830ac61f2c3e487cd0f06385c6b6916b09f639648db83b3089a2bbc8a18af496cb161c55d91e30a4a16bc8d544bd856a12f42ffc6b3192112f62dc858723ba46d42c384bd15f22b441d99202897b46d42d78dbd02863f6c3c387890f661fcc8db8aeb07ae2c5215ac5b90b0e0ad425e919d164a2b3c54d8b330a4a136432f86830fa61e546fc44bd856a16e425e85870bfe2c9c5648a0109b217a446fc5af0d1247ec59145ff8a0a161c29285ff0b5e2d942f488df2152435c54c4b6593ca436450248df8cae237c26c89e5057642ca46fc65711be3fac30282bb140917fe6488a9d141217a415d91ff0c4618d43029151134e1fb41368b650f6d0ad62dc84bd056a42bc2ff8b53155a286434489b50faa1cf45f0c1ad1ca917fe22890af0a1a324428e852515762bb45128ab90b5e18cc31a8b5b1382199c13685ff07ea1db46b687810d562bc68b38fda8bff14942ff831b21a20fdc01e83b11b7a479c66b838917c10ad62dc84bd19220ad40ee858715e217a44f484cd0b5e188c50b896f0c0a13cc037806518112bc615a850d0cb6451c2668af10b5e1a247f587cb0f92385c6b691b715560aec50b4af194362abc15d87db0b5e1eb47bf8b50856b17fc648851d0a4a2aec15a85e913e213342d78633144645443f6876f228247b41fa4abb8a4a143432f84cf1e321e143f791691fb50ad629285ff1922147455d84cd0b5e18cc5788a23056a0aec55b42b58a1a196c15a914f23db0ec418d83f695e345448ad87ed07621dbc8f683f695771494286865b150627c415d87db1ada45448fe44bd8b0e47742dc84bd23c62bc455d8a07159e2a6c9038b3295772aec90183b3150a2be44f992078cae136472552038a4a456c8ff84d90d121f348b551ff8b5e2cc225ec58723ba16e432d84bd215e47fc5a991af155a392c50c51ffa15e149490187cb0d122bb47ecd1f5162d12f62c391dd0b723f648d7865b03ba451c26684bd15122c2c72589f6897b133418f8435097a47fc34487cb0fa21f4c3b787510f2a4816236838f026a154a8ffc65b239a286c4648aaf16760aec2b187db0eee1eb42268f7f0caa19e45a84fd98b0e47742dc865b0a4a3f6426691f524061f2c34491b523fd480e3c192019fb6050c6de51ff93fe2a4415d8f4a9fb347fc5628a7513c6197c26785e905763f628ffc5250766179c6e9915b23fb16bc5754af1964e2a545788a010cae0aec8f74abb94ee2aec4f28ad107660aec32b82b4a3f71f2c3e48e1723f335b48db51478cb62b8c4f4914714f546ae5678abb23562b328fbc78109f53d2e0d68ffc897b13347a584bc953f2a7c15d8a0aa3eb0c7c21a84cd1bbf377c1fa51f38f0a1dc41fa51f188aa148c6e451ef959244e621a9138a3db0c6c1fa51eb85260ac27bcc2b71ef20aca8d9c66715ad416613690588783108c1e04fcfa36605ca7bfcfcf0c0a156c7bf51e9835a0ba28eec50d23b9479e2928f499e9240128f2c603203d373e0a481651b9d0f5e22883b3099a0c7c21a846707ae1d843b951e3a3c617bc2f38a06a3c72bdc2f489f2a3c311446b951df82da05c407280a09aeb11446ba51dd8a1e141457851afa35e179c2f489f69fb711447ed45638ac615848e351db96120c7c57051d98cf214e4250842b0b59475e2668a44a1c309b417050a989b229da7e9d0a921c23f4a6eac5071ba947562828b26a39b01fc012917a9fcb03cc7034fd3963e130c568458798c60d0c199833f0a363bfc2c381d70d463f4c7f291c6a0af39642918f4898c7318c28d905698c7146c63191cca3a70ecc15a51d1a3820acc8e7c18f02d947362dd851b09e211f28e5c4c7142547262638b3aa38f00bc8e2c14b22f5470e05b85349fa73bfc0b9816d1fa6052c058802e9dff01fc77f51c182da05c407281bca37f35d472c8b02a207440c1ff51bd86120f026d1cda3017214e28ddc5231e92358289cc4db227146e621a8a7aa36f156c3028f7f1f7546d68da85e70bd227fa8daca250bde2c5a8d9c69d0086028411c91b183660bea8d7ca190bde2c228d6c527153d46ae1d9915aa0af17e47b046a9a0ae1aa28d4c52f208d469e0ce82b2856b14143ed87810f861ecc29290a1200a050c32486470b9a1fa410482b4a34b149c26288dea347050c27f51a18cee405615882b31b8e05240a590148e371c6c39b82e105d20b040cf82b102e60824042822aa33f1edc39a82e8a33b14342828b24a337)) (q (ReplayFast.packedGroup 6 0x1e8c6b687ad0eea46dc2338b51089a113c59d86791fb2227e2da84f290d7117c2b391428ea329b428683630ea228944f084d1035a286c2928dd50a9a27fc3c8851d0f06227c7ed47518a1a0d8c57d865910d62ae43a88b5290d714341b18afb0cb221ac7a58789240214342ff89b690d714341b18afb10da21ac557852509a2375458782b30562050c1048fdb143e1e1c3c183230f661e446af85ca961f0d8c5578dd509a21494435886d0a1a0b0458781431fb6287c3c4878306461fcc3c886ad1abf15342a586090c0e068c5b3c1ab0d9d2c3e1b18dd5152214748e84afb8bda17945124aef8a1a14947ed8e431bd129b65368363164e2bbc1528a5695df2ccc6de814315de0b04158820915ca2be41d990a1202e3c5a577c1430a4a37a43f6878321420ecc57c8ae58d663762536c36314122a745038659164e14145364a9fa1360fd2545d0f90b95082e11f820a94db17fc4d34a6b8cb22c3a503c5ed0bca281a52cc6831af63fb24fcc1ad178204ac65c46718ce2045c4fc4a35857639847d84a1fa3262aba4fcc523229e13ea4fac66908aa14bc7d186aa939b0ecc6af4997805247124cac78309f5227e0a191d090cf025c61a4793810639923bfc14302d91dee44f86aa8ce73e14091802922f50d8e15582b523b60d8c339877f13fa1dec3c9918b1d4e219c4e6865b0c822cac1d985bf035a40145658783086a1e446c9486795e6219c29281ad0cb63ff23c9d18b13fa2c147538b210cb616fc89c8adc8ef71dec554477fa31627f48a3877b057627e450f8ea714060f5c2df89ea8ef73a9c54b85bf227d19ce15a91db13fa0d8c8c5877f0a6626543c990fd13ea265c3208673167e1dec6e482a714d919ce32083b322b640145b38789078a0c5418b87f30caa458c76f867314d5265e15a91db13fa0d8c8c5877f132a1e4c87e899713eb2bf422a877b1b920a9c5254793966a43f40d684c71ffa153432087930efa37241538a62932b2acc5458aa9076643f48ad85b315611dfe15a8363228e476c4fe877f057627e44fa8a1e8eff462c5598aa115160ecc87e84c722b646ec21a8ae48b6f09b41144363856a476c4fe83630b6e1dfc7538525132a14942828659139a0aec51a8a070b7e47d44f74a358a4a0ecc8ad8dd50b6628124e6c1ad0a4a14148e98ffd09a226924cac5050cb206b44338ffd0a9a0aec3c889f30ede16fc22884670646278a433c4d113291dfe32c877f0a4a14140d68997057627d450884550ef6131c6e4854d10ce27324fac1ad0a4a0ecc8ad89f5146714142638fc91ac127d62d98a0e932f06b429285050f6e3ff43f684c71dbe474c1538a5e8eff149428281ad0efe27d422a877b098e37242a689c510cf463c3c7477f835a0aec2ff8ffd098e265a2dbd1db0b6e3a9c8ee83630cb20ad44fe877f143217fc4da477fa3b60ad44fe86590b6e3a9c8ee8aef06c616fc3bf85b723b60d8c75385bf1f5e28023bfc65905761f0c8f787a120f916de1b18659056a476c4fe85b70a1e1dfc43382a714b227240d684c721b1219e161866b1dbe1fa43f98a9f0f2a37ca3bfc5271d3617fc4d445b795f627dc29382bb054e292482c899886c7476c15a9173225a16dc753852506c62a3c54d85bf23ea2a021b1c52513fa0d8c1d9915b1baa16cc54c4363950a16fc1b145b7a25a14942db8aa508aa1dec6e482a714691dee33485250ef61dfc3c187f31cb2459c35545b7a25a476c29282b513fa156443383b322b637547e682a7145a28cc22a85b7098e237c21a8a269f9b149415a91db13fa456c143866b1f9a146c8e8814321421e1c3c487b30fe617347bd86aa9f9b434454c81430ce63f32433c867054e28a2433ca8708aa14941438dc921861dfc0a187f310ce0aca896d1db056a27f45448aad0ab244b42df8a7aa3cf191c6b951e39bba0fd26eac4d11ba9476e28e91ae8ea314943a851a1857647a282dd05b0a99463e8c791a0a37f052c03f905d08f5458628691609d37149474d51ad8a4a46b285ed0bd0b9546be2fd8f608b9715642e54fcb9f9645ea8d5c7210f494656286850516413cce3e185591e6543468688a94a32713448a249a5a33a26928abc1e50b1d453e8c9848ca28f2aa415d8a14a1df10f48775145a3e647828a0c6e30e6d44fe2868a8b14fa0f5c5594b0f961e1ada896c4350642260426d857300ca1d4e3d18753071d3ebe2868659056a27f489683251f5e1e8c3d087950f860aec4f484cd086a3cd2896c50d0cb22bba82bc43520ad436615d8ffc9ff71e0472c4dd587660c941fa8dd50ee6050c3d9913f056d263e0238db106910d8e32d850513fa3fec89683d714fa27ac1b1898e9ff7114432d850521ae43642688ffaa25b1414545899b0bfe27e286cc50514ea278c2ff8986a1af13348ab49fda25a27f2868ca2b152642be22a90ae9f9b45ec15b80291f99430e5148a87215f148c8ca8e589f9b00b42318fcca03319648864ffb864a3fea4d2cb2b1536281c80c89a4932b2a144f9899515e6406632c85fe9fb312c425984270a712b1e26d84c7158d3dfe80c846c9e9717a48a24f4989b62b4278dc65b0a1a3faa78cc6631e35392e063844a9bf30b047a382289903117c6c24b65960646fc29191949593464c6b0436384da2b2218cc45f06c60c6257bc6571c952bbe4cc89f70bfe2a22564c65b0576) (q (ReplayFast.packedGroup 6 0xac46f6817283a70a2c0e382b503a61434287854083a70a2c152828b0346071c15a8f170c822c8426781d28c832aec6c187cd22d60ecc2a0cae515e5074e15a81c70346150478b8f190bd2383c3e587c91c2e35b48db8b491b7a052432085210a7210ac2138de901920b041588dc7043a074c8834641932e0ad42a081c70346383c3e58f190bd2385c3e48d6d236e2d2433c8dbd0292047c1b18641089a12c425b836909e519064cb828b056a15040e38b210346383c3e5876f1e3217a470b87c91ada46dc5a48dbd0292047c1b184670c82227c257464186d22b7418f8ae51609150614582a50a660ad40e381a316360d8c78b84ed0ce643f466c85411bd21fbc3e68d828a830b0414682b11b8e347a145c1a3038e0ad48e68641134a1a6434a8505135a11648c58aa9117643ec32f84dd0a821a0c53187cb0f92385c6b691b705162d224d2c6411422116428d82b508f6011c4d2900f039a077a508c1a3038e0ad466a8f190bd2283626e91708c83068c0e382b514b6190434a8505166a197c26286830f961f2470b8d6d236e39045a482c10cf640524d6c1c7056a4652320c1a3038e0ad432085e9141a285474d865f098a2842320c9ad0a36068c32b81c7056a47440a18641216526b60d181c7056a2c6c6f885e91406283450a844f0cbe3a6c4d64df18cae3fac66aceb1228e0aec55d8a0294b7068c0e382b514b61a648bc850515523a6459a4a5b8346071c15a8dbd0286190452d8df10bd2272c5068a15058627d252dccd5166a2a846b98a5a9e33280c55d8a149637133c2628b1a9e2f294c55d8a629d632a5c55d8aa89c1f360c5314cd58cae428a320d14714da2a8415d8a0c8347071c1b182b5034636f48c18b4d028628842f4851b0c822ad41528a6f215e2d048bb8cd48c83149415d89bd035a17fc13682e90c82383a6b9c5250cd63b7c16187ed0fd21e0c3208d729d3313142a04e658cf219542b3c567209939862fd83351d3137ce16090e309f537568c2802e915f1de46b684550a5e1234355810f115d372629788849abf19945524cd588b23d5c23d84e116cb011c1a48a5f805a077a519c67920b9284622a89ad910a1a0a4cac451110b1f2c3e487831ada45a427d46c38cbe1b0a38dc50d1341115e7208fe90fdd0a2e7c59185238d071e14581a3038e221455d82a508ae28645338d830f9617b4267850d1eda0c945728b0885170ad428d8dbd02860a2c38d82a5135a141432f85251422297c4ca84591eae138423d80471465297e2f18f38932b149432f8dbd028629b428290b114be360c6be87cb0c9226524d6c4dd0cbe1a0c5b287cb0bda1e744d6845908f632f618d8578935b137432f86830f921de48588a671672149c6be86491b911c6e1458dbd02860d8c15a871b0cbe146c4d64a5585764162508c45b08f611dc18d832f097227f434187cb0f3a1e0c2b9864909f526b61568a5514da26b45088aa589ba22824d6ca6d0a0a19642f68cbd135a17fc5524cbd8bda3eca38dc28b0a36137432f871b16cb228450c471b8cbe1a0c3e685ed16ca2ab44da82bb04da1c6a5b2c5ed2295295622c8a5494db131478c49a586c60ab2145cdbd0286146c1b182b5134a0a94536828b14e642bc5a38af188b23d5c23d84e1008e077c0168a3395ca0d22145c525132e36f40a4811f0286146c15a8a3308b20a2a519c47b0636011c84f81df0f36072c6cf8d6d05621974876428b86c614cc29285050a3645dc79c828b149e29841d989f514660b040cf8fce85171494282828b160611545b2428b8cd6156432c83b314b213f418d87850f1211ec3f9844d08b61aac3de83c505163352536cdbd06c62d4c2ac89a5054a29a446489970292047c57d851b0aea1e6c6b687ad236e2d4453684590cf211ec02391be94db2cec8e48533022e149c66c85b509e1296684f83b30f361e0427e49a595e214141b18afb0cb2269455c8a6d14492696292850506c62bec6de81430a36196415a85590aea44343cd87811cb213ec4d2844d14b12c3e2708f5695e30d8c4598b5314362abc57d851b136e09b438d879f1fd929b62ff89c094b30ab452ac47b0cfa287e0238eb0934b2a9c15d8a1291672abc15d8a1a9143179452c4885899e2aec22b8a19155a17b415d8f1a88af1794267914a838f068c5038885054a22cc59288a11146467452a852509ba360c3e587c90fa61f343c18d6d0f2a45ac70190470a9a152c16082c90596102c06f82b30da21b640a187550e6213ec22b83b50796071c30748b3940e42c40d14885940e0ad44d281a30ea313748af41a3856a0d8c0d18b2d0ea22ad45a685250a1a0a9453784d103561e3c2a6819f1b7a050c57782c10562072c10e86b304f60bea3a8cb2d0cb62d64510850d1e961e249008b4c8ce317ec20045318e321cd20d1c751054a29b43a8836303462d4c53984d103561db41fa832515ca2c5a0d5c5250a1a35b43c08af11bd1068e1b18a6d0ea214344cb8afb0cb2156450f8dbd028605247ed811f0f0a1e1c3c4879f0f661fcc83e909f1e4a46dc1918b0f0a1a3f6c3c287711fc614943c1879109a2153409481ab0346152c3c487f308a219ac57786710f7a14c416082c905121b3c1588051110a236c4598dc706d232f2587cae5149d287e1b18a6d0ea214344cb8afb09a236f40a4811f15ca2c2c192907d0f36) (ReplayFast.packedGroup 6 0x336e0c9812092ef1a7c69481a30b5e32ac2af8c570a3600f469681dd00de25dc0b582b100fe050c0a4814b04323f5c29c8d3101960f6407b8fd302420a8c328855f0a3a146c3128f5107620a7614e8cdb16a934c6279805500b234c40424d2d98ae0ab2687d05d142e25bc51481e51a1d1bfe06286fe9a53315c01e81a31a52095c14288af12ef157c28e829702d6195415789769a53146c2798c57034636342af82b10102094c14280b101660acc0a582ad07b23f4c09080849a4733c482e909b1dbd347605b828498af1acc2fc8efd0d6617e43518c57198b059463d4cab8bf2184c88e8f5098f70bb41594c659d46021262bc1db18ad2ffe68e8bff03fe34b262bc03d034631947a484d718ae3b147a886130fae1acc0b582af10e2373a632c03d09e60774037816b0292052c152811f0109315e279855f0b5e315a010c02101860efa62bc51d096a05ac0a4814b19ae0a9408f84af0cfe195418a8462945328044f4831f13ed05a6184802e81fb0c2488e83be810b03f463d8b8f025e319201ec0850d6600f42fc8f3915ca077428d816902ce0acc0ed82eb05820b4c8178c57016e407c29c85850c0628a207ecc9701fa2e9a64bc12902562f02514c4f30e5a3d248538af11451324667b8bf3026a325a640c40f1a9128a660381351a0927e64ff8a1b14123fb48a543d7934e0f5c4e0420d8b8e08324bbc6530bf2176c762861303570c541df40858b0a021428d847b08fa116427840858356076c04241ab82d2058c8e8408583563d240d1855f03563f4c0ee807d1c8a1f2c38c8085014202c41ec82ac90af136485143d999024032042c5f90346157c03e80851922188c2ed8ca70412215c6c2814b221906ae0ed85f90b0a16bc03e81a30abe27e40a1814b02ce058c3518eb70c6a188c2ed8f5104120abc1d88f7519ae06ac87b8d85194e0c5401e808516aa0a741ec8d35057625dc39a87ed21c23ec47028d23132525de15d87190f06089c850826d136d0f665aa91dd230e0b0c2928df0853b1954279829d198a34a43528caa8357068c7a88f750762157c03e80850d121f2c38c88571b0a329c18a91dd0d121f5439e87d30f2a1f2c3af87190f9a1f2401e808519b606ac4bb8cf522d60f644f489f71a463eca1ecc2bb21c23ec4691898c8357477467881ab0bde0f648b591b883572a1454481ab145125de8ee86570586417415d8feb044e17bc136897699b719548ee900d053a336c7d14857906a206442b82bb20ad27e64fc816923a127e62fc81a30abe0adc159825d1ca616bc7eb81dd007a01f489f90f7225a18943118613192240bc4578f03052a0a5c32a89f919033d2c64049f993f22d528a5d1f513e127e627989f8a27f0adc159825d1ca60b0489691398c061cb2896c1dd0bf2443462b863b0d3e05b2886c51d02d943e615d90e09c0b1aac6f48e04a1b302cc8e148bb8cd222ea868c26103ed34f6132861c9a73109c1b84d359412273c5778a1a9a6312e42578fd299e327546e989d899b713cc6628d290d4a34c2662cbe919e204bc6624cab995630240958cda9a53341469e82df1a5d348e2a28bdf05be34d45f3837f1a712f7e5ef8d2306fe34a2861c1d322aa2c9a698cd071a620b7c39650b9a23a0f0a1ebc9b713260f5c4cf50a982964742851ca3b099e291284dcfed0d121f2482e82c313aa06ac4ec505d938e2aec4e450598b8e1d6281ec3072079415e1368226a09b09b41005017820a195280ac0c706e1124e24f84930ca926964d28f489fdb149450d4fe9883a112a40cc03310313f8e13181f69f9f06b47e6c50f1f6710d42a94faf8a4e2cea7a4c4d11e910f5e2f383d69f4746b47d18e4515062abc5489057154d3e8e3e587d30f061e54850854b14f63db621a8a88935b390459d44cb899626b27a5c67d21b53c6e22a852f1bfd3c6628d8d6308ed2d568ee8b549e0741fc29c8533033630fa773c6ad1f7614945a84ed38a4a4512758c09b1ff13a668eb8a569c1f383c54184cd1539383e26790a89c0b199c5384b559c0a2d524fccac713f2429a563c4d1158d26a62938525135138162928aae9be329a45278a5723ea29126e3c143215d0d8e32f83629a3f14747814ccb83ca3702663c64709f12d565488aaf153a47d45414af18a4a2c9c5718af11615237e29288de95e310d418f84cd1a852ace1618aee9527390c27e4a5ba172411a519c2d11da5284651984d5142128ce54984c914ed26b64d68a9c8997135c2654a11898229e2265c4cb152526b62608aa6934b135c26f89e487c30f84351499788a2141c32048d59e4e0ac2468cccb173e0e0c66344ad89663b9c2564835806620d245dc667168922be05a80b305b117262ac85c8913f19a445746738a0e144c524428b864a0a2a320d1f70fb515068d5822e86c719a43358a60856b0ad4283850915f10ad6593851316150a2e1918ac483a7114422a8b1e838f0aec13691648347071c1b182b503462d6426e81d30a0a2d2a0e9c1c7056a068c0e98b4b0a360d8c5ac88d511a2265c6de814314da2cfc22c864108f62acc02381ad14662d5470287d30f2a14942a641d3856a0d8c0e381a316b22cac55d8b4a8347071c15a828b03a6068c8bb918a83470a2c0e9851b0346071c15a864109ba1502320c51b15e1150632f90fd0d061f243e98d6d0f2a1aac2a682c1033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1326264894309aa24b2264c4c9098224aa907c5ef0459056e0ad9000a36719a48d9520d8bd6278a43fc87f07e90f961f29032a41711648a15209889e12fc234520780fa020474e4cdf8c02360261dcc711876055c66f4fdd80fa02047ee520588aa13ea8cfc1a9233d31b60ab8c3896ff2dfc5c0446f88de31b25eac08301023b0a5e3cbc70b8e2f52901c74706b13a063a691c68fb31f64740902ca40317f47b051ff8d2632e284bd097047547f621283be9d8b02040418ec4a3f70afc28887b69af735ec2bb51f78396417a8f9c6651a8947be33d82a2a2af085c10d81de8cdf19bc8ab51ed87623c1a8f4c4951b393ace00c8eb2a3cf3d2c0174d2f885634ba8d3c197234d475e06c91d69a1b092c123823f1a19475e06e80e1177d474e0bf8177172d1d0629290468a47198c2918dc486530c041da874106510d1e2b28346a39b18447834c3182b2054c618509d882a42728e3c17b01be1b628e2c41b06e9470e2928d6d0f02479c3534ce18a3211f261ec19b0a7930ce619815702a630f2619cc3302b23382636cc6d183931a66348c12a37f006c0364c6d98ea05546364c6998d2055463748838b8e220a65fc1ff197d46f6013834894b3142452c5033884640ca8ddc17b0d852df60988b7ca373073c74451b5861a0d228d5c5950ca9464e20c91bca2d3005c8b4518f8056005c2fa85f3069145e6015814e98bb066c0924b6398ba2d8c5c24c4988161054624516980560d228b2c1ad124524be292892ea2bb066c6c55159839e096c0fa4cdb8206336a8aac421061e0dda8a7cf1306b2452e005800f1ab544fe29381ad034e24727d1c5f31f4507ee13181faa2730664092512d8aaa19e41b485ac9ee3148c7b8510d880a10ea7fec5111ff9115e2628456a1c3198430286a68dcf1b9c23650db88460efa78ec2bd1e3943262688a08a167146420050aba23a184c2ec50a98f561fc2853c603216922b60ed88aca14715643d08574a13709fc845c6b305f53fae32b8517057a3faa82fc04702d13cce32c8f32a0bb17f479c4e99897e3a6434450598482422a82bcb590bd62c5a7f6c2190422068a7d9c0e108751b4e02586d29f63168477546bb81de014c0ce86ba9f5f103418183569d57061c7554c5d826a04bc62e4fa38abe176a65dc0d900cd31f62b28e4a98cf015482f8cbb18fa04bc6334cbb825604d465d4f578a1e1eda796c3b10bb122ae2938525115536866d083ec9e5714342678f429dcf14944ca4ee59cc21cb2750c5e50f3a233a74cc7cb0ede3302730c2c11e51392e2fb8f2a9c670af48554c818a4232021a3c5f1068d347e04d8d1e8b9317942e445cb8bca172a695c5191cc12516286894487f705ec69543f987f61a841fc4df58b1a3f0c71981ee9be316346ae808a9ba300fc6fa4d998cb24562447c54b111e1aaa6abc6590f6d351e28486b69a8b3cb43424d2f84b23eda691c1a90a221532687c5251bd133c603e808307fd32ae08e8c7f896634e42584c57852e195262ac30320b1312e328810896c704d40948b9c9177197c45d4b558832112a42bc8571d3100860ed802095e3146c854802e945302d486449f98a4a3eba37fc18f02d5158e017814b05650f5e33e85628687149444243338566063c7bc403da3e6437a010c5af004212e41eb803d1eae0ccc87b8033098a21ca01ec0211e921374010c02118ae0f5c01e817102e6062c63f85af06670f5c77f86ff066600f40b9817118ae062c1a181d71b0a358c78c8103055a13c481b867d06e214e425b46ff866611ec22e8d8486670ccc22d847a877b35b431e86aa868f18442ed43318cf2436a010c1a3004243dc2d787d7007a315c1eb86ff09e607746a485f90d4628a41988eb70c6a188c2008f5116aa3dd41de8c0515e235146ab8d2f1a9e09b41bd899286630cc41a383090c463d4237fcd49108627e437f8a2893f3282428685f91d6e10044fc46ff86621bfa514c1dd0abe17e4017821b1d42176a37fca090a1a27e214ecb631a6d0a462f784350a1e3662010c1a30b5e00820b4c08302d100861eb85f9007a3adc0108585080100862af85f907ae1a8c31185db1d6e315c37f803d0b0a13cc7a880211a92077410c8f511eea0ec47eb80810d121f5439e87c91ada157c6c283bd062a19541488c05145219fc0378cf1053a0b041578e0302de45748d6429da3ba1a243ea873d0cae0acc0a1829d1956067c15d82e91caa42cc11285ef18aa312c1bd898699e32d8c14b8d369453157c1ec8a28980b14e466b91a6945312bc74f817285233d447ba83b10d121f341488533180a45ac5144c059a8235146a385251a2a163450b429199e2477434487c91ada1f2c3c1855f07b241746918edf0a4212bc0878c0505220acc687864b234535260a581709a63107429d4d1d8a1a154a655d1dd1f452d8e6a286a51a8d25de0648d1c8dff0f5c2fc8ee487af146c1eb8c5712ee383c0cf8f491c8a1f5439e89a509ae395426c898887af35244bb816518ae147428d85030d3e1bfc65591b516aa0f5c4fc826d1a6213cc5b14cab833e17e465585af1b4a18ec3018b5513f23d3c77390551f6135266a481a28dff25dc62b80f10dfe06f26a4c97702ca315c34f85f905660adc160818f043237440de80f3227218ea69ac04100dd34c628d851d0a0617fc5aa4d2d8166392a694c2c10e59) (ReplayFast.packedGroup 6 0x92c106419b81de1b520c6ce1b204505d60c68b6902ea0de4930418d82ea0eac610818d183a031c1c48c1b1dd616649238c2682eb0eac6108175081230940cd8191181a304491883ab184205d42028c1f081230940c68c1d075a308c1ce91e8875b0eac6108175081230940cd8c0d032206fe0988c1082eb495c608817516d206fc60c8199075a30320dfc3ab1842492c8df817516d2495c60881bf24c630320dfc1bf18260eac610924b049a063460e906908fe10cc0c9c131184505d692b8c1102ea01dc607819324a505d60df8c13248e309c0ba8241246d05d69238c270756308492591bf037e304c0ba8e7703fe48da932c49d1819495e1d58c21249646fc0df8c1302ea0e940c5818f16d2303c60c8077049a39dc0ff9247182e493e3138c26a497036c06f924ea37f16240c68c1d24962da41cf818d183a031c05991bf06e1492e2c4818d183a0eac61081bf1826013c0ba80c724ae492c1b88f75060e307c03d8fa90d9d495e0df8c13049a495a925d2652495499e7758c1aa4cb06341cd8c1ca097412c612525f86f63b3a0c6c3ab1842497c606818d1822498e0cd91b8a4bf498c608812f16d2497c61180b31c59498e1d58c21080e06fc60983a5031606440c78b69181e309460c80db090e1f7a92fc3ab1842101c0df8c13090a04c460883a50316063c5b48c0f1832036c3ef43aba4be2da41d5926181661b5292bd2571831497e923925d8c4a309a92dc0d924b318dc60b5257831e06649298c10a4ab037406c924f98220e945b441bf837e0a646b841bf837e493c606525185263062926c5a103ed06fe0df8c27248e2da20dfd24d016600640df925116d2494e0978c0ca4a3073c608818b031e0ae2219c0c701660e74219806ca49f0e9460883ad816604c436a83ad184549360628e88a497308c7d2813b031a3042923d247025e30340cc8c190336350a924c415082e102c2088c1d184a308460f839723d1491e608818f183206446a15245890e0d72921c6371841490614381f4a47f10a41bb429f8706036c203805104aa336c60780771faa16242cd8359184e1d1c91f829f183209440c08e38a47f07d401481229d2b03c474a523d9a86309a91dc6a5184d48e63528c18a46f189c60b523584c6309c06480c50d4a3e4e29e8c2486d7309c20580e10b1208f4064847f06d20dac606804d030a41a4609825b0b4a30547e3878d0c1e171c7c98c1ea0d30614026828d000e38e471486fd001a07c2003c007001241a27a4c2611b36304a1b5c36b1e91410e03c81c3208607fc36a8b68a46708f412a8257182630640e1828d020307c436f8100a46304bc5b4522f96d248b607880c0a45704bc914c11f1819489e23f8487024d489602980ed0195092603c82491c7139ee1208247182e39ec60a5223883e14ea910cf9d243f101c202840b183a307c613859922a9487614c8c129f1b36c47c651b98a8a30928c9c23d047e09041228c15182646e4613404186f6306c020837900dd412e2a28c10824f049c60646bb88261aec6125033855e3052605c18f18153f7e23f84871b2a30923dcc0db00cd01ae1c1838106f62da4611806b183514a62ea861c8417366c60981c901c21ee43a3878d082a014410585891fae3f1460a82611f8e30640c28c0d053207e2105c383082a1f04734835d0416307c294822118491c5e12587169def094c8254e3b80f238ea740c2af181d38760ff8b691be3366c0388c209b371d946c7cb691abb38f41d28c231893152460847dd8b1a10543a386fd06b2003c045476581c2093c0ff838321390f761ee91928d7710342038c1f1842020c35d473f87ba306a2e6c5c30c1d0f06120804f1ab61b5c6bf81c103861e3410f8c150c1e0abc2e1917a860b00040048e1c814f0f240538c190302335c60740a7884602940538d3d0b86175421d8c151dee1d92110c40704421ee439f87470ec60d647d982ff079240cc60d422182ea0914203860f0b8608841ac87470ece3ecc1e483c119ae00ac607818102fe3064606829f023d088617e8d9a84170c0c60f82ff1836002c12280e1080e014436c86cf0e620f24105860f0b121634609822120663092110c6a5183209847e2420b8a1e0c0c17f8305001e0384203805116be179c1ed875d0ec21eb43e185cd0442082a3dfc199024a047c24c801718460e041c28c211b1e2da206bc92b1a7903460688c111d3e040c607818118320bb44578fa681a305dc7518c0e80b710542c681c300f2093c0278df106b207fc3a2874b0e8e305c70d87dd050e016c3df8e3880b7035c02d8c1101a203e474f47bf9d46303c0bb8181074f304460c80f11f4d03ae6c68379074e306c1cf83ab183a31242c682ff1aba0e9c60d80ed00f2093c027858d0fba105417f828701d630443df8c190daa0de41d583591d0230827a4c36f0952350e3528c249807163417f841506bd165e2cb8fde97e7300c5f983831a85300e1bd837f1805129e26e8f488937126c2488654894312842538e0a826704cc09c813b18b1432626e90c8a43719f425852198a3a0fda64acfa91929328690c8ca1079e308290cc3d10796307a90bc4d1166539c606d8e7122191d563aa843aa42b0f2c88685c70eab1d943aa83b4a4270a1c3ee510d87964432908c2b7032a0ac24a1c0e907e23fa2495c5d3056d239e0d681a711cd)) (q (ReplayFast.packedGroup 6 0x49460b8253182a095460981c3019202ac0158711041e170c2e383c7183d04960928c13020a00a414c906d03f1049615080b5002e04940ff8e1d16d21f1460e4125a4aa05dc15080c90206303c03b80ab005606046128417024a2da46f88c1d0dde16241cf83708ddf0e94608804f24aa1b5c3938e3b182a09743f18c18824b05dc0278103181e01dc0558e390e8e1b5c70d81750dde30742c6808b0e02003c143835f08fe0492377c1770206303c03b80ab05420324082802b0ba60de43f545d39cee1b4c2c4803724cd06060158181081610546108c1d095231720c0c04f24aa05dc1508103181e01dc08280ab00561b5c3938e1b030230642e98b69074a1f8c60845d382ee013c0818c0f00ee02ac71c82a1019200ac0ba85d3183a16343ee8701070a0a1c7468c228ba712a41bb836f0b1212ae1bc8e768303032412e8c150386022c2558c1c82ef0a8406480b50206303c08280ab0056007401180a5030605dc0c08c25182230646cb83a51f7209846138b69182e304c0ff84ab183a42741c28c23093230f2150c103181e0414015921d0e4a30741508183184a12ae254859d06ed0a86011801d02ea487406586ef18223e741508c271d2a305c2058d8f019a3d3c60c85d31826040c607807709560f02377c725183a0a846138023003a05d490e80cb00561bbc20b840b184a308425484491d7512ae3928c1d0956307c90e8103005616248aa8371093a36e41cc8c23184a1efe2a18c208ddf040c6078177243a1c9460e84ab183e00ac3df858922aa0dc46dc83990dde30923dfc5d31826013c0818c0f00ee02ac011801d02ea487406580cd0dae1e342558c1f0542309c01585cd078d1c961508c271b1e008c00e8175243a032c0668f4f1832174c609804f0206303c03b80ab01f2163420a8725182205dc05687bf1e26356c3768c25001e0d7c29781468e4b03341d28f9d00d642745b444ab8542309c2088023003a05d490e80cb019a174c609804f0206303c03b80ab01f212ac60e87251b7248c461247258542309c2088023003a05d490e80cb019a174c6098103181e02ac07c92371f2512ae1508c270ba6304c2c6914e8543040c0829247054224ac32a42a1a43a05d40818f4f1832491c9288c1f1b1e008c00e80cb019a303c05580f905420b6416d8283182e09dc39286eb205a30942558ec0a4a3175415b5247a43a3d3c60c81050b2e34f28a7cd8f004600740ba921d019603347a78c190ba6304c0818c0f015603e42069237184a1efc0bb8c11074a3e74035904116d11efe03b8701229e0a1c3df5237809e01dc9184d8f804600740ba921d01963d3c60c85d3182604140158d8f183a1fac1cf8b6903fe48da6c7c023003a05d490e80cb1e9e30642e98c131b1e309c70e9237982e0a5417588ae9b1f174c60986270c4a305c61081ff1b1d487608180dd243a0ada918c183015a1bb48164d538846307a06ed24b1842037492d8b6881bb492c61083a5182203746a98c16a43b3d3c60c921d052a034290ec4030ba6304c0278103181e01dc0558017015a1b5c71c86ed1c361e343a39213184e48c42108419183a30842c6921d001e022c70e8c170b9a00a4118821ca43b100c05b83590f824872918c103181e01dc05584030ba6304c02780ad0dda484c6138e390e8e02dc07c8017183e40b46128427083a3074610858d060639a41ac921d96d20de4036521381f210ac212875b1849480e00e802302ea033492580cb083e30828d5c103082e10542088c25183a307c6dc91549e9f040c7a745d38532174a2d5c5a50b561952836c175024a3a2633c91aa9cf700a40fb45d3805207d2055c0ab047a00a42e981f48eb740b460f45d38156174c613825124a101061c1804116d1174e055823d00523a22055c23d003a008c0148175182609041238c17182a02ac2e98e750439174e6098247182a093460c82af0056008c00e80170156093c61380290ba61d6c6128ec108c2437425581088eb7304c1268c190482305c01180ab003a3ee46088e7b0ddf151461043b78276308a055cc13049e309c2128c1f08523074181842b184a091c60a8241182e093460c80ab01f20abc60784f7205a1bbc3ad83b70b8641b273dc24f184e05d420f8e7aa38f061c0c18189181a303c6668c189c6f05d409044a1824230320e8d1c7094230940e8849b1c6d471e016837706e6109c61291bf873638de2a18c229977171c60a4c5d87323aea080c24f090e163408043a78816094471c424983fe32ea076cc1b183a0bfc203805101060de492581750846189c61383a71822317402980ed244a39cc73c82571826305460c858d02f6480c1244c5d8c4e309c1d38c11183a306c1bc842f16d20ebc14f85891c6d0a7e17f840700a20d64097874d181a126414f8c5d19b6304c14a8c0f049e306403b91c6a10f0994219c17519a10eb61d68c130c6e387460b43ad85fe10541be858906b21d1c02884b9075a305c06c8fa51cb60a6460c915901a2092460a43ad827630441d3c175210d092e125818902fa0e9a125c415049601e41d684331c6f16347ea8c12886701e41258415075a014492586d71c361b643a6838302ea49141ae8c0d08fe3f54609921302490eb6028924b0dae386c36c874d070605d42c487c1248a0d740078c0d08fe049414381f124390eae1bd8e36841b) (ReplayFast.packedGroup 6 0x1d34922835f06f2003c17f8d5b183607fc69a8b6881db008c0458c17020200740ba92550326032c075814301d9071671e8b688117022c61380eb181a0074011817504b2480c37781938116309c0758c0d02fe01dc0368c1d009a02ac20184250856107c36c8c1f184a30843a6819281af022c61380eb181a05fc03b806d183a01340558c1724aa071436c874d01ae1094215841f183e309461081938606121c020835681af050c15b80eb181a05d40a18c4b0116309c60b810103260374609828d1832035c6128023003a032c92a817f015601dc02681c50da21bac07c90350baa1d6a06bc023003a00ac00b802901ae437476041c5982e04040458c27028601b460e801d004605d4201840d0196307c92890348327305c080806d183a03ac606801d004605d40c98c19038a100c20386bb028a032a0e2cc170326306492a808b184e03ac606817f00ee01b460e80ab01f238a423f8487184a10ac7604193820249540458c2701ba304c0758c0d02fe01dc0368c1d009a02ac00e802302ea064c36887df0dd611fc2438c25242606fe86c80ca832701b460e80eb181a007401181750806101c06580ef984203bc0a2cf9d09ed040692a808b184e037460980eb181a01b460e817504ca097c60c8c15051a0ae42098e3f1849022e06e8c1301d630340bf806d183a02ac2c684150116040460b92551be206fc5b4828d09063062080c08b019201b460e80dd182616340758c0d02ea094c12b8c151832070c919828d0202064a045c06d183a0374609858d01d6303407c801d004605d404580cd2496032c610841d083230943ec8c1e811701b460e841501ba304c2c680eb181a05fc03b804d01561b5c36c8e1b0e9a06fc0a28c171c3a022c007811706bd05160758c0d01ba304c0df828d1832051421941bf80da307420a80eb181a05fc0558077009a1b643a686d71c360374609858d0e0207c470e800f182e0d641bc80651b1a2da20a2c06d183a105406e8c130b1a03ac0a18c0d02fe01dc02680ab01f22d7c1438109089a049436b86d91c521c0470d874d091238740f8800f038a0d643828065040d04960368c1d01d6303407c801d004605d4066924b0196308420e8419184a36ac60f40dd8052037409292551716305a092c14301ba051401481bf04b6098412a8c151832305c09282b8837f037473d414580da3074075801d004605d420184150826309c6128263019603b6084846121b1037601487bb01ba162460c85950b3606fc0368c1d184e10540758c0d02fe01dc02680ab01f2005c00e8023005205d436c8e290e9a11fc2438485184a308c91a8145182e3a2c727858118423e245b48d630d2639a42778c1f074603b20a2c5891832166c6138595037e01b460e841501d6303403b817f01f202ac02686d70e5e1b4437583fb059a051460882db02a206e215cc0eb181a01dc0bf80f90156013436b872f0da21bac76a8ea902a20fec16d81b9182106fe0368c1d184e10540758c0d02fe01dc02680ab01f200ac0148175050e0ae460b925503ea456436886d901921bac3a68fa1078e307c181902d06be064e73f8c2480db06fc0758c0d022603ac60681bf073e304c1468c19073a2da40c9806d0b120a1c055817509060f046688c16878301b41e085a30b4e10a40559255032616241ce8b6903fe38ec60a80eb181a06fc1468c190056005c00e802300520abc86e8c0f06de01dc25543c1815649540c9806d0b120e745b481ff1c7630540758c0d037e0a3460c8c27078201dc740448384ae097460b8c1524aa07fc71d439f8b4201b21cec39f002e01ba0c9c0eb181a005c1ce8b69032601ba1cec40300da06fc14380eb181a00ac00b801d004600a40ba8fa5025e49246088c270b52169c2d18c13051a306413280cb21ba48821b3c40b0b32309a17ccc191f2a30520fec0eb181a007401181751da203d460c8e73051a304a036c02b00da0dc40758c0d03fa064c5b441fd805601b41ce837080db06fc14380eb181a005c01480c9016e07f4609828d18321bec0368fa709ed06fe0758c0d009a02ac07c802b037e100c21384210836309460f8c21030e01ec92586d91c521dac23f848318460be41b983790726443460d42f9837e109c61280eb181a100c0c3841b1842492c07c80ab0842307c03d8e290906308c23f83670d2613c20dfc0170e4a06fc61082f921ea2da217cc1bf18421c940758c0d02ea04bc6088f9d1c4e112c0db82f91bb106fe015872506de03ac60685ab184a125461181bf0fba2da20dfc3a5037d16ae925802b0e4a0dc42c4836f08c211fc0758c0d015603e40c384091c52001c2d58c12873b03ac1ce4c3d987a019a6c7c1ff049230f600181e88fbb03ac3e2c4951f491c9607586fb981a064c5b4839d87363e920c9c3a5073a064c60846df8dbe408a377c0cb244a48ba27bc0c116d10ae612a802924810a862138429247906062138421184a13dc60f41779c52049614381f8820706f460840eb854203ac613825f0206099415c40eb82ee0a840818c0f00ee04140558125182e09540c080eb0dde167460e46ef9826013c20a86d12496490a075c1810df60a840928c1704aa304c0278103181e094c60a81c302ee01dc05591ab0da21bbc60e808b01d601845b446ef8542049460b810304ae3064064802b06ee36e46a141818542))) (q (q (ReplayFast.packedGroup 6 0x306c1e4834508e6146c61181bb1891071610f840300e22da41188c150496070c0e241e384fe07460088627184e01c45b48637184225dc003817503a2304c17a8c1101d648aa0e8c07116d2093c17a82eb182230640bd87e7183e108c6a141c58e2e30942e38d52831b0e0c3dc4011a486004477b818c832748ac608418da49600443138c27031a304c2c68c1d0b12064c7ba8c1f082201ec127807116d230540e181bf18360c1c77583731a7225dc612821f041a150c38a8c23205649920dfc41107120c0490a419380220e641cd8c23184205d42a481028023063460985890c4e09ec613858d183a00440ba8193084e06fa008c07116d20e6c611813b002106fe61282eb2471064e02c80cb004e0dc20c6c5891fa905de70581f680e301c46ae8c208157001c71b4041880e0dec731401d983a304c12080512496100c05b800702ea366c61384250856307c612807b0606010400e86d70f2e38e470d86c50e8e0d5c9138481050e308c61e8e2d16d10076003817502fa061c6088c0d074a00745b48faf0e961d3470d86cb015630f2098c17d182104660e8924c81db03b4213811906ee12a47d24125a496098412d826318323054613818500f20e9a08cc0ed18460e34925802d05fa0c1c1878c1b183e10147eb8fe3182a485461340ed87363e0a075c29924a50376120800702ea1b2437e8d8f1f4a02ae143811e814f07fc12092550096162418283670f2d0296611824524aa0e140458c131c3a4272045d08d05323e92036c385071630741c88c1a80bb124c090404d84c6166c809401d800e05d4765401185ea3042003c06d183a022c6078007082610346128cd7183d001e0758c0d003a008c0ba8007184a01740528c270856032c077801102323042008c12500ba029461380ed000e309406e801102ee304c0368c1d01d6303402680ab003a008c1d28d2f00d62da460b8eaf014e1d2c3a68e1b0d96044c6c740a780da30740bb8c1300d6008c00e80a5184e001c6128d2f182e04941d28b6920b216240758c0d01560134008805d01ba03b4757842b00563ebc1ab8c1f001e029c1df4125814a309c0bb8c13000e309400e8023023230441d28d2f16d207fc60b411981d6303400b812f02622da2052c0eb181a005c0528c17023230440978db716d1046602e8007184a00740458c0f014a305c74b8c21002203ac606817718260374055806d183a16348348c1900463edc178806b084625dc7e08c1f0e961e341188cbb0c1d02960368c1d02ee304c2c68007184a017406e801101d63034055801d0046387406b817918220e947848b690eca308202ec01102ee304c0368c1d01d6303405580a500ba309c2c690691832095c12e8c17182a38747a486f918421c0c3a68fc31806307c29b8c1a814b032400881771826001c612806d183a03ac60680f9014a492c92a8c21182e07f412c82530232309c60a86e10b1a063202ec01102ee304c0758c0d015603e4132825f183230540c2828d1d0900460038c2502ea11fc008819301b900460368c1d01d6303423f81771826001c612801d004600440bc8185182230641d2812516d2309c02e8f0918421d9460b8fb705e240da02ec0c91b2900460758c0d022e004460c806d183a03ac6068485184611fc0038c25003a008c0ba81bf184e488c0928d970c4e38f407b401180da30740758c0d090a308c23f817718260134055828d037e309c0768e390da21b2437e81f106a60d540088c3d038900460bb8c1301d6303402680f9002e078c008805d1b6a2da20f8c0eb181a02ac0268e390dfa1d1c0bb8c1300da307438081f1001e0d6403281c4837f07e40bb8c13000e30940458c0f00da30740758c0d009a02ac00e858d037e38e438087470dfa38740f88c17001e3a5c1ac8c2107063a3c5b441bf800e309400e802302ea01ec60f8423037d07e60038c2502ea064e064853c82ef05dc0c982611832022c60781071d1248d20bbc007184a064c12d8c1500f202ac12a8c1724aa03ac60682611832061406480f9005205d473f81768327022c6078107005207d40fb85951f1104962158d9481bb00740118175019a492c065841d1841001e0148007182603741309241000e304c06e826101d630340c3806d183a121c0458c0f015603e40928e2900f240ca092c029024903760038c130052306406e819324aa305c12a8125824a16240fb4193983201b460e80f901d6303406e8187090e02ac71480ed247503760038c13050e03ac03685210116303c083802903f207d41549234800f03ac6068007051a0b3460c400781ba305c0368c1d0326309c2c682b901d630340c38487015603e409280071c510b3606e8c1700da30740c98c270b1a0ae40ba828719a10ae60368c1d01d6303407c825304ae305460c828d0dbe3aaa0c9c19301db00ac076419381ba305c12c920301d630340c3806d183a121c05580f91c520a1c1469087183103760758c0d002e03745b483a5182204c60988db5184504062c68e1d01ad037692a80eb181a061c0368c1d090e02ac01581ff01ae163461380dd01db01e403d8c151f2e307a06ec0eb181a02ac0c3806d183a121c07c8e29025e3e94143828d182230641768ebc81af3c4c8a5835e811701b460e80eb181a0134055807702fe0374609808b182e035c92a858901da309424384130db2) (ReplayFast.packedGroup 6 0x30340c38c2481170e647ba405d80e22da402e8fa5003a307402c81752492309c0458c250812103c6108c1f072e38ac30c8f7481174924613801d183a426424a8c1b011630841cb85991f69022e0388b69006e02a400e8c1d0022013460981ff080a0e243dc8c1f0d8a029c8aa405d803a30740038175024212a46128409082e4974610401d800e05d400e80a9011500760038175003a0a1c91480d1003a017460c817502f22ec46084101850e001c0ba811324510076068801d184201c45b4801124aa0134609824103fe03ac3128c2720820dfc60d81ef0e061cc40768df5183e17341ee40ed800e05d423f81150941034600381750117022c76580d081d7163492e40d181d610342098c1f01a23092075c01d184200440268c1304824954080925c81a30074610841d00e22da4068837906fe1cfc22540d1803a3084008804d182609040388b6903fe495484e925c81170074610925d002201346098c0d003a3084120925502ea1054080847f090e34c4612401d869e00440268c13048201c45b481ff24aa05d43b2801d0706101c613808b182a020412f80cb00aa303406887f7014b012c71c86d31d5e1bf4001811703d1022e0268c1300e22da400881ff0482101c92a8383208216243b28c27069e007400381c30116306413280a501a23034774807f181e060c61287c71a7a03742e18713041d0346003817502fe05e46078c110c46187c64d86a2814b013460981c300f2101c0388b690706004412081ff24aa012c00381751c723abc37e847f03d2045c250408b809a304c0e18079080e01c45b48383002209040ff92550096001c0ba808b1c723abc37e847f024e07a2045c40700e22da41c18011009a304c12081ff000e05d40c28c0d00ba07a43818e210d8a0924002812108fe3be202ec18501a10136008925500e22da4025800700ae013405d823d04c6096c1308c27182a306403c80a51842102c0768c1d07060724105805d0b12167c30786a50b8e309460f8f8d04420eac60d405d80e22da4008804d04c60294134805d02ea42340758c1101161a4c2e085f9203e06f2076c05d014a3084026825b182a098c61380c9002249540388b691f62168460d8f75037e307a02ec04d0392029461080bb00ae001c0768c1d00ba078c2cf8f8c81db01c45b485a1237e03b4612405d983601c45b4804d04c6309c1bc80a51842102c064804b069e0bfc1d7805d211a03ac14c8c11181a04943a38fdf06ad01760388b690096001c0ba85890b2a1f0402e8747024a3032052c04d04c6309c008807116d206ec0fc839907520e8460e8c2318360eb405241f9847a096c60a82611832032492a817503f207f439187e304ee304416d8e2683fb01e492a807116d2012c0ba8797031214e461241f984c6309c20a81c5873230720ddc1bb183a168473e8ef506260f5c84641bb838a06ec2c2908d03e70a9c2e041e380ae001c0e4908d05363e320e2c07116d206ec0268263184e03240088c8f014906ee0268263184e105412d8c1500f2098460c823d0176015c008925500e22da42c4859f0b2a07cc0e28c1f03a2306c01b82ff06fe06ec78541d1868e0f720e2cc27182a01e40388b690762171c18185e1037626441bf8c1b000e3e320ddc589082a49540388b690096001c0ba8f8d18360dfc1d6835918461d1c02e8e39030a3032026c057002249540388b69009605d40268c211c56307c03d81bb183a10341818625184e3f1472d909305320a6c12285890b2a30646068655030a38e43a3835906be0de41c2837f08fe308c60d869317b106ee0268c2100ae05d420d80cb004e16841cc8ef4823309147188e26809b00440388b6902ea046460e84071f8a16242cd8c27048a082c72d90930532183c60c8c0d0b861a940c28c250fce307c21187928023305c02692591842004460982550233168408c4011a4b2308460b804d00b205d40e88011081610146138c1f04b2020c0654011982e493c60b80110376305412392591842492c0388b690096078c03c8e390dfa408c14381d1009a01640038175038a307c04180cb04ae07de60c81f1851a48a20e2cc17002206ec60a824724b23084925807116d2012c0e281e383a206ec60a81c3182e013402c801102ea02a4158825705d6032c31382850106309c10f8c1f0b8e1c5a0e8c1bb182a091c0388b6924b230849258c17009a00440258403084e10842148c25183e309c8e381c58b8e01e47f741bba4b2308460b804d00b205d473c8ef7084e0bd4825405b806e0e24738404d8c6e3074008807116d230849258383080e016c60f8e690e8e1d9c0268c15087641947d4404d838a0132068c28701a23032026c20900b6307c60e807116d230841c181bb02ea07446098ba504aa404c0268e730bc216d44418c2683a30824008807116d239a43a287110386189c61382b1041a095c72f4127850e0a3409341c58412040e17582b080b706ec0ba80831ce6304c60e801100b609fc14182eb003e004c02a8c1903be303414685af054a214202dc627184e308431786350d4601c45b48ef7182a092c6128383002205d41f28c1b05fe016c7d2829f020506ee60e801100e22da42018c9903a2078c3138637184e30840e28c131faa16d42d781bb183e108c612824b1dee30520ddc07116d20e0c92581751cd21d1c3b3910d0876)) (q (ReplayFast.packedGroup 6 0x305a000c001003a10246128003183a00140388b690f8a487a001c005181a00440388407028900060018c131cb60002001c009000a303400880b100e22da4003812f18223e7400586c50116306c00187030dfa386c3a6800d00f201ec60a91f7183d00360388b6900220014606812f18223e740458c1b1f4a03340258e39205603b46129099183a0e0c756818c800700240088005181a01c45b4812f18223e7400586c50116306c023800300020bb47d28f4103d1000e0388b690116306c00880b1015e001c0e08003005e06341838c1c801700040388b69000a30340048011019a012c710800d0f2e04040bf8e110015003603c807700173a0460a4009800a3034008807116d207fc0204001800a3034008807116d20104000807116d200240ff800f0392304a004c011019a01c45b4804b000a303460c8185001238e437e86dd0f2e1b1400080b70016306c02e8c13051a1c046c7804d003a162402f800d031a408460e847f1d0501760008011016a424a004c001183200146068011016a02c4003807900f6002460a8c1f0396417c60d800f00161b14710804d2126304a026c28d03d1003e00880b500e22da40ff81f51825002e008807116d2001c0ba808b1f3a064a000cc190002304c005800f1836001c03c8c15039e01ec60f80110162417a007c005181a00440388b69001e01069168c16801f002c03d8c1f00f230540028c0d002201c45b4800f009a1d0c0e78011016a3f5c9268040809b01c45b48389002202dc3b18fd70b2a19ec32a8fb3079206aa005c005181a061400880cd016a01c45b4804b1c721d1c00e800b183640e47e28041983a1624020401d800a30340778010801f3e74060400b802202c40578007053607247c64001850e00146068c19030a004406680b700e22da47d2812f18223e740788c1703fe002c0078c1b1e1a30741c180a5000200247768248801f00dc04583890da61b140048e2103d1002e00281e1187d0016008800501e230440388b69076e004400280f1182203d461080ab093246e2002c0ab000a30742548c25093a308c3df80ab000a307424e8c2300e22da400880f302763042002cc17009a304c120807116d207fc055847f000a1b143a18e210016007407581eb001e0d6a00ec0ab08fe001436287430016305c0268c13048201c45b4801103fe38840038c2101ee101c1ab800f03d20a1c74f400b800a1b1460b804d18260904055847f00e22da41c183851842308c075849900163092002c00702ea047c0388b69182e013460981ff015611fc00880cd016202bc00382870cfa001461284a30932308c1c28067006e367c7c68c1a800b09040388b6903fe0044209801d02fa30447ce806b031a363c0028ef90e05007600880cd00e22da402580d701d630841c1801c809b001c0ba8299023d007675780010319002e2098743002203340388b6900960d741af838300163e7409887968023007460e805d0022109c8e38c248023017400e8c1d00b20134609801100e22da40ba806d181a06140bc8c1918223e5460a81011d0e1f92036c06d0155029e183836e80db017400e8c1d00e22da40368c0d030e1f14612406d80da308400e8c1d093a12a46118543184901760368c2100ba007460e805900220134609824100e22da40ff9255000e05d40548c15014e306c01b838901161b4c362807b0012388460f81e908420a1c7ca81f6814f02a460a808100da308402e801d183a0164008804d182609040388b6903fe49540258175060e029c71c807b183e10847ca80cb1832097c068858906d60c141bc8d9c81a3007460e807b183e108477540a781523054040806d1842007460e8059002205d405380d106e23e54065836f1832097c1b540d18dfa01c45b4804b0022495402e804d1826090400e8c1d0842307c03d86d10dd607fc2138c251f7e1c8c13b82db019202a460a817501a2306416c8287055e07a4607800d0302051a068c01d05423072054c06d1842017400e8c1d00220134609824100e22da40ff9255009601e40e18e3b1f8e38e42c487150d92022c60d8307014e3dd481d8c1f208a309a053c07116d200440268c1303fe01b461086c90116306c00e8c1d06f20e4c06e408b806e0e243dc406d8c4a007460e841b00b201c45b48011009a304c0ff817500da02a47ca8c1501161d5c37e81011c21022e053801d183a106c068858906e20bf40458c1f184e05d402c806d01523e5460a85c700ba0ed41e48eb881a3022c60f8c27003a307420d817500b201b40548f95182a171c0268c1300ba0044120807116d207fc76486f880db022c60f807b003a307420d805d00b200440268c13048201c45b481ff24aa05d40368e3b01a20be2036c011009a304c12092550116307c03d807116d2012c02e8c271e221c8c00e8c1d083607fc2e980a702ea16248e2806d18461274606812f02323042068c05d00220134609824100e22da40ff9255000e05d4380828703e102a660c841b02ea06140c48c0d184a12a429d40a7803a0712045c01d183a022c00e8c1d0b120e640538c19003a30746ce805d002249540268c13048211fc8348c0d094a0c3c20d87ea814f007460e830f0836017402c807116d200440268c1303fe49540ba8f95182a0e6462e8f750b12074437c90431836388401b86c504920e2c611849d23d2) (q (ReplayFast.packedGroup 6 0x32b201ac6c9006a20aa07fc1ad0c1d00d630781ad017e02c402c8055006a06f465940358d7602fc05881ed0972198434187d30dca04fc09e80350b1603fc0de81ed0d02206435d803300aa0ea41d18cb719620bfc0c6847f09d903fe01a81ed0d7612e434187c90cae036c0a88819006602fc058805508ca06f41d483a3196e420c3dc844d0d8e193436d80ff021907b641688190d7613942738817017e02c40de86bb0972015427682a7209247fa0c4c5ed1469036e40c86bb0066183c05f80b100b2014c0da82fd08fe139427087fb0352036c453810b170231d42de83a90746235c63c8c73063a0c9c0c640db90321aec17e87fb0a22183c0d482bd09c21b2425c80330092195c06d81ed0cc2397434187cb0fa61f5437987950e7a3c84691855305c610240708243031235fc12986ce83db042c44e40db8d760bf43fd85110c1e06a415e847f017e02c40da84b90066016402b805500a631645c08c6f18ea1b4479b8d230aa6104c06d86d320b21ad483c8e5d0cca07b2369c1a9057a1984341901b0f961f7c3798e328da3206435d82fd09c2207217ec7fb05fa02fc05881b50d76183c02a81a909da0a9c824881d0216316217ec6bb1032139c25c8821102e20b43fd85110a4e0bf235dc6bb10561b262da88188d771aec364882c8d9701540298133025b2e5c0968b808d9316fc40c45bd8b7a20b235dc6bb103216ec41446bba26a1f4c3ca86ba8d8b14847cf46bb8d7601640298819075e10bc22188171036137428785528d77155c89a87cb0f3a0c6c2bb4691898a0bf20fec2c303f918ae2f585571b410a7e283829e8c4313b41d7461f86fe32ca30cd1570561183e307852510c1183e64385d3818602fc29c8c668b9b086c15b45c98a3611f21a6c34d0b9101fe03f90b68b8f14945a645ab884206aa2d4c07500f630da2d3cc9f07ad168e32c865b1659167e34080d08b37358c23d405185fe01421ebc3d723cd014602884151c690f861ef83e08867194c21941cf9856073c61683d119a5160616182bd1c25109602e84251c95156e6b486548a87474c5d68179172908562fb856d042a176a2a0c2171d3914f632b8e4c8a6f0e0c82c440b8816433227dce330a223d32098c2bb0bda09b409844f789ba136c56d44bb87fa1a441fb44ab8136180488144a989522c442f78a20895317b42f589fe89472bec51085e916b10dae292836a8943199c29286aa841b08341714495860e34e2245c4cf19e51226017856d201d005600a91bc879b101419440d581aa0f32242c31705c5120e08e810889030b0c6f743cd879a1014046444b8a22449a219c1090acd10ae0d48f1c884f35b47dd441d9532181454d44118066414a206c1ad122d0fee2f883ad247e17621f6c4550a5e122a1f2c5191bad0a6e2f5829a84ef199c13b43dd8be242aa1e0c5111e3d0ede203925e876b08cc6f643ad8be247321d5c6b31b9d0e9e0298dd0874b14146b9439f884630121cece031c090e5e2f290bc872310ac781438d8a1a435a1c3c5eb14d50e0626e91c886d714348fa426f882a09ba1b3c12d192d0d7e2f28a8a86bb141c7ed435b8a4e2b4a1accd9d20620ff2004c23700110d5e12f85d51e4d02a60548bf3070a0e041be8bf0815302a41ab838b070e2fda1abcd3f071a2fb2054c0a91a810d560d381ad12490d3e26e90c71c110c5e7288e44861f152c27c842f07624862182c527111d0c0e2fe8efc85fb391c64e42f9a0160c843a942f1889e198c267850d0d063cac3e587c90ede1de47be9208859b023c07b428383520a0a15cd08f22a63952154d0b5213610bc84442a1835a134483d429f88a21dfc27d429b8a26453206bc65b01ad0a162ab866e85073b7c82a8f1c815302a46a642778ab63ffa131c17d2375098615f80890a2e35dc117425b8cb2196c56542598cea09560d5865484a717bc8fd424b8b760082124c55d2285091e8ac82b1056e09840ca82d8847b155c07842218a4a3822107c69b0e7a0b8c16086f721c638ca106cde1051d082e2fa8d8083fb12ec6aa41fb8aaa19147fb85da83f31fd435541f78506422a0f8cd4b1d8507be287917483d71acc7bb41e98c5618820f1c59b03f5037621180dc83a32fc41e68bee839f30ac66441c5896a0ebc20c83be83870e6475c41bf86fe06fa0c6c18d080e41ba0e0c04302e106fe7338fae83773e2c6ea41939df60dca0c2c52520b5060e2f785eb142906062a690cb09f105fe28285251f9213ea0bac5050a4a470c3c7854c828b00a400b81de827700fc03741318a8215d2093c3170789049628c91ae823317ac2f28b08822b17947994113a1e62d2a080c61118f903d630a8ecc81e30c941f640ef8d3e1002076c4b9191503ae0d282e30e7a145c34d40e7834a406a06ec309078d035e28a810b1e79034626e84c709a22c7a060c527166d02ae6038c090d4a2fa2054cbf307122fe2052c2bf0bde022428b9128811711546e440718bea1762036c14b056e08cc0b5406b858643e2033c651197a420a02fc2bb1b3101762fb82170bbd013614b82ef05b101060178d63065e420a00ec0b11fca03cc82f83fc802317d430081a2801f14348ea400d8cb6265a005c6011d61002607380430142388c28e8f391ca5001e34f8172800b065437f4003877217d47834001800a30340388b690182000400880f12326) (ReplayFast.packedGroup 6 0xb400d81de8e7f116425b473189ee3e22397c4410892032a392cb19208d1c8e16a82d701951c5e66d82b2863b1c5c18e8ae68e2f0c742f38abe8e2b197c28285251b890bc629382f08b4f04742d342618bde0982389c50b01151c4622780d68e0b145428389568e070acc380ccdb05451aee22f86ba83f70b040fd46ff8cca0ac237ec6031a511bee15d8a0c8df307647a9814b08211bbe68789e88dd714647bb46e18bca428a1adc52506b505be04d851d02dd1b7e2928e1e8dbb149424042938a3a0a4a1d4c3a91e0d1b6e87282a28daf0c0c36b46d98a2214f236bc51b00ad1b4e22c86ba8da313dc23b46cb89ba2ba2364c47b08ba116c1e8c1d904730754017404582e6011411c403380662ff41e583d116ed010628d809b02e2052c77f81d903aa010201ac03505451b1e0ca91ce8d8b05140a7459ba11e09b43d2870f1ab1004e009859a80ff004c03f45a78026169a219c01308650f5e00983d68913004c24441f1802607c22b3c0130acd1aee0098e648377004c0dd41f7802607da07ac01301e91ad60098f8c8083004c02045638026158a337c01315e105a6009816887b3004c1ec4665802628ca326c0131e31183e00990ee8757004c1d545f9802640222e9c0131f5516f60098fb88b17004c73a455180263c3a29ac0131b2d148e0098d848197004c065402f802600ba27bc0131ac5139e3d4866e89cb0af40d282e881d70af40754411817e392a1d4cd9d0b590c9e2f6920c863b17ac2f28ac285ff0a5489c42ef85363cea0e8c4d703a108360f2820c8527026c68f81710762468a145c5ed0bca27ba0e8c29b1ea9043610d82b081b72b441458ae88187195405fc0131a9502c6085815c80b3023c2a04055898e13da029cdfb0aa501261499158806b405c090403383a22dca009c0350556004a00fc37f1a25004e0098819002620b400f842f075200d415280b10d0a13743e9879510461414291854b0d8a208200fc0130066012400f805900a60ebc05f8055103902fe18d833b066a20a440d85eb09ba02fc424882b0aae448205fc8211ad61f2c3ce8578803f00cc25c8049002602fc27088211ad61f4c3ca801f1ee2208a05fc013103a012400980548163199440940559576208a024c013105900ce40c8013802643dc009805510e2135c01982ff108e14342798d650fa61e54019804910e63e7c290854d033e036a02ac03300260bfc4238657006a360c3e580b1106a01543598f391dae146c4378253100902c62fe80350066004c17f88471b061f4c3ca84dd0d663bf443a822110090156019801305fe211c01985f90be221e46af88808093045c0868048802701544648013006a030c05f85250a7202c46628055018602fc29c82ee816302fc05881b718cd0156009850300aa137472287d30f2a15340cf85d280ab01540098035017e02c466281b680ab0bfc45585211f3e138426e852500aa212a17fc2a5006907b615f853c802716ec009401f817e030c29a819f03d9004e01a86b30026007c7b481de851f1dec8b3817e80af3ddc0d140559c8a1f2439487d10f561c2c3e5876f0cbe149444b850d0b6a22fc0f2805508d21924325866f0d4a0a3a02ac05700aa080c095813519590bbe6338525119106d617786a2831b17ec79c410d806a015402982f50109012602a805300922e9a07fc37f19f103ee2608cc0806b03ec349803501fe16d487b40ff81f612e401986890fa61e5407f810d1ee621d2086c5b5006b183c0d6810d006a03ec349818d11ae23740da82b10412085c47182fd8c0a09362e587b10f3e338a0dac18d01f61a4c46e803511ae155c156860f05820a5c0da879b0e660b8c34b8574836b03ec34988dd0cce043415684b900ae35b43558fbb0a42180c30288e31c96413c45a889f1191063607d84b90c1e063417e901b01f61a4c156805700aa0b04151867d017e02c40da84ed01f61a4c01a824d0b810bf601a860f0d2e0af4406913b1011093607d80c3017e09320c6c0fb0d2600d42e080c3017e02c40de818d049b138429a81ed9156319a0c6c0fb0d2600d42e08057021a0ea41d18beb09721a243ea873d0fa61e54156860f0186016402a84ed0cfa0a8c160901b1bee1a5c2a68521209e3d740d5805d0f9235b43e58e170a4a23148db88be821b00d4009801f03bd00d601a80fb0d2612e4019860f0b76221c34487d50e7a076c41a84111ca903ee30780bf016206f40d686cb017e02c40de80db80aa014c042404980ae015465f8cc2806b206435d83a90092183c0d680bf016206f440c86bb00a600d41d18bb8806b02fc05881bd0c1e06b402486bb103200d409583a318e5012630781ad017e02c40de803500b2014c02490851775012635d84b90c1e07b402986890fa61e5437281ad017e02c40de803501b605440248bbf028203ec01d818d076e1d143a48da9021a0a847a08eaa821b1b6c086418d818602fc029847f090e14d45e1404985fe183c0d680bf016206f401a8033018604ac01b804918f2063429a848718cd012601b82ff0d7612e430781ed1032014c34487d50e7a1f4c3ca81ad017e02c40de82fd006a00cc024847f09c206342a88553030e104c34c850d1d9e0b8c17487f90e9a09348eb86d885fb00d430780bf0162015c02981bd035a2ecc0958c6e806b183c0d6805700aa00d405f80b1037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23da0bac4790caa011c8da401f803e0aac08281750be6147c79c424386621aec01741758b8219e41d685650d660f7412a401f820a11644cb855f0caa19740ed81dd01460a943cb82ab08fe16143598f6507ba3d6c28184b90936125c24f801e81f30fbc07c815782562a2c47240f984e604a430f401fa11a055c0cf82ed11ba36941ef8c7b205201fc30181430316053c1ab80cd01f2007c0ba81cf8ba6073a0bac1851579007e1f7801f02ea090c0ff8bdf07120e0c6904243948e2354640818700ea090c46482411c520a344918be284872f7c5f382431cdd187e8388b8c82eb05d42e9c033025610566508c95192505d60ba899882af1acc17d82d105a6174c07b862514be0abc0ab8413082a150e2a1812b026a32b40ff8cae8a87150c63881ff18dd150e5b1812f03fe316a20ac543082a08944978bc2882725ac53585ef130d055e2098156882b150c5b6861f1709104e0328543044a2edc5e28bb917662eec20a8b6e844b2d8c30f812917522e845cc8b9f17562dac20982248c3f00045c18b93170e2e2420ac415044b300c3a68bd682af08940ab88e50256187c65848e598e60dfc63a4157975a2f145c08bb317762dbc0ab8a88844b2d8c5458225034e2392545c135025e317c1bf8c60844b08940948b6d17422e645d58a898b1a23ca112c001044a088c5bf917111ed265e0828797055617023cbc565241513be2f88611203d11ce015834a87a338540424105827604120fac53306b6301c66c812b1951078e28d851d0689041635981e31eee04147b481a283c7041428d84eb020a0bfc28d8ac7198a0212082c13b0209048e4cb88dd03e904163eb82ab020a078c02a812283c7075c2c281dd0f2d048e35982ab054a04140f181231ed204140f1917716c9048e2e0851908e211cc8b48b650b2e048c85a84ef0109078e15585c109e21f5c1528105207e11e422e8a8907a236f43dc8d6883931a843598d710392265c71781e29513194c328834722b223420f1ce4f03c6407a535c98712d6264c4748517057e2832491cbe506f62f9a3cbc4f70f2d23462f88611075122fe6ce8fb51ea10fbe46888bf07de2e8238bc597203d156e5e5837d1791041609d8923020a0a9415582f507be184463d818b0ab50f7e3598f770be2407c079871707be3d442e04a5f868e3e8c2e047178be218441d683df203d0bfe17f8716948f2fd45d78bfa9467176c2ee8083017d281e13d82eb043a0ac24cbce4f1f1e0bea491c13b020a248c81481cb11ba087249ccdad11ba1872491c10503b60aac2e084ef216a0bb42cb82b3031635a2277ce2f031631ea082c2ab09de3f4c08286b305f60bfc042455b8b8219fc2be855a921f08cc15b46b98d72448a082c2ab054a09fc7e984ef010a048c08281450b5e15f433f865487bf0f7c5aa48f58b0a23d2471c1e51581235e4718bd0803f007c46b48f594be0d2a476cd2503fe238e68a837f1a35237605a80c5036d235e46b8bce869b0d3467148d797920dec5e5401f803e0e241c18d10803f007c68c48d596e62de41bd8b7491932f6c1bd8bdc918b2f1c5e648bf87120dfc66748b5933e0ecc4db48ab8a2a141c4ae48a780fa020c1fc47778cb61f0c3d083230ae619243bb489f8d262f0244ed13d0d091dfe3bf893c912f23bc28388ec8f77246c2858a948e0b1c14590850b128d0c268018beb0016072c04080470612158a339c4d91f9a370c6b344bf8ce61eea227c4bf05dd0246227809085270a4c1fa48818a2a2202447ca8507ea2a22443d0f91361220e11983f89103141c48f4879834a0b0c8f943378042110c19b427783ca09da073c2bd01cd05a65f58169001521d615e82bb120121ce2f491fa90e3141449c414d8046053237cc7d70df10fb633483ec8b5301dc2d445a38cae168a187c505061d02462868f2e803b024400e42e58a220b920c0c50503010616282818488170914205486f8ca647621d5c7d7075506fe01b81be871b17941c643878a260e1a430c3550bca214642881a5220121460d689209097275415f891a9093212448c82bf13a5212615d82bd11fd0da633c836908b2138425648479ad23de206ecdb301ba12da41ac5050a22255a149c31b052520b634c8ee69057280c15f8946905333cc7b98ea506b9208e28d8b0e9043292c28b8912903b13847ad481b832a369a40cc33d08f9205e158921105b1204e34082ac901b0acc15881491fda032a404c5fd0ec520162c582312421053615882b304220534065439389620e4c25b47fb98d230c46368cdc8183149406047f988a23f9a3dfc95f057e28723a9c7530f7e24823fbc7f7120e0aec49147f7857a0afc4ee47e791d6179c47a419d833a066425741b183620bea3efc5110fbd14fe34c853e8fcb42ec8c647e385a60ac23efc50f121d1f765038a030bd22caa3ecc7db0fda1eb48db42f392be145c586416d8296158c0b882b702da023c17990370bf11f1e072823a85170a2c4f585e915cd1f163008ed68f8303a404f47bf857e276a3ddca510a12291a3dcc0c505a623523d8cd0f13191e5e27884788f27010c0b9476b88c21daa3c6c64f05451dfe2858517160d1dae33e8caa8ecb06948b24763813e08ea2b0c5230ac20f623adc5271a451d5e223843f01951d4e15d82bd12091d2e286850f15e91d262f585e516251d162f58f568e87) (ReplayFast.packedGroup 6 0x2be22f0c79d19190fc62fe80b504f209743b1823b07e218ea2e9c5bb0011139e2ac8ea109cd165e88d8b2c8b230c94315458394260224581456f8a0a143c4cc455d93ee0bbc5004543912e142c28a89a08957147425544ef8a2225a2137c9670a2e2c5206dc26f01b512de5a088c11659127e1d9863e892f15cc84f855716b511be82890668847293c58190af161510662688b2c882f3acc6d8856e882b176c2ee856b077d104e5b18c71176e04ac657440f81ea176a1f7c0bf07ad0fae3d387da87cb19140e143df8bde351a139c1ad04e50f4654e82bb14110f3e26f86ca8713060c58242f98bd617b44e94225844a278411282f884e7069c49340ff84e632141c480fe879b17ec221839b866a42ca10ec0c5043a48421c1caed158a0ecc57141999d463de40cc82b286fb3dd473685d886ef2ae415e8968837f0df41bb81be86fb34cc5f183851a6d0dde1c5837d17c90ca6583913b16090c9e06490fe863f2ccc3028b3085f30af448542f785ee17ac2f689f284f70c9c55f85ef13d509be137827b16590bde50185ef15e50bd64558b270a162532146c8810f7509ee18f8323162109be190832315f1095643a884a844b0afc15d892683932f5407a8a328387196488541bf97d20dfc69d41ab86ee0eba0c8ca25057e25a20bec429084217820bcc3bb1dc505d621185dc82af1344598415592920afc50240a5962a02944b3413f8292041616982b280c712c41cd84b6801304ec00440459df612ca00fc5850b81002600f8ae5003e0aac010806305ea007c00481e3008a3bca004c063054a0aac082801f01d213cc253827b05ea18bc0048c6502d5018e00f806305560082031c01f00c60d14091c6b30dad018e00f80630556041427980e988b2420a031c01f055603a42e084ef0d66018c17d82b3034605947b44063855603a42e084ef003e018c2cc90b50345018e15586b30b8213bc082801f03463da485a815700c503a600f87d705560a9408286b301d246c417d8eb91fd2439c2578e9f0052005c12185c081d30bb409186b3003e0aac75b85c10c4a18b41d6813f038603a40b59097034504fe176801f054a04147069107193e439c751894302d5048e15582a5020a10640d585c10cf20efc25a802b095900ee32c8260803f007c17582f705ea0aac152803b07ca13cc253808501f33a8c159403b803e0aac08287d7027e075c0ee803b0b063bcc15282eb05ea05542be849b097218dc2c281db04d213cc22c86550cba127c07c841302ea081c1008179024605f449981e5121905f62f785031c4609a41598143057e0224000822f0e3e1bd409a815e82f327b40f289c282eb1c3438787950faa1a0c49b822115c50556082813f0b0a3d6c00f85830a3e3bca09fc01f054a392417b82f5055604142e0827f0c5e189c79c814502aa0f9427984a7027e194c88384a50109055613f86270b8219e47248b6502aa00dc2d685690aca281a0aacf5b0a3d04fe33c86550b2612b202dc8b5138100de2c9849a803f04143eb8155003e160c2c281db03ae0774155803b190600dc0ba901f00b636446c4809d095e3dd41fc405b81ca0fe41ab9028806f055400f82ab020a1f5c0ee81d700761acc7b282a5211a3d7c25385851906160c0ed857105f604fc80f826520fe05e401b809d07f23dd488e8ee9095d00de83f83c901ee40d41f585c3192205f401b819100b60f345ff405b9312264c4c6805b1ba5064665281351a0105f67c08c0682f302a4808802b07a104fe359813f05f5055600f82ab0bf61acc2e082a5020a0f9435184f3039205540bc901f00c616642308e9f095e0644437417982aa007c0bacdad11ba111c03f8c7a82ab0aac00f86b307ca13cc2fd86a30b82041417d8155203e018c2cc8157a0fe118470a84ae82ab1acc17d801f0fae04fe223843f0cc900ce01981390829048e4718a38814736f43dc86c480771574121401f803e1f5c082803b11ba36b46d2812303ba075c2be85830486028a091c7d7055604142e0812303aa076485a85910485048e79390288147187480f40638d421c5a01dc13f00761acc28f8f64807704fc0ed81dd0146160c2c2857d03ae15c400f87d705560a94082847f08b2004c7ad869f0972126c17d81230caa0b046dd8497093e42e403184130a8600ec30186251ade00cc562403b82aa2f245e98bcd16e223145c1803b081e0f3c194406381f218940ba854302ae2a2c0318cb1196606fc65a417582aa2e640bc8bb282ab05d45cb8ba902fa05520bac1791786061c0ba417982f2089209fc2ab0d660bec09f84f3094e095428f8f6884ab05141e8413f820a0aac2e086790fae04fc8b48eb30d6904fe0828459054a0aac35982fb1c1a170433c801f0fae11ec350920b0b2e164c31d8d2d027e005c70a8d8b0e7d05d65db8bbb177a2f141378bb482ab2e845ce8ba3175609bc5cd413f8d66116423d86a10b82165c31d842f2416164c2aa86791b3e42e40ba84b905f60b0416d86d303be1ae410f823b055e04242d4810f027e0c740aa87fb210209540ff81a7187509564c98715131905564989149126d04fe0aa825500ca0a3434487d10e16080c1038fbd027d0a364b182f9128104fe02786890d861cb43e887d3049e105c38586e5040e04fc1318e2482ab11bc840837f18660004472815518d5095647887e72292)) (q (ReplayFast.packedGroup 6 0x45a4759868b0d692e2e81b8da4825b06e40964b898a361b22239c01708e52e1e81283be970b0ac412b8816970702140998b9096ff08740a7917a942302d476c419381521a2c0c944c9801216e4156412d810a284409984c9034a04b25bccc79177e04ac65b440d834e10325bbc0171d8d2b160e78ac496eb04240614b7384da09825b8cfd721a20ac24a7c525129d1f1e3e3876296df3dcc6ee8cf296db1d5c1fe430f86360c3a5b5c6670ef52da63ef848896c7149456e46718eae19c25afc99f0bd6109a5aac985057a23da249d00d092612941d74b19876207c23a2c6590e892bee10b8f2905ca0b043fa8e4095e311440bf4ad397d6002c18d83b100791c6e282871a918323046ee87ba957b0a6c3c88fce9517024c07b4a898aaa3e422a9c553227e152a535c6050d2e109c7bd824c94bf069c4a64a4da04a0f120c2c667030922ee45d86aa8c9b13844e3864c93e70ee490c49c7867a420a4a4c50f162924f687d866e9203047424448f98c9a0d0423e47779d7e0d2423c43ff899a1dda1accd9d06b20ffa24bc31b092d22ae22a817e914307c424b48958a3a07aa438c51110e10ca62868328881f17c4207448388c2120a442c08100fa08ea30ec21305610c8619183211509031606280c70c3921e631a8cde8c6718cc7bb485d8bea45f43ef810c909717d41dd832b24311fee17788128fbf17d419783bb243118662b68f908ac7147404b90c08abb147404b90be8a9f052c15b453f877600ba194c50515290bbe26e8051024600240288ae50a7e17c42da865f0d061f2c3e4879d0f0635b4177832904fe3fd443c43298bda15c417b8abb0ab90bbe2b88575119e1554324824306520bbc591453f80a22b943598e450f9235b40d1827f0bfa14fc4a181188a7f014435980090cbe22840d1827f0bfa39143e48d6d0f961e74467894886330eec195856b063111162228e0686cb0d941d7440b994e3e4410d802e821b04342b142cb8bda070a0d0c2e90816364a028c0511025063610b881682ab002422190b50c263fd410b818d1e5101460d0815500a2002422190b50c0616d439682c11272426a0d0c1550ae2028a0aac00900a2110c0d08155001216d434c86971c8a0b2c3f38e4502aa1a5c34c80090b6a0b2c15f848ba276285a165c7cb0f3a0b2c29288850c9215d2165c903211e2562121c741115640120c6c27d0cc9055672287cb00a206340048503088636642da8155034342d43018ee482ab39143e5876f0f061f4c3ca8051031a14640aa8009088617d40d089010fce28020d0cabb0d6639143e887ab0e16285c4b781e5050a180c31d82690401055647c89c71392133c0a9c48b06ba054c7b940df83f635f2028c8130a7e068434b913b0d3215c4004837901be07640ea81550cbe39146be87cb0fa6155432485590f3a1e5444a8893149a2c4c2bc82431602115c8d28527098a0b24165854b0a9a014442e453f81be068434b865f1c8a27cc6be41a183420f9428181eb1279068616d80df043e15c40aa86950bca14fc4ce865f11262244526893f07f61a143a487d10fa607942ab870b0f561e542c782010406180c305860d01b242d4712842f0a5a06842a7453f8bc6037c13f8ff50012076426e87fb0c31037e2b8815501be212442583e50fbe14fc8b7484b8ae20554425493da162466206fc57107f6055449e80df141a44ec3bf40df82aa17b447f80df069d24f634b913b127905560aa881293e71f246b681fa929f149c4a741fb8bee3ca410b81fa82ab05544f9827f0bfa1acc00485eb0cbe391489d81110f9215646b689498b6a25245a74a4789ba154a43cc7fb1e51055605181eb0a0600242f586570cbe3914506913b02221f2c324879d0af20c6c19281550b6a2074060888512b2094c50b4155801216d40aa44d38646134a425c8490bda0be4425887911fd24f64fd82bf1279281e49e868715e927ce32f81110aaa274e10b8f5300ba48448bc4427919e109c3cd49978ea62832227c663089d11ae192846a932b145c1f2425d8be2031412e840e8c33076c30c48718a1e21c23b5c02b0ed5101e0ff840682f315ac0bc416d805205b2388c507132913ee15e84fa89831304388401d8a3a0072404c02310091d9613f88088a6f0b6c3b24407880e14da182c6690609037e4cb80df138b17ac29289f6932f17b406fc5250711014606f805092db02fc0a58f52929313744a1405d80ba10941df453ba34e14ea4a1c74122661c52497c06309d9248e2da895e87cb0f9429e48e5a26e33d2471c3250af123561cf84ae83df13640f747fb85820b4c1688d6f0e5e4792312c7fb0c49232626b82f6918b19f408e84611fb122d60958cb29157180c79648978a3605b40174881843619ba36dc6db056521d6340824a90df3f5c8f544d389a60fd2425c5eb0bda27123fdc5eb0bda25b23f3c525069d1eee263919a8c4b25c42f7899a87f716d400441c5838a17641fd86248f7336c432246258c4a0eba3d3c62501511d3630784008e7f13748e5471788860eba365c0691d1e08ea0acc1590d951c367ba903b0bb91b9615e844a875315941d446cb8b1a459235dcb11169a0ecc5ac46b99ab21c243c24531857608a429890f88cf3455491f85dc8cbb0adc90886c48c8b367c780463f8382477a317cff10d920cf419682388c57449482b461f89a2) (ReplayFast.packedGroup 6 0x5c4575830d0f1a2cc41c68b508f1b084c0ec8b8909ee379435a84f10cfa0ab2186c1d9014a238415b82b102860b045a889f5168a0e345988b8908b2075444b830d201a0ab21c6c451071905c60d186e10d3e02941c38ab70c5e2cc40b882b702862d44351c525092f1a8c1ae417183461b8434f824b16b6084c7f688e1070e18bc5ab83b502e2050c0a48b5102aa149458a906b14b10e1e0a5890f1a9109861308b5b0f1a2c5424b83871661125e5ad878d162a179c4a481a311c2092c5ab86590f861e8424b8b888f1b068c5ad833716ae4064380c50516a11b865ad86d7166214340528ab71bb22c545a8852508a20ecc27c86a38f061e44150463f8426086c0d144c9968a14bc45d42d386ba2d42130c24b16ad055e108823a82ab1804307855d02d1029605285fd014a0a9453885d316ae055413082c10d662b941818b3102ae41ac423426182aa02940c5cf290e020aca0aac0a50d6605541598f2904fe426c0c58e2f127218ea0aac0a50ba61acc3518b570012238416882d304fe1cbc31d860302aa02947f98541041209345ad4155814a09fc2e986b311c20b4c00482d10e5e18ec3018b5704660adc0a1826102aa2c542f58b5113a615542ba91c30f3509862e982c116ae0a945388b5b0dc21fc46878b5081fb069c26440a58f1a02948bb8b14814b1acc3c6863f12ce144451182bf11c20f242f780090b762d5c0a286590e8a1f0c13080a50f221e8413482090f762d1440e8b0f06360cf435080fd11411e360ab8b310c7e259c08581a716de2d4231fc2a514e200243c6863f10fe22562dd8b568c7f146c411863f168a371c5a8487f966241ac0ab887f05820acc5a881431da521fe1528a71108f2d4443f8d0e8f1b22540d1470f82860d72380c1a32136059482e46b9831a3ca413286f88d2300cc1a3465188b2240490d4633898e22aa311c3b1030107de16189748213194c08441b383ee06cc065461f834e1a422e5c02b005a068c5bf45638012204a298c5250ef513ae75383e2899313445b744938c0a179421341e1801229e40f091b3131604b41538adb0d0a1f5439e849303b6279c13684e5004224b2249c1e103e604b21f1c2a702590ea6437870283c316bc56a81e10c06184456c85b315b6197c396868505821f2c70b8f470b9507861d483e30b6616bc0f043e395b216cc56d865f154a16bc56a43a98012204c2d98ada83c3262c56d8ad50b8239143e5879d0fa21c2c0f0810113cd0786671908f15b22b5c2f880090cf60ea453c81e120990f4600482ac81df1a7407743ab835a29f21b2c1a722c90d5e0d489da838b0aec897419d8ff619ec0ce81a31fe207545c481d909ee0c6c6f284b90caa15540e242f78c4637320e7c7d7037507166bd8688835701f404183fc833b0d1c10b8032824b011c19d906281f317b46bc40b192ae2c840d380b0806703e401985fb0886158c2dd90628067068c2f8819d01f216fc2da9063008600fc02380811fda00cc0e0816b05661a7c281851b033e0b0400282ed0b461cbc7bc8125052a180c1ab82f70e5a12a40e283d1146a1e6c5578ab71ada1282019c19d01f2068c7f685bf0b6a3f5c8318043007e011c00d80170102050c15781490e5e00cc34f85030a3605940d582a505f60eac08f826906ca073c1f186890f961e0c2498e571e2e07945a4835d1651124e4d88abb13450f8e5968b4d137a2d5c53786b906b9073e17784a9039e0f421b2c4b906ca03421e8c8cf20d615e20e7c79b0f4a1e0438783d1039e0ec485089b704020f565a88a6903ca26da1e8cb0b06ba2be20e2c1cf13fd06ae7f6808102921cbc0a185bf0b6a3f5c0d582ad0cfa0bdc15184930aaa0f4432f8d7d11920be40d683d4835717c42df84ed055a336c3c681c48067052439781430be216fc021803f008e006c79c8793006606ac84186510e020ab20d5c5bf0b6a06aa1eeca5514dd06ae2769037035500ce58782ad0cfa067c156903705460efc249855505ee0f5486485ed0aea1e843e88e450066187a1ead1dd07aa0f46254857503861e6c45983d10f020d721ead1dd2292197c2f689c51e850bde2d191dd07aa477417b8cd514190bde17b8abb07110f562548ab5144217fc4de419d8b7603e2092cef10c7503e607c802120c6010c07c81a3024a00842e087430aca0eb400483bf12ee0f7481b8006824b068c2f8851d024a418c3198562824b008407cc5b920c6006c00b82a701f2067405980b70b6604941b8811f07c50676004801b01023bdc15386af034617c42d981250c761a4c309903b01ea067440640f9a0c603e400b82a70d5e37642d98eb91fd234b4092811f07a903e683182a70086006c079816b0b660abc77a812501f20f8e6d783d58d2612ba1b3c4c522110d162fe827f047642d42ee83e30f8108be32c85ef0f3a1c643db907707aa08ba121c7cb0f921e0c6b6824282670214099834506ce04dc5cb434582662df45c041f58b7e04b20c9c26d0a6104b600482ad0b6604963eb8009055a1abc09286d709d60bfc00482ad024a476c2648345027604b40c98eb71a5a2b1c7bc8165010904b617f813b158e07d2092c009055a1a4c00482ad099204b40928b8d025a0024156812505fe04ec23c8b83032634b44234b83801206e409d835b0a662e0a096c2ff027600240964b9199ee33ec1bf8bc0971b))) (q (q (ReplayFast.packedGroup 6 0x335c71f91570bb9189e22c900d0ad6157c3cb81d90bee189c01190d50ca2138437fd1570e19189e22c81d90bee19f40618081240e189c51946c19b46030a1c9c985035223da0cbc3a3023a1184241867d0726065c462461d930a1b9447b457b8d8609ca259c61d034512b62688b2683ff2fd468b81ff1a4d072e0e5910f1b7d12566548cd90252341212ec4ad092a45a4759857a81e303c4324825c895b116425984ac8af71b0481e44b388c200ac00b857b1eb5125622c8f5b0966125425846e18b0a3eb2360c0170036405408f457b8caa15ec3bb45d589b6134456645ab8b56436c25745998aca166425a85d88ab715942d585d50b5905ae0b58f8502650e2e75b80a8870b235c2ad838b070a344235ec6570d121f2c4a785270a4a3a6c4398b388d633a3c2de81328d531af46ac4663854e16fc271812c8c9b06b40d388fa8c5f3fc45c4415b857617b438c815b1aad081e1368065035a081c35e8e548c37052c05f85f50562206c2ed46158bd61e7447145c58b8a45aa306ca5b0c0f149454a454b88b20f8a131c6630d061f4c3ca90c5234a149c131860d0c162d9c2a545a78a121fe2076c66b01d916463eb86fe8173005c05c43678cc60d9a235c51b11f10976289846a817702ec12e458f8a3618ba207cbd5081d160e2838eee8007186c001416d804605b22c0c0811101132632c8590889733c43a6404588be011220cc4dd08310f3e02388f483ef13440788325153d03f6004897d079e07dc1e782a7089606842c089870bd61324004897d079e25d433580fd132206344b5898d05761b7a07ec975079e03f427589890b02261c22581a120fa1e6c6b687b08b030f3c3578dd901f9132607e86590cb606844c4858518c50fc6301834481fb0f3c1f885e3089606842f589870d5e3b5c4c488e9021603f44c6444b8b720f3a1f8c00912fa23a41e781a50a220a9c4ba85810cb216e40d041f7854e07da1e7c009132625f40d684dd1c8a1f4c3ca8f7313190eae3d991f88517042c07e41a1879e27ac0048a7d0576068451f8b63075612020d0c1a1054e2ba20d0c3cf13d6002453e82bb10ee21f443d865f1c8a1f243e987d51ada1e5439e83f107922b74282874116c6283430186ab0516329c16082c70342067c0d4893110ce04321f8ce450f9a195c1e789eb001229f415d8abf04f6160a1e7c4c9079e0b6c1f8881315d10fc61e782db031a112c55f86af079e28fc16185fd15ce0fc44988efd15ba2b2c1d98d0f1c86437a1f8c3cf07e228fa225c3cf147e476c49883f196c60a0a0c6d2010d5e1ae4794818d0c2a0fc21e7c00914fa0a9c57483cf1cc2112a1e7cae90cbe1a1422587cb0f921f4c16087831ada1e5415981430b1e169c34c82dd16c60f3c2a645a7941a141456e458f95ce1a5456e8b6309fa17143a045839a8e2b72264c00914f9112e5b18cf4888f09a42a043ff8e463ca21ccc76f0f0609821c6c5e71fc10dfe84788b104ed09e622c864c82af09e40ab436b8fae45a435a4293857e0a4a19fc58312a90cde56491f086530a144588c8c861b16e412542d38c0a09dc85490ea859704d445a429d8cce1aa2149c5170bde1ada137c33f066a170206ac0d5130906be0d78d1d01c20ba2130c45105250726330889d0b1d06fe05f825c82e33bdc5c240ab837e02ac14e837f1a9e1a946a841098b7e002207cc557059503b615d826d05861aa206ac1a3089623da05cc0230052169a052c0b9032e0424017408788360e643f5400fa3ba25148ed871b001e39143ea873d0f961c640528329010e1a5434c826d1bf243e2052d1dd0bf602942e99194814b140c05286b1001d0296281865f154a07ac8ce4087a3ba02940079161010e1fec4a2850301a71f5c04d8d4903b2034c0ea816881a710fc22387231019021e4a280872329029628186af1ed24582043c5b9066d01660e48b5700b2034c58a4059814a2adc02c8967010e2cc428a865b057a17ac06a40d3814a2adc02c8967010e2cc428a865b057a034c5ad85e501ab112c3ed82c10f020acc0a182d281a703e43008087166201644b380a5156e085c5a882e51ea61e2c387408783922d5c32c8b5701f2021c0528ab700b2259c15e81a901a617945ad8f2916a20b0417187330e7635b43ca84c901da3dca069c0a5156e01644b381a90a2203e404386010792087c15e88db0f6e1a6c22587350dee0b0416282c705d20acc794814316b60b9471983c10ab2082401c80d30d82181c0464087814a03e410f8ab700b2259c15e88db162a09bc0d485fd02e207245ab85eb0d36112c37b82c1058a0b1c1598f2902860b945ad83c10412021c852811501aa1a946ed41c983b603e20b8c0f90cb2076c5ab40f9944603e45ab80a5137e01644b38ab7035216ec5a88e5515d6149439d879509b6348a07cc0a503922ada02cc1710e0201644df826101f22252130c0590e02029455b82b1056e0b040a18b510a4a27d45a28823092e2cc207cc659014a2adc104821714460aec13680f883d341fc1cf85dc80b3016451180a5156e00845ab81c98e0217b432c85ff137d01660e48b310a3601620e4caeb039214340108b57014a2adc02c8a23057617b41ff41c98a3a2c541b58b5080b305c447082170be207641c386f9242202fc0e481e900b105c605288e116b6068c370869f04c21a641258b57070e) (ReplayFast.packedGroup 6 0x85c0fd8f292226151c160872d0c0617746be83b90d2e032c1708093088d0d0e0ed80710122197c3a889651686008c5978687169d01c603880d38a3a034a038c1db012201c459e8b4900462aec59440719c8a1f246b687cb0f3a1f340ed809100e2008c1a18b0715762bd21a1c61516460d0459783b322d50d0632f82f383f60442038caff0bd6074458e8067997a18ba02fc05f065e3914179806700e2283c1a08abb14090d0672287d30f2a0cbc23a89ed09be0bee0d68f7280e30cbc72287d50e7a07cc4dc8be11439017e1978e4505e61f3432b805f143a2c3415d83de80bf0cbc72282f300ce1f2c34082a500e2017c17d81f3020a27ea02fc74b00be27ec30a8a0485f70a943eb80e910460c8420b4071941e2bfc15d85091b31019e72287cb0f3a0cbc23f809100e20bcc045852f0d2a1d2c284877f19ea2c341608067075101c60488e45065e0a9403887f705e61f2c38c808b0cba1a542858209120e16dc4794071812211fc72287c91ada1f2c3c1832f05e646a4297860319ea0b0415882b31fae050c3818f670c9e0ec403881a285e71f5439e87cb0e32285c4d98b4904da0aec87c85ed1bf1024672282f30c020bec04d80410682024459143418082003c04542fb9c8a0bec4af871316910bee23f8e450f9235b4197868106823ca414b82fa86830d042f2834312b2141404543438cbe0af436c4341969e1c4c4b242f39c8a0d34179832f1c8a1f2c3ce834109ba0d0a179cb4905e6022a1a6ce4503b2075423f86810fae0d3427b851b08ee0e1c2c784f0869b1d2c0458b23160e113c5a443438e92338c2bc8b1306360c947f58b2f0c5e25921a0c47f1c8a1f246b6865f0d0207ec79482c1117614bc0888b0686770a9c02c432f854a0cec0ed8ab1054e0cbc02c433b854a27743eb82a700b239140f987d315621e5419d8aa30ac2120c0a584dd06ca3dcc555433b88ae0b04159814314da2aaa197c1f3065e0a944ee432f9c8a1f2c3c1833b0a4e149455582cf065d0cee67a82c10566050c72287cb0f060cbc53682a515550cbe1598143054a2a8c555802306ba2a62165c2170bee3ca47a9881b0bb9081e0a18f5283df131434487d30f2a149c0f787c90ef24694361825107da0d9c78d83510eb107ce12181b383e606cc2b882cb1c8a1f2c3ea873d065e081c26e833b00be457c8c8433ba2be2492103c21f020a081c19d865d076a0f3219dc91917c223aa103c21f020a1a04278833b123223ac103892886771f5c28c865d043611f41a086d0865f0b2c028865f03e617b480785551af90b2e0f9821f0ae21a043eb81a306420b2a194c2651f410c8641180e9055a2d941978341028a122217dc0c111760b041d442cb8bda07cc89d821f033a00cc06088e484ab3fb43ab41f383e6090e15282ee83e7137412181f30d121f2c3ce82bb211e16d454c882d1555090e00785ed0d02090c37d8e0e848717b434487cb0f3a07cc15d915f20ee45242aa8649048629ec4168a7684871f2c00785ed200e0c8454d8a950bea090a0f9c65f001e17b429e41e78a3a17d490c8401012e14fa0d9c2bf0bda14441f2415b82b63952082c1050bd606cc0f382bf1329079e0d981050bd6143c1f282bb0cbe391408886490686247a0d9c10500a21a042f5865f1c8a143c0e881110a7a1f4c12a85550f2a403c3268e9b0e7e1532082c3c90ea624ec082890513b60d5c32f8673034206cc17182c11c8a0acc3e587d30a7a050c379879507820f4c52341b38e6e1f3489a85b5143904162f783c91276265a03fc0f31c5e01fc08281b883631acc0d881b2839f008c15641b7926e29141418a82836b0314004416d818a00240b6419588de2de20b6c0230a3637ac15640c58fae16d4062411b869e2582062c81d065a2c3c34f86a108b205b4411833b063611d4011811b0c8a19d4156827f0c76180c81a80c50eca06dc10482fb05820654396805b13820d344de41958e5a016431581950d7638645ac419586be0ca4539411b842e075440e832d161e1a8422c833d005e1384411847500461b0408d82ad032a06d40598764836b193c7ec8ea312550656411834482372c3c350832d08ea1b042708395193e43a408d90db1c7e17720b6c3a1103902963eb81cb005d008e05281db0046207433e84591b3e13843dc8e91023a03763eb86b480df1acc181402383b607cc0ec900f0cfa11647c5806f0f8a073c2ca811d0546180428c81b502da04ec011855503b60a9c052847b08661c040ca81b9023a008c30083c90b1219f406e854700fa1d5c1fe8e2301261c8c1b686170972101c0f382cb1a0633bc67e8cf9049e31520f3cbc5177a2eec5da81e718a90b2e1658412880f33946748ce719da343462a42cb880e0b2a25ccc6f18ea31c45c0840718f105b628c816c839f01bc30085190da606ae0d58631110901be22c8f8b03b60d24037847a80fb09cc4288861215901be052867d149a146c22c8f8b03b60d242ca82a71eb612e4037807d039e00240dc867d0046047438082a31fe60b04402836d21aa18dc29086c30af603fc562407d80fa027c0dd8daf0b3a43522cac595201d1c0633e811d09060abc15144178cfa105c807453f810614fa360c5db0ca347f42ef4185830a2d32313c017008e420c0a740a58bee19f422c81d9201a15b42af856b0c4e1b0408e8483014a)) (q (ReplayFast.packedGroup 6 0x1ec03a8079000a01a415d822704da42844124069800e3c843ff400580e2001c16d80050d0201cc034803306420ac41608e0321fa07cc74d4125814207540388f29058200143e48d6d0f06001c16d8681024a04c40e78137000a001c16d8681039e01c403981d903aa13dc32a856510a619842aa81111c06222c2978888826f076c03b807b115a3d9c45e413180e201cc0ec84f70caa1594002868104de10e2092c2970249049e30181c8824b001c16d881300090286050878300ee01ec850889881430284092878300ee01ec78a812700e2001c002807303aa0764794821705823d4c0bc802f0296201c26b80e6824f01ec03b87831e2a222a092c78300ee01ec0928f15107a01ec03b87831e2a1c64003807500f20aec113826d1049049638c800700ea01e441c82bb044e09b440f40a18142049c098807b00ee1e0c78a8719024a20f2098c07b00ee1e0c0938f1503b622f2093c719113604940ed8838824b001c03a80790576483a050c75f024a00142f587c91ada1f3403880070cae22646a382bb068220e2038c0a1026201c444985eb000a001c03d807503e620fc0e8850f024e228c34487cb0de61d7c79083db101e0c6c3174071814201c40024131814200140388005014207cc41f800705b6204c09386890f961bcc79080d3101d049e26e80048143001400380a11c8a1f2c37988d31e420c3440740a1800a4254002812710a616bc7b7807700f61e0c050412780f601e42e74007800e02467228004800f001c2e98090824b01ec03a85eb1ed502463e680908143428445e4091854a001403d82ef22d622f2038ce451e463c92003c00500ee01ec0038e4480d321d400240078f961e0c093400580ee01ec03a8069000e00140388833057e144409b4071800e01c4002807700f63c843788781214220f2038c005034a024400282bd00ee01d4038815f0a162092038c6f50e76024403888151e3a0012048c005057a01dc03a807904da0284048822b0d2a057c37a873b1ca902860d2800481231c7439c8e54800b00143fe80691006001c3ff80a100ea16e42d9880b10a6155c0984007800a01a40038803100e02444008071854e0282003c0a100d201dc03d8007057a218c85087870f6604944348f2905820a9c0388844824b0284034807b00f23c942e7812510c9001e288806900ee01ec03a8007026f218c850878b0dee3d8a003c0a100ee01ec79081a90de21bd43c0873b21420a9c00382e2824b16c442940a180d221b400288111e421bc43c081811195001600288cb000a01a443681ad0142210403b807b214214943198783116e1e440b682a111510286002806910da01dc03d88cb105e09b48508f9923410016034800481230b0c038c07700f642847218d0e800f0b0c4264005854e01c40d18073000a052c048868b000d024628d84eb0cc6172440c8125065a02fc1588817064e0ca2003c00500e2068c09b8007145200cc40b40078296066403980070122059c02180bf02d60ac477188af014105ae1da85f31ec1024603d8075012230b2003c07302d630d40b98007170e1a84895416b829640942918043076a043430d8327170d04de002814b00e2068c03980750002010c05f80c302d64094017810d026e118a0b5c07b00f200cc644413784360c9c30d8258800b01c41598f79115e1b1c00286a10d3e010c8174127a142218a048c129188101c68ed809100e2049c002813707862e1c2a086771f3504de1538326824f01c40488f29024e0f141e18315016e40dc8b19027149a39ac346816a812301c403a800100f601e462185a9055e311c09b903718820a2462880910a650a2603d80750d4a314c20f8545189904de038807500f616a403c8c43055e311c0a480730a723144900858b02ca311462082df0a4a218a048c07b00ea04a409b8c2d0932313a038c071013601dc03d86af06060c34048888d111642843c387b31e4a3d4c44940918122179c2f58f5311a50246048800f00f601d41448899064a0f6c3ae87ad1e4a3d4c463428980ee01ec03a90a10f0e1d843d983db1e4a0c947a988a2812321941538090830301dc03d90a0812301dc427889b156622f2038c167240101a608488cb0a0a01dc03d8075001242843c586f700e222dc03488a9018a208c4208811057e3d8a034c10900e222dc465807700f642843c487f30f0a1dc4292882f0012141403a865b08a213442348181025204d415288551a1e19ac16086a705620acc30191591d4601a414481e50f7a44b44294069985201a45cc40718212232c03d8337054a215202fc33b00e2024402f82c10451017e038805f01221cb430181a300663e8a114c03305610246722807100be075c5b887d50e7a0a943fb832f0fae024433e8561023a0a8c160853705c5024603887d50e7a1f2c38c82a50fee0cbc048890711e6254c13690f905820ac410482290d2a022c4ac409180e21f4c3ca832f01220d0c13682f3141d0d0e4d582f3898a1d6a048c7d50e7a0a9403887f7065e14dc17440718cbe0d0c1a686850f961e7467187c91ada076c048807115fe0bcc5a14071869a01c41a181d903aa1f5c01183d70aaa04445038b06869b01c40ed86812222257c048834d16790d0e03881db0cbe02441a18b3d12be0d360118b290d0e2d221a1ce450faa1cf43e48d6d0cbe180419787d70686) (q (ReplayFast.packedGroup 6 0x21401e8a99226a296c67a87cb0c060b043c18f510762438c8504085809e2a7401e841d0c1901a6303804f153a00f452d8cf51cc21072027c5b9152e00f454c804f00d22a6c3fd8a9d145606344bf89d503ca1c1c03285bf14ed01a62f28659001e338c3cf86b7007a29ac54c404f809e2a7402ac5bf0005013e01e8a990aae15c433080491c8a04443e58a850f3a15dc18d800308862fac54a87e71235012654b89d50bda00f489d8a98807b16cc01e85af152d00f654e80378ff600d62da8002804f16ec0014005800a098a012c0050d9d005e00280ac802b00147124003802e00240018025054e005401384dd09e2068c20681b90d7a14cc6824027854e005c278802503b6170400a81a102760bfc0f080091ad61f4c3ca84dd004e06741ad8533180e3364097800f2189009e0dc8084804b0a9c00a801700122a0c0f084c7035a2b8c00fc5270cd2141431991670ef5005e00a82a701fa002400b85af0342007c0128a83004e27c41368ce30f4a1cf48d0402780120a9c00a80251506005c2d781a1003e179432c802315a2009c49b82bd034a042c28a820e804f0a9c00a802500462b4400b85af0006034c253838301b600f45714025802a005c2d781a10ea2007e00a8017054e16bc0d0800315da007c567802303e627ba00fcabb15c1005e15385c10fae15f41ec4003854e007c00180170b81000e002801f0cfa0a9c3eb8015001221ac2b2879702020d1c2d783ad0c220cc4806821b043200bc06e804309e6129c1cf80250792000c01385ad094a02bc16b87230ce21d5c066869f0a3a07e40bb8d0119d632e46838d05009e061c1278eda804f007c3cb82a7075a13cc14c85a111a9009633e85ab0532156a00fc2a7002a00240f082ff004a19ec0808347075a007c02482b3098e13c466b835b0d2206e424a402585fe00540f082a7001221bc2e088bf00be008426384f1037210346758cfb197216342438d071a0a184c29d401f8aca234200bc1dd03ae15f476283d6802b0a9c0048015002e007c09d80a9085e009c0dc8037004a00d41398ce10d12003c3e987950aa6009c00482a7003e06e400a8037004a09cc00b813b015202e402a85c1017a21ac31b81d503b23f740174055803e005c05c87d70ac100de02a8f5b094d00d600f8017002a04ec05487a70012284431b80270f8206e401288e7006a16bc7e2838511da2dec5fc8c0902b22e3a01ac01f002a005c09d82a70012009c0dc802504e61a243e5879d015218b431b87c110a202f467181d90476455c1aa4027803e0a9c00a85c9094e002400b813b0152009c5c587a7010a457414a80aa804f14741c54025802a005c5c88cf719f6066c1bd8d00803f0a9c00a801709e213cc011900f001213c427980e9037204ec641801f004a03fa00fcd2d003d00962be8176803f03a42be85c10d8a1e5c6de4015854e005433d801e802b0a9c00f80470b0a3b1c2c28017002a011c74981df16ca15a428c82f70b5900562c2801503aa0dac0b582a7004613c475f4015808e009400a81df0a3218040d54017804e00d400b856d006e086c0be4017806a1f5c183907501ba005c8c7806906fa3d2c39880a700063ad2034d18f002e0c1c2b2855f0dfd00d61839075006a01a406e821d22f6041c0a586550afe1b12034c035060e41d401b80b70842106c0e6865500d20dcc80783ce80d300642d78ec71d6611c42fd81a3097500de00c830706e20dbc8c2845907cd00d61839075006e02dc1b8836f03aa008c06e803504922dda01bc30720ea00dc06382d72226053410980dc806f0c1c15387d720ea00dc15b81db03aa011c35a8473020e008c2788776806f1f5c10880cb060e41d410980dd006a005c18381db076a04dc3dc847306920db428c8358806b1f5c0b581db16ed009e01a802b0626006c013802d07ae0c440dd8375018e048405b86d51df619dc00484f100aa06f4042403580d200d405b8371006e0dba01ac069006a1f5c153872309e20db424d857d0b8101a601a82d7006a0a5483a80b300d23f4425840698166118401a82950fae04ec2b080870bfa17c409981a300d1021e04382a70b820db401a80090276404414a81b30d3e18d40998069145206f42a88fe523821664157823b034506ce14a87d70d6218ea0bbc273017b21440d9864c816700d414a800906de123c05b81bd026500d683a80b306de0dcc06385a10b2600d2059d075017a127424882a301660dc40648176817b0a9c11380bd06da17043b58522844f02bc1b840879d763bd404380ae8167127424d85a523dd02be2ce84a50b4247ba043c08708361f5c39140879d7602bc2308086815f02bc77a8ebb016600bc0dd849103aa089a059c1d91d7602cc77a82a720ea089c24d84910aca3f2c31384f2844f3aec7ad80b3016a02bc77a862d1d6e1d5c2cc81a30a3d07e62f883e1077216f431d41c9915e05c20e0c1ad13b106d68cf8aae830328040f98b2082d7076427b4137846a418a098c14b0905007628e8019002e07043c9801d029206f2092c3fb00b1028615d80f881233ca410b82c105ca07e203dc2bf01f101e613b87a90f56385c3f891b680ef0e6456987911e6101d62da805880e716d407c805880e306d40e7406985da06e2003c52b0c16296a002c0050f960242002c091024a02843e48d6d0f061c64379800700ee) (ReplayFast.packedGroup 6 0x17b434a865f1c8a1f5439e87d30f2a1f2c379862511fe20dc15282f90352351417482c7058a0b0413882b10566418c0a1803102be023426e834f08123cd202ec12110e205dc327867b02b228340c1805d020a21220c1ce450f9235b43e58e170f3a017c46790fd236e046a02ecf29042e017416b802b222d05660908e450fa61e540ac89d3017a04dc0bec4dd1ee505de09080030b6a0ea416080e799ea253c26e80e7235905664388e450fa61e5426e88610a9a3dcc08c90fc829b43f467a41378712060c2f689f682431a040e784590cfa03fe50f881d0005038645781c90ec50356014821b221e1732048c2871025020e20283cb06021d5202dc05b0bfa0adc15892110fae3ce40048f3f04fe020c168872f047616d485a81670122027c3e38f05206a33340ca89d3026617441d182b70476059c78287c70286147c0f480c513f207fc21183cb1802328c09a8cfe812317f479c82b704fe08ec0b387d705620b4490880090e5e42d42da837901063cfc16d81db043e0f2413e83f3029e35a4872859101ea00ac32284031b5a10a4365867f032a104c23f80e108761d9c3b487470e4e09d411f82411a160edc684405b856e050c15882c1012225ec02d80d522ee26dc57789a681ab076c4de92110fae016c00482b105a216d402c872f216a180c1608b5e80b702444bd85fd056e050c15882c1170a205c457823b04ca035404f86f9136e016c2b78d0f0a4a2a4a06ac091170a26144bd85fd05620b0480189b711ee343c17287f481230ac41608f3f01aa076c04889bc81ab26140908973057603fc4e085e901a903fe4b98121068e01644db8667130a0aec36f85ed01fe26f2048c2b7130a07640ea85fd026e270408089b700b2199c0a188310a4a141404889f511ee26bc0a583ee826f0adc0a180030242179430e80d3029626dc4cf858f0a4a269c097c32514b1048632c8027137903fe4c28027015903f60018009015a2612079c0f30bf103ae58d859680ef134403b40e985620adc160814315dd036e08588c0812b1e443dd40218006008203bc52500ed009616382c5081206bc0124021812a036c0108a4101fe06840048a7f01fa03ac07485eb1582146490040e981b6290407f81a1001229fc07e82c30cb2008437280e881d70b0c32c866b01b627b415d85ed01d503f600780db1482002453f82c30cd62b7c0d685d50a6103ae36f8ade81bb19642f681c481b7002406d800301ba1ea407e80eb04ee04bc48682bd144d03ae06e87350006036c0758a43126a10ac54040dd81b603ac01085b9034203747508935057a2a0206ec0210b72068432c800301b603ac06e87b70bca290c49a8a8115c2069436e40db800604dc51e8525004204dc51e80db0c0a16e40d0855702421a5c33387af0766476c51c413781b6181401080fd0b72139c0d040db8042036c07585b90342155c3578ae123b60c0c56181f7159d048609080eb148604be06e80210b7240640d04121801203ac0908a81035a12042928ae08243036c07e80eb01ba008430283e302da16e48ed81a1063a096c1f5828481d7008406d800901d5041e295802481d7000c0c640db804216e401080dd0342041c050800313860b0c35785570cb2036c090827b13c603ac47e8efd13ca07dc4f4412180421abc00189c30586036c6c088fd034a3c743998d6d0ddd041e00480ff0342155c4e880dd004201ec48b84eb0d5e376453d803d03ee29d207fc5b90041037628180db1ec2008206dc0210d4216e48d785f10342025402a80fd01fe036c06e8a3915860dfc56040db81fa008402a80950b72068432c80090bc603fc06d8a7f038e290206dc0ff004201542dc81a10012036c0508a2681ff03f40108055012a17f42f885e3138627b403c89ee81bb17f435080210a26145c06e80ff01b627946f583e281b703f401085b9034217c4004859b01b62a0207fc09500422b34074c4eb126503760108055147613ac48640db81fa008402a80950b7206840048a2706fe29fa04ac5b30041023e04780951e521c8c7a98425029602fa066c0090006204a010c0030ac60082002c4c50009031e2288525061e0fd205cc2b3056221740a482548167000c1e8402180062b8c5228021034202cc0048a830586149468781b70fda1ae43ce878315da427c18d80b90c5e160c56840b98762347c1c140b3948a008433581a10cb22b8c4f885ed00122a0c15d82c30dbd00860048ae3004214940db4083859e3832040c08101063b8a057c50b0f6d02b64bd830d136e0b6c1c98b550db902ae13686a900d5029e2dc826d01da0a7448a82c103520acc72a81430e66470c8c34087898637fa042c3e10c7501a61c9805903ca28dc0d48914809f097c88e85288093013c59e81db0091013e024804f010a17945a1805f00d1021602f8659009e2a8c52e82c3010a2d0c40980590d5e021c3f6878301821b944a98b371bb21b5c57f85a71639021e0278aa314ba030476f40858092013c034c7fb031a0162024c049141e01a459e85ed009e2a8c02a89ab14ba01ac16180ed0e6a064c30182090f3a283c0278aa304da01a459e85ed057608bc671857515fe2a245a1404980b201245074069941e16e402c8049862e26ac0278aa300d60122027c109009e174c59e404f80b2017c3fd404980be297201eca950a4a013c54e80690092))))) (q (q (q (ReplayFast.packedGroup 6 0xc4348803307aa43c4158410f81f6042e01885c3034503ee0798b4d00162c2c0858b27064a0ad401881d90bd623340ea810f025a03ec59d83d70aaa15cc098879b00b235b43d6817712da2d4a098c1310acd04b60798b4d00162c2c0858b27064a17ac3b9876d0f4235b483e857303f62d4a087c10f006204b4160818a825b043c534866b006204fc00480f3169a233402d8209042e08445a9872f214e0e5a087c0f3169a002c585810b164e0c9401885eb0d722d4c84f879b1ada1eb48db80590b6a0f42085c0310a3605b41c3858f0213000c096410780162c2c0798b4d0bd615e2079c24b006103c606b84450195002e018824b169a002c0158a1b15ca2abc4db81ad05721a4402c402b95ca034c35c400b80622b9406788cd034600ac2218beb001621e419583c701a60c9c184402b8346092c01584ab008e12ac020834a8057068c2fd809b02ae00b4015801b02d218e421f8757200605240b780f30565032e39182b1056608640a480ca81af10f44f940cf9bb200c2041c323004101ce59a81f3141501860ea83d6806300c42df815880630564083803102122d344ae86592302018458585eb0e8a1f0c3c887a100e6020c5938325191a01d2039c0312302041c5a68159021201ca030c0312302041c5a6815902120184039c07314350186018918100c22abc4db895d020e2d340ac81090c02033c2f282a516a629a42da86b304fe110c02c86eb203e2c9c30182850f52069c08586f3040e0572067c21f079200c48c08107169a19644ae815902121edc3c88083164e196434d86f70d6e1b8c0d384d1021605747fe80d7028204f40b0818708a6033c36686e9028d020e06287bb1675018601889b700c2286c1368107169a17b416d865912ba04248c081b480c300c40838b4d0cb2257408481a500c21cdc17182c11e522d4c2f291810d6d0186018815900c2031459d86690f3e25740d28107169a460467189f907022d4c730877a80c300c44db815b00c21dc439586e30f3e25740d282db020e2d34466815906f20bd4593810b185e03c459d8b0b088612b40dc846d027a11a4087844d0c96338c5a985b500b2332c534867d03b231e45ba80630106335c63b415b8f3e00c40838b4d02b60b047948ce316a5056e371803112ba06940ac810905c61ccc6b6815b018a26b20adc03112ba2c9c08584ad0281056600183d102b200240018021020e056c0af895714c62aa459081a500ca1354085814122823c720afc15902b60024010806502be247c146803d0646135408581a70dcd057e0d6802109b600840ac815b00ca002409d81b9113d056e00480030042041c47789b1130226842a18979034a0c8c26a810b1efe3c720acc1590006041c331812d0a963d6c3458a1e82b31f5c083815903b2075427b866308f21a2c4c7415983b2075427b86631d7d041e0ed80310b72286c4db85bb0042000c0048a69155e01ac13687370e1216bc1ea8065040902c62da8b488063197c08487d7016215c40288e4500060a943e48d6d02b2041c2fb8f29042e07ec16082d705aa1cb436586031afa17740dc80310c1e0ee406582811515041e05880511c8a1f2c3ce8003020e1a5446780e6820f02c40288e450faa1cf43e9879500060de43e582a5021228346cc85eb120625bc41d89d909ca06941358271090a13741a782c7020e3cd20acc0b100a239143ea873d0f961e74152815919c628644ad89b502b62ab20acc0b100a239143e48d6d0f96385c00183790faa0a94084815f00be05dc4ad88c3155a17f48c882e50e8a06a40028fd7090a056459c41778bca46da0afc0b1006a0142058c12701622d2c72287cb0cae255c0668873142a07542da812701622d2c4d88e450f9235b43e887ab1692044c5b8827722a21cb453190fd02b30b0433e86da824f16ec06640b1819a16ec0848957136202c45548e450faa1cf427281a504da12147308a14816317c44d889570cbe042415286b31e7216d45318503169244d40f28a0d0f961f24379876f1ada1ca409081370dd6137459080b1021611a40a1864b21e20aca090c21703f6049c1a2410982b2042409082bf057a057c5a68aa9142a05dc794821705820fc4396417782be05644d886971696048415e8aa9054a298c03c83fb1691057e0af810902420af455782bf143605dc0c1c21700b505de0af810916a6048415e8aaf054a29a44db8697001201e403a415f80a239143e48d6d02420af415f8697054a276406f875115590486084815912ae25740288121054a247a090c2bb120604244ae815912ae39143e48d6d0d2e037c3a8895a81bf197c06f41098b6604840848959057a2aaa090c10902be056434c86970242247c4ab80a1120601544888079031a256a090c10902be1a5c15e812100aa28bc03c818d1559057e4c082bd11dd05660ac81db12060aec2e9891e82b3076c15f82bd0ba62762090c681057e0af450d82ab13b1041650685e713ee076c58240e78b6a017a046c5e70bca1a5434b87350e6e1bcc3e68e451622258c1e681a502ba042c5964031854a00c40ec87d70bc602347948217058233d439685210c06177420880e7096a4352046ce450f961e7467185eb0bda197c49f8a8f035235148b38891133a197c72287d50e7a1f2c37981a91a8a0ba416382c5078238cc1388039011a14ac1a740318bd6) (ReplayFast.packedGroup 6 0xacc0a1800b000606b43198b4110462cb420c8af082271cd439987831ada37f2046c08d12c62cb4074c28b0015023620c8b2d0a1a168c51080e90346171c04640e995ca171c2548419165a14342d18a21022603a44b14113857e465a074c1a308322cb428685a3144202341528a6f001600cc074408d956a06b483d82bb0f2202343db41118016003c596828b00ee258a046c7990e7a1a5c55a81ad05c639845108e55137901f60ed860104762e14001809d0b4609a415b814305620b04088807d156a258c59682bd0a2a0b840468d8682232ae4599837705c21cd43c1810f86ba002a03ec1db0c0208ec15882690582156467187a5021e1cf4493807d05cd043e2f281db0c0208ec5c28003013a168c15882570fae484430782b7028607543cd8d6d0f021eb40bb80590cf6043c22583fd0d6a0ec40cb800b05ea430c27f410f8f361e043d085030f86002c15e810b86ba00f206fc3bb110605e2054c245049e080204bc0a9075e008202ac04900aa0a1c0fa804880ab01545164049954e00de34080df102601245508037007a132c72287cb05362a1c3b7885f1bb21a74085802100160fd4283831b0732111404b81a28217134c0054037809200dc5504049861a037a01bc0cd013a2a1c2f580372276012201bc5b3006e2a9a06fc91d01be00f4082c65f01e71a1c00540df819a247404e8a8701be01442dd8aa081bf39143e6865710be197c14989d703b607540b58aa10bd644ec08880490aaa3e2206ec09d0005033e10c8590813b110c04e86010a320cd467886c8813b033c06e83cd1a560f1c05b80430346027206ec5cb019f0cd421c80cf0ca63e4428c82f6819f146419a85f519e20e6c10d8043002502c632983d680e717dc3eb8f29042e0ffc29a817480d70bec0054065812228c202bc525001500c64a1800b801616e4018806b00ae037c0108f6d00161abc067403180d6015c554800b0d5e26040188073016100c606f802100ca01ac02b8031007a0c8c26a838f0e9e1e743b7829b213e223c1058aac8163037c1f1800a80e7002c753803080d7037c00440578162002c2dc80f300ae0b6c4d88a63169201ac03982d3169501ae0058057169226c40798a630d5e079416d8031142a451c076806b02261cdc39e8f770e5637642818dc1026e190c34d40578016015402b800b0062042c16d86b914ce1abc8ed92010606292452880dd0209042e018805700161964079897913920aec2f685870a0646bc25f85bf09d504162d98a6481e7015400540df8b7e002a06ec50314d6132206bc2170bee0ac440b832704ca105202bc0570062002c3578cdf01ba26642fe8efd1342134406b40dd80ae00c406e800b05a61abc06f80f306062c92079c00b01ba015c0f282870b1200c484685710b7e008490081e302760c8c0328bc881bf015c143803105b61ae206ec0b100ae002c01885bf0042480428e851b160e2c8c2668abc81af16fc55e8020816316cc00540578162140c00586af00ae00c2058c00b0d5e0b0c01880b10b7e008406b80dd1d4e136c5008abd1bb227da06bc1ad12de032e32c818881630b0c335865905b602c415d85ed01ba26a43f440b194163a6c0e084c70ef5025e06b80ca804b136c010400b801602c4012881280e71ae4018402580e6009410f810a804b025c0188073001639143ea873d0fa61e5405881db01be1a5c34a85e50bce041455488b90006010426e837916420a8480e80251e6903c62fe809b02ae14743eb8b6d02920b5c15940df801639143e48d6d0f96385c03991b7006a017a05cc69905ba431204bc10b00e7037c01881a3006202e406f800b1c8a1f2c0588657001e092c0c0807303e6451c3db8137000602c400580310be207cc55487d71c8a1f5439e84430aba212c08682c1110d01ce018824b142a002c01885f1099e1f5c0e889f700e60b040798697223e000c18d80f080e715c401885f10fae002c72287cb0ede0ac41598fed0c7e052c0a4875703ce0c6c74c846700e6113433e86550186175c04b8ff881e702c44ec800b0cbe04b205cc0df0016197c058803101e6043c3eb811903e6276408f8697026e02e4160812d8382351208fc00b006206740f9848a8233068c018410f8062037c00580b10cae1f5c1258a1515522d2c8a3810f201e11642b6856b04f224f40d684dd00420a44582410f8062092c0588aa9142a002c59a84c508ae0b0405c813723162bda06fc03101be146c0018107870e163a06fc0df01a600c206fc1db001600c406f8b4b021e1bf437c40df800616d400581db020e39143e48d6d0f961e7406f805f161208f459241078016041c301872d0582043c7948118821f3ca45a541078062041c37c8b4a820f00c437c81188163002c12180b1061a00c2058c00b006202c415281a315ca048c2f88b210e8605140198009027e0ac417886c1023e07a459a86530c9e018a058c03115ca2c1400580fb1696179c32f81231642133c34187c91ada1f2c70b8009236e02c207dc27f20ba085c2a08167056d002e0188107164e048c07d80f300162d344db8a1b161617ac32c8aaf116646242c3410781e62d344db80fb1436002c58585eb0cb2144c0838aaf1166161a083c0f3169a002c5858325020e03cc5a6800b021e2d4c1528b0b064a144c232879b0f461ca43ba84ad08ce192c534866b01f6)) (q (ReplayFast.packedGroup 6 0x195c72287cb000207944af8a1d04a62c32000c01700be000435985e31c8a1f246b68e5704d213740184001800a03ac72287d10e16005c02f82db226242340a2893b00ca28343df800703ca395c101804b01b20004482834f09ba14b400a80a9059235ba000c223000204ac09a8c291d3e30e2032c65f000a272c5258913104217bc0f6405f800a195c04880651396292c5b9891280a317d42ae884b0219013e09380cd00ce017c028804f000a02744fe893b1419019e028804f000a028c3a9405f809e001402f80cd1c8a1f2c3e48e171ada019c4b091b71245019e002804f00a2019c32f80f31055019e027805f000a1c14506405f80a2013c3f281050fb901460278051000a002c292811a80a301443f3800a80bb16d481a40519c8a1f443d5804f002e00140288563122609dc49140519c8a1f246b687cd00a2002c2e2874080a3013c0028051106a2832028ce450fa61e5432f800500ae33d452d82c10c0601444a3802309ba254415480b9124101461608005099e3cac15482dd1241013e0d1804f000a39148c5800b0f9a0014292808b22d61c44028816d15fa0ecc59f405196560ecc579404f95ca204c0058e4501e21f341d8916a806f0a041664017824e001401b801711e2266c32b8e450f96094c4b8804f010a26ea027c005006e013c72287cb13361f246b68e170ac6179c8db85b51371013e15280050cbe005c47880371336143c4c181a9057a28346a286250bce013a00bc00b09ba1a243e987950f9235b43e587830ede001401b899b104e149438a87411ee61b0c218843702f6094400b86ed1052268c09182fb130500de01b868900a200dc00286890fa61e544c1806b006f001426c84cf006e0082028c7d30f2a1f2c3c1876f000a2b948bb88f10016054c4d1404f9cc226ea01bc09d134500160028037009e117422d808903b20292002c0051c8a00dc04487cb0f3a17ac033404f8ff600142f58e450f961e742ba88cf0aaa3e2402f400580ba00dc027808900a205b40ce806f150e2a3472287c91ada149c8708859001645cc0f7800480a301440278037011201741528e450fa61e5401189190f762a1a02ec0b105b6204c72287c91ada1f2c70b804f006e15c43408089039e02fc67a80bd02ee01740ce80c0817f013c01b868101120b6c0e78e450f961e0c3ce82c10566050c6718b011cb2002a05ec457160102c604480859e520b0405e40378ff639143e5879d010a021c67182a50fa61e5402780bf054a02240ec81d5010a39143e5879d010e013c26e80370fa61e5403540379c8a1f2c3c1885b05e200dc33e80b10186120c0a1810e817f2a3c26b806a810b391415287d30f2a00f426e806a80271464678801280e718043eb8101042e0ffc03981790e1a0ee4309843f085901861dc8ee0809f1d443fd808901a6013c066809d00161f9c55d894a809f018408880cd0886022404e868109da037c2da80bf0886180408c823301de0fe40278084823319e436583ae817f180474782310e2e0d1c33c4061819a110c08888a701121fec030831903aa19f40ec80b1005e04742418cd700c5018604480cd0ff6110c08888a717d618041fb83f90132388c34f85b50cfa110c30080610c76194c2b680bf1fc604741c880628223033404487fb02221f5c1958339032e08e2088c0cd013a167c0668089063639143e5876f00160fd408883b1013a1f246b681190c061c9208cc089063639143e5879d0c0217642aa85768223033404e800b088639143e987950f9235b43e587831ac21c9430182fb216a015205ed0d30015022612180bd0d2a39143e680890cae3b7400540bd8ae2044400580bd1c8a1f4c3ca817c8223046400587d7022239143e987950f961e0c26e811f05f2147438a8f730a4a434c217819f053e0b0442e803c823f137417d411981122832088ce450faa1cf43e48d6d0f9615c40f980890cae044488a81a3017a24244ef82e3069e1a943a0800a8223068c00781111c8a1f2c3ce8ce32331044604e80cc81d716d406640e78286052c1578b191e29023655d800a81131fec34b80cd2276039a043c5eb11c50196028806480eb021c08c8ab500120224411808d022203ec07580748113047c4b14087810e022408c8ab5010e048c046408782322ad40c18b410a4e046455a800b010e049208cc1290232258a094c151023f047c04440eb8d7618ac096408796b22d0422a80eb010e1aec315915a81d72d643f79150810f2d0433687710efa021c010809d01d612dc24681290c0a0612096cb590b8e456a08fc00b034e0a2c596801f00e22d0200fc4c7003d02264de8a210112171c046809d22ee000c1ee8ab48113197410489630016142c51082bf162212a489880890002418c116803f0e3e1c743ca87c3044204e45ae4119823e04c4096811911b2171c09b816d022606b42d1800f05c6384c39a87330c561e0c6b680f10d56002c1d88cc6826f171c0968119034604dc58884a90a1e06b41718e13077a1cca09bc5c7025a0464008800b230606b417187350e661e0c6b686ad0d56180c323911123da13e2089cf53011e002c0a1854102263802098c12d14de171c0d68480825b0aec510816d03b2171c34c811911b206b420c877b0cd64444537813100c1047e08c8b410a4e39043fa87f30e7a1e540d684c71bc5046616082c314de) (ReplayFast.packedGroup 6 0xdc0158013068e01642fe80530fae0b5c15b81db028600042ab80610a820a0407a85dd0762002c07d811909fa42443c24061806e0104015801300a61f5c047809f016e076c000834700b20b042fe84150c06109a029c041006e004c012832705960efc1a3867f2049004e01285fd002500ae01b8041004a17f40298013813a018403982cb0056004c0ab88168027035404c83e9002501862fe82811f0d014e34b8037058200942fe80530fae008c0ed80010bd60324067852715f6044c05f4053804a035a026c435004100de030800f00820b0401287d7056e076c0ec81d502860004026814b001600bc01b80d7002e27d4249805910d6002c08c80cf025e03c201bc04103aa1f5c0ec82b7009a052c0179211006217f416a80030e5e1b2c01b872306c2014c22f830b0c41014e02081db0002076415b804d02961f5c00182c1052e030c029404d80820adc9088061006200942fe80e105aa000c28f90e51ad23da402686350ec608ec0718daf125e04ca030c041004a17f43eb9211056e076c043814f1ad2018411d809300c601f439182ac80fb0c9c0018c570b6a372a031c0410bfa018411d809324220adc01281db010e35a487281430fae002c160834703d2103c07a864f0bba0ec41dc87230b82018c08c81010a021e243f9839c80c3484415b8025010e053c2fe82371012018403e4087a006034c5c2407f876633fa03ac0c90dca02fa020c0250082017600182ac80b700f4372804a8083085c00b82c103b601040004053802e0106249803b8b6a0162018c02518160094018818f0bfa00ec16c833302c6055a01dc18f0bfa000c0de844901ca150411d82af23a21a7c02e863a806306e4012c00900b6009410b8016804b009485a844900761104018909b11ba01fa01dc0250b6a016413f90b508821124152908d0ba600047fa80310362099c10482fc80633fd433240258c06174c000805b0412093200bc02503b602c401880cd013a008401280170172002c0818505007602ec03a81a90152008c052866908aa130c147403b806203340128041016100c600b80b1004a073c05280010bd6196401880bb0236145c3db8094806302c428d8025020e143c00b80b90042000c261843501520b0c1824025834602ec012812d0161009601d81a30176021c0668031004900ee0d180bb002e02e4043811d019a145c0d48053004200c600b80b90b7600c4000826d00750476058809d0346047405d412d813a047608e8075802e02e4081828280a7005c05c82bb052210d432c805300020b0c03a411d800602a2058c00b0162005c05c850702060a2c08e82a101761e443b787830346076c1fa826100020c940664075804e02a2000c00100e901f6000807c80b7000402d40fd800203f2095c00114d101a60008068814f000405340ad800202b2094c001067d049e000827280b3000402c41258002297a090c0010c55047e0008224823b000490b411b80020dda08cc00113f10446000831e821f00042514105800212a2081c001219d040600081d281f700048c440f380024602078c001163d03be0008a6081d7000457c40df8002293a06cc00113fd033e0008b02819b000458b40c980022a42060c00111ed02fe0008940817b000448540bb800225a205cc001157102c60008b328153000453940a580022d1a048c001146d02360008a5681170004504408980022782043c00114490216000884280ef00044e740718002249a037c001142501b600089ae80d700044c2406780022552032c0011229017e00089a6809700044a640478002229200bc001002e0a9453940178002002c00b8b3308a21414867804f008d005e00080090016005c0628b470096007c4b4819f00da163a023c001002e076c03a800900be011c58b405f8f36021a027c7811ada37cc6f4404b8002002c00b81a70516007c5998071168d011e000800b002e02740078b3300ee0a2c4b440318002270200bc2a50002002400b81a312d213bc5128031166616ec03a814500f60da402c40318002068c0748968802f00040d1819112d213bc5a38001001216ec03a84a3000b069c26386592231000634080010496005c00280cd0002013c018804b0fae17c40a280330562205c19388af04ca02ec0df84150ada011c22181e68097013c2f8800115ca1f5c0f581450e8600cc3f186c105620adc329864f05a205940b383a70e5e03dc07a901e8063005c00080310066040a018c017000200cc0028b84802f0014000804f01f61ae2002c04f0be20334000804f000a39143e58783006200cc72287d50e7a1f2c3c18005009e0a940668001002e0adc158814302960b04005872d0c06176c2ee8a330ca60ec44e38f15140643e401e40318fae085c0478f530016151c88985410286052c2c58613042a17740aa83b123163d1200ac5bb0e8500060008005019a16ec26e8e450fa61e5415288511ee6002a003c0c9019d00060938813009e000400380cd018a001479482c10299001e00b8007226a1f246b6804f0002001400a891303ca048200ac001000e005c32f800b002a079489a87c91ada04840274015800a1a1c5294007800a03ac4af8001019a144400380c5167a149c30f4007800a03ac4af8105165100060028e450fa61e540668001013a1374003808d128d001e110800a8003019400280eb002e))) (q (q (ReplayFast.packedGroup 6 0x1fc0a18029022a196400686a5024e384a014c003013a00a4038828b007900a615e86a30095007600982b1041201fc0a181db0002010400b855900c603cc00e8029057a02fc1c687b50f1227346ba802e803b004c00c82b1041201fc0a181db0002010400b803b000219642f2806301e602fc02e8034803301fc0a18041002e004c0ed80010562082400c801d007600cc064403b8bca014a019c0130562082400085e500a60e9406f401d8032004c158820900fe050c0ed80010082005c2ac8063003a00cc014c0f301920e343da8789139a35d401480150079006603f814303b6000402080170bca018c00c801d0066149401d803d08a247843c387890f661fcc8db80590b6a383c01b817e8077005404e80290f9e00dc455403381e60af416189f515de00be01480150095007603282bd012100660ed80010cb201fc0a1806301e6010400b85e500260ac410485591eb20064323845508a213d400e8015007a0e94046402d809613ec01e402980aa0af4033401b8022006c2da80b2803700a42e9802d003600a4005855f0fae005408f83d90b76016407e80f3005e00dc01e8e0f01223dcc2928451009e1e3a017c02f0156029c04688570c06114429281a90c463d42017c065015601c2016c00b002a02f4145808a8053016400a80010052047c00f82a50016114401680e9017900b607982bf211e01943cd8525009d00a6000805901e600a407c80bc8053005401480010bda01642ab80f3038500a6074808a803f012c15f808a8037005c00f85af0002006c08f80f32031008e6de8023043a053a00fc01b023e005402c801f0b76047c02c801f002e000c07e80290bd201dc16980888053000c08f801f002e181403c806a803f005c07985a3021e1f0c1d587da803700242dd80a2802b005400f801b07a1008e01481ca802b16ec2da801f00020164011801514d6005a00ac4e1018a1f5c0a2809d0be23d6c196833d002a01ca011c01f09c2379c079800100b2155c04e80c5020a070a00fc0230b66007a011c4e31eb616e433a8459018a287a00fc4e319163d6c2dc867504ba006e013867d0046116407f40118496001e005800700fa018c00f80010bda00cc15882b70582050c00840198a4a1902008c52520e60d72003c0190086021c00d8011000e018c0d1851b22da05cc3298033206e00ea00ec07501dd0066008806303461f5c0ef85f1005200b400ac56d005d004603180110102016400a81de8023001c008801c802b005403e800b00c61f5c0d1801f0002006401685cd021a039c3c2879f211d00560038dd90022018c3eb81a3002a116487d803f0c5202643ef8b69005224f201fd0fb194e24f42c08618802b018c28e81a3002a0064014856d05ee018200ac09d0fae13c4235400795ca018c15283d10346001c3eb813f0e5e1acc0f585f1028a005401982b120520adc17581670c76184c07a83bf01ee00fc0f8403b877e177a017c02f04361944519401f80c6007c0418ae501b2013401d8063003e2b9406c80510116092c00080950015020e031801f01062b9406c40838106092c000408380c6002c29280510116003c19290c91bbd0146091801f80c6092c000800b0a4a022400f80d900a201f419290c923c60a82028c0630066018c04281a30496002c28282b1056e0b040a189f5064201ba00fc08f01ba023c0058093003e0b042508035806a016200fc07d003e10bc03180850346092c000800b0a4a0acc0288143134a020c8a2409380fa018c005852501121fcc3ca82a0811f007c2178063011e1a740058525010a068c125808900ee024c76f8697020a1fb43f9876f0f061e5404c807d018e15242404099a2fa1f7c33785810c36173200fc06300161494044801f00ee3b7c3f98795035a364a00fc063001614942828089000606b46c9801f0f2201bc3c188230b6a01f4864805906ba459c5b5409380c6092c000808900ee3b7c3f6879d0d22233c02c408f811e180c03181a31bb2024c0438efd00fa002c29280d9049618440008059064a199c35385e10fd9023e0318dd9010e3bf403e800b01b2023c026824b0b6a000402c80958aae07da049c06304960412047c08700163bf403e845100c6068c04783b100661772047d0c911bd021e03185f1034501f6031808b0016092c040800f0002016429280a1211e00f43cd82a500fa35b4160839c8103018c34881a280fb08a4031c00b00fe052c0a1802500c6141404080c90a4a01f406f8087092e03aa043c58f000501f61618aef13ea01f2040c0810082005a040c1db0002004c2ac80810f0e1ecc7a3838c81030ecc850407f80260aca03ec0cf02da03aa031ccdf01361474357801300c61f5c79484b3070e0764159816902921d5a03ad17f00a901ce19e81de80d716e408f8077014e0242015c5b9005500861a98020800f02d400340638bfa055a030c0810815017605787d880a7142424f404180263ca201bc009024d00c605e81a9011100ae056806a802700dc0128013013a0172009c0370026076c000804100620b0401281210056073c00180530a9e163a029c659002e01d4093849300b219ec526800b0a66046403f402b805600dc00981db0002005c02080250bfa038431782b70636002c08c8143213e29643cd8ffb019d00ae01b8041004a17f40b680e0802700dc01281cf0082) (ReplayFast.packedGroup 4 0x4417f801f024a2d8488c401d803200242da80e90032134400e84ed00b20a94008908d05fe019406086bf00cd007600c8025003500660068021002e00640458011003602f4260806e8033008400b801d00be004400d801901810076010801d0052003c00b85870cb6168c0158027011900ae07685af022100a6007801d004200a4045805f005618f432185a3049616ec00180370b5e023402c82c3041900ae02f80170bfd00a60078021002e196c3ed878100520eb41d890df001500a602c8667001e005c010865b0fb61e0400586df22ce0d7200ec01d0043004408f401d807a005c008801b00e2130402a4019898201b200bc017000217b4009808b003201bc00880db01790066009801a802f005c0ed801a802f006400b85e90ba60c342dd800303b601dc045806f011200c40fe40198b7613a47e981db049616ec0018009048e16bc0158059117e006468d81e500d201dc077812b012212f47b840198b760024001802100de0124077805714a9004e012800d8016003400e80dd0031003600e801300320ac4104806301e6076c0008041002e179403f81430052045430486590fc21e5434d86f70fb61e041e4821f021600340258047005a016c1e081a9058e00e48308d92801b007400980190562082403180f303b6000402080170bca)) (q (ReplayFast.packedGroup 3 0x140098011023e000432c800d01e61a6c3908019001e00540378129200201b200bc0130022047c079800d0016001400c80010cb2003c00a9105002e01ba006c019002200340824005802200340038011000200640648011023e01c407985eb001e005400280548033003c04e80150211005e08280f3000219640e280c101e600040d280ca80230a94012800f001216ec04e8105002a0fec00880f300b200040058525002e1e0400c8143240a01bc03d80668033003c00485bb00020fec02c8015013a041400b8d6d06c643b415940178f36233a007c01d0032009400d800f00320a940468025002e03c427680d1022e) (q (ReplayFast.packedGroup 2 0x1a4c004800303320004084868b008a16cc63f8461000a17f42f881a300450016000868b0212005402286e10d1e04ec00284af012e469c6c54005800216cc004800306e2404477a80b702e218ea000c001004e00441564001800e004c006800b0002196400880f3023e005c160800508aa14bc8718640800b) (ReplayFast.packedGroup 0 0x85bf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31502 : (runProg 6 (evenMask 217) (s31502,get4 s31502 0) p31502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s31502 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4063,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5269 u109 109),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1976,Z6871,Z1976,Z1976⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4498,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),Z5594,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z7100 u74 74),Z2194,Z2194⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),Z5721,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),Z7479,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6733 u74 74),Z1823,Z1823⟩,(R u116 Z2598 116),Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4154 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z5301,Z1078,Z1078⟩,⟨(R u71 Z2016 71),(R Z6896 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 Z2908 120)⟩,⟨⟨Z296,Z4573,Z296,Z296⟩,⟨Z1386,Z5619,Z1386,Z1386⟩,⟨Z2226,(R Z7158 u74 74),Z2226,Z2226⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z541 u76 76),Z4985,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1724,(R Z5762 u109 109),Z1724,Z1724⟩,⟨Z2401,Z7705,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u48 Z762 48),(R (R Z5149 u84 84) u109 109),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u116 Z1856 116),Z6757,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2649 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z5449,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2062 120),Z6940,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z328 71),(R Z4631 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u12 Z2246 12),Z7224,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3339⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5010,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1756,Z5805,Z1756,Z1756⟩,⟨(R u48 Z2458 48),Z7799,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3635⟩,⟨⟨Z811,(R Z5188 u84 84),Z811,Z811⟩,⟨Z1920,Z6789,Z1920,Z1920⟩,(R u116 (R Z2716 u84 84) 116),Z3830⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4438 u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1172 71),Z5479,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z7046 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5683 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2270,Z7299,Z2270,Z2270⟩,Z3428⟩,⟨⟨Z678,Z5043,Z678,Z678⟩,⟨Z1792,Z6217,Z1792,Z1792⟩,(R u121 Z2541 121),Z3675⟩,⟨⟨Z917,Z5245,Z917,Z917⟩,⟨Z1953,Z6836,Z1953,Z1953⟩,(R Z2771 u125 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4098,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6880,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z2840 63)⟩,⟨⟨Z267,Z4519,Z267,Z267⟩,⟨Z1352,(R Z5600 u109 109),Z1352,Z1352⟩,⟨Z2209,(R Z7112 u74 74),Z2209,Z2209⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4933,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R u65 Z1692 65),(R Z5728 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),Z7570,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3510⟩,⟨⟨(R u7 Z725 7),(R Z5128 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R Z6741 u74 74),Z1831,Z1831⟩,Z2613,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u18 18),Z5432,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2022 71),Z6904,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 Z2912 120)⟩,⟨⟨(R u7 Z315 7),Z4583,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 Z1427 92),(R Z5626 u109 109),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2233,(R Z7167 u74 74),Z2233,Z2233⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z547 12),Z4991,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1735,Z5774,Z1735,Z1735⟩,⟨(R u48 Z2408 48),Z7713,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3572⟩,⟨⟨(R u48 Z774 48),(R (R Z5157 u84 84) u109 109),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u116 Z1861 116),Z6761,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2658,Z3786⟩⟩,⟨⟨⟨Z88,Z4334,Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z5456 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2075 120),Z7017,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z332 71),(R Z4642 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1571 63),(R Z5664 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u12 Z2251 12),Z7266,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3353⟩,⟨⟨(R u93 Z628 93),Z5016,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1761,(R Z5823 u109 109),Z1761,Z1761⟩,⟨(R u48 Z2472 48),Z7818,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3647⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5214 u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1924,Z6810,Z1924,Z1924⟩,(R Z2740 u61 61),Z3858⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4455,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z5486 u109 109),Z1182,Z1182⟩,⟨Z2159,(R Z7055 u74 74),Z2159,Z2159⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z364 71),(R Z4909 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5696,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2289 u112 112),Z7417,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3441⟩,⟨⟨Z693,Z5052,Z693,Z693⟩,⟨Z1799,(R Z6713 u74 74),Z1799,Z1799⟩,(R u121 Z2548 121),Z3694⟩,⟨⟨Z938,(R Z5250 u109 109),Z938,Z938⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,(R u62 Z2781 62),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4115,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1051 93),Z5281,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),(R Z6886 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2852 120)⟩,⟨⟨Z288,Z4537,Z288,Z288⟩,⟨(R Z1364 u28 28),Z5606,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2217,(R Z7145 u74 74),Z2217,Z2217⟩,(R u92 Z3116 92)⟩,⟨⟨(R u12 Z496 12),(R Z4958 u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7605,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3519⟩,⟨⟨(R u71 Z740 71),(R Z5134 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1845,(R Z6745 u74 74),Z1845,Z1845⟩,(R u116 Z2640 116),Z3759⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),Z35,Z35⟩,⟨(R u82 Z1103 82),Z5437,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u48 Z2032 48),Z6919,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u71 Z319 71),Z4603,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5638,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2238,Z7194,Z2238,Z2238⟩,(R u126 Z3303 126)⟩,⟨⟨(R u12 Z553 12),Z4996,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u63 Z2415 63),Z7729,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3613⟩,⟨⟨Z787,(R (R Z5166 u84 84) u109 109),Z787,Z787⟩,⟨Z1871,Z6776,Z1871,Z1871⟩,(R u116 Z2694 116),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5465 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z7024,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),Z4678,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1581 93),Z5670,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z7274,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,Z3384⟩,⟨⟨Z652,Z5023,Z652,Z652⟩,⟨Z1767,(R Z5830 u109 109),Z1767,Z1767⟩,⟨(R (R u48 Z2479 48) u64 64),Z7829,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3656⟩,⟨⟨(R u65 Z853 65),Z5235,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6814,Z1937,Z1937⟩,Z2757,Z3862⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4474,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨Z2167,(R Z7071 u74 74),Z2167,Z2167⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z368 71),(R Z4915 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,(R Z5709 u109 109),Z1640,Z1640⟩,⟨(R (R Z2293 u76 76) u112 112),Z7457,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3451⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5067 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1814,Z6718,Z1814,Z1814⟩,Z2560,Z3710⟩,⟨⟨Z943,Z5256,Z943,Z943⟩,⟨Z1965,Z6858,Z1965,Z1965⟩,(R u126 (R u120 Z2800 120) 126),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1064 93),(R Z5288 u109 109),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2007 71),(R Z6892 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2858 120)⟩,⟨⟨Z292,(R Z4559 u109 109),Z292,Z292⟩,⟨(R u92 Z1375 92),Z5612,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2222,(R Z7151 u74 74),Z2222,Z2222⟩,(R u62 Z3193 62)⟩,⟨⟨Z519,Z4980,Z519,Z519⟩,⟨Z1706,(R Z5753 u109 109),Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z7613,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨(R u71 Z748 71),(R (R Z5140 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1850 116),Z6751,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2645 116),Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5443,Z1118,Z1118⟩,⟨(R u48 Z2048 48),Z6933,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u71 Z324 71),(R Z4625 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5648,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2242,Z7198,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u12 Z561 12),(R Z5004 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1751,(R Z5792 u109 109),Z1751,Z1751⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z7777,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3617⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5178 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1900,Z6785,Z1900,Z1900⟩,(R u120 (R u116 Z2703 116) 120),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5473 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z7038 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1604 u127 127),Z5676,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u48 Z2259 48),Z7287,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3390⟩,⟨⟨Z663,(R Z5031 u109 109),Z663,Z663⟩,⟨Z1788,Z5858,Z1788,Z1788⟩,(R u57 Z2512 57),Z3668⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5239 u109 109),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1948,Z6826,Z1948,Z1948⟩,(R Z2766 u125 125),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4490,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),Z5589,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7077 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z387,Z4922,Z387,Z387⟩,⟨(R u92 Z1651 92),Z5715,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2316 u61 61),Z7469,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R (R Z5094 u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,(R (R Z2586 u18 18) u52 52),Z3716⟩,⟨⟨(R Z967 u84 84),Z5262,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,Z6865,Z1972,Z1972⟩,(R u126 (R u120 Z2809 120) 126),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5271,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1977,Z6874,Z1977,Z1977⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4500,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1228 120),Z5596,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,(R Z7102 u74 74),Z2196,Z2196⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4929 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z5723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2348,Z7482,Z2348,Z2348⟩,Z3506⟩,⟨⟨(R u7 Z720 7),(R Z5121 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z6735 u74 74),Z1825,Z1825⟩,(R u116 (R u82 Z2599 82) 116),Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4158 u84 84) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,Z5305,Z1090,Z1090⟩,⟨(R u71 Z2018 71),(R Z6897 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨Z298,Z4575,Z298,Z298⟩,⟨(R Z1393 u89 89),Z5620,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2228,(R Z7160 u74 74),Z2228,Z2228⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z543 u76 76),Z4986,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1726,(R Z5763 u109 109),Z1726,Z1726⟩,⟨(R u48 Z2402 48),Z7707,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3545⟩,⟨⟨(R u48 (R u12 Z765 12) 48),(R Z5151 u84 84),(R u48 (R u12 Z765 12) 48),(R u48 (R u12 Z765 12) 48)⟩,⟨(R u116 Z1858 116),Z6758,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2651,Z3782⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4248,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1137 7),Z5450,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2068 120),Z6976,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z329 71),(R Z4633 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u63 Z1560 63),Z5659,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u48 Z2247 48),Z7244,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3341⟩,⟨⟨Z599,Z5012,Z599,Z599⟩,⟨Z1758,Z5807,Z1758,Z1758⟩,⟨(R u48 Z2459 48),Z7808,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3642⟩,⟨⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u109 109),Z6790,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z2719,Z3833⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4439 u109 109),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1174 71),(R Z5482 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),(R Z7048 u74 74),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),Z4714,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5685 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2271,Z7300,Z2271,Z2271⟩,Z3434⟩,⟨⟨Z680,Z5045,Z680,Z680⟩,⟨Z1793,Z6517,Z1793,Z1793⟩,(R u121 Z2542 121),Z3689⟩,⟨⟨Z921,Z5247,Z921,Z921⟩,⟨Z1954,Z6848,Z1954,Z1954⟩,Z2772,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4099,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1044 u29 29),(R Z5277 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z6882,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z2842 63)⟩,⟨⟨Z269,(R Z4523 u109 109),Z269,Z269⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨Z2210,(R Z7120 u74 74),Z2210,Z2210⟩,(R u116 (R u92 Z3106 92) 116)⟩,⟨⟨(R u12 Z453 12),Z4935,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),(R Z5730 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2358 62),Z7571,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3512⟩,⟨⟨(R u71 Z733 71),(R Z5129 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,(R Z6742 u74 74),Z1833,Z1833⟩,Z2629,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5433,Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z6909,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u7 Z316 7),(R Z4590 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5627 u109 109),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2234,(R Z7169 u74 74),Z2234,Z2234⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z548 12),Z4992,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1739,Z5775,Z1739,Z1739⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7714,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3575⟩,⟨⟨(R u48 (R u12 Z776 12) 48),(R Z5160 u84 84),(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨(R u116 Z1863 116),Z6763,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2659,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4338 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u112 112),Z7018,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z333 71),(R Z4643 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u63 Z1572 63),Z5666,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u12 Z2252 12),Z7267,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3359⟩,⟨⟨(R u93 Z631 93),Z5017,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1762,(R Z5824 u109 109),Z1762,Z1762⟩,⟨(R (R u48 Z2475 48) u64 64),Z7820,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3649⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5216,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1925,Z6811,Z1925,Z1925⟩,(R Z2741 u61 61),Z3859⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4461,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1187,Z5494,Z1187,Z1187⟩,⟨Z2161,(R Z7060 u74 74),Z2161,Z2161⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z365 71),(R Z4910 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 Z1637 92),Z5700,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7419,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3443⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5061 u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1805,Z6714,Z1805,Z1805⟩,(R u121 Z2550 121),Z3696⟩,⟨⟨Z940,Z5252,Z940,Z940⟩,⟨Z1959,Z6853,Z1959,Z1959⟩,(R u62 Z2789 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1054 93),Z5283,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),(R Z6888 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2854 120)⟩,⟨⟨Z289,Z4539,Z289,Z289⟩,⟨(R u92 Z1372 92),Z5608,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2219,(R Z7146 u74 74),Z2219,Z2219⟩,(R u116 (R u92 Z3117 92) 116)⟩,⟨⟨(R u12 Z499 12),Z4960,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1701 65),Z5743,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2365 62),Z7607,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3521⟩,⟨⟨(R u71 Z742 71),(R Z5136 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1846,(R Z6747 u74 74),Z1846,Z1846⟩,(R u116 Z2642 116),Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1108 82),Z5438,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u48 Z2035 48),Z6924,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u71 Z320 71),Z4613,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5639,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2239,Z7195,Z2239,Z2239⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u12 Z555 12),Z4997,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z7769,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3614⟩,⟨⟨Z798,(R (R Z5167 u84 84) u109 109),Z798,Z798⟩,⟨Z1879,Z6780,Z1879,Z1879⟩,(R u120 (R u116 Z2697 116) 120),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z5467,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z7026,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),Z4679,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1582 93),(R Z5672 u109 109),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2256,Z7278,Z2256,Z2256⟩,Z3385⟩,⟨⟨Z653,Z5024,Z653,Z653⟩,⟨Z1773,(R Z5833 u109 109),Z1773,Z1773⟩,⟨(R (R u48 Z2480 48) u64 64),Z7834,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3658⟩,⟨⟨(R u65 Z856 65),Z5236,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1940,Z6815,Z1940,Z1940⟩,Z2758,Z3863⟩⟩,⟨⟨⟨Z194,Z4478,Z194,Z194⟩,⟨(R Z1205 u56 56),Z5504,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2173,(R Z7074 u74 74),Z2173,Z2173⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),(R Z4916 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1642,Z5711,Z1642,Z1642⟩,⟨(R (R Z2294 u76 76) u112 112),Z7461,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3452⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5071 u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1815,Z6723,Z1815,Z1815⟩,(R Z2581 u52 52),Z3712⟩,⟨⟨Z956,Z5258,Z956,Z956⟩,⟨Z1968,Z6859,Z1968,Z1968⟩,(R u126 Z2803 126),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4146 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1067 93),(R Z5290 u109 109),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2010 71),(R Z6893 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2863⟩,⟨⟨Z293,Z4567,Z293,Z293⟩,⟨(R u92 Z1376 92),Z5613,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2223,(R Z7153 u74 74),Z2223,Z2223⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z532,Z4981,Z532,Z532⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨(R u126 Z2393 126),Z7614,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u71 Z749 71),(R Z5142 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1852 116),Z6752,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2646 116),Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4221 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z5444,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u56 56),Z6935,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u120 Z2928 120)⟩,⟨⟨(R u71 Z325 71),(R Z4626 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1515 62),Z5653,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u48 Z2243 48),Z7199,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3328⟩,⟨⟨(R u12 Z564 12),Z5006,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1752,(R Z5794 u109 109),Z1752,Z1752⟩,⟨(R (R Z2452 u112 112) u127 127),Z7778,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3618⟩,⟨⟨(R Z808 u112 112),(R Z5179 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1903,Z6786,Z1903,Z1903⟩,(R u120 (R u116 Z2704 116) 120),Z3823⟩⟩,⟨⟨⟨Z153,Z4428,Z153,Z153⟩,⟨(R u71 Z1167 71),Z5475,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z7040 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z341 7),Z4701,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1606,Z5678,Z1606,Z1606⟩,⟨(R u48 (R u12 Z2260 12) 48),Z7289,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3413⟩,⟨⟨Z667,(R Z5032 u109 109),Z667,Z667⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,(R u57 Z2518 57),Z3670⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5241,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1949,Z6831,Z1949,Z1949⟩,(R Z2767 u125 125),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4491,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5590 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7078 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z389 1),Z4924,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1656 u94 94),(R Z5717 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2318 u61 61),Z7470,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z713 7),(R Z5100 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z6727,Z1819,Z1819⟩,(R u116 Z2589 116),Z3718⟩,⟨⟨(R Z968 u84 84),Z5263,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,Z6866,Z1973,Z1973⟩,(R u126 (R u120 Z2812 120) 126),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5272,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6875,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2836 63)⟩,⟨⟨Z247,Z4505,Z247,Z247⟩,⟨(R Z1229 u84 84),Z5598,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z7106 u74 74),Z2198,Z2198⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),(R Z5726 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7483,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3508⟩,⟨⟨(R u7 Z722 7),(R Z5125 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z6737 u74 74),Z1827,Z1827⟩,(R u116 (R u82 Z2602 82) 116),Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4159 u84 84) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1092,Z5308,Z1092,Z1092⟩,⟨(R u71 Z2019 71),(R Z6898 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u7 Z304 7),Z4581,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5621,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2230,(R Z7163 u74 74),Z2230,Z2230⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z544 u76 76),Z4987,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1729,(R Z5764 u109 109),Z1729,Z1729⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7708,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3546⟩,⟨⟨(R u12 Z770 12),(R Z5153 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1859,Z6759,Z1859,Z1859⟩,Z2655,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z6986,Z2069,Z2069⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z330 71),(R Z4634 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 Z1562 63),Z5661,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u48 Z2248 48),Z7261,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3351⟩,⟨⟨(R Z620 u29 29),(R Z5013 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1759,Z5809,Z1759,Z1759⟩,⟨(R u48 Z2463 48),Z7812,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨(R u1 Z825 1),Z5211,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u109 109),Z6792,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z2722,Z3837⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4447,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1175 71),(R Z5483 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z7049 u74 74),Z2136,Z2136⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z362 71),(R Z4904 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1630 u64 64),Z5693,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2276,Z7411,Z2276,Z2276⟩,Z3437⟩,⟨⟨Z682,Z5047,Z682,Z682⟩,⟨Z1796,Z6529,Z1796,Z1796⟩,(R u121 Z2544 121),Z3690⟩,⟨⟨Z926,Z5248,Z926,Z926⟩,⟨Z1955,Z6849,Z1955,Z1955⟩,(R u62 Z2777 62),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5279,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6884 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2843 63)⟩,⟨⟨Z270,Z4531,Z270,Z270⟩,⟨Z1358,Z5603,Z1358,Z1358⟩,⟨Z2212,(R Z7121 u74 74),Z2212,Z2212⟩,(R u92 Z3107 92)⟩,⟨⟨(R Z465 u26 26),Z4954,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7587,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3514⟩,⟨⟨(R u71 Z736 71),(R (R Z5130 u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1836,(R Z6743 u74 74),Z1836,Z1836⟩,Z2632,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u18 18),Z5434,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2024,Z6911,Z2024,Z2024⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R u7 Z317 7),Z4599,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5628 u109 109),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2236,Z7189,Z2236,Z2236⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z550 12),Z4993,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1740,Z5777,Z1740,Z1740⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7719,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3579⟩,⟨⟨(R u48 (R u12 Z777 12) 48),(R Z5161 u84 84),(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨(R u116 Z1864 116),Z6764,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2665,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z7022,Z2083,Z2083⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z334,(R Z4644 u109 109),Z334,Z334⟩,⟨(R Z1574 u29 29),Z5667,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u48 Z2253 48),Z7268,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3372⟩,⟨⟨(R u93 Z637 93),Z5019,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1764,(R Z5826 u109 109),Z1764,Z1764⟩,⟨(R (R u48 Z2477 48) u64 64),Z7823,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3651⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5218,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1928,Z6812,Z1928,Z1928⟩,(R Z2744 u61 61),Z3860⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4463,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1193,Z5495,Z1193,Z1193⟩,⟨Z2162,(R Z7061 u74 74),Z2162,Z2162⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),(R Z4911 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1638 92),Z5703,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7422,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3446⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5062 u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1808,Z6715,Z1808,Z1808⟩,(R u121 Z2551 121),Z3707⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨Z1961,Z6856,Z1961,Z1961⟩,(R u62 Z2790 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4131 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R Z5286 u109 109),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R Z6889 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2855 120)⟩,⟨⟨Z290,Z4540,Z290,Z290⟩,⟨(R u92 Z1373 92),(R Z5609 u109 109),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2220,(R Z7147 u74 74),Z2220,Z2220⟩,(R u62 Z3191 62)⟩,⟨⟨(R u12 Z500 12),Z4964,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2367 62),Z7608,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R Z5138 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1847 116),Z6748,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2643 116),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1109 82),Z5439,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u48 Z2041 48),Z6925,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5641,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2240,Z7196,Z2240,Z2240⟩,Z3318⟩,⟨⟨(R u12 Z557 12),Z4998,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1749,(R Z5790 u109 109),Z1749,Z1749⟩,⟨(R (R Z2449 u109 109) u112 112),Z7771,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3615⟩,⟨⟨(R Z805 u76 76),(R (R Z5168 u84 84) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1894,Z6781,Z1894,Z1894⟩,(R u120 (R u116 Z2698 116) 120),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z7027,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4680,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1590 93),Z5674,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u12 Z2257 12),Z7280,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3386⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨Z1779,Z5853,Z1779,Z1779⟩,⟨Z2507,Z7837,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5237,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1942,Z6817,Z1942,Z1942⟩,Z2761,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4482 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),Z5587,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u122 122),(R Z7075 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),(R Z4917 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1649 92),Z5712,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2306,Z7463,Z2306,Z2306⟩,Z3456⟩,⟨⟨Z705,(R Z5090 u84 84),Z705,Z705⟩,⟨Z1816,Z6724,Z1816,Z1816⟩,(R (R Z2582 u18 18) u52 52),Z3713⟩,⟨⟨(R Z964 u84 84),Z5259,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,Z6860,Z1969,Z1969⟩,(R u126 Z2806 126),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,Z5298,Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R Z6894 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2877 u127 127)⟩,⟨⟨Z294,Z4570,Z294,Z294⟩,⟨(R u92 Z1377 92),Z5615,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2224,(R Z7154 u74 74),Z2224,Z2224⟩,(R u126 Z3201 126)⟩,⟨⟨Z535,Z4982,Z535,Z535⟩,⟨Z1720,Z5756,Z1720,Z1720⟩,⟨(R u126 Z2394 126),Z7619,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R u71 Z751 71),(R Z5144 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,(R u116 Z2647 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4223 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R Z5446 u109 109),Z1129,Z1129⟩,⟨Z2057,Z6938,Z2057,Z2057⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z326 71),(R Z4627 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1516 62),(R Z5655 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2244,Z7220,Z2244,Z2244⟩,Z3333⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5007,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1753,Z5802,Z1753,Z1753⟩,⟨(R (R Z2453 u109 109) u127 127),Z7791,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3619⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5181 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1909,Z6787,Z1909,Z1909⟩,(R u116 Z2706 116),Z3824⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4434,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1169 71),Z5476,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z7042 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1609,(R Z5681 u109 109),Z1609,Z1609⟩,⟨(R u48 (R u12 Z2261 12) 48),Z7294,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3425⟩,⟨⟨Z675,(R Z5034 u109 109),Z675,Z675⟩,⟨Z1790,Z5953,Z1790,Z1790⟩,(R u121 Z2535 121),Z3671⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5242,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1951,Z6832,Z1951,Z1951⟩,(R Z2769 u125 125),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4492,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,Z5592,Z1222,Z1222⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7079 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z392 1),Z4925,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨(R Z2319 u61 61),Z7474,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z714 7),(R Z5115 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z6731 u74 74),Z1820,Z1820⟩,(R u116 (R u82 Z2590 82) 116),Z3719⟩,⟨⟨Z969,Z5264,Z969,Z969⟩,⟨Z1974,Z6869,Z1974,Z1974⟩,(R u126 (R u120 Z2813 120) 126),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4091 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5273,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6878,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2839 63)⟩,⟨⟨Z265,Z4506,Z265,Z265⟩,⟨Z1341,Z5599,Z1341,Z1341⟩,⟨Z2207,(R Z7110 u74 74),Z2207,Z2207⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5727 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),Z7485,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3509⟩,⟨⟨(R u7 Z723 7),(R Z5127 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R Z6740 u74 74),Z1829,Z1829⟩,(R u82 Z2605 82),Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4165 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1097 u18 18),Z5431,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2021 71),(R Z6900 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5623,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2232,(R Z7166 u74 74),Z2232,Z2232⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z545,Z4989,Z545,Z545⟩,⟨Z1732,(R Z5766 u109 109),Z1732,Z1732⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7709,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3550⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z5155 u84 84),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨(R u116 Z1860 116),Z6760,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2656,Z3784⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4322,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),Z7003,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z331 71),(R Z4635 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1563 63),Z5663,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z7265,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3352⟩,⟨⟨(R Z625 u29 29),Z5015,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1760,Z5812,Z1760,Z1760⟩,⟨(R u48 Z2467 48),Z7814,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3645⟩,⟨⟨(R u1 Z827 1),Z5212,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u109 109),Z6806,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z2735,Z3854⟩⟩,⟨⟨⟨Z164,Z4451,Z164,Z164⟩,⟨Z1177,(R Z5484 u109 109),Z1177,Z1177⟩,⟨Z2157,(R Z7050 u74 74),Z2157,Z2157⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z363 71),(R Z4908 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5694,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2282,Z7416,Z2282,Z2282⟩,Z3439⟩,⟨⟨Z687,Z5049,Z687,Z687⟩,⟨Z1797,Z6661,Z1797,Z1797⟩,(R u121 Z2547 121),Z3691⟩,⟨⟨Z932,Z5249,Z932,Z932⟩,⟨Z1956,Z6851,Z1956,Z1956⟩,(R u62 Z2780 62),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u29 29),Z5280,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),(R Z6885 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2848 u56 56)⟩,⟨⟨Z287,Z4535,Z287,Z287⟩,⟨(R Z1363 u28 28),Z5604,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2216,(R Z7123 u74 74),Z2216,Z2216⟩,(R u116 (R u92 Z3115 92) 116)⟩,⟨⟨Z493,Z4955,Z493,Z493⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7597,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3515⟩,⟨⟨(R u71 Z739 71),(R Z5132 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1844 u52 52),(R Z6744 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z2635 u52 52),Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4183 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u18 18),(R Z5435 u109 109),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2030,Z6912,Z2030,Z2030⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨(R u71 Z318 71),Z4602,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1487 93),(R Z5630 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z7191,Z2237,Z2237⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u12 Z551 12),(R Z4994 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,⟨(R u63 Z2413 63),Z7727,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3611⟩,⟨⟨(R u48 Z778 48),(R Z5163 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1866,Z6772,Z1866,Z1866⟩,(R u120 (R u116 Z2693 116) 120),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4347,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z7023,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),Z4675,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1580 93),Z5668,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u48 Z2254 48),Z7273,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3382⟩,⟨⟨(R Z647 u109 109),(R Z5021 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1765,(R Z5828 u109 109),Z1765,Z1765⟩,⟨(R (R u48 Z2478 48) u64 64),Z7827,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3653⟩,⟨⟨(R u65 Z849 65),Z5220,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6813,Z1931,Z1931⟩,(R Z2745 u61 61),Z3861⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4470,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1194,Z5497,Z1194,Z1194⟩,⟨Z2164,(R Z7069 u74 74),Z2164,Z2164⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4913 u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1639 92),Z5708,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2292 u76 76),Z7429,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3449⟩,⟨⟨(R Z702 u94 94),(R (R Z5065 u84 84) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1813,Z6716,Z1813,Z1813⟩,Z2556,Z3708⟩,⟨⟨Z942,Z5254,Z942,Z942⟩,⟨Z1963,Z6857,Z1963,Z1963⟩,(R u62 Z2792 62),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1058 93),(R Z5287 u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),(R Z6890 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2857 120)⟩,⟨⟨Z291,(R Z4558 u109 109),Z291,Z291⟩,⟨(R u92 Z1374 92),Z5611,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2221,(R Z7148 u74 74),Z2221,Z2221⟩,(R u62 Z3192 62)⟩,⟨⟨(R u12 Z503 12),Z4979,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1704 65),Z5748,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2368 62),Z7609,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3525⟩,⟨⟨(R u71 Z746 71),(R Z5139 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1849,Z6749,Z1849,Z1849⟩,(R u116 Z2644 116),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4209,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1114 82),Z5441,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u48 Z2045 48),Z6926,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u71 Z322 71),Z4615,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5645,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2241,Z7197,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u12 Z559 12),Z5000,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1750,(R Z5791 u109 109),Z1750,Z1750⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z7772,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3616⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5170 u84 84) u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1897,Z6782,Z1897,Z1897⟩,(R u116 Z2700 116),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z7031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z339 7),Z4686,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1591 93),Z5675,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u12 Z2258 12),Z7283,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3388⟩,⟨⟨Z657,(R Z5030 u109 109),Z657,Z657⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨(R u57 Z2509 57),Z7843,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5238,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1945,Z6818,Z1945,Z1945⟩,Z2764,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4489,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),Z5588,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7076 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨Z386,(R Z4919 u84 84),Z386,Z386⟩,⟨(R u92 Z1650 92),Z5713,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2310,Z7464,Z2310,Z2310⟩,Z3458⟩,⟨⟨(R u7 Z707 7),(R Z5091 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z6725,Z1817,Z1817⟩,(R (R Z2584 u18 18) u52 52),Z3715⟩,⟨⟨(R Z966 u84 84),(R Z5260 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,Z6864,Z1971,Z1971⟩,(R u126 Z2807 126),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4151 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z6895 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨Z295,Z4571,Z295,Z295⟩,⟨Z1384,(R Z5617 u109 109),Z1384,Z1384⟩,⟨Z2225,(R Z7155 u74 74),Z2225,Z2225⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z540 u76 76),(R Z4983 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1723,Z5759,Z1723,Z1723⟩,⟨(R (R Z2396 u109 109) u112 112),Z7627,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3533⟩,⟨⟨Z758,(R Z5146 u84 84),Z758,Z758⟩,⟨(R u116 Z1854 116),Z6756,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2648 116),Z3778⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4239,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1132 7),Z5448,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2059 120),Z6939,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z327 71),(R Z4630 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1520 62),Z5657,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,Z7223,Z2245,Z2245⟩,Z3337⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5008,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1755,Z5803,Z1755,Z1755⟩,⟨(R u48 Z2455 48),Z7798,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3620⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5185 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1919 u109 109),Z6788,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 (R u116 Z2709 116) 120),Z3825⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4436,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1171 71),Z5477,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z7045 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z343 7),Z4703,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,(R Z5682 u109 109),Z1614,Z1614⟩,⟨(R u12 Z2262 12),Z7296,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3427⟩,⟨⟨Z676,Z5042,Z676,Z676⟩,⟨Z1791,(R Z6029 u74 74),Z1791,Z1791⟩,(R u121 Z2538 121),Z3672⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5243,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1952,Z6834,Z1952,Z1952⟩,(R Z2770 u125 125),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4495,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),Z5593,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2189,(R Z7099 u74 74),Z2189,Z2189⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z395 1),Z4926,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1663 1),Z5720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2320 u61 61),Z7476,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z6732 u74 74),Z1822,Z1822⟩,(R u82 Z2596 82),Z3722⟩,⟨⟨Z976,Z5266,Z976,Z976⟩,⟨Z1975,Z6870,Z1975,Z1975⟩,(R u126 Z2815 126),Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31502 ok31502)
