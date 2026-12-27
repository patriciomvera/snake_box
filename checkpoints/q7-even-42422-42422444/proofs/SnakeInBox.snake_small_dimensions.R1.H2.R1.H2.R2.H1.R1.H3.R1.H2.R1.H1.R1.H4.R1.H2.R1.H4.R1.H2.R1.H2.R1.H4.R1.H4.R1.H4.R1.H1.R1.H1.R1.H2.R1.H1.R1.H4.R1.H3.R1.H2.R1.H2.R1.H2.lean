import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s13383 : Store4 := (node (node (node (node (node (lf 548883) (lf 127008023109831) (lf 974903) (lf 954857684640153644)) (node (lf 1695919) (lf 16040845519) (lf 3391789) (lf 1117018059967332410)) (node (lf 2214846487) (lf 12765570287955624935450) (lf 3359103) (lf 13959790604)) (node (lf 16040452267) (lf 61029942616135) (lf 981870486714007580) (lf 13960249412))) (node (node (lf 1155205) (lf 128106595147973) (lf 892989) (lf 8486484153190006341676)) (node (lf 14027202705) (lf 14765719765) (lf 3227975) (lf 9150593976835685220424)) (node (lf 10625756950164884652048) (lf 1810651) (lf 1008900883591462956) (lf 114362497417236)) (node (lf 4094124077) (lf 66527500754985) (lf 8412679153700431380508) (lf 972891881875374148))) (node (node (lf 106507) (lf 12175256455500754599946) (lf 3547567) (lf 1008922871206674486)) (node (lf 14563860617) (lf 122060220711062) (lf 3375457) (lf 8412724221582542372950)) (node (lf 25841275035683) (lf 123710025195735) (lf 1008922873824018516) (lf 87971265249306)) (node (lf 5570617411) (lf 1949866) (lf 1035922479140667432) (lf 5570617411))) (node (node (lf 6346382602072256233604) (lf 120959836651660) (lf 3195157) (lf 1117002666804314170)) (node (lf 1286173) (lf 123709622509769) (lf 3375481) (lf 91268592222216)) (node (lf 11879686315) (lf 123709890896033) (lf 981870486713860124) (lf 108862791794726)) (node (lf 14295834821) (lf 202317522370664) (lf 1026938369496236072) (lf 14295834821)))) (node (node (node (lf 1597575) (lf 1646665) (lf 13872496543863466164312) (lf 7822320301741961707564)) (node (lf 2214731789) (lf 14027399313) (lf 3424567) (lf 8265096218100487585864)) (node (lf 10805829787) (lf 122060556427418) (lf 3506559) (lf 882787994900283412)) (node (lf 3288719401) (lf 108203214782563847118798886) (lf 7896107269240841109532) (lf 13960265798))) (node (node (lf 188423) (lf 114912455614601) (lf 2097372) (lf 8486529189186280128556)) (node (lf 5570224147) (lf 52232775721031) (lf 3195211) (lf 9150548947436481200212)) (node (lf 1319069) (lf 15101304989) (lf 109955995058183) (lf 122059750096916)) (node (lf 12819243169) (lf 8121032777) (lf 9150566931048665137180) (lf 999917878491463768))) (node (node (lf 1269899) (lf 1663171) (lf 3227913) (lf 1035947767908483126)) (node (lf 14496825494) (lf 66526426882133) (lf 3514795) (lf 9150593986731289870426)) (node (lf 11678310534) (lf 8265145767599913156766) (lf 1026938372113596502) (lf 122056126218266)) (node (lf 13624729795) (lf 7315693613) (lf 119852807700520) (lf 13624729795))) (node (node (lf 647199) (lf 6375989319) (lf 3227927) (lf 1117009263874179130)) (node (lf 15944730714125) (lf 16711885015) (lf 3473785) (lf 122054918258696)) (node (lf 96768634470540) (lf 9445746397716005191888) (lf 7379472334386467536924) (lf 122056931524646)) (node (lf 125907571875973) (lf 974931) (lf 1117012562409111592) (lf 125907571875973)))) (node (node (node (lf 1409359877) (lf 48933166964745) (lf 141303956185305) (lf 9150485875051465343020)) (node (lf 10805715085) (lf 6107603027) (lf 3440955) (lf 8265105225299742343240)) (node (lf 10671579287) (lf 6510321755) (lf 85770967105564) (lf 10737680404)) (node (lf 11879686289) (lf 127558852591782) (lf 9150485866255372320796) (lf 122059347443786))) (node (node (lf 1237127) (lf 114912455598217) (lf 17249018081) (lf 119852807700534)) (node (lf 1237015) (lf 122610110881991) (lf 3424597) (lf 8412724220483030745172)) (node (lf 1319057) (lf 1826911) (lf 136348770959414) (lf 1044957166320730132)) (node (lf 12752126112) (lf 128108608659657) (lf 8486529180390187106332) (lf 12752126112))) (node (node (lf 80999653353768227677749252) (lf 14832771275) (lf 3195149) (lf 1035953265466703926)) (node (lf 1269787) (lf 53332287332425) (lf 3285391) (lf 8486529217773582450784)) (node (lf 57727112241161) (lf 53332690018337) (lf 1026943869403299936) (lf 107762877497376)) (node (lf 55531042054213) (lf 909391) (lf 981894675969933352) (lf 55531042054213))) (node (node (lf 1302673) (lf 14027448519) (lf 3195163) (lf 1117010363385823290)) (node (lf 88521223397517) (lf 15101272265) (lf 3219847) (lf 972891877848842248)) (node (lf 7449468971) (lf 9445746396616225063072) (lf 9150359765465805717532) (lf 13960085552)) (node (lf 98531217785703672605851654) (lf 958565) (lf 1117019159478976552) (lf 98531217785703672605851654)))) (node (node (node (lf 4630683653) (lf 57729259970569) (lf 16712007896) (lf 9150539918246993887276)) (node (lf 11879456905) (lf 102762974726248130400632900) (lf 3547567) (lf 8412697192288196706376)) (node (lf 14966579351) (lf 6510321693) (lf 117656804573224) (lf 13288128532)) (node (lf 170432221601814) (lf 7047274597) (lf 8486457122796149047324) (lf 15570960488))) (node (node (lf 9740061023700435124228) (lf 128107132035209) (lf 3227907) (lf 981894675969933366)) (node (lf 14429708439) (lf 122060287959238) (lf 3391835) (lf 9150611997831264501844)) (node (lf 1876141) (lf 6510338127) (lf 981894675969933323) (lf 107762206408726)) (node (lf 1597507) (lf 128108541542600) (lf 954857684640038952) (lf 1597507))) (node (node (lf 11611021453) (lf 14832672909) (lf 3211535) (lf 963880277192015930)) (node (lf 86871888846986) (lf 12691792317210438565960) (lf 3457393) (lf 1044926380867649574)) (node (lf 11745468587) (lf 123710025179345) (lf 1117018061242564708) (lf 93469628776486)) (node (lf 125907571876035) (lf 7449976937) (lf 1008922871206674472) (lf 125907571876035))) (node (node (lf 1433735) (lf 14966972619) (lf 3211553) (lf 1117012562409111610)) (node (lf 990879889489084556) (lf 1794139) (lf 3441021) (lf 84671790792716)) (node (lf 12819243183) (lf 13134604257418583777378) (lf 1008892084880850972) (lf 14497071192)) (node (lf 118210990497987) (lf 8121147479) (lf 1008900880973873196) (lf 118210990497987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896134315035445444742) (lf 7986798679) (lf 981879282807029804)) (node (lf 7600842271574581133446) (lf 14027448521) (lf 3457325) (lf 1117019159478976570)) (node (lf 6375612447) (lf 12765561280206010400794) (lf 3383707) (lf 118756651761676)) (node (lf 12819226791) (lf 61029942616103) (lf 1008892084880883740) (lf 118760409858116))) (node (node (lf 1613957) (lf 110514274869385) (lf 761917) (lf 9150566939844758159404)) (node (lf 1543675923) (lf 14765695172) (lf 3260743) (lf 9150611991234194735176)) (node (lf 1297089471455674384) (lf 14832853149) (lf 1026915279751708679) (lf 999907975236206612)) (node (lf 4094124061) (lf 8121032805) (lf 8265123215508996046876) (lf 1044949475913433156))) (node (node (lf 221195) (lf 14698537163) (lf 3383707) (lf 1117009263874179126)) (node (lf 14563942537) (lf 1777753) (lf 3408225) (lf 9150593984532266614870)) (node (lf 30239321546787) (lf 123710025162911) (lf 1117009264881107028) (lf 855771900465643546)) (node (lf 6644359235) (lf 1654954) (lf 1116987273641295912) (lf 6644359235))) (node (node (lf 253969) (lf 120960239304844) (lf 3227925) (lf 963886874261880890)) (node (lf 18143888236565) (lf 15101272279) (lf 3408249) (lf 96766150443016)) (node (lf 97318390292621) (lf 141302345441489) (lf 1008892084880736284) (lf 111061815083046)) (node (lf 15369576645) (lf 1657385143260479536) (lf 1008926169741606952) (lf 15369576645)))) (node (node (node (lf 1597579) (lf 48933166964805) (lf 1693419988264583272) (lf 8043681230626878980140)) (node (lf 2214731785) (lf 123709085524113) (lf 3522871) (lf 8412670170690432434248)) (node (lf 10805829783) (lf 999920078253801626) (lf 3539327) (lf 999881586956746772)) (node (lf 3288703017) (lf 131407277777095) (lf 8043681221830785957916) (lf 118760544075846))) (node (node (lf 319495) (lf 128107668906183) (lf 210014640652382) (lf 9150611975841031946284)) (node (lf 1243008891726479364) (lf 52232775720983) (lf 3244363) (lf 8265123246295321624660)) (node (lf 15100813469) (lf 1810645) (lf 109960223064118) (lf 127557308317716)) (node (lf 17248542897) (lf 8121032745) (lf 8412724189696705167388) (lf 1044953874765250648))) (node (node (lf 1400971) (lf 1794251) (lf 3260681) (lf 1117012562409111606)) (node (lf 14496743560) (lf 53332287348809) (lf 3391845) (lf 8486529214475047567450)) (node (lf 15436406918) (lf 1008928926708908190) (lf 1117010364392734806) (lf 127553684439066)) (node (lf 111063963566275) (lf 1957999) (lf 123151745237032) (lf 111063963566275))) (node (node (lf 81605370723245044590002182) (lf 7449731143) (lf 3277079) (lf 981902372551442490)) (node (lf 33537051025429) (lf 15101272277) (lf 3506553) (lf 127552476479496)) (node (lf 1433647) (lf 8302034753247350751392) (lf 8043555121041219354652) (lf 127554489745446)) (node (lf 15369674949) (lf 811091) (lf 1026943867054456872) (lf 15369674949)))) (node (node (node (lf 4630585349) (lf 57729259986953) (lf 140754200363224) (lf 8043735273822407524396)) (node (lf 11879456909) (lf 6107619411) (lf 3506491) (lf 8412679177889687191624)) (node (lf 12819095707) (lf 6241869909) (lf 1116978478555529244) (lf 999887084514967572)) (node (lf 97318457409680) (lf 1071984270166769830) (lf 8043735265026314502172) (lf 127556905664586))) (node (node (lf 1368199) (lf 128107668906181) (lf 2105593) (lf 123151745237046)) (node (lf 10256632915856606773254) (lf 122610110881943) (lf 3178841) (lf 8486511196778003169364)) (node (lf 1843361) (lf 53332690034775) (lf 123154631229498) (lf 855768601662275606)) (node (lf 17181425840) (lf 136904835915977) (lf 9150611967044938924060) (lf 17181425840))) (node (node (lf 9887580933094851559428) (lf 14027415693) (lf 3244301) (lf 1117018059967332406)) (node (lf 50031738724379) (lf 66526963769429) (lf 3375473) (lf 9150612004428334268512)) (node (lf 57727649128457) (lf 1585320401457348696) (lf 1026943869671735392) (lf 13959954464)) (node (lf 55531042021381) (lf 16040911055) (lf 1026930672914726952) (lf 55531042021381))) (node (node (lf 1433745) (lf 14966989007) (lf 3244315) (lf 1008926169741606970)) (node (lf 121506840682637) (lf 16711950553) (lf 3375485) (lf 1044949471886901256)) (node (lf 7449468967) (lf 6913040483) (lf 900805692213346332) (lf 118759067680816)) (node (lf 98531217821735768226848774) (lf 958549) (lf 900814488306368556) (lf 98531217821735768226848774)))) (node (node (node (lf 9463472261) (lf 57730333745161) (lf 140754200363224) (lf 8412679162496524402732)) (node (lf 14026940553) (lf 102762974726248130400632852) (lf 3195205) (lf 8486484168583169130568)) (node (lf 14966841503) (lf 6241820701) (lf 123154362794024) (lf 1703956)) (node (lf 1396180759362191382) (lf 57731273498665) (lf 9150539909450900865052) (lf 122060286967896))) (node (node (lf 9740205138888510980100) (lf 1663051) (lf 3285391) (lf 1008916274136809526)) (node (lf 117658348609670) (lf 122060287959190) (lf 3473755) (lf 9150621005030519259220)) (node (lf 1876101) (lf 6510338079) (lf 1008916276754251848) (lf 13959872534)) (node (lf 4765294659) (lf 136355080093896) (lf 981879282806915112) (lf 4765294659))) (node (node (lf 10537246853) (lf 120960239354052) (lf 3244303) (lf 981894675969933370)) (node (lf 981871590655615114) (lf 123709622509781) (lf 3482023) (lf 13154295876)) (node (lf 95669055742090) (lf 123710025179297) (lf 774704900767809564) (lf 96768163708966)) (node (lf 14295802051) (lf 7449976881) (lf 1026937269984591912) (lf 14295802051))) (node (node (lf 1695879) (lf 16040714443) (lf 3244321) (lf 1026943867054456890)) (node (lf 120956816408716) (lf 52232909840411) (lf 3473789) (lf 87970325725196)) (node (lf 16040468655) (lf 15638241477) (lf 1026906483658768412) (lf 14899724382)) (node (lf 127007083520195) (lf 8121147447) (lf 1026915279751790636) (lf 127007083520195))))) (node (node (node (node (lf 1106053) (lf 8486430125394151096454) (lf 7986798647) (lf 1008900880973905964)) (node (lf 1187857) (lf 123709085573321) (lf 3522861) (lf 7896161336625625464904)) (node (lf 2080595991) (lf 122610245001371) (lf 3408255) (lf 122055186694156)) (node (lf 16040452263) (lf 57731273252903) (lf 1116978477548388380) (lf 122058944790596))) (node (node (lf 1105927) (lf 119311039013063) (lf 1711431637323710524) (lf 8412724198492798189612)) (node (lf 1812111379) (lf 120960776315076) (lf 3342663) (lf 8265105231896812109908)) (node (lf 1319071) (lf 15101305045) (lf 1026915279751708683) (lf 999910174259494932)) (node (lf 4094009373) (lf 7047258185) (lf 8412697168098940895260) (lf 1044949476047650886))) (node (node (lf 614411) (lf 1695947) (lf 3178761) (lf 1026938369496236086)) (node (lf 10738647176) (lf 53332287348821) (lf 3440993) (lf 9150611998930776129622)) (node (lf 30239724216359) (lf 122610245099727) (lf 981902375571374166) (lf 91269800181786)) (node (lf 13356277955) (lf 893029) (lf 136347495350312) (lf 13356277955))) (node (node (lf 385041) (lf 5302214727) (lf 3162391) (lf 1008922871206674490)) (node (lf 18143888236557) (lf 136903762043081) (lf 3424633) (lf 13959757832)) (node (lf 11611234445) (lf 123709622460577) (lf 1026906483658653724) (lf 13960003622)) (node (lf 13490495621) (lf 202317522337840) (lf 1026940568519524392) (lf 13490495621)))) (node (node (node (lf 106661890015364) (lf 57729259987013) (lf 1693419988264583256) (lf 8265042159511796252716)) (node (lf 3288473609) (lf 1008921229322158224) (lf 3359035) (lf 9150539933640156676168)) (node (lf 12819112095) (lf 120960977551514) (lf 85771235328007) (lf 10334978068)) (node (lf 3288670225) (lf 130857454854342) (lf 8265042150715703230492) (lf 127556637229126))) (node (node (lf 581639) (lf 119311039013061) (lf 25636552814) (lf 9150620983040286703660)) (node (lf 10182981046450943836164) (lf 48934106488855) (lf 3375445) (lf 8412697198885266473044)) (node (lf 10805813393) (lf 14832803997) (lf 117656804573238) (lf 999917870841004052)) (node (lf 17248542881) (lf 7047028777) (lf 8486511165991677591580) (lf 17248542881))) (node (node (lf 1663115) (lf 14698504387) (lf 3326217) (lf 1026943867054456886)) (node (lf 118757994446984) (lf 66526963769431) (lf 3424613) (lf 9150612001129799385178)) (node (lf 26940786663433) (lf 1008928926440472734) (lf 1117012563415990362) (lf 91270202834976)) (node (lf 1613893) (lf 909415) (lf 125351036928040) (lf 1613893))) (node (node (lf 1187979) (lf 7449862223) (lf 3326231) (lf 1008923970718318650)) (node (lf 18143888187405) (lf 136903762026697) (lf 3539321) (lf 936856483759947784)) (node (lf 3288719403) (lf 9445746397716005191840) (lf 8264916049926136627228) (lf 130853024677926)) (node (lf 8412670170696942895236) (lf 1666396741098553426) (lf 1035953265466703912) (lf 8412670170696942895236)))) (node (node (node (lf 1409392645) (lf 57730333745221) (lf 17181909224) (lf 8265096202707324796972)) (node (lf 14026940557) (lf 1744981) (lf 3522875) (lf 9150548940839411433544)) (node (lf 14966579355) (lf 6241869853) (lf 109960223064104) (lf 11140382740)) (node (lf 65424633159703) (lf 130857387475110) (lf 8265096193911231774748) (lf 14497218648))) (node (node (lf 1630343) (lf 128107668971721) (lf 2105569) (lf 136347495383094)) (node (lf 10256777031044682629126) (lf 119311441649815) (lf 3277145) (lf 9150593983432754987092)) (node (lf 15100813457) (lf 6510338139) (lf 954873081225707592) (lf 855771900197208086)) (node (lf 17181425824) (lf 136904835899593) (lf 9150620974244193681436) (lf 17181425824))) (node (node (lf 9887652990688889487364) (lf 14832771269) (lf 3260685) (lf 1117019159478976566)) (node (lf 85232590831888008332066826) (lf 66526426865737) (lf 3408241) (lf 9150621011627589025888)) (node (lf 1333122667527872550) (lf 12986944728738600517664) (lf 1035951068658057312) (lf 122056528871456)) (node (lf 11953868501719538221060) (lf 16040911023) (lf 1117002666804314152) (lf 11953868501719538221060))) (node (node (lf 1695889) (lf 16040730831) (lf 3277083) (lf 1026940568519524410)) (node (lf 87971467575436) (lf 16711885001) (lf 3391869) (lf 9395404812)) (node (lf 11879702699) (lf 1876069) (lf 954848888547098652) (lf 127555160834096)) (node (lf 98531217821735768159698950) (lf 991351) (lf 954857684640120876) (lf 98531217821735768159698950)))) (node (node (node (lf 1122437) (lf 114912455614661) (lf 958525) (lf 8265123224305089069100)) (node (lf 11879587985) (lf 121510599237829) (lf 3162439) (lf 9150566955237920948296)) (node (lf 1318945) (lf 15101305051) (lf 125353654517800) (lf 114362363183124)) (node (lf 172627352576042) (lf 8121032807) (lf 8043744272225569259548) (lf 127557845188696))) (node (node (lf 9740205152082650513412) (lf 12175256455500754599946) (lf 3449251) (lf 1026930672914726966)) (node (lf 10805764233) (lf 118761685827734) (lf 3490139) (lf 8412697199984778100822)) (node (lf 15302230148) (lf 6376087639) (lf 1117002667811340360) (lf 127553416003606)) (node (lf 5033730115) (lf 136355080077512) (lf 1008900880973791272) (lf 5033730115))) (node (node (lf 11610988677) (lf 114362766885004) (lf 3260687) (lf 1008916274136809530)) (node (lf 119857237680266) (lf 119311441764553) (lf 3359091) (lf 9126969352)) (node (lf 1417261) (lf 123710025113761) (lf 85765799608348) (lf 12752044070)) (node (lf 15369543875) (lf 7449944113) (lf 1035944469373550632) (lf 15369543875))) (node (node (lf 1433759) (lf 14966972615) (lf 3277089) (lf 1035951066443415610)) (node (lf 120957017759884) (lf 12765570287955625001034) (lf 3506557) (lf 91268860657676)) (node (lf 11745452199) (lf 15571132612) (lf 1116978477548355612) (lf 15570813032)) (node (lf 127008023060679) (lf 974951) (lf 1116987273641377836) (lf 127008023060679))))) (node (node (node (node (lf 1597573) (lf 8486466157489772093574) (lf 2039929) (lf 1116987273641410604)) (node (lf 1140957193) (lf 15101206729) (lf 3359031) (lf 8043735289215570313288)) (node (lf 6375596055) (lf 122060556427466) (lf 3441023) (lf 127552744914956)) (node (lf 16040583343) (lf 61029808136231) (lf 7822320292945868685340) (lf 127556503011396))) (node (node (lf 73735) (lf 128107132035271) (lf 2105565) (lf 9150593961442522431532)) (node (lf 1812127763) (lf 1761367) (lf 3162443) (lf 8412679184486756958292)) (node (lf 15100813471) (lf 1843421) (lf 1026915282369413164) (lf 118761215164436)) (node (lf 12819218590) (lf 7047258153) (lf 8486484144393913319452) (lf 8781695123058330501190))) (node (node (lf 1155211) (lf 14698504387) (lf 3211529) (lf 1026940568519524406)) (node (lf 118757994446984) (lf 48934106603593) (lf 3490145) (lf 8412724223781565628506)) (node (lf 56628540153895) (lf 122610245099679) (lf 1008923973335646294) (lf 12751945754)) (node (lf 13624713411) (lf 892973) (lf 116553870164008) (lf 13624713411))) (node (node (lf 647185) (lf 6375989323) (lf 3211543) (lf 1035944469373550650)) (node (lf 33537319477275) (lf 14564384969) (lf 3449251) (lf 118756383326216)) (node (lf 11879686285) (lf 141302345375905) (lf 1116978477548240924) (lf 118758396592166)) (node (lf 125908377215173) (lf 202317388120112) (lf 1035947767908483112) (lf 125908377215173)))) (node (node (node (lf 872488965) (lf 40136939708425) (lf 1693419988130267224) (lf 8412616112101741101100)) (node (lf 9731940489) (lf 5839167571) (lf 3391803) (lf 8043744296414825070664)) (node (lf 14966595743) (lf 1810525) (lf 117656804573195) (lf 999883785980035092)) (node (lf 11879702701) (lf 130857454854310) (lf 8412616103305648078876) (lf 130855172161606))) (node (node (lf 1122439) (lf 128107132035269) (lf 25636552798) (lf 109955995090998)) (node (lf 1243039678052057092) (lf 52232641372183) (lf 3391829) (lf 9150566961834990714964)) (node (lf 15100813469) (lf 1810589) (lf 123154362794038) (lf 1044953867785797652)) (node (lf 17248428193) (lf 136904835916005) (lf 9150593952646429409308) (lf 17248428193))) (node (node (lf 1155085) (lf 14027415749) (lf 3178765) (lf 1117015860944044086)) (node (lf 14496825480) (lf 66526426882121) (lf 3457383) (lf 9150621008329054142554)) (node (lf 57727649128487) (lf 1843297) (lf 1117012563684425818) (lf 96767761055776)) (node (lf 55531042021443) (lf 7449927727) (lf 136347495383080) (lf 55531042021443))) (node (node (lf 1187975) (lf 14027448523) (lf 3162395) (lf 1026938369496236090)) (node (lf 33537319477269) (lf 14564368585) (lf 3187075) (lf 936857583271591944)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 8412490002516081475612) (lf 12752126000)) (node (lf 98530627489893313900199942) (lf 991349) (lf 1117018059967332392) (lf 98530627489893313900199942)))) (node (node (node (lf 4630618117) (lf 48933166948361) (lf 17181909208) (lf 8412670155297269645356)) (node (lf 10805715081) (lf 48933972254741) (lf 3350935) (lf 8265123239698251857992)) (node (lf 12819095703) (lf 6510321749) (lf 116557292929064) (lf 999890383049900052)) (node (lf 170432221601830) (lf 1908841) (lf 8412670146501176623132) (lf 14899871838))) (node (node (lf 1122313) (lf 119311039013001) (lf 3195139) (lf 954873077803057206)) (node (lf 84023517546408279781031942) (lf 122609976533143) (lf 3359067) (lf 8486529211176512684116)) (node (lf 1417349) (lf 6510338135) (lf 963880280480464968) (lf 91269531746326)) (node (lf 17181311136) (lf 136355080093924) (lf 94561892663336) (lf 17181311136))) (node (node (lf 95118293082253) (lf 14027366541) (lf 3162383) (lf 954873077803057210)) (node (lf 120407194837147) (lf 66526963769417) (lf 3441009) (lf 9150621013826612281444)) (node (lf 1400875) (lf 1585320401457315872) (lf 1117015861950873696) (lf 127554087092256)) (node (lf 13490495683) (lf 131407076245678) (lf 981901273039798312) (lf 13490495683))) (node (node (lf 1302663) (lf 13893198023) (lf 3178785) (lf 1035947767908483130)) (node (lf 120957017759898) (lf 9150593986187843240136) (lf 3416479) (lf 999876089398591500)) (node (lf 11879702695) (lf 107598678076773038304280644) (lf 981870486713974812) (lf 13289111622)) (node (lf 113812943986883) (lf 8121147495) (lf 981879282806997036) (lf 113812943986883)))) (node (node (node (lf 13221568645) (lf 119310502125765) (lf 893021) (lf 8412697176895033917484)) (node (lf 14027071633) (lf 120960776315076) (lf 3211591) (lf 8412724213885960978504)) (node (lf 1297054836638056464) (lf 14832853205) (lf 136348502523944) (lf 999906875724562452)) (node (lf 172627352576026) (lf 7047274537) (lf 8265105201110486532124) (lf 936857587298123844))) (node (node (lf 900799099506311300) (lf 1486230763019452426) (lf 3482023) (lf 1117002666804314166)) (node (lf 14563942551) (lf 999917878962077846) (lf 3211615) (lf 9150566962934502342742)) (node (lf 1368103) (lf 105784551419033653416149022) (lf 963886877550231636) (lf 8781695096670051434518)) (node (lf 5033746499) (lf 1949898) (lf 1026915279751708712) (lf 5033746499))) (node (node (lf 11611119757) (lf 120960239353996) (lf 3178773) (lf 1026930672914726970)) (node (lf 119857371897994) (lf 14564384981) (lf 3252619) (lf 114358336258056)) (node (lf 11068532865974057410602) (lf 123709890961617) (lf 954848888546983964) (lf 107763280150566)) (node (lf 125908377182403) (lf 7315726385) (lf 1117009263874179112) (lf 125908377182403))) (node (node (lf 1695903) (lf 16040714439) (lf 3457321) (lf 1117015860944044090)) (node (lf 2214846491) (lf 12765570287955625000986) (lf 3539325) (lf 96766418878476)) (node (lf 12819226795) (lf 1892455) (lf 900805692213379100) (lf 108864805060676)) (node (lf 127008023044291) (lf 974935) (lf 900814488306401324) (lf 127008023044291))))))
set_option maxRecDepth 524288 in
private def p13383 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcd417f4813809a01241864055801e00ec4098054911f013402583c289bb10fc26e484187de2102446c35b0699222e0a9876a9113044c06c488787fa10b2442c10d0105220e13f8206910305d40b0815a85b70f141bc42a185b60a8243fc3e310fb10fc274446b88d6115402944e78032139a43dc04b02fe020a43cc29705b11176014845c90bb044405d47b184ee2172221c4430f6121de197805f01f905e60bc81a690e321c40db4875879a0e7c1f14873864e0db2438c45906e112c621182c509610de61b9837890df1ecc401486d836a06dc0bc81a710d701c40c94869898e1422433c3251079219619b835290c70ed40f1837c90c30784152485f8972212242ec1c90409216e219842890b30cd4188835490af0c7c15043eb895e132c1bb83eb053121561df83cb0859214e19083f504960c1c1df83cb066210aa428c1eb0549213e282842e909b10d409781b490970c8412583069093130c1a947dd8fba1032423c3f5081a21161fa844388861382421c3f5081920ee189883a90832034204483f89ca103241ec435085120ee148830288f30c84186421f838a087c1014051823e11e402841f1865203f2009c013041e07c411e803a90730d14183436f822203621b5c36f084e0daa41bc31d06820c1a281c1c5056e140a41ac363085103ce0798833835e10a2418c29105f920be0188117010520b60728052905710441de44fd89fa119a414c17b032511660bc811b08b1209e08d87d485bb0b7414f4823837607ba3fec11700621ff240bc12100a611e622884788fab061c3ea47f388c6114a281c27d040502ae27880aa89ff111c27ec45100a513ee007803889ef09c410140918122136a27ac48d09e513c6232845e89df115c3f944e7852e02b226fc3c5094d07b61bd81ec89b70d8414644d18202208a266c101102d015602080548073009c01c403d804e00f201dc0270075035602180d483e300b40f840518082014211fc045047d07be01681ee83eb00b40fa41f3805a07ca05ac029016902ce01480b280a70104029429b87e60a6a120c0450481102e1f7840a881f0fbc207429987e60a621bbc3f106ed0de61f883788913139c24444c989ce1332253c4f709e9120627b84808007137c001446389be118a22bc4ef08ad126627784a6892b126424a448589321212263c4c9098d12f626484bc899f136c26743ed8a060fb225ac4d1096911f6268847c886f13c421b449b89e2126a212c4ff084913e627e842489eb13d421244f389e6109226ec4fb084910e627c842487db13741f640038872000a21bc43700051f8e02587e28f8f00d43e347cf813e1f3a0a4c0330291052e019814a82b7012c0ad4205806a081205dc031017501860238060807f00bc01f40db8092036a06cc04901b1037602480dc840f00d41034203806a080a3ebc1c90fad0d9e00e83668473026c11c47fd830e2002209c08d0ff90b9617284128f7b10d43de4825884e06ca237c4ef08dd208e05180b2904307f415e481f805e007401f47f981121fe240ec2f106e111660508273010508f624e844480d701ac11e845889170fbc24544a989e212a211ec4f1095208f222ec06b08ba02d23e4c7c901f1206e282842a80ab003c02a481986ca0a3240bc0270169115e22b806a8feb009c009821900751296001806b0fea10da24bc4970949205622c806a90271124229481186220a4c19982fe82ef00cc0bb480787de201a247c4f7091d1fee023809302ce1fea407c40b101b109427184f709e911fe26d847e90170b0405f82b882ef05dc0a448098fba0d52403c3f50815201628284b989ee12e2272c4e709c912be27b84ae90070ffc19b842e900309d4041444989be11223fec02b029a1ff205bc02900d6117405b448d8a0612323ffc07f034d1ff6008803888a313c422847bf885e140621287bf0a01110e2218501085d1fee01080608ff303fc072806b00a6115c277844e88b7116c03544a189be128211cc01d04711fde026847584de020a21dc43b00d511a626f846888bb11a426f845a887710ec22e446589de1192235c4d108e910ee21d846b016511c62788470893b13bc24e47f589e211623f9c47702411fc60d38179036d1186278846089b301cc0d341838066060c0a4443f887e13623dcc3f5085a1ed42044231803e08c206fc04901bd122e1fa87b8853f0784195829e8883110424547ef87ea10ba258c35507e60a3c26284b105351fb6010813c8fd7100421744878a06121a206c3ef08191fa619084288fcf0ba420bc433082d12c627384b08fcb12f42648492896f140c25b443d887a12240cc47e382fe056a3f0c3210496096a3efc3530fbb139427384c4886310c41de47db89461f66268846a8faf00d413b82028fab0a0404147d3821e0d2220dc43308351f461938262847300bc11c803e8f9f0d74139828c86cf00bc04c803e86c30d9c1b084288f9b09cc146807106951f2e1388035043a07141024231805e026c118803e8f93043c1ae827306951f1e138822904051f1609d800c8f870cbc21447c1884a12dc3dfc50309e5132e27b84ca8907057c212848309b613ea3dec32708510a2e18882fe850b0a1414580828f770fbc1fa8391072a0e5c1e587b988161ede21687b589c21ece28185008f630fbc1fd840c8f5f0c4419987ad85260bf2204c3ef0811) (ReplayFast.packedGroup 6 0xc542ca45938d560c642c947298fbe103a393c31b06260c5c2d14725862e15e215cc1fd05711c8e099836c8e430b2416986c08e3f1b4c16286c48e3b034c2c7471b867a0bf238cc86906a51c5e19b86bc8a7b000c29e46df878a1b7a144c28901051c4e08e88768e131f0441d40098012141a380c1e311451bfe04f828c8dbf0e8c38646dd89aa0f8234ac3350a822014342c3fd079a10aa2a3c2cd05ae1a122a0c29103d1130625b84c084070e541c783b3040514fe08480828a6b129c2718806884b0f14212450f85a20b4c2c844d185a20b4c35144cd800614d224cc2d105a60b1434a446187ea20fa221c401088502ce04480b2811f011c04740ad814a02b2106c2130419113e19088a88543043c446408d854202321c3c015070d10ee19788be85b70e6416d401b803622aa21bc17d02b510c614081810105087e13e82b1043d104e17382be86f30e6c1e48378875b0e941d64411875a1a8c1d585d2875b0eb41d485ee811f00bc04787d486cb071427b435f871622ba14ec37b077a104445b429984920efa14ac3cd085a141c244819684b309642a082cd0a7d096616982c90a8d095619780fc83830cac1514173816a119c23080ae82830c4c1488298816f10ac3da840c816700541af409186b20d32028c08900a102360188035057e01ec03b8857069500e619881c2801313944034003805e000c26686e48007000c045808d010e082400487710dfe02443a740098006022c043850f041e0844104807b00de0024146803904ae1c4c3c140398df60d943814009806a113c00180870e02022c3a981af04b1000e2878213041200d400181c1089e1e64004837b053a20ac21440038a1e083c108820900f601bc0018783004b1b741464003841201ec037800306f6095421484310519000e28782130006093c3c940038a1e084c0b980b300661dac209877500621cf405180350f1a004401c8209004a011413281bf0282119c05b875709a20404001814508b50506018873d00661dac01284370286050421d81010eae06a43be41738a1e084c01a8445093205cc3bf8799049e1e4c13281bf047d05ce0b984cd05291b6e0d68428852b02cc018873b0146111c230801104120a52266c3ed041201ec037881908e507b608382af016905ce22284650a1e083c10880b300621e0c3c08739014607b41b281730ea20abc26641ed8a1e083c0f687808a1f11cc01a83ed041202dc3c44473806200bc065429580120a54057409180f60242231c79f04321e921f6c031005e0312001c469014613440a18002870f03b41c343e582ca01821c3c08900a502b600a80e901590d8e231847286bf03b440b435d802a02243f940c7805e00c406340b380f60d7c0378209051a02cc1ae435f870e02cc1b1835f06b90d8e059838708520d8c1ae40b3870e02cc36e807b016601bc104828c816702cc01a8720816f0d9445a40b38426083c05983ed070e082403d806f006a1c24227828d00661d7c36d82af020e09a4161802506ca1d4417182f30116143c36f854b016e103c43e83e48e1300c4384471386ca1d42387c49f0e1712a411f46f7879a221a36ec35f10690fb638d820907da0e1c41a88b487db00d436e871904120e1c14e8255042600243cc438787da0c9c10488b5070d1b7e157814d0a310fb61c38209107a22d21c3c03506ba1c84108872686bb00bc36f41c1806a07043c482110f2907d615785468387211440341c1805e1b920cac313112d05ce3c083590f0902ce05980350e4200bc01a80b30e4600c40b981ec8167082403d806f0dba084c10880b30e5e1cac39880db86b20a32059c6dd04121f0c10486dd041e084405981950e3a1c9c1758008816700cc01880250e5a1ca438b870b0e3e0d941af83630e26093c059870f060e036a059c0a70202022c12782570e4a1bdc13280e501650656017803102e70d641ae80c6816f0e1c0b9845b094207d400081c3038202dc0ca840907da138236ec02f0db9083610686ec8087010c3fc47c385d2083c45a871d0f86082410788b500121c723c6c8c5043608443c648c58f16084c3ce477f8efe0864107878c8eff1dfc1098786889f1e24107878083db082445a4009801200140f640b38082003c0298453089e112423484570072051405947f381da1fca12cc2590851230e1fa842a9183092c1df48bf80be098a3e1c1eb077901ae02281bf00d5036e03b87c301b51fce02987f3015922f618887be91770a3c14c40138376004a45cc49b03a90ba617484168f2f01ec03b803500620af41a642e980f601dc17a82e9069a01ec037828d0f2d22de12a8428916b01ec037828c91670c8c07e48b18376082c0f748af84fe0812456c0a501d2035241cc321048620e2455c08f007d0436086887a83a30f1418b82d1074a07441f548a984960982453c427048a097a0f4c311066a0bf20ecc1d903d20032452c6e10ebe083c3b044d78992135a20ac4330829228e1d8837c914304cc0db489f826606d244ec7b30859226e197825e8e230474064470d894e138c20743258e221c3407286f481f3011c02480f885430c94150483f907e10e2406c3ef101a22661d5840a81f30ca409780f8912f0a4414d4895887e0f82280c501085913b61fd84ec887b10f428344ed83321034220c44109d9224e1b381b689eb034c27a819e9123)) (q (ReplayFast.packedGroup 6 0xb6c3424329886a0ca4438884c8a6b0c540698792881721fc205441987de14d21c4c329112d0dce1b9838887670ecc20c415f878e057a462c2750519230e1f883f30d150f861e183bf03020f5a12ac25507c103be25e84b909f2130c0778354914722fc227802102ca228a410c433036920663f787d18a0a123c0cf44b3834a068c30342d9806a20620f7c26906a20aa40f784b305b1019e24f844703de019c01d433f84ce0d4419f477f85ce2082260c35509820bf2235c15b03020a6206ac0170112039423580d48b17068c3bf44d78636162a1ccc2870fa10dde1e2839906e60f8426b83768557066415587ea8fe71fcc0db48bf84960f0a451c061012a1f823c1c8a306360c6435a45478a8e1e0c35a4885830e221245bc42701f920061eb827b07850d6e12283be84f30d6c13c42a184e60a82110c1c504411f4e050880084f309e43e9434984e60d641a4480182f6200245ac08b007522be3de828c82470a341a78122915711b424b81f29153045c05d46f9805e0264041409184ea0242111c1c90f8d007e111801e844308841af405780ae03f2192c6f906491bae197825a800300040f74127824e0daa2afc14f0dd50d2e18b83190abd00fe1a588130105007e00f803e82d3011c025816888c70e5c109846280ab021c02a412181ca0482430c32106950bb6176886088f311e43f283069147166c18b85ae8b07160c33983190b01160e18a83110b0522761e28840913704cc17b48998146041c05a47d3860a1f4a259c49d096508f611e8556912f04bc1b640b3820602ca12cc2590a95075600c81d4880b0e3c1ca81fd07790e262028388912b0ac43eb489187960f82428c32b10a111061fd83a1111a1104403488d828e065a443c33511851d061fd88988df3221c3a086f8910f03b437c46fb89ee001c01f46f98df6038c37c474181d21d0243ec88710fa17bc1cc85f0875f0ebc1f3488787560e8c1ce85ec90fb0e9c1cf86d690d3029c05a4365843a0d92408c00f0075183e1e383c50c1d1f9608a80d88f4f163419a858a82fb05f40a4442b8da21adc16986d687a3092c23c433987a20ce4215473f879a0e74245472b849a0c1a0e3c023038d1c9e3f282fe88eb0bec3a2443d880210f43f541098212012404f847488e3004405280e301160354238803a8def041c15584988aaf09940df81ee8a0708742814555814a03fc06a41d58376082c14b81d483a30f140e8455184760efa29bc0030a6d15160698810815302a4051829a841f083c3d1453b83ea0cdc19a85448a5f000c290c3370a6d146e18b82d30e550ebe43e840a85cb00d40198761055e1da20fac51b03ea0b9401a8033072107d629782e5000614ec1d98557075e15441fd81f507960f141d38899112a13a21d7c2e5075e155c0fa83cb0ff204e429043af806a00cc1d742e583ea01ec03c83d683eb000c29d87270aae21a42aa839f05d2000c29d88690aaa0f34219803500621bdc2a883b505ca1cfc0fa87a68def000c29d88690aaa1bdc16dc50509960b6a434c03500660ecc1c947278e4e0fdc2aa47f98756062c1e3874e8e4f00cc01a839487ef0fdc44c84e10f661bda2a1c2a704b2150c16285568b27017c3fc429d8e4e164a047c11b011d08be117829c82c305841e1485f8202126242bc35310d210ba0c7c191031e020a352c3c1086e0e52238c471088d0b5e16b86a48eeb042406f47318e621dd4364471986221c620efc1df054521160ab8834838f01340e3417582ea05ec1e041138226037a0e3c1c700192026404865d05aa1992404c2d3101118ee2ec81470d65126605180b485af126416b863a907f1b9c3b9814d0ecd20d61e583c081e303c4067470d87de1c32415c24704b518ee31b863b05a618fa40ec67f066e19c240dc0a30202117240cc1c50019202616b865688c30fbc23042d18c22189c16886188173031405c80de8a2b000c28a440d87ea103205bc3f5016d1dd619b86be8dd71bac3ba814d0ed5201619880088dc7017c44d46a58d4a190a06bc32301ae0c321d7c3af0721053e0a7875b02a21b8a3fcc32f04c11fce21380f682a70c8c183414f829e054c37040098012230a3efc32910791e4e3c984f28fab0a1c40e47c3859a1a9a3dbc33d1089076e0ed82a28baf0c5c2eb46dd874e17a2269c4b70515095644e84d280b7016c12a4529862e16520e8c1d10db90e260a3838885130784152419b85060a22015c02b033614a23dac075069910363db840c85cb0ed417244bb887e12ea0fcc1f903950f8e0c583e28f3f21142074793896e0bfa3c6c3370d091e16253881a8f030cc41a94185830a0522145c29105151b0e148889082bf062c0af429588020a52352c64f05a218fa2a3c31706261b2224cc64105aa18ea121c2730486096a163c2c70932151c3c042c78d4a1b0c163478386221aba352c6a50d6a0b3c34446c385920b5434842c78d420b1c36147818d520b2c346477f87de20fa3bec1750ea7024c0c94751810201d40c947198666217c3d7432d866e0b3438c88c2854b0cb417782a48e9f21fc403430381a20c0a38dc2930e35106617a84188e2f0cd438b4739866a1faa398c33d066a1b0a397c72f0d920c542d7472f86220c642d4472d867a1b02395c80908191aae19a85070fdd184e358861506f217622cac613062218522c9c5930622) (q (ReplayFast.packedGroup 6 0x6740ab8835091500c632b80310cb501e627184b9095e1a2c34c83130522050438681cd00f2183a068c8c30c7a076c36f40a9858604a406780c906ce00ac3f94039825e03e40cd8388805300a4346863f0cc21a7420081a10522184405485050a0e12e401c8489033202c4068814281531ce43ef86a080731a3414886a30846108425c83eb039a01e2014c80709c2121c01480a907f60664058803902870b0c1c482bb058d02a616182d7002f005c0e14029900e13843d98259090e138c25784230842096c1fd8263034200a42768197027e0ef414286870c1614e42e883eb0152110c44681450286122c0e681d3039e041c34d83cb04da1294197843b0b260e4c042883d04ee0a32142c80709c21ecc14287390fbe1a22142c80709c60684211842107d60a440e684e10f66138c25c832f00f21ce41424079865e01e2142c83d0c19098e32d87390fbe197212dc4b90846108431b862f0c720fac0d08291065e073403c85f284b318f434c87390fbe1a7a0ecc71d0d3101de03b81d90b0d08ce461868d0d46198434e859100ee0f1427a41f5878a1c320edc637062618e20d7c1af0b0d076618d83150d0d071e1e983d5010506be2c882c90b1104d609a83708007000c21841ad800610420d5c003104906a600181da8337000c194418f80061fda0a8c003038d053e00187d2829b000c442403f800600fa086c003031d0426001810881f7000c0cd40ef80060762073c00302190366001887a819b000c41340c78006116205ac0030f89020e0018082814f000c142400d80060032046c0d9061501ee268869e80f3017c2c980fb04760c0a03bc31309ad01be197885a80a3055c1e04033866600cc0ca84b1095a039c269403381d603bc145403186261b7a017c0030e560032001c00305e611cc17a87e700060ba429781f4800b10d444f400380061454001851f000a07d4296838d0696145c169847305ce14641fc87dd10c90016195851500070014001853c802f0cc41c44003800604cc1f64003802e0014018802f00060a9c17b80ca8007001429b8017000a000c29581f507f613341f6811d0a360cc41604017800a005c29b82df0119005e17582a7000a07d416680030a42211a002c01705ce0b0c002832b00a200cc4234051802e0b9c195839103ea01ec03c8077069a0cdc0d3877a806b21bc256401786560e3400b8259006a00c4209800500f601dc4304033864214ea00bc02f00620334019802f107e06a43bc4005871a005c0028033005e20cc0a74005805e00cc00b8429035e157c195852d0a260014028813d06f601bc030825904c608d441f4051805e00cc00b8429035e157c01881ad0a260cac03b807b069a150c104803502720edc1bf80510ede053439b87150ec2028c08382e504d202d2028c02f0066005c21481af0abe144c195807700f60d34296811d04b207d43cd8233046a096c06c851104760c6418483550986131425c84e500a2152c3d7854c80a30a8c20440178a86144c2968429065609640638077065601ec1a68033005e0e840a8814d002e157c11a8770802f01dc195807b069a082403c806f00621fec0d5819302ba04e406c8733002e08d41db837f00a2029c39d405180ee03640288510814f00d43bb874704d2029a00bc0310f321cf41168016874300cc3a6808b006a1d8401887370eca0b943b48235045a152c134876b0ebe0e8400945438a260cac296807b00ee00bc06c834d061214ec37442598a860962289c0350062144c20942c1806a00c4160451386560b9c3cb45118a26110c2884705834614d22b8c1a30e4d0a560a38294828b05140cb452d806200bc09480c485e70bcc29642eb85d614b6018802f026603321c8c2f505ce152a031c06300750e36177847286570bc423942ff87960952068c05f065e0be4198842305fa0bfc11d80d10f921b8a151c3f907f614b20efc1a1034615c20edc1db111e0cac1518023001a077c09e420f8de6083c3d241db911e04dc0ed4185872206141c645d5804604f22b4c1a1034615a20edc1db001914fe2d1833d0b3d1046024853e875b215c1d68411074e1752168c88b05a1039636683350da5029e05382af016b22ac05a40178e961e1c3ab8707020a005a028c7550e0a03943a44017802e0394028449f87e20fcc35c43699172127a0f7c29703dd043e1b8810f06d11cce399810502021d0a399c73301fe1cd2407c3ef101d10c60258430912f01c403f828c904b20940db813111091e063c0884a91170b54169860c90d701f4435487190e203d243fc0f501fa0c8c0894871916600aa217c0a105190a7e177829e874b0cd421741d1874a0742434c2d30329025e04b881e90af0e8c208484d87aa0efa393c31b01a60a44393819e9033034c40c44fb810e13ea415c331016210f21b7c30906de0aea408c3a30752197c0d1858e824303fc090447181fe11c2048c11b01211fb612384788efb05344454555814223121c4c4350711058e0b1877c82cb05943f641db8656076a176c32b05d90c7e0438810860f038c2aa40df863e0c1a015c11101bd00a6014802a8fab0c8441546c3864e1f52294c34f0a51090e19082428d2f0c4c361468f8d1e0cdc34b4793915a0d8c0564121811204823a9c10510d1059e0b38752871f056c2358081071e0812342c33710ad08ae115835e85b7) (ReplayFast.packedGroup 6 0x2760e481f707c1025e16886af062a166a038c3c302d20efa030c07300c100e6006846b05c900be0ad80ea803b09241e14007800e025c038881e800f00bc00e800705c600e2003c00700ae00ba00bc1370019001e00e87e7005e04a4447802f002e02d400381b1036e0b7c21380f703ba044a003c88f002e074c447802f002e02d4003801d02ee0eec13180c502f6059c4384017802e223c017801d0252060406281b7116e0acc213802101ee003405c824702a5005e00e809d0fce005a04ec1b30baa04f401081770196066c00e87e7003a0ef404e40cb805e032c1de83b9072a20a4096887f1041032e20a810c805f00bc00e82e304b100be00e87e7005d02660ef84b30b0900be017888f01321ec4065818304ba0eec1be81650785032e3d882710f960b3c1468427012a098204cc099111e00bc00e820103fe060c00680b5026e0ef400b80cb029a0ad406281250262071c15183c081971bfc16f4099805e007404c888f02ee1fec0c1825d03921ec405a83bd002e0276202809d029900be4478185077600bc011813b026e005c10681b3003a069c0a881b110721bfa017c88f030a0eec00681d3057e00bc0658151803a069c3e6880b0361032e44781850776074c006802f002e08340a8801d05320f0c1f081650502229c40581b6805f00341dd802f019506ce3a8842e830b06141de837b016a06ae12481ca813b09fc0bd801d056a031404e8125111e020a0cdc751033608120c1c02305b105360c1814d043608543764173814605ca0c1c14d0f46085c37941818252033a0a6c7a10de208643d5401d83520072065c213002d02060408383070a1e3a040c76107021db2017c55505310076040814d05ae080c00e881f084e10d4036809b032a0bdc16387ab005e032c3d483a90e61053604082d7040608e421a82f7058e1e52075c8010781032e075879a8103020420a80cb029905a60c0815a829b033c04084150f7a0bda086c20d002d039e1e3858a8103060c04080cb9136049406540818866060c08681b30102223c09c87e30db60f041e1827b0355020608683b9086606cc0988081029a039c09b816905cb0f0c0b0c24900190436440809d024a043441483c0821b04e40b083c1077201341e9810c8307033c0c183bd05ee04e421a886c830710cc0c181b485bf069c0d840cb8176032a12dc1a304b5069e040889709b20a3204cc271085d01c603980710132069c0d842d78866080e04b8892830722a4062414d830604f4447800701020534101420f8022003c37a420d841a083a16ac6c5067a1b32109c2130f310b4618d83130b510b3e21786ff036d020604087fe828b051435683150b2d0b262fa83170bf107ae00d86e083b71b1c18a85aa826b076c09a41c183d607020e9c1d3016907760ee87d48583055c0ce42bf86421fb215dc3ef093d0aae1888352854b0ffc15542a3886e0e3a145c31109810a16081833e84c700340ff839484bf0c4418c85a483cf079c2ae81a50b6d096e149833d0a69096609980ce84870b9c15c41998e2e06620c8c7210321045e08d8117057d07c60f88641063215d2119c3ef07ea14020fac1f506961762106c463041a1bba109c6e504261e220fac31b062e158a0f8c31b0e49079e0d181a10ab5076e16782d50d4d07662948595062618720e9c1dd06f9016602c825e82830c640a04029826600a40da836d018e0dc20e7c1e7054906be121834c8337001c09e41998e5a1b1a0cac0710f6906463e186b0826b1a4c164868a814f029c09a808282f310d409986c2828b0c6c18985a482830cdc1f7814082870f2c20641419092129c1ec832c825f0cdc16680b682570eac2f540fd83461ce406987d081d71a3c19a833d0d21037619a88bc80f7038c0cf40178352005a014c4351141005e014801700f618fc330840101d501ee1d6807b002e00a406e83f501fa03ae07584950a16049e018842c81fb0b0c32b880905920c7432c834106dd037606e840f09c603c624780eb833a055c45f40dd8cbe195c2bf83c506361c3203dc3ad00520c8c03d82c3025203f400d80ce80f701dc0144017802e01ec33081a30b2101ee00b8811002e00a403d81a30b0e01dc16181af05a6163418e843506821c8a03dc0dd00f5005e00b86610342184402bc12910ed005e1d68029064603ac0d080770586005c09480fd01ee03c402b82d10c11015e02b881e81d7195c03d82c30592202432c812b068220dc0f8825306d501ee20784eb098e01e432e84230f0101e621a87e880ef1ee4018c3cb118100a601480310cc216440d1823280630eb4018802900ee230c03c80eb00f60fd403b83c5015101ee161868b0d32163c03d8819086a0cc4099887281d7197c068c3c5083101e603b807907f60344420840f09c6123c0cf83c503b1034644e865e806300a4408802900620b0c06e85690346161c0d7850f0b1a10d406840dd8586195c404857f059210d40d286590bfe03460998005036e05e40c8807f068622bc0934031805200c40d1879f0f7a1e9a018c02900620fec20484e3095e195c2bf865b032a03ac06e83bd0e9500c631781a30ae500a61d688c3005200c434686a30c7e198434e8401078a0c4c054c4f30f6612342168845033900c601480a9006101e631e81db03e900c646180d107f6102403c803107f6102407cc4e3091e)))) (q (q (ReplayFast.packedGroup 6 0x85c10d82110ebe1dac110876080db040c080806d0ed21cdc3b3821704221d7c2818760811b0234223406d820604043b4875d0e6e0acc048405381221d72011c09b0dc2025437e800f010a008c03688a5007601b43b0826b01421d6c0b7809b0dc2009c04a86fd0082027c3a68085088a014c22b80ff0e8901b605a876700da1da41ac82b1032901b6050875b02de026c3708027012a1bf4020809f0e9a0214136810300d902d6042809b012a1bf404f874d00461d7c370800f042e22d4223845100a620b43a24053888e114404d86e1012a1bf400780850eba014c07088888047008c04d809f019d008e011876104d602843ad816f01361b8401380950dfa010404f874d010a02d407e806d902a114403640fd813e1d34081876906b2065205ac09f0e9a02d408181010ed203de1598736816b008c3b0826b01421d6c0b7809b0dc2009c04a86fd0082021440a808d88a2025437e809f0e9a01b61c3871480470714036802280eb1c04003406f80de02340ae8070803b007405a406f82fa0c3c037885b0756151a037c17d011a01d420f842300de151c40383f509c6120409680dd908a057a046c07500ae076406e82c911820f2c04640f18766001a06ec601062e1812046c401084610b4078850480eb0c3c03a885b0f0501d60f88401053a049c0f8850709ca1d040fa405f8d06017c09c812f01ee1b3c32a85b50346034c03a86bb0802067c2498495097a142c41d823b10a901d607b86cf0caa219c07e86d480bf06a402f85b50f7a1b5418c862d034a195435d83f3000e10041e3807503c616d418c83f309f212f4451808d0d9d01d62f8818b10fa01d202fc7df00bd023619a8541011a1e1202fc6d50c5a195402f83c7000e1a0c0d080dd07e20fcc36b81cf0d75037620080dd0f7e1b3c198824b02a5017e36a831703521aea01ac05f0bd600d42b2831902f6178202fc5eb0bc20b140d485da806b17ac2f08337006a174c16588030a12131c3898356806b0a242ed8337006a017c14782c5062e22ec0e68877089e164c08e85e504760a2a0e3c08b09dd066e20f8421066e05040d5415787920e9c1f140df841e00ea06bc02d008a099422d4031833615f43ef86350062055c2fe40318062193c0e581cd038e066c2be8653049614c437183770caa213406f864303a218fc06b80fa81bf037c00341cb833615f412585930bfa055c31a41c784960084003419b81c2066a03fc0e100fd01d61e381a500ea0346422848280eb06940cb402183c61c041f083c3077e01d414180d104ba00841f24157800e17140d083c70062071c32983a707c6135424088bf02ae057a0e3c70101ed03e627184e109721ecc07c41c38716220a000c465093a0abc134800103d906d613a83d683671d84134876883570b3439441a78642216a0cdc321049611e2011c023001906161e3839f079a06120cbc3c7030b13741f141838ace068c2e74181874e159a0bec17d0bb20c4c2f1417d8622175a0b4c2f5000d017602e81aa82530fc41e2816880b704a402d416988060f3419b87848007212c46088bf07a2065408a800281ef212c12580f680e3092c038415584961f8414183e082a3071c1e040f781ee0efa02ac70300aa1b9a09fc00906ea04ba09ec24903ae07e2097c12900b621dc09e40d1848a09d4375409d8fe206d202ec1fb013900261d1815101a205540d18007027e017440384e10f66138c25c840706ea05a4004888701f20f2c1498291078205f420281a90cc500260d18423100e13ac263840700120f2c1e0817d080a19ac19b82cd06a500260038009025e0cc4121866a82d3054406881550346001c09f805d100e13843d984e9099e138c25c8169110e03e41e68291035206120b4c6310b92060433b415181a205540d187bd000e04fc02e8423100e13a426784e30972101c1ba81690ce6122c1e583bf078208ec0be84050e3605420b4c7bd0b96060c0c0867c82ab0554003813f00ba201c27087b309d2133c1ba819b02d20fd41d24169900e138424387b307ea101c2bb848b10060f2c0cb81690b39066e1fa83a50aee15840c085a682ab1ef4003813f00ba201c270848709d2133c1fa840706ea158c2bc81810b5a122c1e581c3032e05a429f405d8642204c15f800d00ba0794227413f8f7a034440384e5034e04fc0d281a302aa1aac30141558f7a181209fc421100e139409f86ab100e13a421f856b0ac2062c1f3413f900e13a423f84e30996101c1ba856d0ac606cc0c587f902aa0f2c09f8405033506de1e583be836715b42b183790b5903e6443808d03d103463de80d1036603e42c141b3883e201c274843f035f092c44883be81bf092c16e81e101be0f4408a81ae836321a434b80e310b1069e460884b0796201207cc0f9100d066e2d187b70b3d06162cc81a30ccd06061e68180830715e40d1863283030e6c1b9417b87fe1a1206ac0ff01a905de1d183ab0b7d05a609f840482cf11042fd408d8796154203fc24b11820c841f0828100fe0232065c10b017502e61e380b901960f14169861682cb051c33b415b8b9e0e9c34041518cda068c2cf414d878e0f142df41318e3e1ae2096c18b081504961cb837c8227097c0ed40cb878a032a086c6a90d5e151435a40f785020f82075c2fd0f5a0a4435340cb878e189205cc3c7078a18aa00ec46b0039) (q (ReplayFast.packedGroup 6 0x9c3af800b0e8a099c0de871100360a1425f84a90481006e153885c8017029407182fb09ce0d8c1834001803e003c00d82a700021b8400580130df61d82009c0ff003d002e11482370ec20aa43b34001803601940b58715004e1d7c00c80150ec6007c13380430016082401d8445006e1d8400982a900021d9c39b8235005a01143b5875b111e053c040403784121c54007822504e21d9c37b888f0e6e0114041400b806e006c15380270ebe00540058219114a1dac138820707160efa005c027006e006c153816b0ebe007c08e800f00821d8413884f70016020c02280c4808301940b580150ec6099c009837f036a0102022c0150ec6044423a806c8037019438a80270ebe006400a876300361cdc02286e10092012c0278761114a057a027c16b001e09c415a84f7001620bc3ae404b823a033a024c715004e1d7c00c80150ec6007c133820900761114225849d096a208c3b082250ece0d4443c4045802a1d8c013875f037a007c38a8045041208a411b876103de1d9a022c01b0e6e00b41b3875a805b003c0b6816f0eba1d643b6804b0ff9006e013875f0e2a007c42f80430dc200b437e801b0e2a028c00a876304ce082411480b30ec1010e3ec844b08d211ec0328715004e1d7c00c801f0206003c01b803b114a08241388122804f047401382310189009e02182310dc2013c3a280490222009c3b3805305f200aa013c08b004e00543b1801f04ce040c022800f06a205ec04d81c680a7014c3b08231009e1d1408e8069002a1d8c11886e10116009c00f8267020601aa034c1110092003c0b5808304ea1db40b781710eb61d743ac888902c621c2029c2b506c9013e370808b0e2a010c00a8763003e040c17d830708de11dc08f40438e2a03b4046401f8ed2007c00a8763008609943b0871102320adc05d404783aa1d7a021c75d003e04740678715003e1d9c027875f052e1da400780430eda023c06686fd00920d74052874480871c54027875f00321da408d800f0eca09cc06c8759023a05c402980c70092011c3a280f5064a1bf4286804280a708e43ad83dd0ed5013e3b280a10ed2046c007876504e603643ac801f0ece00543b180450e2a022c027821101221d843b683650a0605c4153881b0e6d013e38a876504ae1bf40768152803f1d943b4801f001e09cc06d4041879e1db2011c089011607ac37e401f803e1d8400a87630e2a08240558023054e0acc2ab804f0e6d008e00a8763003e1d84132875f0eca08dc11a86e100a61daa00fc00f0eca09f41ac82250519005600a8765003e089403488950ed1007e00f86fd00821d3438a80ed0eca02d43af8019002a008c04f86e080d301043a68765002a032406a846708a2049a027c7db10bd01060568015018603f4153804f008202d43af80150e2a003c3708087020203a43a2806904ee072415882b5035a1da439b816b01aa028c08387d908ba112c13687f50eda08ac3b540698dc20a9c05a875f002a1c543b088a501be111424e8465104601a40d9849901ed040637080870e2a02d43af80190202027e452809e820303f438a80b50ebe006408a801481fb02d400a80c301fa08243eb88a481fb005405a871501fa1d1407480c30dc21d7c00c809e81fb010400a8715017e1cdc05182790ed2041c3b2810902d603243b081b3055e03f422e40c9847605f43eb40b383da0abc2368497104502b637e801f84a61d9200ac765002a094c37e4015802a1d3408287690eca1d9c06481190201005611d810b0ece1c5400a81c9003e1d7c14b876504521f1c05980bd054e1cdc3ba8745015a13c43a9401f801e007a00ac015016a1d7a00ac7610ece02f439b820b0ec206ec38a8297002a0ab40bf88b100d205ca0bfc297002a0da2082c715002a1d9c044810301da0d4440b40b38e2a1d9c007824f0ebe0a5c13b87d7020a1da4146834f06c202cc3a6410585f21c5415b83050e6e1d14082879281fb021c07e417d844a08a4085c76302fa1d92036c71502160444036874c82fb1d9c37087150022094c128824f0dfa1d7c10b809f01da1d3436d875c82f71c54008826f04e21d8c3b082110552057e11e803a82a71d940508715002a027a090c0bd0e6d0456158876909fa035638a82a7056a226439b40ab845a1d92016c715014603b400a80ab10bd008e38a823b049e094c093875f0dfa114c22a845100820224234847d00461d1401680c104461cdc153885e80471c5416180a50242035438c8753004500b638a802d022a0c141a482a7056604b642f8736805b1d840168715001e1da40d9810301fe205424c816b0e6e04440c741278e2a094c1c386fc8203003c0c781010eba05fc1e04101830e1d72064c11d0586032207fc2a9055e008c3b340fd81861b8205ac24f0ec9028611886e0813f0c7c04384fe813705ac04140538ec2022c009805301010256370803d063e157c3fd86fc811b095c37e4085842208f418f406d88e21d12007c00f0ec9008e0608736801f0214050809501361d6c37e86e1001e008c3b6808d007613ec048877d107e01b411788a480db008c3b680a10eb6026c37080950dfa023427d877d001e021401d8091107e027c3a6806d041202d40e1838b06be1da415382b50f6206e439b876304ce08fc38a84ab08d2126205ac0910ece082410f82b10ebe070c10c876a8123) (ReplayFast.packedGroup 6 0x34002801f0b8d003609c800d034216e4002801f85a6210c27584c709c21ecc01e8853001100361fa8139000e00141a7806f03c60494407880700e20f1c0068008800704fc070800303ce068c09c85cc800700141a7806f027e000c2e685c702720b4c23083c70b6d000e09f8003003e01d42ed401f800a0d3c037813f05a600a428e8007003e11842f0802f029900a603a8002803b212c0044003800a0d3c037813f0e7e17b42ee800307ea0b4c0734005800e007409c888f01de049401485bd078e06a40378005083100a621a813310d90076003813f02f217aa002c1a10035000e09c85c08003001c2f78003003a0b9c329800103fa0014072843d01620af2002c00705ce10d40998005022e027200ec00305aa002434081a90d7215c409785b2800700743628681025e16cc00180070ab210d418e82f10051000e00186d2803b194c2f78001000e0b9c15c882b0efd0006000805e80330c840044013911e0072006c5b9001a16f2004c007006204bc00440118f7a01ba004c03500121ef439780190d9a0fc42f480110026188c1e486dd0075004e00480190d9a0f1400487bd0e5e1b2400881a90d5e00cc00986be806700242a78007005f04f400b4023886a008a00cc1390012004400380190c4617a401980970d5e0fcc0c2870100bd006643180068013001c004802f00860fd4008880d078a0f1c30f87010c420a542fb4009805e010c00885bb078e106400480470bca0064003402f8012012409d8043000e070438081e300de00bc03083988093044c4338144808704e400880090c8e19d42f28441000e1b2c02483cb0086124424a84e50912142c42187eb05860a9419882b90d7901261d5848a803304e42dd83c700321c042f34031827600c401040118096068c2e480490cf2004407881650c61012602581a30092002433a404b8092169402580090b51012e2b0801101e215dc0a385a6809304e4024856b0346180a024c1a1034a1602023c3dd07be08ca022c1910261010e028819c80830bfc1df403d866a0aaa011c10f0045004607880108077062c0688196806f0fc4212403582d2105a018c04d02c1000e0188035066e000c01e81a7006e14143f5803a807b03c4001403b8ca20fc41e2825b0c9100de018803503460c6425c802d0a8a1b2a001c035054e0d3c001833707fe213c0d1801f063212e401685450d9900c601a81a3003e0c641bf878d025214142848007091e12bc25c84c70a8a00c401b829f0d7100de03f82ed0d5900d60038863000e1c040f181a3003e0a9c1a7805f0f1a1414284848f095e12e4263803102aa0434019c2ef10a1007e18c8337003e06aa018c1a306320cdc162828f053601ec1aa402d87e2137a015c3131061009e1e9835a804b0c4c0194023886a029a00fc2cd0281006e00d867f003e04fc33d401f800e14cc00f867d076203bc1be401f8b960a54319401b81e219f42e586330003052c0004019879a0e743a740158062192a009c3ff066e0fcc3df400d852203e2000c1470001002e1e2800b001a19141e2812f0f7a15ec0cd864c801b04d40bc8190801704bc00983c5083e10840038179032200d41d58741002a138c24784af0016066c2a481370cde0b04172400b800e05e40c884070016154c36088bb039a04dc02e800c802b0f1420f85a10b560cdc0d54013878a0f1c20383f502ee053429185270a4a201c27087b3025e15bc00387bd0412189405c83390336186c173879d076e0dfc0fe878b03e61284009877307b606240c680b70676116a009c1750ea221ac0c986f901260152007c641001e18ec008c14b0001003e078800b80161ac409f86b48017002c09c86148017002c0d086648017002c00786b507561762007c5d9073e03c4359400b878e01bc0058439000e19041f783f10d6a1ac4078814b076a18ec36c400b8bb2001c320815d09ca13243a086b501e21acc31d814b0c260ed400c841a8003003c00580010ebe08743b24001801e082438a80130dc2004400580010e9a1d941138015088e0c7c01e80950dfa03cc2af40158e2a00643b3829700261b8400a8763037a003c008820911710066007800b044a1d92007c765001e002c138800109b61d32009c76500021d34061823100021d3409087670ebe002c1148715052e006405180010e9a02bc22f84650dee1f3c3b4400b8eca004c000874d001600543b18761037e1c5405e86e1017e00443b3808504221bf403382570936011a009c2a700021d34065800b8ec200043a687370016004c15680c30ecd004e00a87630ec2004c00d8556802700543b181bf04ca1c3a005c7370ec200543b187150dc20044009801b0016155a00dc7150e6e028c00a87630ec206fc13282090eca006c3b481ed0e16119a00dc0010f9e1d32009c7370ec20a9c15782ad0ed21d9c3b2800105421d32005c4a3092e1f642268063093100063b2801f020600543b18715004e1d7c00c80010016004c1048237044a1b843b0808b0076112406b401380160004013801f020600543b18715004a1d8401180d7002611a400d4025804a002a009c0010e2a009c3af8019003e040c00a87630046035c25084490076155c00986e0804b003c13880248037229406080ff0259002e00a8763004e1d7c00f87150ece002c3a2801b05f200ac388401b8ece1c5400a8763003e))) (q (ReplayFast.packedGroup 5 0x1a004c00300b6223c01c4007800a004400183fd000e0e7c14a8029009206841f98196800f00140088003008a008c00581a100d9001601883f30022001c0018045004e00f4029803b009e009c001803d00621ef400d818b025e001c02287010042011c02f823b0a8212ec43a4003800604e415d400380ae000c3de804508020fa400a8043002600cc03787048007001411d81b700ae04e40008003008a095428083a700b90016007800500a2006402b8003000e223c09c806b00020054012801b001a018400b87910fca0022006c06f003a0b6c006805e804b01140d1803e801f001402b8045027201ac000805500261004020400580ae001c0078179000a012c19a8541097a14243f58012801f015c3de8003008a00940078031066a068c3e0802a804b011402c81a3003600940268007111e00ba02cc04509e6019c25b80d300d1014e0138053073e1c0402f403f880202a200ec01d00c6019400c80fb00d6007402c803e808f01ac0104045878a000409c8045078a00041e38047000e1c04010805f04761a54035406f86620cd400e404580de0f1c3de804480df0f1409c800080db0fcc280402b80560c04069800480d3006c2a0803080cf0c4c384400980d2002201fc06500ce00fa004c30d001101ae125800880d309340044067868a0022032c3470011018e1a08008804b0b1420e802480a301e400440038352014403c81a900dd00060018000802b000c00a40618006207202fc00300bd0176001818280ab000c0c040538006056a028c003012d013e0018098809b000c338404b800616ba024c0030c85011e0018618808b000c31340438006193a01ec0030c0d00ce00186348063000c3344029800617f2013c0030b9d008e00185c2803f000c2e24013800615f2005c0030bbd00162cd8003800604e40024003803e004c0058003027e059c314401f87ea000c1d583c703160eba002c12f000e00c400183f7001604fc00287bd0da100160d4834f027e002c2d884070d6e10ac00280090016101c43e8076801701d409f8007080e0a7c00587bd008a210c27184b9003e050c1df401f80de08ec1258009033203aa005c007004e223c00581fd0d4a0f5400f8287064e0b84011401f801601d409f800703fa1a941e5829f0006007c01482d30256122a014c13f0ff2185a00fc00b000e07f40a186a48017001c00581fd001a05243dd400b8f7a01d409f8007053e101c022884309c21ecc3f78075027e001c14f87bd080e011442184e9087e000c0cc83ab001606ba006c88f00e601f40ac8150800b0b4c42184eb098e138c25c84af0361000e0d4813f000600140978564800b) (q (ReplayFast.packedGroup 1 0x6a40018009009e00440038001005a00dc26a8485000a00a400f80dd02ad001600280030012013c00880070576011401f4007800e01d402f4007879a) (ReplayFast.packedGroup 0 0x6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13383 : (runProg 6 (evenMask 217) (s13383,get4 s13383 0) p13383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h31 h40 h56 h63 h64 h74 h76 h84 h90 h94 h96 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s13383 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1808,(R u63 (R u57 Z3031 57) 63),(R Z5225 u93 93)⟩,⟨(R u71 Z332 71),(R u71 Z2023 71),Z3528,(R Z5575 u93 93)⟩,⟨(R u7 Z710 7),(R Z2319 u61 61),Z3880,(R (R (R Z6996 u28 28) u40 40) u92 92)⟩,⟨(R u71 Z1171 71),Z2619,(R Z4971 u93 93),(R (R (R Z7743 u28 28) u40 40) u92 92)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1847,(R u62 Z3192 62),Z5287⟩,⟨(R u71 Z370 71),(R (R (R Z2185 u74 74) u105 105) u122 122),Z3645,Z5691⟩,⟨(R Z780 u12 12),(R u126 (R u102 Z2382 102) 126),Z4226,(R (R Z7153 u40 40) u74 74)⟩,⟨(R u62 Z1509 62),Z2675,Z5023,(R Z7808 u40 40)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1897 u53 53),Z3339,(R Z5466 u91 91)⟩,⟨(R u76 Z581 76),(R (R Z2241 u105 105) u123 123),Z3758,Z5796⟩,⟨Z918,Z2428,Z4562,(R (R Z7297 u28 28) u92 92)⟩,⟨(R u1 Z1674 1),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z5068 u84 84),(R u1 Z1674 1)⟩⟩,⟨⟨Z294,(R (R u102 Z1975 102) u118 118),Z3413,(R Z5530 u93 93)⟩,⟨Z652,Z2273,Z3858,(R (R Z6808 u28 28) u92 92)⟩,⟨(R u82 Z1103 82),Z2495,(R Z4913 u84 84),(R (R Z7590 u28 28) u92 92)⟩,⟨(R u102 Z1749 102),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z5159 u84 84),(R u102 Z1749 102)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1818,(R Z3092 u64 64),Z5248⟩,⟨(R u7 Z336 7),(R u102 Z2069 102),Z3575,Z5665⟩,⟨(R u71 Z733 71),(R (R Z2344 u105 105) u125 125),Z3885,(R Z7045 u74 74)⟩,⟨(R u56 Z1189 56),Z2635,Z4993,(R (R (R Z7749 u28 28) u40 40) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1851,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z5298⟩,⟨(R u1 Z402 1),Z2194,Z3663,Z5759⟩,⟨(R u96 (R u76 Z796 76) 96),(R u126 Z2390 126),(R Z4321 u91 91),(R (R Z7164 u40 40) u74 74)⟩,⟨(R u96 Z1640 96),(R u56 Z2683 56),Z5034,(R Z7843 u40 40)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u117 (R u102 Z1903 102) 117),Z3353,(R Z5483 u91 91)⟩,⟨(R (R u76 (R Z595 u74 74) 76) u92 92),Z2245,Z3763,Z5821⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z2449,Z4600,(R (R Z7359 u28 28) u92 92)⟩,⟨(R u65 Z1698 65),(R u62 Z2790 62),(R (R Z5107 u84 84) u93 93),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1995 7),Z3425,(R Z5549 u93 93)⟩,⟨Z657,(R u76 Z2278 76),Z3862,(R (R Z6845 u28 28) u92 92)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2501,Z4925,(R (R Z7594 u28 28) u92 92)⟩,⟨Z1754,(R u57 Z2940 57),(R Z5170 u84 84),Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1827,Z3114,Z5256⟩,⟨(R u71 Z362 71),(R u57 Z2089 57),Z3593,Z5673⟩,⟨(R u71 Z742 71),(R u62 Z2351 62),(R Z4062 u91 91),(R (R (R Z7072 u28 28) u74 74) u92 92)⟩,⟨(R u96 Z1222 96),(R (R Z2663 u113 113) u123 123),Z5000,(R (R Z7756 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1857,(R u126 Z3302 126),(R (R Z5423 u91 91) u93 93)⟩,⟨Z493,Z2220,Z3710,Z5768⟩,⟨(R u96 (R u76 Z801 76) 96),Z2401,(R Z4364 u91 91),(R Z7170 u74 74)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2695,Z5042,(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩⟩,⟨⟨Z268,(R u102 Z1952 102),Z3373,(R Z5494 u91 91)⟩,⟨Z599,Z2253,Z3823,Z5838⟩,⟨Z980,Z2461,Z4650,(R (R Z7445 u28 28) u92 92)⟩,⟨Z1726,(R u63 (R u56 Z2833 56) 63),(R Z5130 u84 84),Z1726⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2010 71),Z3443,(R Z5557 u93 93)⟩,⟨Z680,(R u76 Z2286 76),Z3868,(R Z6874 u40 40)⟩,⟨(R u7 Z1145 7),Z2506,Z4935,(R (R (R Z7692 u28 28) u40 40) u92 92)⟩,⟨Z1788,(R u62 (R u57 Z2970 57) 62),(R Z5185 u84 84),Z1788⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1834,(R (R (R Z3121 u92 92) u122 122) u123 123),Z5275⟩,⟨(R u71 Z366 71),Z2157,Z3620,Z5681⟩,⟨(R u71 Z749 71),(R u62 Z2364 62),(R Z4154 u84 84),(R (R (R Z7130 u28 28) u74 74) u92 92)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u31 31),(R u56 Z2667 56),Z5016,(R (R (R Z7761 u28 28) u40 40) u92 92)⟩⟩,⟨⟨(R Z162 u12 12),Z1863,Z3321,(R Z5446 u91 91)⟩,⟨(R u76 Z526 76),(R (R Z2236 u105 105) u123 123),Z3735,Z5777⟩,⟨(R u90 (R u82 Z908 82) 90),(R u63 Z2409 63),Z4483,(R (R Z7249 u28 28) u92 92)⟩,⟨Z1659,(R (R Z2715 u84 84) u120 120),(R Z5063 u84 84),Z1659⟩⟩,⟨⟨(R u102 Z289 102),(R u102 Z1968 102),Z3384,(R Z5523 u93 93)⟩,⟨(R (R Z646 u73 73) u93 93),(R Z2264 u12 12),Z3829,Z6441⟩,⟨(R u117 Z1053 117),Z2485,Z4688,(R (R Z7568 u28 28) u92 92)⟩,⟨Z1741,(R u56 Z2879 56),(R Z5150 u84 84),Z1741⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z2018 71),Z3470,(R Z5564 u93 93)⟩,⟨(R Z702 u94 94),Z2295,Z3876,(R (R Z6922 u28 28) u92 92)⟩,⟨(R u71 Z1163 71),(R Z2582 u18 18),(R Z4959 u91 91),(R (R (R Z7737 u28 28) u31 31) u92 92)⟩,⟨Z1793,(R u57 Z3021 57),(R Z5215 u91 91),Z1793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1813,(R u57 Z3032 57),(R Z5227 u93 93)⟩,⟨(R u71 Z333 71),(R u102 Z2057 102),Z3531,(R Z5579 u93 93)⟩,⟨(R u7 Z714 7),(R Z2320 u61 61),Z3881,(R (R Z6997 u28 28) u92 92)⟩,⟨(R u71 Z1172 71),Z2620,(R Z4972 u93 93),(R (R Z7744 u28 28) u92 92)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),Z1848,(R u62 Z3193 62),Z5290⟩,⟨(R u1 Z389 1),(R (R (R Z2187 u74 74) u105 105) u122 122),Z3647,Z5696⟩,⟨(R (R Z783 u12 12) u32 32),(R u126 Z2384 126),Z4229,(R Z7155 u74 74)⟩,⟨(R u62 Z1510 62),(R u56 Z2677 56),Z5029,(R Z7810 u40 40)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u102 Z1899 102),Z3341,(R Z5471 u91 91)⟩,⟨(R u76 Z590 76),Z2242,Z3759,Z5800⟩,⟨Z919,Z2434,Z4582,(R Z7298 u31 31)⟩,⟨(R u1 Z1675 1),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z5071 u84 84),(R u1 Z1675 1)⟩⟩,⟨⟨(R u7 Z304 7),(R (R u102 Z1976 102) u118 118),Z3415,(R Z5542 u93 93)⟩,⟨Z653,(R u76 Z2275 76),Z3859,(R (R Z6829 u28 28) u92 92)⟩,⟨Z1105,Z2497,(R Z4914 u84 84),(R (R Z7591 u28 28) u92 92)⟩,⟨(R u102 Z1750 102),(R (R u56 Z2900 56) u64 64),(R Z5165 u84 84),(R u102 Z1750 102)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1820,(R (R Z3093 u28 28) u64 64),Z5250⟩,⟨(R u7 Z339 7),Z2074,Z3579,Z5666⟩,⟨(R u71 Z736 71),(R Z2345 u125 125),Z3886,(R Z7050 u74 74)⟩,⟨(R u56 Z1195 56),Z2645,Z4994,(R (R Z7750 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1852,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5301⟩,⟨(R (R Z461 u12 12) u26 26),Z2196,Z3665,Z5761⟩,⟨(R u76 Z797 76),(R u126 (R u102 Z2391 102) 126),(R Z4322 u91 91),(R (R Z7165 u40 40) u74 74)⟩,⟨(R u96 Z1641 96),(R u56 Z2684 56),Z5036,(R Z7844 u40 40)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u117 (R u102 Z1905 102) 117),Z3355,(R Z5486 u91 91)⟩,⟨(R (R u76 (R Z596 u74 74) 76) u92 92),Z2247,Z3776,Z5823⟩,⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z2451 u127 127),Z4614,(R (R Z7360 u28 28) u92 92)⟩,⟨(R (R Z1706 u105 105) u113 113),Z2825,(R (R Z5108 u84 84) u93 93),(R (R Z1706 u105 105) u113 113)⟩⟩,⟨⟨(R u7 Z317 7),(R u7 Z1996 7),Z3427,(R Z5551 u93 93)⟩,⟨Z658,(R u76 Z2281 76),Z3863,(R (R Z6846 u28 28) u92 92)⟩,⟨Z1129,Z2502,Z4929,(R (R Z7595 u28 28) u92 92)⟩,⟨(R u102 Z1755 102),(R u57 Z2945 57),(R Z5172 u84 84),(R u102 Z1755 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1828,(R (R Z3118 u122 122) u123 123),Z5269⟩,⟨(R u71 Z363 71),(R u57 Z2095 57),Z3595,Z5674⟩,⟨(R u71 Z745 71),(R u62 Z2354 62),Z4114,(R Z7079 u74 74)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2664 u123 123),Z5013,(R (R Z7757 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1858,(R u126 (R u96 Z3303 96) 126),(R (R Z5424 u91 91) u93 93)⟩,⟨(R Z514 u12 12),Z2222,Z3725,Z5769⟩,⟨(R u96 (R u76 Z803 76) 96),Z2402,(R Z4396 u93 93),(R Z7179 u31 31)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2700,Z5045,(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩⟩,⟨⟨(R Z269 u38 38),(R u102 Z1954 102),Z3375,(R Z5497 u91 91)⟩,⟨Z609,Z2254,Z3826,Z5841⟩,⟨Z989,(R (R Z2475 u40 40) u64 64),Z4652,(R (R (R Z7448 u28 28) u40 40) u92 92)⟩,⟨Z1732,(R u117 Z2863 117),(R Z5132 u84 84),Z1732⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2012 71),Z3445,(R Z5559 u93 93)⟩,⟨Z693,(R u76 Z2287 76),Z3873,(R Z6876 u40 40)⟩,⟨(R u7 Z1148 7),(R u57 Z2509 57),(R Z4954 u91 91),(R (R Z7693 u28 28) u92 92)⟩,⟨Z1790,(R u62 (R u57 Z2971 57) 62),(R Z5210 u91 91),Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1838,(R (R Z3123 u92 92) u122 122),Z5279⟩,⟨(R u71 Z367 71),Z2159,Z3633,Z5682⟩,⟨(R u71 Z751 71),(R u62 Z2367 62),(R Z4162 u84 84),(R (R (R (R Z7132 u28 28) u40 40) u74 74) u92 92)⟩,⟨(R (R Z1367 u25 25) u31 31),Z2670,Z5019,(R (R Z7763 u28 28) u92 92)⟩⟩,⟨⟨(R Z163 u12 12),Z1871,Z3324,(R Z5447 u91 91)⟩,⟨(R (R Z545 u73 73) u91 91),(R (R Z2238 u105 105) u123 123),Z3738,Z5781⟩,⟨(R u90 (R u82 Z910 82) 90),(R u63 Z2411 63),Z4486,(R (R (R Z7252 u28 28) u40 40) u92 92)⟩,⟨(R u1 Z1663 1),(R (R Z2717 u84 84) u120 120),(R Z5065 u84 84),(R u1 Z1663 1)⟩⟩,⟨⟨(R u102 Z291 102),(R (R u102 Z1971 102) u118 118),Z3385,(R Z5524 u93 93)⟩,⟨(R Z647 u73 73),Z2269,Z3830,(R (R Z6537 u28 28) u92 92)⟩,⟨(R (R Z1070 u81 81) u93 93),Z2487,(R Z4904 u84 84),(R (R Z7578 u28 28) u92 92)⟩,⟨(R u102 Z1743 102),(R u56 Z2882 56),(R Z5151 u84 84),(R u102 Z1743 102)⟩⟩,⟨⟨(R u71 Z329 71),(R u71 Z2019 71),Z3471,(R Z5566 u93 93)⟩,⟨(R (R Z703 u74 74) u94 94),Z2310,Z3877,(R (R Z6936 u28 28) u92 92)⟩,⟨(R u71 Z1165 71),(R u82 Z2602 82),(R Z4960 u91 91),(R (R (R Z7738 u28 28) u31 31) u92 92)⟩,⟨Z1794,(R u57 Z3022 57),(R Z5216 u91 91),Z1794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1814,(R u57 Z3033 57),(R Z5228 u93 93)⟩,⟨Z334,Z2061,Z3534,Z5663⟩,⟨(R u7 Z716 7),Z2336,Z3882,(R (R Z6998 u28 28) u92 92)⟩,⟨(R u71 Z1174 71),Z2623,(R Z4977 u93 93),(R (R Z7745 u28 28) u92 92)⟩⟩,⟨⟨Z88,Z1849,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5292⟩,⟨(R u1 Z392 1),(R (R Z2188 u74 74) u122 122),Z3651,Z5754⟩,⟨(R u96 (R u76 Z790 76) 96),(R u126 Z2386 126),Z4231,(R Z7160 u74 74)⟩,⟨(R u62 Z1520 62),(R u56 Z2678 56),Z5030,(R Z7825 u40 40)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u117 (R u102 Z1900 102) 117),Z3351,(R Z5475 u91 91)⟩,⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z2243,Z3760,Z5805⟩,⟨Z922,Z2438,Z4590,(R (R Z7322 u28 28) u92 92)⟩,⟨(R u65 Z1689 65),(R u62 (R u56 Z2783 56) 62),(R (R Z5100 u84 84) u91 91),(R u65 Z1689 65)⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1990 7),Z3422,(R Z5544 u93 93)⟩,⟨Z654,Z2276,Z3860,(R (R (R Z6843 u28 28) u40 40) u92 92)⟩,⟨(R u82 Z1108 82),Z2498,(R Z4915 u84 84),(R (R (R Z7592 u28 28) u40 40) u92 92)⟩,⟨(R u102 Z1751 102),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z5166 u84 84),(R u102 Z1751 102)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z1821,(R (R Z3094 u28 28) u64 64),Z5251⟩,⟨(R u7 Z340 7),(R Z2081 u120 120),Z3589,Z5670⟩,⟨(R u71 Z739 71),(R (R Z2346 u105 105) u125 125),Z3898,(R (R (R Z7058 u28 28) u74 74) u92 92)⟩,⟨(R u56 Z1201 56),(R (R Z2660 u113 113) u123 123),Z4995,(R (R Z7752 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1855,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z5305⟩,⟨(R Z462 u12 12),Z2198,Z3707,Z5762⟩,⟨(R u96 Z798 96),(R u126 Z2393 126),(R Z4334 u91 91),(R Z7167 u74 74)⟩,⟨(R u96 Z1642 96),(R u56 Z2685 56),Z5037,(R u96 Z1642 96)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u117 Z1914 117),Z3359,(R Z5488 u91 91)⟩,⟨(R (R u76 Z597 76) u92 92),Z2248,Z3778,Z5826⟩,⟨Z976,(R Z2452 u127 127),Z4642,(R (R Z7413 u28 28) u92 92)⟩,⟨Z1712,(R u63 (R u56 Z2830 56) 63),(R (R Z5109 u84 84) u93 93),Z1712⟩⟩,⟨⟨(R u71 Z318 71),(R u7 Z1997 7),Z3430,(R Z5552 u93 93)⟩,⟨Z663,Z2282,Z3864,(R Z6858 u40 40)⟩,⟨(R u7 Z1132 7),Z2503,Z4930,(R (R Z7596 u28 28) u92 92)⟩,⟨Z1762,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z5178 u84 84),Z1762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1832,(R (R (R Z3119 u92 92) u122 122) u123 123),Z5270⟩,⟨(R u71 Z364 71),Z2136,Z3596,Z5678⟩,⟨(R u71 Z746 71),(R u62 Z2358 62),(R Z4142 u84 84),(R (R (R Z7097 u28 28) u74 74) u92 92)⟩,⟨Z1361,(R (R Z2665 u113 113) u123 123),Z5014,(R (R (R Z7759 u28 28) u40 40) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1861,(R u126 (R u96 Z3306 96) 126),(R (R Z5429 u91 91) u93 93)⟩,⟨(R Z515 u12 12),Z2224,Z3729,Z5772⟩,⟨(R u96 Z804 96),(R u63 Z2404 63),Z4474,(R Z7193 u31 31)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2706,Z5049,(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩⟩,⟨⟨(R Z270 u38 38),(R u102 Z1961 102),Z3376,(R Z5501 u91 91)⟩,⟨Z621,Z2256,Z3827,Z5845⟩,⟨(R (R Z992 u18 18) u28 28),(R Z2477 u64 64),Z4654,(R (R Z7450 u28 28) u92 92)⟩,⟨(R Z1734 u38 38),(R u117 Z2864 117),(R Z5136 u84 84),(R Z1734 u38 38)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2013 71),Z3446,(R Z5560 u93 93)⟩,⟨(R (R Z699 u74 74) u94 94),(R u76 Z2288 76),Z3874,(R (R (R Z6891 u28 28) u74 74) u92 92)⟩,⟨(R u71 Z1158 71),Z2560,(R Z4956 u91 91),(R (R Z7695 u28 28) u92 92)⟩,⟨Z1791,(R u63 (R u57 Z3019 57) 63),(R Z5212 u91 91),Z1791⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z1845,(R u62 Z3190 62),Z5285⟩,⟨(R u71 Z368 71),Z2173,Z3642,Z5685⟩,⟨Z758,(R u126 Z2377 126),(R Z4168 u84 84),(R (R Z7147 u40 40) u74 74)⟩,⟨(R (R (R Z1469 u25 25) u31 31) u61 61),(R u56 Z2671 56),Z5021,(R (R Z7764 u28 28) u92 92)⟩⟩,⟨⟨(R Z165 u12 12),(R Z1893 u38 38),Z3333,(R Z5448 u91 91)⟩,⟨(R u76 Z577 76),(R (R Z2239 u105 105) u123 123),Z3739,Z5790⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R u63 Z2413 63),Z4506,(R (R Z7255 u28 28) u92 92)⟩,⟨(R u1 Z1666 1),(R (R Z2718 u84 84) u120 120),(R Z5066 u84 84),(R u1 Z1666 1)⟩⟩,⟨⟨(R u102 Z292 102),(R (R u102 Z1973 102) u118 118),Z3386,(R Z5525 u93 93)⟩,⟨(R (R Z650 u73 73) u93 93),Z2270,Z3833,(R (R (R Z6738 u28 28) u74 74) u92 92)⟩,⟨Z1076,Z2489,(R (R Z4907 u84 84) u93 93),(R (R (R Z7588 u28 28) u31 31) u92 92)⟩,⟨(R u102 Z1744 102),(R u56 Z2885 56),(R Z5152 u84 84),(R u102 Z1744 102)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z2021 71),Z3472,(R Z5567 u93 93)⟩,⟨(R (R Z704 u74 74) u94 94),(R Z2316 u61 61),Z3878,(R (R Z6961 u28 28) u92 92)⟩,⟨(R u71 Z1167 71),(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z4964 u91 91),(R (R (R Z7739 u28 28) u31 31) u92 92)⟩,⟨Z1799,(R u63 (R u57 Z3029 57) 63),(R Z5220 u91 91),Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1816,Z3071,(R Z5233 u93 93)⟩,⟨(R u7 Z335 7),(R u102 Z2067 102),Z3572,Z5664⟩,⟨(R u7 Z723 7),(R (R Z2342 u105 105) u125 125),Z3883,(R (R Z6999 u28 28) u92 92)⟩,⟨(R u71 Z1175 71),Z2632,Z4992,(R (R Z7746 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1850,(R u126 Z3202 126),Z5296⟩,⟨(R u1 Z398 1),Z2189,Z3661,Z5755⟩,⟨(R u76 Z791 76),(R u126 (R u102 Z2388 102) 126),Z4232,(R (R Z7163 u40 40) u74 74)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R u56 Z2679 56),Z5031,Z7832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u102 Z1902 102),Z3352,(R Z5482 u91 91)⟩,⟨(R u76 (R Z594 u74 74) 76),Z2244,Z3762,Z5817⟩,⟨Z926,Z2440,Z4594,(R (R (R Z7353 u28 28) u31 31) u92 92)⟩,⟨(R u65 Z1692 65),(R u62 (R u56 Z2787 56) 62),(R (R Z5105 u84 84) u93 93),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1992 7),Z3424,(R Z5546 u93 93)⟩,⟨Z655,(R u76 Z2277 76),Z3861,(R (R Z6844 u28 28) u92 92)⟩,⟨(R u82 Z1114 82),Z2500,(R Z4919 u84 84),(R (R Z7593 u28 28) u92 92)⟩,⟨Z1752,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z5167 u84 84),Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1822,(R (R Z3097 u28 28) u64 64),Z5252⟩,⟨(R u71 Z361 71),(R u57 Z2086 57),Z3591,Z5672⟩,⟨(R u71 Z740 71),Z2348,Z3939,(R Z7065 u74 74)⟩,⟨(R u96 Z1210 96),(R (R Z2661 u113 113) u123 123),Z4996,(R (R Z7753 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1856,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5419 u91 91) u93 93)⟩,⟨(R (R Z464 u12 12) u26 26),Z2207,Z3708,Z5766⟩,⟨(R u96 Z800 96),(R u126 (R u102 Z2394 102) 126),(R Z4342 u91 91),(R Z7168 u74 74)⟩,⟨(R u96 Z1652 96),Z2694,Z5040,(R u96 Z1652 96)⟩⟩,⟨⟨Z247,(R u102 Z1951 102),Z3372,(R Z5492 u91 91)⟩,⟨(R (R u76 (R Z598 u74 74) 76) u92 92),Z2250,Z3789,Z5830⟩,⟨Z977,Z2454,Z4644,(R (R Z7434 u28 28) u92 92)⟩,⟨Z1720,(R u56 Z2832 56),(R (R Z5113 u84 84) u93 93),Z1720⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z2007 71),Z3441,(R Z5553 u93 93)⟩,⟨Z664,(R u76 Z2283 76),Z3866,(R Z6864 u40 40)⟩,⟨(R u7 Z1139 7),Z2505,Z4931,(R (R (R Z7688 u28 28) u31 31) u92 92)⟩,⟨Z1787,(R u62 (R u57 Z2966 57) 62),(R Z5181 u84 84),Z1787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1833,(R (R (R Z3120 u92 92) u122 122) u123 123),Z5271⟩,⟨(R u71 Z365 71),Z2151,Z3613,Z5680⟩,⟨(R u71 Z748 71),(R u62 Z2360 62),(R Z4150 u84 84),(R Z7104 u74 74)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u31 31),Z2666,Z5015,(R (R (R Z7760 u28 28) u40 40) u92 92)⟩⟩,⟨⟨Z141,Z1862,Z3319,(R Z5444 u91 91)⟩,⟨Z519,Z2233,Z3733,Z5774⟩,⟨(R u90 (R u82 Z907 82) 90),(R u63 Z2407 63),Z4478,(R (R Z7217 u28 28) u92 92)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z2714 u84 84) u120 120),(R (R Z5059 u84 84) u93 93),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩⟩,⟨⟨Z287,(R u102 Z1963 102),Z3382,(R Z5522 u93 93)⟩,⟨Z629,Z2259,Z3828,Z5855⟩,⟨Z1023,(R (R Z2479 u40 40) u64 64),Z4666,(R (R Z7451 u28 28) u92 92)⟩,⟨(R u102 Z1739 102),(R (R Z2876 u120 120) u127 127),(R Z5149 u84 84),(R u102 Z1739 102)⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z2016 71),Z3469,(R Z5561 u93 93)⟩,⟨(R (R Z701 u74 74) u94 94),Z2289,Z3875,(R Z6898 u74 74)⟩,⟨(R u71 Z1161 71),Z2581,(R Z4958 u91 91),(R (R (R Z7734 u28 28) u31 31) u92 92)⟩,⟨Z1792,(R u57 Z3020 57),(R Z5214 u91 91),Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1846,(R u62 Z3191 62),Z5286⟩,⟨(R u71 Z369 71),(R (R Z2183 u105 105) u122 122),Z3644,Z5687⟩,⟨(R (R Z779 u12 12) u32 32),(R u126 Z2380 126),(R Z4182 u84 84),(R Z7149 u74 74)⟩,⟨(R (R (R Z1470 u25 25) u31 31) u61 61),(R u56 Z2673 56),Z5022,(R Z7798 u40 40)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1894 u38 38) u53 53),Z3335,(R Z5452 u91 91)⟩,⟨(R u76 Z579 76),(R Z2240 u123 123),Z3752,Z5794⟩,⟨Z917,Z2423,Z4554,Z7292⟩,⟨(R u1 Z1672 1),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z5067 u84 84),(R u1 Z1672 1)⟩⟩,⟨⟨(R u102 Z293 102),(R (R u102 Z1974 102) u118 118),Z3412,(R Z5526 u93 93)⟩,⟨(R (R Z651 u73 73) u93 93),(R u76 Z2272 76),Z3854,(R (R Z6743 u40 40) u74 74)⟩,⟨(R Z1098 u18 18),Z2491,(R Z4911 u84 84),(R (R Z7589 u28 28) u92 92)⟩,⟨Z1746,(R u56 Z2891 56),(R Z5155 u84 84),Z1746⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z2022 71),Z3512,(R Z5570 u93 93)⟩,⟨(R u7 Z707 7),(R Z2318 u61 61),Z3879,(R (R Z6982 u28 28) u92 92)⟩,⟨(R u71 Z1169 71),Z2613,(R Z4967 u93 93),(R (R Z7741 u28 28) u92 92)⟩,⟨Z1805,(R u63 (R u57 Z3030 57) 63),(R Z5223 u93 93),Z1805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13383 ok13383)
