import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997877296545816) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 136347495383084) (lf 10805829785) (lf 10805829785)) (node (lf 396360752573218824) (lf 666607517547266056) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 110511187370117) (lf 136348770959418) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361715875) (lf 1035951066443415604) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 6124985642184786214924) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762365821102) (lf 1071957877524906022) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 954846689523761176) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 1117024657037197370) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 6272568606372032331796) (lf 117112082825364) (lf 117112082825364)) (node (lf 1148553160883421374) (lf 999910174259609674) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954929289) (lf 116553870049308) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 8634112170965712289876) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530023070) (lf 7453376399873705295892) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162431))) (node (node (node (lf 1335429) (lf 100064618266668) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1117018059967332396) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 828747002958528520) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974473) (lf 7305658338692754096160) (lf 1974473) (lf 1974473))) (node (node (lf 42333143932933) (lf 1008922874092453972) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 1144046255204073524) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 828744804203675660) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 7305793452179133595690) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1116976278525083672) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 8486484168583169130568) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 8191048004439824875540) (lf 8120901717) (lf 8120901717)) (lf 3244301)) (node (node (lf 85231410240267290920763402) (lf 1035927976698888220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 9371981937213971415130) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101198496) (lf 828750302432985110) (lf 15101198496) (lf 15101198496)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 9328607284) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1144014369366392884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456714) (lf 828753600028393480) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 7453376406470775062560) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 1144037459715145824) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 9371900852629469298742) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 7231844329804901122060) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800679) (lf 936853188446388286) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558434312338) (lf 7822320290746845429784) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148527) (lf 9150666034429723279432) (lf 34638576148527) (lf 34638576148527)) (node (lf 51683154083914) (lf 7453223277486374420500) (lf 51683154083914) (lf 51683154083914)) (lf 3227927)) (node (node (lf 15944663597068) (lf 1026937269984591900) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289221) (lf 8855491123045232099428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 855785094336987158) (lf 1876069) (lf 1876069)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 900819990092513334) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 1053954470104891444) (lf 12416589989) (lf 12416589989)) (node (lf 114362968260804) (lf 855758701897170952) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735787) (lf 7674737337554715590692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731789) (lf 83566373601304) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 9372026953419035902006) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 792710506137124876) (lf 14295916739) (lf 14295916739)) (node (lf 8121139288) (lf 999913478834339920) (lf 8121139288) (lf 8121139288))) (node (node (lf 819742003734659206) (lf 9150566928849641881624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564857) (lf 9150666036628746534988) (lf 1564857) (lf 1564857)) (node (lf 6510338079) (lf 7231916391796985692180) (lf 6510338079) (lf 6510338079)) (lf 3211559)) (node (node (lf 14966595743) (lf 1053968763756265500) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 6051162634893771505672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 531485236082262054) (lf 999881586957287446) (lf 531485236082262054) (lf 531485236082262054)) (lf 83571943882776)))) (node (node (node (node (lf 548869) (lf 100064886702108) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1080973869248479276) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027399367) (lf 6051207670890045292552) (lf 14027399367) (lf 14027399367)) (node (lf 1974503) (lf 101165405241370) (lf 1974503) (lf 1974503))) (node (node (lf 13490069641) (lf 1008916274136809483) (lf 13490069641) (lf 13490069641)) (node (lf 128654337392778) (lf 1035953265466703924) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893198023) (lf 7010429357724455305228) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 936839987864404006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1080947480969183256) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 8486421118188385828936) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376071239) (lf 7674521155976508391444) (lf 6376071239) (lf 6376071239)) (node (lf 3227907) (lf 1071978764487606360) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349909) (lf 109955995041820) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161600707) (lf 8855491114249139077204) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7674755343157132083220) (lf 53332689952801) (lf 53332689952801)) (lf 3178821))) (node (node (node (lf 1597575) (lf 109960491499564) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1144040757645852716) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 8191047997842755108872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 7305703374689027883040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1144030862645379156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 7822320307239519846454) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 5903651734897633214476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 882806693846089776) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 9150593976835685220424) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288921) (lf 7010483405318030360596) (lf 6510288921) (lf 6510288921)) (lf 3162383)) (node (node (lf 120407194820755) (lf 109955995090972) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681115943859833552900) (lf 8486529217773582450784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778806339) (lf 6493992586751244533782) (lf 6778806339) (lf 6778806339)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 116557561364532) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 128649974464564) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 828755799051681800) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 828753601907441700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 1117019159478976519) (lf 1302667) (lf 1302667)) (node (lf 1369121227842879504) (lf 8412724203990356328502) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8265082710607389065360) (lf 8191075021639542636556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 891820490707484740) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 9150485864056349065240) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 8855392030659290234956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 2214846487) (lf 1144030862041055260) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 9372063007504822370404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531914428452) (lf 999900282413105174) (lf 55531914428452) (lf 55531914428452)) (lf 9328361479))) (node (node (node (lf 319495) (lf 1026920779659116598) (lf 319495) (lf 319495)) (node (lf 1515697) (lf 1026937269984591924) (lf 1515697) (lf 1515697)) (node (lf 114362968211596) (lf 7674737322161552801800) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735759) (lf 7231889380094826070054) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 954846689523630104) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1117002666804314170) (lf 12282388627) (lf 12282388627)) (node (lf 981901281160872082) (lf 936849886958714892) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 69826438225983) (lf 1071978769453793374) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346069) (lf 8486529178191163850776) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819308705) (lf 9150566961834990714964) (lf 12819308705) (lf 12819308705)) (node (lf 123710025195727) (lf 855785094202769428) (lf 123710025195727) (lf 123710025195727)) (lf 3326247)) (node (node (lf 12819095703) (lf 1080992560946429980) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 7305541231908302716936) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 6493974574551758274586) (lf 16577847527) (lf 16577847527)) (lf 954846692946640920)))) (node (node (node (node (lf 548875) (lf 125353654517788) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 1008922871206674476) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 7305586267904576503816) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081637) (lf 891797394520850458) (lf 16712081637) (lf 16712081637))) (node (node (lf 221195) (lf 1144024265575612488) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1053968763756265524) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7674512144379207122956) (lf 16040714439) (lf 16040714439)) (node (lf 7583957040) (lf 855785095679164458) (lf 7583957040) (lf 7583957040))) (node (node (lf 3422740499) (lf 918817891967991832) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 8265096218100487585864) (lf 135802505322647) (lf 135802505322647)) (node (lf 6375923735) (lf 6051225691885624573972) (lf 6375923735) (lf 6375923735)) (lf 3178761)) (node (node (lf 828746454143238280) (lf 128649974415388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8338874188302428700867) (lf 9372026969911710318676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332622835744) (lf 999880487445659668) (lf 53332622835744) (lf 53332622835744)) (lf 3293509))) (node (node (node (lf 1335443) (lf 126453166161964) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 900819985864507444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 7453205256490795139080) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830449360938) (lf 936849888300892192) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112159649513604) (lf 1117012563415990362) (lf 112159649513604) (lf 112159649513604)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 7010456379322219577356) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 1071957878195994672) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 981868287690752024) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9371972920119112007752) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 720657310145576980) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 119857170497674) (lf 981894675969933340) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 9371981940512506298464) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 747680007421476886) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 128651921014836) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 1008916274136809524) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099844) (lf 792708307113869320) (lf 43985633099844) (lf 43985633099844)) (node (lf 69826572574799) (lf 765702102512386084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433735) (lf 1117021359777448042) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 9371972910223507357750) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609772716176) (lf 738667310608580620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712130743) (lf 936857586492899398) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 8265096191712208519192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 9150593979034708475980) (lf 12819292335) (lf 12819292335)) (node (lf 122060489244826) (lf 8781397857995132813332) (lf 122060489244826) (lf 122060489244826)) (lf 3178785)) (node (node (lf 4228112411) (lf 1035951066443415580) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 9150666050922397696102) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369543845) (lf 882787996242837526) (lf 15369543845) (lf 15369543845)) (lf 123154362793995))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1117009263874179124) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 936823495189987336) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 792724799788285990) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436219409) (lf 1035911484024258584) (lf 5436219409) (lf 5436219409)) (node (lf 3557064724) (lf 1117012562409111610) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547396) (lf 7674737324360576057356) (lf 48384216547396) (lf 48384216547396)) (node (lf 140204310388959) (lf 7674737355146901635140) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619751945) (lf 8855473066865280729112) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450145) (lf 8634085149367948017748) (lf 1450145) (lf 1450145)) (node (lf 140202833862815) (lf 101165002588180) (lf 140202833862815) (lf 140202833862815)) (lf 3260715)) (node (node (lf 53328528793629) (lf 116553870114860) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852103) (lf 5534689829625983565832) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 7305631313796454940698) (lf 15503777959) (lf 15503777959)) (lf 1026904286984699928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1117012562409111596) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 6051225685288554807304) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 999883785980543002) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 1144026464598868044) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1080992560946430004) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 5682272791614206427148) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 999900283755282474) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094675) (lf 1026904284635496472) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9150539933640156676168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 531473140044840982) (lf 7010456383720266088468) (lf 531473140044840982) (lf 531473140044840982)) (lf 3293449)) (node (node (lf 32437673631771) (lf 900819985864507420) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505150531) (lf 8486529214475047567450) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101313232) (lf 7305604289999667413014) (lf 15101313232) (lf 15101313232)) (lf 3293511))) (node (node (node (lf 1089541) (lf 136348770959404) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 1035927976698888244) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 7305649318299359805448) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139978) (lf 7305766425083811184672) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647199) (lf 1026943869403299936) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8265096208204882935862) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 6051252709085342334988) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 936845485422542896) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 1080947480969297944) (lf 117108257235091) (lf 117108257235091)) (node (lf 34088820293674) (lf 9371981927318366765128) (lf 34088820293674) (lf 34088820293674)) (node (lf 103972048137830297449857048) (lf 6493992585651732906004) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227925)) (node (node (lf 15944730714125) (lf 1144024264971190300) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 8634112179761805312100) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 765694405930991638) (lf 15504007331) (lf 15504007331)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 136348770959412) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 1080973869248479284) (lf 1450151) (lf 1450151)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567638062) (lf 936849888569327652) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 1144046255808168048) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 9371981917422762115126) (lf 16174686353) (lf 16174686353)) (node (lf 745555) (lf 828755799320117260) (lf 745555) (lf 745555)) (node (lf 1144050661371723958) (lf 936859785516154954) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 6715326495144419672198) (lf 9150539907251877609496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 8855473095452583051340) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 7305676346494193844244) (lf 1826911) (lf 1826911)) (lf 3293473)) (node (node (lf 6375858207) (lf 1035953265466703900) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 9372063014101892137072) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 8191246163922941165590) (lf 56631493189671) (lf 56631493189671)) (lf 83572212203544))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161978) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1053962166686400564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 5534689831825006821388) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 909828290939273254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 83566373732376) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 1035953265466703930) (lf 65425170161703) (lf 65425170161703)) (node (lf 48384216432660) (lf 999876089399148556) (lf 48384216432660) (lf 48384216432660)) (node (lf 140204243271902) (lf 7674755370644922777670) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 396334361072549908) (lf 9150666008041444212760) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 7305793440084505690132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 87046200935750735069642768) (lf 1035927976698888236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120437257) (lf 828743704423596040) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 828752501724708890) (lf 135805726941383) (lf 135805726941383)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 90117) (lf 9328492572) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 954873077803057196) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614661) (lf 8191020976244990836744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999717) (lf 792718202718519322) (lf 16711999717) (lf 16711999717))) (node (node (lf 13490004101) (lf 139647305891898) (lf 13490004101) (lf 13490004101)) (node (lf 95668988559498) (lf 1053965465221333044) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 6272559594774731063308) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 882796792335859750) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 981868287690637336) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 1144050653250650170) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112082825364) (lf 828744804740546580) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 8781650089261079969866) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 123151745122332) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161584323) (lf 8855473099850629562452) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 3244351))) (node (node (node (lf 1597573) (lf 100064886702124) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1053968763756265516) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 7010456377123196321800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040009) (lf 7674593220167616217120) (lf 2040009) (lf 2040009))) (node (node (lf 42334217805837) (lf 1117009263874179079) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1144050653250650164) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 7674521151578461880332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8781532978078582079530) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1143997876691959832) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 9150566955237920948296) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 6051252713483388846100) (lf 5973385241) (lf 5973385241)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 1080963973643681820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 9150639022727563657306) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 109960223064116) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 109955995090996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 7305658325498614562824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1144037459983581280) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 7305631306099873546252) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040503) (lf 104465953390654) (lf 1040503) (lf 1040503))) (node (node (lf 954846693886673028) (lf 8265042148516679974936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 9372026963314640552008) (lf 69823216705591) (lf 69823216705591)) (node (lf 51683154083866) (lf 738671708655091732) (lf 51683154083866) (lf 51683154083866)) (lf 3277079)) (node (node (lf 17594132365324) (lf 1035944469373550620) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311429) (lf 9150639028225121796196) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 891813891356016662) (lf 55531981545509) (lf 55531981545509)) (lf 3187075))) (node (node (node (lf 1105927) (lf 954863185889493046) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 1117004865827602484) (lf 1450149) (lf 1450149)) (node (lf 936861435992506508) (lf 7305793433487435923464) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090831) (lf 891802892078989348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 819738698689249304) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 9372062982216054931510) (lf 3959840803) (lf 3959840803)) (node (lf 14295916691) (lf 855785093665898508) (lf 14295916691) (lf 14295916691)) (node (lf 991320) (lf 1071971072872398928) (lf 991320) (lf 991320))) (node (node (lf 1253401) (lf 9371927857734559154200) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 9372062994310682837068) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 7453277320681902964756) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 10671579287) (lf 1080990361923141660) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 6272523563778688778248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 531481387455791142) (lf 1071939182068957206) (lf 531481387455791142) (lf 531481387455791142)) (lf 83572212318232)))) (node (node (node (node (lf 155655) (lf 9328607260) (lf 155655) (lf 155655)) (node (lf 15100813465) (lf 1117002666804314156) (lf 15100813465) (lf 15100813465)) (node (lf 114912455614601) (lf 6493929528659879837704) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999689) (lf 999900282681540634) (lf 16711999689) (lf 16711999689))) (node (node (lf 13490135177) (lf 1026930675263766600) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 1080989262411497524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7231790286609372577804) (lf 14966972619) (lf 14966972619)) (node (lf 7584202832) (lf 999890383050309670) (lf 7584202832) (lf 7584202832))) (node (node (lf 1543675923) (lf 1116976278525018136) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 8855355999663247949896) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376071191) (lf 675621313871790100) (lf 6376071191) (lf 6376071191)) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 123151745187868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 9150639019429028773972) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 909808494495481876) (lf 53332287299617) (lf 53332287299617)) (lf 3195205))) (node (node (node (lf 1204363) (lf 116557561364524) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 1117021358502264876) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 6051252706886319079432) (lf 113813212455107) (lf 113813212455107)) (node (lf 60480320979018) (lf 792721501253402656) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 79174300680324) (lf 1008926172627337306) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449468967) (lf 8412616117599299239990) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 6051225687487578062860) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 936849889374634032) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 900803493190123544) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515673) (lf 9371954905720602493000) (lf 1515673) (lf 1515673)) (node (lf 8120901705) (lf 7231844334202947633172) (lf 8120901705) (lf 8120901705)) (lf 3211535)) (node (node (lf 86871821664394) (lf 136347495383068) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943860034904068) (lf 8855464099248444571744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 828752501456273430) (lf 7181492323) (lf 7181492323)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 119855827861556) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 131948912001076) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 765686709349597192) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 7305658340891777351716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 1117019160485757030) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 9150593966940080570422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855378520966094717072) (lf 828752500785184780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974903) (lf 909834889216999492) (lf 974903) (lf 974903))) (node (node (lf 30238650343447) (lf 7822338305145354944536) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732696719070832476190) (lf 9150539935839179931724) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245001371) (lf 7231871355800711905300) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 4228128799) (lf 1117012562409111580) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 8855491124144743727206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778552356) (lf 1071957876451164182) (lf 6778552356) (lf 6778552356)) (lf 9060057099))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 1450121) (lf 1035944469373550644) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 891787498916200456) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 7453250308979743342630) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 981868287690506264) (lf 5435957257) (lf 5435957257)) (node (lf 3557179428) (lf 1117004865827602490) (lf 3557179428) (lf 3557179428)) (node (lf 1744981) (lf 101164465717260) (lf 1744981) (lf 1744981)) (node (lf 69826908110942) (lf 882809986475393086) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 18143619768329) (lf 8855464059666025971736) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243169) (lf 9371927890719907987540) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862875) (lf 882806691967041556) (lf 140202833862875) (lf 140202833862875)) (lf 3162411)) (node (node (lf 14966579351) (lf 1117021358502264860) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7453115184498247565320) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 828750302701420570) (lf 16040911047) (lf 16040911047)) (lf 954846693215076376)))) (node (node (node (node (lf 286739) (lf 128652189450268) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1035944469373550636) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 7674521149379438624776) (lf 13490495625) (lf 13490495625)) (node (lf 16175112393) (lf 8191246166121964421146) (lf 16175112393) (lf 16175112393))) (node (node (lf 352267) (lf 1117004866834595916) (lf 352267) (lf 352267)) (node (lf 26391299309580) (lf 1080990361923141684) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040845519) (lf 666609716570521612) (lf 16040845519) (lf 16040845519)) (node (lf 16175194321) (lf 909828291207708714) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422773267) (lf 954846689523826712) (lf 3422773267) (lf 3422773267)) (node (lf 135801968320663) (lf 8412670170690432434248) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986536471) (lf 6272586620770541846548) (lf 7986536471) (lf 7986536471)) (lf 3211529)) (node (node (lf 828750302635278472) (lf 131948911951900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (node (lf 436900846807679008) (lf 1071938082557329428) (lf 436900846807679008) (lf 436900846807679008)) (lf 3342661))) (node (node (node (lf 1597587) (lf 128651921014828) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 954863182198259764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206375243971) (lf 720650713075810312) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 101165807894560) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 1117012563684425818) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 9371846809433940754486) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 7231817308207136849932) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 882802289893998640) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1026904284635545624) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 8634112164368642523208) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 8781370836397368541204) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 981871590588432522) (lf 1026930672914726940) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 9150639026026098540640) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 6494019608349008805910) (lf 15369789603) (lf 15369789603)) (lf 3227993))) (node (node (node (lf 13221568645) (lf 128652189450292) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 1026930672914726964) (lf 1368229) (lf 1368229)) (node (lf 43985633099788) (lf 855785093397463048) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826572574767) (lf 828759099465662500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 1144042957541720170) (lf 1695879) (lf 1695879)) (node (lf 1450129) (lf 8634112154473037873206) (lf 1450129) (lf 1450129)) (node (lf 1728595) (lf 6272640659568023879692) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 108863999901766) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 8412670144302153367576) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292319) (lf 8486529206778466173004) (lf 12819292319) (lf 12819292319)) (node (lf 122060489179290) (lf 6494019607249497178132) (lf 122060489179290) (lf 122060489179290)) (lf 3211553)) (node (node (lf 6375596059) (lf 1080987063388209180) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 9372063008604333998182) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 7453376400973216923670) (lf 125909249589412) (lf 125909249589412)) (lf 83571943637016))) (node (node (node (lf 1630343) (lf 109960491499578) (lf 1630343) (lf 1630343)) (node (lf 25841543503907) (lf 1144030862041055284) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449747535) (lf 8191291192222633558024) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 855785095410728998) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 1080947480969052184) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1026943867054456890) (lf 1499191) (lf 1499191)) (node (lf 48384216547348) (lf 891789697939456012) (lf 48384216547348) (lf 48384216547348)) (node (lf 140204310388927) (lf 891820484265033796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233365) (lf 9150620972045170425880) (lf 48930482233365) (lf 48930482233365)) (node (lf 104465954111648) (lf 8855446078252865290324) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612367) (lf 999900282278887444) (lf 140202699612367) (lf 140202699612367)) (lf 3309867)) (node (node (lf 53328528777241) (lf 126450682724396) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 5682263782215928414216) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 720660608680460314) (lf 131407143526599) (lf 131407143526599)) (lf 1026904287253135384)))) (node (node (node (node (lf 1106053) (lf 139647305891868) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1035951066443415596) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 6125012661583527231496) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876169) (lf 7305649331493499338784) (lf 1876169) (lf 1876169))) (node (node (lf 1400971) (lf 981901273039798279) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1117021358502264884) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 6051207673089068548108) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 1071957877793341482) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 1035911484024455192) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9371900862525073948744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 531476438579724310) (lf 7231817312605183361044) (lf 531476438579724310) (lf 531476438579724310)) (lf 3326217)) (node (node (lf 32437539397651) (lf 918834384642424860) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 9150612001129799385178) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313184) (lf 7674539171474529533974) (lf 15101313184) (lf 15101313184)) (lf 3342663))) (node (node (node (lf 872488965) (lf 139647305891884) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1053942375476805684) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 7453223270889304653832) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 7305793446681575456800) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8412670160794827784246) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 6272613637970259607564) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 999895880608448560) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 1116976278525132824) (lf 117108257235077) (lf 117108257235077)) (node (lf 34088820293658) (lf 8855491107652069310536) (lf 34088820293658) (lf 34088820293658)) (node (lf 1794139) (lf 828752501322055700) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 18143888187405) (lf 954875276826345500) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 8855473108646722584676) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 828759098526138390) (lf 15772442819) (lf 15772442819)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 139647037456436) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1117002666804314164) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 101164197281800) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 101166076330020) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 1144050653854679160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 9150639002936354357302) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 765688908372852748) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 111063023157322) (lf 2039929) (lf 2039929))) (node (node (lf 711652314142883974) (lf 9371900836136794882072) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551833775) (lf 9150621000632472748108) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338139) (lf 7453250299084138692628) (lf 6510338139) (lf 6510338139)) (lf 3326241)) (node (node (lf 10805829787) (lf 1080989262411497500) (lf 10805829787) (lf 10805829787)) (node (lf 6912811079) (lf 5460866824533992112136) (lf 6912811079) (lf 6912811079)) (node (lf 61029808136231) (lf 7674755344256643710998) (lf 61029808136231) (lf 61029808136231)) (lf 83571943833624))) (node (node (node (lf 9740205138888510980100) (lf 128652189450298) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1117012562409111604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 5682263784414951669772) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 936849888703545382) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 819738698689380376) (lf 10805715081) (lf 10805715081)) (node (lf 531458844581576726) (lf 1117018059967332410) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 117112149942421) (lf 5682272796012252938260) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243271870) (lf 936857580050448454) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88520954929301) (lf 9372062965723380514840) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 8855464092651374805076) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 7453367392674450538516) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244337)) (node (node (lf 10625756950164884652048) (lf 1080963973643681836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 6272640667264605274138) (lf 135805726941351) (lf 135805726941351)) (lf 1116976278524854279))))) (node (node (node (node (node (lf 155653) (lf 9060122652) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 1008916274136809516) (lf 15100813471) (lf 15100813471)) (node (lf 13490512069) (lf 5682272789415183171592) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 855785094605422618) (lf 15504023753) (lf 15504023753))) (node (node (lf 10268844169) (lf 954873077803057159) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981793255562) (lf 1117015860944044084) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966989007) (lf 6493920523659648335884) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 7674737338654227218470) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 1008889885857513496) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 7822338331533634011208) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295793812) (lf 7305586274501646270484) (lf 14295793812) (lf 14295793812)) (node (lf 3187075) (lf 999913472794493008) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 126450682658844) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 891794095985967124) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))) (node (node (node (lf 1204359) (lf 9328607276) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1080990361923141676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 7305604282303086018568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664420122824) (lf 747685504979615776) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1008906378532044854) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 675616915825278988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 891806190613872682) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 7379517368183718068248) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 9371927884122838220872) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 6272613642368306118676) (lf 6510288969) (lf 6510288969)) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 1116992771199516700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926090784102505085681668) (lf 9150666044325327929434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 720658409657204758) (lf 6913040483) (lf 6913040483)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 112159514787892) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 123151745237044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 747672310840082440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 891800693055733792) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 62125695688749) (lf 9150566945342316298294) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 7453205258689818394636) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 999903583229689918) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558232961156) (lf 8412616101106624823320) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 9372062992111659581512) (lf 69823216705567) (lf 69823216705567)) (node (lf 50033282596890) (lf 6272640663966070390804) (lf 50033282596890) (lf 50033282596890)) (lf 3293463)) (node (node (lf 1302559) (lf 1080980466318344220) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 9150666049822886068324) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778798148) (lf 936849887629803542) (lf 6778798148) (lf 6778798148)) (lf 3219847))) (node (node (node (lf 73735) (lf 981884780365135879) (lf 73735) (lf 73735)) (node (lf 1515685) (lf 1144026463994478644) (lf 1515685) (lf 1515685)) (node (lf 114362968260748) (lf 7674728314962298044424) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192090799) (lf 999889283538681892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 83566776254488) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 1008916274136809530) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 882806691430170636) (lf 14698569923) (lf 14698569923)) (node (lf 16712122552) (lf 122058139484248) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143619768341) (lf 9150593950447406153752) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564833) (lf 8265123246295321624660) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 792714904183635988) (lf 8523603999) (lf 8523603999)) (lf 3260711)) (node (node (lf 12819095707) (lf 1117019159478976540) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 6493884492663606050824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911075) (lf 6051252716781923729434) (lf 16040911075) (lf 16040911075)) (lf 900803497418096664)))) (node (node (node (node (lf 548871) (lf 116557292929052) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 1035940071326973996) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 828744803935240200) (lf 13490512009) (lf 13490512009)) (node (lf 2040039) (lf 855768597501820954) (lf 2040039) (lf 2040039))) (node (node (lf 7379382255801213173892) (lf 1117002667811340360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 1117018059967332404) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305577262904345001996) (lf 16040714443) (lf 16040714443)) (node (lf 7584202800) (lf 828759099868315690) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812111379) (lf 1143997876691894296) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 9150503904843137646664) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973270551) (lf 8191029990041315360788) (lf 5973270551) (lf 5973270551)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 125351036878876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 9371999948313946046548) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901328) (lf 8781559987581718446100) (lf 53332622901328) (lf 53332622901328)) (lf 3227973))) (node (node (node (lf 1335435) (lf 119856096297004) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 1117024657037197356) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 828750301493461000) (lf 120410416455883) (lf 120410416455883)) (node (lf 60480320978986) (lf 855785095008075808) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 918813498284261508) (lf 1053962168901124186) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600047) (lf 8486403093894271664182) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 101166881636400) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 918817891968040984) (lf 29139004497941) (lf 29139004497941)) (node (lf 2039993) (lf 8855464086054305038408) (lf 2039993) (lf 2039993)) (node (lf 5973286937) (lf 7305631310497920057364) (lf 5973286937) (lf 5973286937)) (lf 3244303)) (node (node (lf 981871590588432522) (lf 918844280247222300) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 9150612004428334268512) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 738672808166719510) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 123154631229492) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 136347495383092) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 7231916385199915925512) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897103) (lf 747687704002871332) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695883) (lf 1117019160754192486) (lf 1695883) (lf 1695883)) (node (lf 1369155862660497424) (lf 8486529194683838267446) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8855446076609906966672) (lf 7231862344203410636812) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114800375) (lf 936856486981271620) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 9150503878454858579992) (lf 3691192343) (lf 3691192343)) (node (lf 11732696719070564040734) (lf 9371900864724097204300) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410684874907) (lf 7453232284685629177876) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 6375612447) (lf 1144034160575987740) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 9150639029324633423974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 7305766419586253045782) (lf 15369789637) (lf 15369789637)) (lf 109960223064075))) (node (node (node (lf 1122439) (lf 1053942377691824182) (lf 1122439) (lf 1122439)) (node (lf 1515657) (lf 1053958868151468084) (lf 1515657) (lf 1515657)) (node (lf 5436465227) (lf 8191246156226359771144) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 828759099599880230) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288604689) (lf 1008889885857382424) (lf 3288604689) (lf 3288604689)) (node (lf 3557179412) (lf 1008922871206674490) (lf 3557179412) (lf 3557179412)) (node (lf 46734814781461) (lf 1071957875780075532) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826908110910) (lf 891817185730150462) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 48930482233367) (lf 9150611964845915668504) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515697) (lf 8412724220483030745172) (lf 1515697) (lf 1515697)) (node (lf 123710025195679) (lf 891813891221798932) (lf 123710025195679) (lf 123710025195679)) (lf 3195179)) (node (node (lf 14966841503) (lf 1117024657037197340) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 630578720528236552) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 7010483408616565243930) (lf 16040911015) (lf 16040911015)) (lf 981868290710913048)))) (node (node (node (node (lf 548883) (lf 131950724382748) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1117009263874179116) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 675614716802023432) (lf 14027399305) (lf 14027399305)) (node (lf 1974501) (lf 7674755346455666966554) (lf 1974501) (lf 1974501))) (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 1117019159478976564) (lf 24741830492172) (lf 24741830492172)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 936849888971980842) (lf 16175194289) (lf 16175194289))) (node (node (lf 3025491222364862709779) (lf 981868287690702872) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7010591510958326464662) (lf 8486457146985404858440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 531476438982475846) (lf 6493947549655459119124) (lf 531476438982475846) (lf 531476438982475846)) (lf 3227913)) (node (node (lf 828750302635262088) (lf 136347495333916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 42336097181763) (lf 8486511200076538052698) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332220182560) (lf 828747003898052630) (lf 53332220182560) (lf 53332220182560)) (lf 3162439))) (node (node (node (lf 1597603) (lf 128652189450284) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 1008906378532012084) (lf 15369281699) (lf 15369281699)) (node (lf 129207314784459) (lf 6272631650169745866760) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 999900283084193824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1144034161180262490) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 8486421108292781178934) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 7305604284502109274124) (lf 123709085556937) (lf 123709085556937)) (node (lf 135255098540210) (lf 891809489148756016) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83418980732527781374738436) (lf 1035911484024504344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 8855473093253559795784) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 6125057704176870785044) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 18143888236565) (lf 1053952271081603100) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 9150666047623862812768) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 828755799991205910) (lf 15772475619) (lf 15772475619)) (lf 3162463))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 1035937872303685684) (lf 12416589991) (lf 12416589991)) (node (lf 42336164282380) (lf 882806691161735176) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826438324327) (lf 792723700276658212) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 1117024658043895920) (lf 1433759) (lf 1433759)) (node (lf 1974449) (lf 8855473083357955145782) (lf 1974449) (lf 1974449)) (node (lf 696403) (lf 828753600296828940) (lf 696403) (lf 696403)) (node (lf 17114783927) (lf 999907981276201030) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 8486457120597125791768) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 8855464088253328293964) (lf 17114325175) (lf 17114325175)) (node (lf 120410617757850) (lf 828755799856988180) (lf 120410617757850) (lf 120410617757850)) (lf 3244321)) (node (node (lf 4228112407) (lf 1117015860944044060) (lf 4228112407) (lf 4228112407)) (node (lf 4899528771) (lf 9150666053121420951658) (lf 4899528771) (lf 4899528771)) (node (lf 1892455) (lf 7674737329858134196246) (lf 1892455) (lf 1892455)) (lf 83572212072472))) (node (node (node (lf 1122313) (lf 123154631229498) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 1008926169741606964) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 999873890375893000) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 882806693175001126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 1116976278524887064) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 1035951066443415610) (lf 34638307680295) (lf 34638307680295)) (node (lf 396363501956268052) (lf 909804096448970764) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 140204310257855) (lf 936856480538820676) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48929945329673) (lf 9371981900930087698456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1071957876316946452) (lf 140202699612319) (lf 140202699612319)) (lf 3326251)) (node (node (lf 53328528777233) (lf 136347495333932) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964745) (lf 5903624711100845686792) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 6272631660065350516762) (lf 131407143526567) (lf 131407143526567)) (lf 1035911486239457304)))) (node (node (node (node (lf 1138821) (lf 9060122668) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1117015860944044076) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 6272586614173472079880) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712081609) (lf 738678305724858400) (lf 16712081609) (lf 16712081609))) (node (node (lf 1663115) (lf 1008922873824018516) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1144042956669141044) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 7453340383171314171946) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1053925882802372632) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8265123239698251857992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 7305604288900155785236) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 50031738724379) (lf 1008906378532012060) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 9371972930014716657754) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 693636811892932630) (lf 123709957996704) (lf 123709957996704)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 100064618266676) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 1080963973643681844) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 738665111585325064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857655943338) (lf 7674728328156437577760) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 828750301761896460) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 1071953475720118320) (lf 991351) (lf 991351))) (node (node (lf 83572884127876) (lf 1143997876692008984) (lf 83572884127876) (lf 83572884127876)) (node (lf 32438948806682) (lf 9150639012831959007304) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909840411) (lf 7010501419716539875348) (lf 52232909840411) (lf 52232909840411)) (lf 3293461)) (node (node (lf 17594132414484) (lf 1035940071326973980) (lf 17594132414484) (lf 17594132414484)) (node (lf 117111478853765) (lf 9150621013826612281444) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 7305703369191469744150) (lf 15772442787) (lf 15772442787)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 100064618299446) (lf 13221666949) (lf 13221666949)) (node (lf 1515687) (lf 1144024264971190324) (lf 1515687) (lf 1515687)) (node (lf 112713566560397) (lf 999900281473581064) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 999900283352629284) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 1144050654123114616) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9371999931821271629878) (lf 3959857203) (lf 3959857203)) (node (lf 679955) (lf 828759097855049740) (lf 679955) (lf 679955)) (node (lf 8121139288) (lf 999910180299456586) (lf 8121139288) (lf 8121139288))) (node (node (lf 819738705199775878) (lf 8265123213309972791320) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551833759) (lf 9371981929517390020684) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 765693306419363860) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 10805829783) (lf 1117018059967332380) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 5534653800828964536328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 936831191771381782) (lf 65427854647335) (lf 65427854647335)) (lf 83572212269080))) (node (node (node (lf 9740205143286557491204) (lf 131950724382778) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 1144034160575987764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 5903624713299868942348) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 101166210547750) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 83566776385560) (lf 11879456905) (lf 11879456905)) (node (lf 531454995955236886) (lf 1117019159478976570) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14295908548) (lf 5903633724897170210836) (lf 14295908548) (lf 14295908548)) (node (lf 140204243140798) (lf 999907975236354118) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84122774184073) (lf 3490021404) (lf 84122774184073) (lf 84122774184073)) (node (lf 6644359235) (lf 9150611997831264501844) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161129118) (lf 882786896731209748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260721)) (node (node (lf 10625756950164884619280) (lf 1116992771199516716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933703852041) (lf 7453151213295266594824) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 828753601236353050) (lf 131407143297191) (lf 131407143297191)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286725) (lf 9328558108) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 1035937872303685676) (lf 10805780625) (lf 10805780625)) (node (lf 110514274869385) (lf 5903633718300100444168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 891813891624452122) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 1008916276754251848) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654538793098) (lf 1144037459110920244) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040730831) (lf 828743704692031500) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 891803991590617126) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 1035911484024389656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 8265060189303468556360) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973368903) (lf 7453160227091591118868) (lf 5973368903) (lf 5973368903)) (node (lf 3195139) (lf 1071971067906162768) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 136347495268380) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624729795) (lf 9371981933915436531796) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 8191246162823429537812) (lf 53332690018337) (lf 53332690018337)) (lf 3350935))) (node (node (node (lf 1335431) (lf 109960223064108) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1117019159478976556) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 693629115311538184) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 828755800662294560) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 1117009265149542484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1116992771199549494) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 8191029985643268849676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 64877763379250) (lf 8781541985277836836906) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161240211) (lf 8633895965198249279512) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 8412724213885960978504) (lf 12416639129) (lf 12416639129)) (node (lf 8120967257) (lf 828750302298767380) (lf 8120967257) (lf 8120967257)) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 1144014369366392860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 9372063002007264231514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 6272631657866327261206) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 116557292929076) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 126450682773556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 6494019600652427411464) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 999887084515426336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 1117018061242564708) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 9371927874227233570870) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966728) (lf 720652912099065868) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974951) (lf 1071961177267748926) (lf 974951) (lf 974951))) (node (node (lf 116558434312324) (lf 8486403077401597247512) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216672815) (lf 8265096220299510841420) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066955) (lf 6494001592850987663380) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 2214846491) (lf 1117009263874179100) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 9372026978707803340900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778798116) (lf 101165136805910) (lf 6778798116) (lf 6778798116)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 981884783653765174) (lf 188423) (lf 188423)) (node (lf 1351817) (lf 1008922871206674484) (lf 1351817) (lf 1351817)) (node (lf 112713499443340) (lf 882780299661443080) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735783) (lf 828755801064947750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731785) (lf 900803493189877784) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1026930672914726970) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 130854232637528) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 9371954879332323426328) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819308721) (lf 8855419056655101018196) (lf 12819308721) (lf 12819308721)) (node (lf 105785658228184424664121374) (lf 8781442893991406600212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863)) (node (node (lf 14966579355) (lf 1144040757645852700) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 7231754255613330292744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007367) (lf 6272613645666841002010) (lf 15504007367) (lf 15504007367)) (lf 900803497686532120)))) (node (node (node (node (lf 286731) (lf 116557561364508) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 1117004865827602476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 7231799291609604079624) (lf 14027399365) (lf 14027399365)) (node (lf 1892553) (lf 7674737332057157451802) (lf 1892553) (lf 1892553))) (node (node (lf 106507) (lf 1117002668079775816) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1144039658134208564) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (node (lf 62129789599792) (lf 792726998811541546) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1812127763) (lf 900803493190074392) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 8043735289215570313288) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376022087) (lf 8781325800401094754324) (lf 6376022087) (lf 6376022087)) (lf 3350935)) (node (node (lf 828750302635278484) (lf 126450682724380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235375299) (lf 9150666041026793046100) (lf 15235375299) (lf 15235375299)) (node (lf 53332622901280) (lf 936830092259754004) (lf 53332622901280) (lf 53332622901280)) (lf 3260741))) (node (node (node (lf 1597579) (lf 123154631229484) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 1144050653250650156) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 7305631303900850290696) (lf 129206509478091) (lf 129206509478091)) (node (lf 60480320782378) (lf 891813892027105312) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112159850864778) (lf 1117012562409111559) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879702699) (lf 8855337975369133785142) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 828747003226963980) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 999900284157935664) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 954846689523875864) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 9150611991234194735176) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 7453205263087864905748) (lf 8120901657) (lf 8120901657)) (lf 3260687)) (node (node (lf 119857371897994) (lf 954873077803057180) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 9150621011627589025888) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 828753600967917590) (lf 15772459235) (lf 15772459235)) (lf 3293521))) (node (node (node (lf 10000343173) (lf 126452897726516) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 954873077803057204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7305703361494888349704) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 828755800930730020) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302663) (lf 1117021358502264843) (lf 1302663) (lf 1302663)) (node (lf 1450159) (lf 9150611981338590085174) (lf 1450159) (lf 1450159)) (node (lf 8855446076609906933904) (lf 7453223273088327909388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130791) (lf 107764488273988) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 8043735262827291246616) (lf 3691241495) (lf 3691241495)) (node (lf 96114251522628260181950494) (lf 9150566957436944203852) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244874) (lf 747678907909849108) (lf 122060489244874) (lf 122060489244874)) (lf 3293467)) (node (node (lf 2080595991) (lf 1026943867054456860) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 9371999958209550696550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789605) (lf 855766398478565398) (lf 15369789605) (lf 15369789605)) (lf 112159246352395))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 1080980466318344244) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 909801897425715208) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 7305703377987562766374) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436088337) (lf 1026904284635299864) (lf 5436088337) (lf 5436088337)) (node (lf 29140413874196) (lf 1117009263874179130) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972254741) (lf 7231979437793722482700) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826907979838) (lf 936853182003937342) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 48929945346057) (lf 8634112137980363456536) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515681) (lf 8486511196778003169364) (lf 1515681) (lf 1515681)) (node (lf 140202833862863) (lf 936849887495585812) (lf 140202833862863) (lf 140202833862863)) (lf 3244331)) (node (node (lf 1318945) (lf 1144050653250650140) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8190984947447971807240) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7231844337501482516506) (lf 16577781959) (lf 16577781959)) (lf 1008889888475185176)))) (node (node (node (node (lf 548899) (lf 136348502523932) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1035947767908483116) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 8191029983444245594120) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16711983305) (lf 8191291202118238208026) (lf 16711983305) (lf 16711983305))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 26391299260428) (lf 1144040757645852724) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750412361) (lf 8781316788803793485836) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 101166478983210) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 1008889885857579032) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8855392028460266979400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 531476438982475798) (lf 828747003763834900) (lf 531476438982475798) (lf 531476438982475798)) (lf 3260681)) (node (node (lf 1269787) (lf 139646432870428) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 9150593986731289870426) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025113761) (lf 7010456384819777716246) (lf 123710025113761) (lf 123710025113761)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 136347495268359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1026920777309929524) (lf 15369281669) (lf 15369281669)) (node (lf 129206509461699) (lf 6493992579054663139336) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 1071957877122252832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 1144034161448697946) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150503894947532996662) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579145) (lf 693631314334793740) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 909823887658270768) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 1053925882802421784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439015923739) (lf 9150620998433449492552) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 6272631656766815633428) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 18143888236557) (lf 1117002666804314140) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 9372063005305799114848) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 7453250300183650320406) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 136347495333899) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1053952271081603124) (lf 11879637129) (lf 11879637129)) (node (lf 43985633050636) (lf 891813890416492552) (lf 43985633050636) (lf 43985633050636)) (node (lf 110620845065368920025317422) (lf 891813892295540772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 1117024658312331376) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 9150620988537844842550) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 7305658327697637818380) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 8855392002071987912728) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 9150611993433217990732) (lf 17114325167) (lf 17114325167)) (node (lf 999919527894007962) (lf 7231889370199221420052) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 6375596055) (lf 1144037459110920220) (lf 6375596055) (lf 6375596055)) (node (lf 5302198343) (lf 9372063010803357253738) (lf 5302198343) (lf 5302198343)) (node (lf 61029808365607) (lf 891795195497594902) (lf 61029808365607) (lf 61029808365607)) (lf 83571943768088))) (node (node (node (lf 9739988966106397196292) (lf 126452897726522) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 1035947767908483124) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1071931485487562760) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 891813892429758502) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 1143997876691763224) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1117015860944044090) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734747664404) (lf 8191291194421656813580) (lf 46734747664404) (lf 46734747664404)) (node (lf 140203773386943) (lf 999906875724726340) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48930482233353) (lf 9150638986443679940632) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 9371954912317672259668) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 855765298966937620) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178801)) (node (node (lf 10625473221738958618640) (lf 954863182198259756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852101) (lf 6051198663690790535176) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 6493992588950267789338) (lf 127008828350631) (lf 127008828350631)) (lf 1053925885017407512)))) (node (node (node (node (lf 1204357) (lf 9328558124) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1035953265466703916) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 6493947543058389352456) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040049) (lf 828753601639006240) (lf 2040049) (lf 2040049))) (node (node (lf 1155085) (lf 1008922871206674443) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1117024657037197364) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 6493929530858903093260) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 8781505956480817807402) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1080947480969248792) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8412697192288196706376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 693635712381304852) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 50031738740763) (lf 1026920777309929500) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336097181701) (lf 9150621008329054142554) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709957996704) (lf 6272613643467817746454) (lf 123709957996704) (lf 123709957996704)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 9060171828) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1116992771199516724) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 6272640657369000624136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 882793493800976416) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 7010483400919983849484) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 891817192172601406) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 7527172385566955733016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 9371999941716876279880) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 7305649324896429572116) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 17594132414476) (lf 1117004865827602460) (lf 17594132414476) (lf 17594132414476)) (node (lf 125908377247941) (lf 9371981942711529554020) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 792716003695263766) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 100064886734902) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 954875276826345524) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 1071957875511640072) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 1071957877390688292) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 83565836730392) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 9150666024534118629430) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 7305703363693911605260) (lf 14698586323) (lf 14698586323)) (node (lf 991350) (lf 114361558040656) (lf 991350) (lf 991350))) (node (node (lf 819742003801809030) (lf 8634058094784834912280) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 9150639015030982262860) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523620447) (lf 828759098391920660) (lf 8523620447) (lf 8523620447)) (lf 3162407)) (node (node (lf 12819112095) (lf 1144039658134208540) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 5903588682303826657288) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 531485236082262086) (lf 8191291199919214952470) (lf 531485236082262086) (lf 531485236082262086)) (lf 819738704125280280))) (node (node (node (lf 9740205143287027277830) (lf 136347495383051) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 1026943867054456884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 6051198665889813790732) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 999900283486847014) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 900803493190008856) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 1117021358502264890) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295908500) (lf 6051207677487115059220) (lf 14295908500) (lf 14295908500)) (node (lf 140203706269886) (lf 1071965570348023878) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715094462613) (lf 109955994976284) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 9371972926716181774420) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621381278) (lf 8781532965983954173972) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309873)) (node (node (lf 10625756950164750401552) (lf 126450682773548) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 396360752573235268) (lf 7674512142180183867400) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 135805189808295) (lf 828755800259641370) (lf 135805189808295) (lf 135805189808295)) (lf 1116976279800709144))))))
set_option maxRecDepth 524288 in
private def p33517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa12143c09b050d3c7e04d8f1e8513026c14443e180e60f820acc06f02b105860378160811b01b404640ad812e02b2055c097015502be04b80ae82b701bc0ad41ad813206b20d5c099035506c604c81b087c701cc1f143e580e60f927a4c3871e913c3e0388f0ea0df0b047fb476b8ed609ea836c6c90d4d41ae0bb81f8a0d301bc0ee818302b1419e2d88390a027404c03b5065812204340da81a0a0c716ec01b5061822e0576037815ca0bf117c2654fe381d23f8a82ec1dd02bf01bc0af4fcd853e03b4164476d9f9a1db27a0c5971e811d36048874ca0b71aa431f43e780e60f9a3a6c1a70e9a09fa810c1e10afd402e7a8857e9f4318fc35486fc8e9b402c3a64767855201a40e890210ec63e823a7c74f0ecd1d8e3b187c10f053ece0ea8fb28f4b1e1c3d247478f861d1a82cc08f01c60a4402280a4a0af042c0b28150a0ab0b74353505383ba036a828c035079d3fbe7f7827e9e43026c7904f2b80a63caa29fc53f0d4d3f5e14880e31f3d090e03482428e5f01b47eb40bd8e5e02f2827c06905ee3f22826c1050906036a825c1052093121406d4fc59f8a02a2823c2cf01b51cee3dd873aa08b1a2425250438f2a1c423a0c74103f93f267e480bca0830a8c7d0479f8f8a1e7a81fc09b055e036a220c09d08811ca603280bd0e521f0c388807b000e3e9281ec101041d40ee186835e888b0274222503980e20ac406d503787f2128a81ac4850b0140ce17b8fb2a06300ec054502f84b21a6a816c7150edd40ae03283f307b91cce39980bca05302f439487c30e2201ea813c6290851409638a87aaa0471ca405e450f8a1e1a9a7d2cfa5048540168028766a037019480d5021866a0d2280fc7150ef54076073807f80ca01fa80dc03f00ed3f4e0b580e7053a3ece0328fd30f6e1d9c1208013000e3eca7e9c0650e321d147e94fc99f92091280cc6e906991e163dd87849f73006405e8fb90e0d1dce3db8772a02f045c80ac06f03d6056a3c6c7c10f191e6e3c3879a8e9f1edc3a74fc59f8a02f2395c72b0179404e7f481f6a023019406f80a500f2403e38a8720a01b13642ad854284f3024c13c47418e821d52805c7bb0ee140263d887870e4d401e3b990058f6e1c92801c20b0b411c3638687b08e631cc405e4f5785ba0bb23b5c76b1eae0b22800c4bb0d353ffe361855f0ddd3ff6170834306753fee07a8f988e6f1cdc3e287129ff30b7419d4ff7890e036a7fac0f30e1d3fce16e82ea9fe309ec7f7c0bd1f721db27f6c7c30ed53fae3e087629fd31d5438ac7c10e293f8e0348fe29fcf035c1af4fe58eda3f341654f4f809e3d3a7f1c03d00ed1c7e3e2871e9f3b3e741654fe18f8a1db27e4cfc90ec53f660348fd89fbf071c0db80bd014e3f1639487c30e391d7e071829105951c3e04b804d01551c3605e870f0e651c163af87670e0a1c3438887991f891cb639680bc9f8b3f1403d4fdd817a0f7439687978f821e5a7edc06f0606057a7ecc21704853f5e20a808c9fab043c7e34fd380ee00140a84fd1814a3f3e164871f1f9b1f143bc4fcb813a120406d4fc79f8e02f23a0c7c10e813f263e0872c9f8f1cbc3a181508eff1c343bf4fc580120f727ccc0971f311cfe3e1873e9f87019c01f80e702d63f0603b8f9b817a3e6c3884fbf8f761d327d7cfaf0ebd3ef60e781509f771f0c3af47498f8a1d223cac7c30f293ee63e2872a9f6f1d440fc4fb5817a3e6c3a841af813206ba7d9c15100ee3ec639f8faf8f861c427d6c7531f571f1439b4fa381363e8a7a3c09d1e8d3ea638687669f4f169c3154fa58ece02f438687309f470ae414341b3813206ca7d0c217048106ce08f81b29f3f0b247cec0bd0eee3e6e3e187289f3301540554f97818603141af4f958d721bb27c9c6c10dd93e4624a84609f1f02640d94f8d8d721b7a7c5c48f0b313e2633386fa9f0f0ed427e4f85893e16327c1c08503253e060f9858e9eff1aec36e4f7d833a06f27bdc4d509e53de636383db0a293dde06c857e864b1b4419286e49eeb3d2c01b4f738d8a1bba7b8c4d90a853dbe0a682fa9edb0cb437242d9898a1682168c2d905a2036a7b5c031006616fa7b4c6cb0a52053428b4f6785720a0a7b2c3bf08c1134621a8460898f131c06384d09ec7147c7b0c4d509e13d7e10c82829ebb123c79e4f29870e3ca27adc09d09120e1c2224f59822e04f27abc7c30eed3d5606180c70af13d4e24781eb0af11e063e187809ea3031c06b820e87bf01cc1ef4f4f80da03ec0c3808c8e871eec3a145ef87c2179e2f385ef0d693d3606680d3006d3d2e10d821d0d693d26039848907bd3d1e24584449e8b1b342bb4f438926036a7a0c4851e793cfe6c88d0d0a1a361a79ec1e10af13cee23684a69e7303ec0ee8181041d1ed63e187b49e6f05ec08b813e9e6b1b343724f338b2e3cc624284ce9e5f1b3436986249e5b0ad43414f29813a122421e457b813a0e0479445778af6035c2bb4f2589063c92795c06d01fe10440464f2988b2120421e4f278906102c1ef4f258816133a791c4210a813c8615d82869e3f087c141462f884218ba78ec6b30d56078c0f283189e3710842a24f198962130c06d4f178d7a1b8629786e086530ca437241ad824e06b278ac5270a422dca789c6bf0dc13c4627084e3006d3c3e10f82b7049d3c362ad84d90a813c2e24d849f16a1) (ReplayFast.packedGroup 6 0x6e465f4cb1996237b28decdf3037632da19dc19d067546ee2678464a01f00ec03c900f0f7946e617082eca36f00ac06481609a33198434d4cb19a3206ec65851b5836a06dc64451b38372331a8d8cce3036e38b28d7cfb102a146b613b8338a357088411186b4a353024c14d8730a34f15fc06184cc8e0701a41098702a34b025423b87b8a347038c0768bdea34307940d5519f820246760ef80daa33704048ccc1e101b5465e24883e4a32b135c2a151938b4e17228c8c6c10ddd364e6ae86291b25463e649816f18f1463608180f519213f963148fe4a31700ec8c4c44b014d461e29e8422a30b0ff41fc8dd099a70a6c14e8cd2a30718a42125181839e043c0d0517fa0f61c828bed00f014942560249094a2f7026c15c80daa2f303a403b473787f613bc39b8078a2ef042c0878c7a8e6f1cdc09a476d80be00da2dbc5b70dae1ad213cc29b05921db413c517585360854145827aa2e71a24166517183c6047c0b0515b8912456a74fc2770c8e3a7a8b7c4931e5945b61358192a2d713548b4c51d09e5459e2d286a6a2cb16942e34147823206aa0a0c147003e05028b1c3b50a09458626f8f86a2bf137c27e515d85763d7a197c32f0dc9456e1c383e087a308b414a43c7878e008c1e8515985b60baa8abc4df09fd455626f8502a2a70eec2825151877e174a8a7c5af0c71453621a854e8d731ae436e514b8eba1ea22d8c5b30b6200da8a4c4df0a9d451e0f7859aa28b19ac06d5143826607028a0c5210db944fe0f29108a27b12542cc513b8d7a1b7289cc2dd067944de10c8284a26b02540479130a2671adc36e5131893a114a897c485098a036a3ccc0690f321e5c7d4872d001e090a896c09508f21ee2895c09701ea036a864c1f721920292894c05901590d3e19a834ea24f1104222838108d1410e1ee904300f544960ed81aca24707840819048a24306ec052511f8b6a18e288ec04107de0f748218078998b0fbc1fa8eb29863447461880df1989447607380e117d5446e02680aca23300947c7511783c6047c0d541ad8a9206b288ac0a5219207e2889c32702c144460ea82f702a140b607482a3042e40b2887c119221b076c0d5510b81ca011c22780a8a21306ac0d781270a9d3f9614582151fc9441e0f4815aa0c716f483151058a7615e2881c4850afd17e6019811b023a0f9c2f9c5f30bf21ad21c5c38b07121ad27f7c093054a0cd47f751019f5e090a87fc01f02b543f608b817d02b541c63c29070a1f719a437c50f98426406c7d78240a1ef11c43dc50f580de07a406d50f380760fe422790f180f243be80780a6a1db016c875c11702fe04f2874c6730df13ede39f8fb6a1cf198431e505380de414a872c5a50b91438e06f90e1807601da86fc2a70e59437606c84c8a1b70acc0f6904aa1b307b47a150d78d061a0486ac5b50c7d434e2c584a2a1a3198c06d50cf822e0582837c1e900de41ba866c15b219700cc1ef50c98e3e1d4a863c383079942c624990b0a18b0c4418586b4a187123c1f34f4385823d0a860c48f07c942fe2d7863ea17b1ce439050bb80fe409425150b983d240aa85bcfe903f142d61bf90b3891e0f7a858c6f721310e1638a8739070a01e2803c0ed0376010c80350af85ba0ce2856c483213d42ae22780a6a00f0a3480350a98306057a853c48307bd42962c581f8a147120c26450a185c20cea84fc37f07bd427601a83caa1371ee47db509985821a0a84bc031047142562778134a12718fc2d785bd047142461bf83e6a05b0a3401d902ca11f07a40af508d8baa0f9a845cf4b0471422638a807aa09b03a41fe904ca10f0ddc1ee5085822e05627f2c29b1fca09ea841c7a70945420607a80aaa0ff17441e6507d8e2a01fa83dc71500ed404e0e381b5007a404a83cc0f920ef117c056507586fe0f32816c27b205a01da803c0a5200e09ea3b5c093051608543b543858a3e04d21c1c38507061ad2839c1d30f71415e03b8fb11f7941363448473094940de14e8fd181c601141488fd0a063040c264502b822e056a18ec16b1f790c5618a86ad06391dae14d876a9fa3023c7e84fd7811e3f5a7e2c08f1f893e960348fa49f9301a47e44fdf81c23f7a2f7c0730bdd1c1603587049f8707247e1502781d640da811c29f0599404604a90269fa7023c80847c58392415a3e1c07320991f060e48fd28f7f11bc81547bd811e40c203dc06500f501de032807680fb019403e407980ca01e20d0c0910341090603482408153023c054427b812609ea0d1c0910345069e04881a687bb01ac1ee40a5811e0292212c0950849069604881a4848f01a4123424580d209120a8c06702a1108e04a8422884f025421340a7811e029a3ddc49d08a109fe049827e88530254214427d812609f2384c7c10e111ece3e087b28e731f0439c47b98f86408a381c7c30e051ede3e187b88f3b1f0c3ce47878f0e1efa3d8c7870f611e4e3c387928f171edc3de47578f761d5a383c7c50e0d1d763e2878a8e171f143ae40198e160062384c70900311c1e38380188e071c0c00c501381ce01948095071866a07441528348a08301a48204fbd821e019c7de5065838e41927b3c09b1ecd3d7e04d8f5e9e4f01cc7934f2581fe3c92799c1031e6510f604e843c8163025c058443f813a10fa221c09d0885093e038824e8507026c14142858136)) (q (ReplayFast.packedGroup 6 0xf1402d85d29187083425e859c916f05fc0ad48b3833a344a456c8ad116623bc09889c0916704b40998952915b24644c6812f14d1211e3e987e902661f6a406c847100a04c44064847825e04b4423488f833a150a441c0a3038521f636986f890f713fc28284e1079521e61d088738b4e1712433c6d506aa1bf2431c39d0b89217e2e3869d0dbd20ee26f85970aa2443c8ab481b83be45ea315c81b0d4218aa276c6a109da172241ac5af217e457431c4831886a119a412c5a50b89208e0518456903715742a048138c8a16ac31547d980b202c2130c7d904c232b44404809a20201ea130c7d904c2202430f882510fa21d406680bf0c4621cc267849f012e026c6748e95051a0a3c75582631cb12026130885f236e033406580c90dca1b3c366886710f21a141af888310f619546e5814d0fc6082c8b683728fb3098440487d910261b9443388350c4e033406580c90d9e1b34418868506be20ec32a83431d8d204e13080cb0192026c411888f102609dc37286cd06be206c1a18e909047098406680c90132208c29d819d0dca1b3443385811c16218c13b856311a5218e04d80991bfd20ae04e809708c9208e130882b104609dc431888f8dca219e04e809b20b5218e04e809910c622b2415c82b013a0264431482b9e6a46fa411c0cb0192026c7488f3506bd207e09791c68fb3207c40487d904c2033406580c9013620e440c88232386235c43388b3101e32ec416835f11ba1a0441588d090cf20e440c82e1033a219c68988d090cf470c04e8097013642fc232863f096a16d43124823813a025c04d8099112e028c411827711a242fc433888f1165219e46388970196032404b802f003a203c65d88a7079e0d7c46e83a3068633ba411c0970136336240fc7d910ce098440482e1103e208c40788b31072206444b80970132028c447c19d195d208e40788b31072033405f809d012e007404d802d1046234485f863d118e119c23283b5099e1a5c40c8859047206741168df4904720e413b880f11660cf40ce8818903f1f64433883910120b8413088a7104639a440f8f8911a209dc46191ad11ba0cfc36488cd0da61bec321862d0b4e231c46b88bf019a02fc4478605099d223e04e80970136118c45b83b7093e223a364c6c90b561a9a7c4c09d013618fc2d185b50d4e1b24466481f8fb2219c411809d012e119425b881e9d471b4c7c44ea1867e1bea734c09d0132134c26b85551165230e17083432359207e41c80cb013a026c01686930c7a234413b881f111e229c066802f003a026c3048615119a0f8446383cd07423a8c75085db1cd1208e3ec886704c2033405f8823118618842664ec585223362461c2610fb2219c41c8823117e230c31088d69187225c453809d005e007404d849d116e234485f88c7079e0e8c76648b784ee3a52411c897114e22fc06680bf005e0074411888e9157126c34548679012098406680cb01920264433857923961b341af88ab1c163b141a191bf033a206a455c8c31156157c45b48c38ab6158c46151cb84c21b928a0c37b1f7137e634984ce90cf098443386e490db12742c64867819a032404e80990d561b342bf8556904713241e4849907363b32404c7d910e209844338809033a21b4411486784c2027404c886710c7155435586e48fb309843ec8ca9101237e443190938d7a45026fcc80f10ce0674436c09d012e007404d80991bfe32bc13b828f10da424c6fc4e9f8416063a68accaf051e37e265fc4b50b4120be0458192905b027404d90bf012e00bc00e8cbe90570d0c74f48298746171240fc609049d1fde2bc86fe8fb3208c3ec87f69007349c68b81b7190d1fde68a882a8fb3208c13091b70fee203c41680990fb2200c0ce880b829a36523fbc6bf0dba149c417820b032614ac045882884c346dc13087f71046207c19587d905c2202c4158d9f82620bb2405c80f105a207c19587d90132200c405812d033a053467d4d158d7e450265fc46708ca12d41e64cad90be32a635f86de90830b6c3f9481185b60bb2405c02b003a201e195813c84c309843fbc85f06561f8c42082db10161fce09682ec8fab196c3c5873084c30dbc19591b7013a026c1308809100e1f5413b8813217e20443eec22d1fe51f563ea802b003a04f404d87dd029a34023eec7d501361f740a68d9e8fbb05940b98db884c300ac195801d027a46dc04e8097013600b404c8cad04ee32fc68a8261193232a40b287f70fba42fc11c87f3045a32aa65fc32b0056007409e8cad012e0cd41b08cbe9bd3348c0db8c7e84c30a3414781bb1bd209846f24d15812e026463d828d051e34541308d10a387027404b84bb08c932ee04e80990ad6154a656c09b195a32ec0db81b91a4932ee65680970136320c0da8cba90931084315480f813a02648e147eb901e21243ee81330fd52126097812d1091203e3ea88070262203a8e4ccfb18f206dc67e4f6f8d963dba8e3c4d50a4613ca8e2c13305d93a76365814d0a46145a735c27708423a746db82f71cd537de21086309beb025c04d8099195637d41468df6a387137c2aa51c18ab2150a2f2c5e50d69379e24a868a9a2709dc19e4cad812e026c04c8cad1bce06ec68951bf916e0d0c433433b85c20cea8dac09d0136439a8d8c5a70b8d37b68d88e04996332fc6584d298d7e0bea65fd1b51a52) (ReplayFast.packedGroup 6 0x34c265802900364862615c0c1003602b25efc8b923f6165c039807100de01b4031844717be09946158c6b182a31146198c3d18ce0724025826918a203b41ec8d4d17d90f6614e821305220f626a6c0c1003602aa1eccfc501520f643908cd39fd6090a615c31f17be0994615806d00e630e4036807304d2313c0608025003604f40558be905222072615c06f00da0fb45f5c50d181d2f7e22f8459088e22e48fd8597186201cc037806d04ca2f7c1b68d4c97bf353c03691a301a201cc0378063004e0a0c3e58bdf17d6334c61c8c09187a30ac61d81c9187e11d47da4cd3808a3f3c0544c3f82da07240fe4beb80e201b414e829b187d2f7e03691a300e601c4037806317d22f7c5f58bdd19a6072423a8f9e9a9f034403680270506353c5f0828b17c5207640e8327102220826a7c28d052230d26a6cc4f18a214346054c619c760fcc71e48b9917230c48f788bd18c20fd489d4c61917230c48f788bd00de01b46998c150a27144c36e48b9986247bc45e83e901a60304039806d1a9a318444e853518d63bcc1fc83a11df6353c45c4c619a9a034c06780731a663bf463084fc9a9b30c418f807300da35346998c6b1da635449038d5786561fba6a8c0cf018206241074d4f8c2a133a6a6c3931a660ffa6a2c69f05d934ce61891ef0a5622f2621c07300e23a1c6218e848ccf398c1fe8e60863f0c7c039806d17f6199c45dcd8307fa3612333c06d00e60c7c5fd8d8700de3414060801b1176165c6c2818d02de0fec6bc851f0fd2455c333907700e634746968d45191922ee61883e901a603048f788bd099e182445d852b23de3dfc45e431f9a660fd41f783e9063e1e8c6a5c3f507e6363a18fc3e91a660fbc1fa83f31b22363c06980cf00e601c4037806d0b2e35f46a78d0b1a6206340b591e11a96455c27f85810d561abc35986010dee35dc18f91e49a9700a400d8d478c0e0f326a2c1b70fa52ffe60083f117fd34ce036806f1a5f2fc42868c009863160c6184d2581223f7a687c07100de39c47598ebd1b7e395422c847d05563adc04a8fc29a0f0aa48194d0184d23ae2618c497106714942c647a381a6030426484cf1bf220cc0388d4b1afe176c155847d088e1a1c0688027186235ec1bd87a30c4e18a41428d56986301c46a586991ac203a46bf82ab088e0344013845b19160a0c6ab828d1fb240143de4833888e1a64343845908be20cc6c580d1004e0a0c618884702c635946498d93205a3572419c0711a8e32040388d511a9a034401382830c7a35141468629106530c603780631862343c6b38d331b1a325c074829d02d6072404a847500763f02618c06f00da018c23e8d01186234bc6838d63191e05ac0e4808f007639a2680c5db055611f4068806f00c6009c04a837b0f46189c31482851a02320c6a98d250076037c0b581c91cd301dc38a8e68a17b371c0b58e32a0ff0fbc76644a18052006c83f449780e601b424b84a118ae0ff47694df1a2fe029a28ac1bb2179128688c84a1092e1454904921c996b32d46f881b9198532d60dd81b5196948260b183f907fa0fa406980cf00e601c4037806d0052006c9048ef31bae3a1c6c2818d0af2042c8ab83cd0ba2398c80d87110e7e44441b48eeca43b145488c83fd092e47bc039806f1bae36140b3921b8dc61ff228ad11907fa125c8f78514a43318541e5451582521b8c42a82ed0d4a1a7c28a520380e601bc6d181671a59476e21a8638a233149424b806d00e631aa24bc49f23de0fc424b86e311a9318626f85789897084c8ed449787d60fcc1f8806d092e319a43bc37b0845199e0679118892f00a400d83e9092e18541e6449787e60fc424b84a1093e034c06880cf00de01b40139209182a480c373857922ae051c6138091039e1f5433086670dee0a146308c4b066a0f6c43b47d580e201b4622806318ee481415587d4a42f09a434d5215845a172a85ec0a7217a04d2909d20b18ad410e00b8007208548460208079241f0e9c3ae8712a3d301bc03691e8a41b07bc2c7520b87e60fe4764520980e601b463a83f31df9481e039806f07e6375c0b58e44a23b0ddc88e4c4380e601c403683f107fa310a902c07300da31dc2ed8c6aa407034c067857ea40301c4037806d188a36c40b58e24a3ff47fc294852d110d47fe3f785250fc947f63ae83a4a3df0cb48f751fb80e601bc0368c75182e143463651f98c4637e28f7d1ef23e547de36091f58c961baa8f9c06f00e647c67728ed50a1a37228f7c0d3019e1b94366857ea3db316c0b68c0ca3d3349c8f48bf900de01b48f5c165181947a60378d2700da30b2693cd2702d605c46814d279a4e059c6d051e782d638d2423c0cf0182083a406c80d108d479617b87dea3c701cc037806d1b86315c0b58e2ea3c31fd41ed87e4a3bf13547bc4df981a603046fc51dd80e201bc1aa8314a3b70a747d247058e0a090a8ecc21323af0aac12151d58946474e84487aaa3a30134079808ca39f008c014802f006a47367888500a39711b42248423074a1e343d051bf9e9a0f828b6c49107c140ee15e903aa203031c06286f70d09416e1c0843c9f1304340dc81a29d231b5437d4e698542038c39647a3884a195c3c587a29bff14f40d34df5871e1ad2677c0c1017e0e0402e8036995b05ec0ad49c18a963ca2123c2a3048d2376091816091a7))) (q (q (ReplayFast.packedGroup 6 0x330e060801b20ed31861b7839780e6335c717839704d238a23e7c1d51a0d0e5e0a5807319ae38bc30880cf004a352c039806f1b46042c094920300e238847f187110e263eac38f80e9007a0fa409a84eb18c2390c6a68e3b07360e5c0538cc304ca386c38180950f9e116c7204d4d80e600a400d83c9088e117c0538cc298c301cc07483e9018200a400d849507f231841e48447014e02ac66144978b06125a66fcfe3053a3e6a66bccd70b42335c66f887b0c22052c0b880731a9a404c7074d4d8c22052c0b884971aad337e66b8611029605c4094807300de01b4768818b092e1fba5f6c0e717d9335e067807300de009466b81c9038e06ac6cc4cd787d2034c0608d510992111c2678611029605c403980711a9a1a6466f8e771cde099466b4cdf8d321a1c0b880e7007a01cc03b87130e321c7c3bf8c7719be0a741664d518c22052c0b880e7007a35446b0d07b0ea935462c18611029605c407380cf00e600940fc8d4b9a9a06ac65a44978b12125a63bc1bb01c2029a308c06d00e6315c63b861106de1682636c043037204d25f4c7390e9521ee0678025035518460a5806d00e601bc6088c7718da30bc0b2810b02520fa406980c10c22132c2238c6b031a147c3f4850508be2fa428ac04301c21452308c14b00da01cc0378c1118ee31b46178165025212ec636806d00e601bc1f4801b18d60634295851f0ffa1fa4308887a98db01b4039806f1822165c636850b18d531de036807300de304463b8c6a9a1f1abc2814c778a1634ca621c2f70f812fb60b590b700ed2f7e388807691770a4405447d185e63f223d1c70d094d199e32585de87b30f6462b83fb1d910f661fa83ed18a9052e0a5806f00da35841ec88bb0cce1e8c6be8d4a8f4701cc036806f17be31aa333c8b900e601bc3d1866707fa142c6ea466780e6310c2ac806f1df63ad46eb8471053a099433385991aa239142c487d11f851e8e03783f507e614446ee43d99ac2052c2ac806f1af635fc1ec87a307ea2fb463b8d0a97db052c28887a3829635846bd8d7f07b21564039806f0f4631dc68247a39af6052c6b08d7f07b21564285807318ee36121ecc07300e201bc6c183d91b0a3ad46eb8e8701d20a740eb8bed1c8a05ac81983611dd90f661f48df91b06034c06084c907de1e8c5f68d0f07b201c403785111b610f6607483ef088e01bc03185111b4a37440e6826508be36b4652803f07b1343e1f78e2b04ca343a6c1c3e923fe1494295833111792fae039806f17d535fe6bd8073029601bc6bf8beb97d63b4a6bfc073029601bc1fa850b1b8535ee0a58d7b1afb1424039806f00da2f7a6bdc07300de01b46358d4b8a2230525ffc36f0b3522ee0398bff1a9622ea5ffc07300da2ffc5fd4d618296358413488b89ac315641f480d301821a642678c3186e2166a5f5c5111b8d2f7e2858c10917301cc5f583ff87fe0fd43e5c3f31dbd0ffe769831f87fa3b420a5c31f11722f7c1ff83f307ea052c3e582691dbd1f2e1fa806f00da009400d87cb04d2064c09e4c2b84d23b3a0a5cbdf07fe0fd41f9831f1172052c6158ede82970c7c45c8bdf07fe0fd41f7807100de1f2c0a58e3f1d9e37447418cc501ce05ac0e4829d20660d84775481d842e3e920a5c31f17be0ffc1fa806f004a006c0a58dc71b7e09946d68d4d194a0a4440e813c82970c7c45c8bdf07fe0fd43e58c3102963ab4715826501ce05ac0e48d611ca9052e18f88b917be0ffc1fa87cb186201c4074814b1cfa38949008265039239346b0c03f1a9f35fc03b47cb8b2e2fb4772414b97be0ffc6b083f51a9a052c3e58d4f1af633ac1488e5a9a9f006c013823899eb08b417847cb863e009400d83bf0289052e1f480d3018200a400d87cb1afa0a741fa844708b2052c6758cc719ea099423a8fc319a1052e14e80e907ea01bc031803b01521c8438a8feb00ee42f40b582651c3a084c1ec814b04810ffe18f88b917be01cc1ff8d4f07fa30ac7684d4f80e630ac7694c4f85463f621ffcbdf00de01cc6278dd711720c7c6a785971c8a05ac0738c3107fe3bcc020807700de01cc6eb85971c8a07240b580e71aff1c5c3ab81fc87ff313c24a839307fd313e45c831f17be353c2cb83e901a60344039806f00da0fec6bd8ec90326478c62784bb0ff214ac3fe86e50d9e1b3434187f51002192c76b4d7da432132a6bdcd79063d335e074807300e2392c66b803f052245fc3de4d79804a006c4034d678076415a6a7c0731daa31de5f6859a98df3b941348eba97bf22e418f8bdf17d630ae2d08bed8312009400d813c97d701cc0368c5718b60fc462c4bdf80e601bc0368bdf18ae30345f3c50d18b52f7e45c831f23f630c45ef8bed07d201cc0368beb189e30ac5f483ed17cd2fae5f680c107d2034c2658d6117d51de63858778989f03046a74c4d85223e725f5c59700e601b434c8beb189a0fb46274beb80e601bc0368c6f17d6318a637c06d013e468c039806f07da011c6088c2f02da072463791150522099461c4c6f819e01cc0368025003606dc0a28c25035a13f25f6c0c107d2034c26586870b2e033c039807100de01b4031802918d630546228c33039230ac5f6808f01c2358463383770d321a4c628920518ee0a7423e872b0e661f543cf87870dce195c3138581087e14ec637844d0845358606083e91a9f) (ReplayFast.packedGroup 6 0x452e24680da852b028c14a46138c260f22890c05701593d0e2408f42a237120421f4ea99d5213da88cc51d175944561d18f60a223157c2c750f3870e122421f50c989b21a9a443c029110d42f622c848109fa138426f8444a157031c222507789021662836c6c30ac61bba835c445090211a2821c1f30b29364e04e8037027a364a81dc321062940b608c813ca047443c2cd501380522232808c12905d9401e25c80daa00b12ec2cc4fef82663d5a6c7cd8f0c613f8e3258f948367078c0d94fdf8206133a7eccd450dbd3f4e2d2823c9f9f16947e2c2db20d92e065c08b889f6f182c5484b818c962e0259ac6470caa2cd27dac6470caa2e0a7cec133026223da7c9c4af1e87123434d4f1f9a9a064a780c645170d3bbe293913a9ddb0f6c2ef4b3b87423d8a599cb3316753bae20483de9dbb12d42344ed7826613ca764c13310213af64f68133171d3aee3258f929d73076c06d4eb782660bc2421c0291085087e10f82b705093ad636686fc9d67188466f4ea98d4a0bb274ec5310a66296a744c4d50d913a1e07591d49d0b038488a4e8383a23fba6abc0491aad1f5607387d48ccf1b043334e7186f2472a737c39d104939a607891729ccb039c8354e63890a469a1a7c2a5069d17e624885f89cc30a6c8034c2b812e30aa636c10d18d922ee02288ba8c57191c3154dff83a637fa726c0e52155392e159919e9c87135474e4e418086448271fc0e521e538f60b890129c7703b48114e2f88f24042715c03b1fa52276236889c9c53079c0a74c77808631da656c1dd195938960f4903a9c4303e405647bd81be1ef270ec2b91ebd06b60f381ac9c370adc78f4df980ae08e26f9c6090c420f826e8c441087e137c6c9c3810a0536462ed87049b1f1a842a24d8d8122024c89c4d878926360e15d80da9aff04c48e34d7d8d861baa6bdc3551d21355e27781369aa31acc18d4d4d82be433c0ca4d3381f202ba680c28b1f99337e24682bb0c6e19fa382d0430e0915f624981ed0dee15f2123c217048d331602d814499870e8c8c94cb791d2239c29a88f48a27144c8d98df298df1b1c35e86c317a531865998b390c8a2cfa599c64b0c8e2cca3f7c03b0fdd31164008f950ff930ae03680f31e85304e10982a90481303e079911a97cf013c08b817d027d2f7626f85509173079c0a3489d86f2112421148478bd645b2397c0ff0e5d1fbe06f917d00ed1f560e7816b1f6e0c723e9c5bb086618e233ec03d22f119ee33d80d90cf91f1e02c80aa8e0711bc1bb83f7089e011c07285230a520e948a584a28b27148c294852f16e9125e029841301190ffe35d86de872f1484293889c847b0b6c353414b8bb6475a014c0d3018201c403783e902960e5c11e802907fe0fd401e83ef07e636c46e88ddd198609a46528dbf01be125c2648df9088e378c2ed82651b5a22ec80291d8892f01bc0148397029608f41ff83f507e637741f78dd11986164c6f085971b4a05c424b45938ab22ffa1ffc06f00da30541f883ed1826303c6618bdd07fe164c2848c168b2701bc0368c150252165c0c68c0702e606ec3e943ff8a1234ca1eac4d709e1053e2a58f8e80c706ec07090c880530ffc1cb83d507e60fd4014814b047a168468080711d12059c0858fe30e221cfc88883691ddd00a60a583d502ce0e5c036812900de00a40c687c707de0fd4038806307ae053c7418c2b1c7e331407381c919bd053e1cb83d707b6052c1ea816700da04a40378029031a1f1c1fa823d00e2018c6618593198e389406f82691c563f8c14e87111f761ee40a782448b27059c43d806d025201bc0c687d30a2706ec0da8cb6892f01b4094806f031a033c01281ab0fc21f4c40691570fda06748de402987fe0fa41cb83d50296059c08581290b2e00a41ff859707aa0e5c1f783f50a223bda014c029198614441cb814b007a0fd411e80711d1633e47808c6f011e0dec7f187110e06099473243ff872e14441cb83ff092e0f541fa814b02ce0fcc094806f00da47bc3fe818d03de164a24bc8bd0a2247ba1ffc39707aa0fd428943d5872e14341cb83d707aa01b40a5812900de0ffc0c687c7186608f41cb83e90faa01b40a5812900de06346198c71092e16843f747d5839201c40368c4501a6033c060806304d2314414e80ed017a1d5c28891fb08be133c6fc857f0d0e1b9c3ea445f8b0607f21ffc36f04790f560a5823d00da05941b78c32847b052c036823d07aa059c0b48c5a87ab0e5c037806d181a0fd46e3423d80da01bc11e8c0d17ce0e5a11ec23d01d2037c1cb83f307de0f547558ea9198633721eac23d01be0e5c1f783f507d2034c06083d50d32132c675845f1d9d0f5611e80df072e0fcc060801b015633a211ec14b007a01dc45c83ff047a0e5c1fa806f1b8e0e5c1fa83d48f8b08e413746119dd23b743148e9887ab01b41cb814b025201bc0c888470b2e1444772423d8e221cfc389814b007a0e5c1fa812907d201c4037806d00c6062c3e383d51c66371c73e80290f8a07240858edb08ea0dec11e43d580da052c094806f03161f1c388873f0e260e5c1f9803d00e2018c7188dc51cf61f140e4810b07aa0f5c11ec707047a1ee21ffc39707de0fd476743978c22052c037807318c2370c1cb806d02520ffc7698191108e165c2858ed4805300a400d8d4b88b215ec66bd1570791)) (q (ReplayFast.packedGroup 6 0x22c6190886f06561ff40a685290d561bc48f8855b11624d2643d8550a3e301bc6f0488d8052223430786d891ab00a4446888701a6033c039806f0c4223542bf934923e12356014888d0d563e1c36a886f0da6232c46a888701a60304039807100de224c266849d1da239ec6e282f70bb63b043798ee2a697127431088d4a693157c46d53478656064a45ec07100de1ac4354831a910f221c45e86bd110e1b7c45e53459882176c62b48878c46221a9a1cd0f0ba54d061dd915e872f0e5c452851d117939a61508e68869f07441a74c2b83da30aa45dc0e3117539060708e40995b045c65643298da20ca21c2c16907093f1e0338fc6a67f3d7c98382390576453a99ec3f9008201e299dc7650e2e01dc0038242a67301447ba46e18dc24cde3668f6ca667013c04649278c861a2a370cadb0d7a1b84493532b8a5a1b72493d32b124e48a499946798da619e437d533589b2223a999c33115b54cae79a932aa66301741e4532f8ae21672996c1031fed4cae9148adaa6530834992514585ba1fca334c669228910b6216854ea64f0ad48cd532586b20d5c06d53238ad61672990cd7118b6059c6e3531f8aba3dca98ec63b1c36180281bcead1cb633ac81b8e7ca637025c04e8466a633026404e8554a62f054c18d531599b615522d9c6b10d520c62112c5b3046a092411253038e921c4a2fdc5fb0d69494e26f84e31f1d47ae1748f8e9d8b157c2c64e8f84ee44e2746c665261e1a6a72ad2531439349e6938c2d23d62fe2728c3b3239d393e7468ec51c9d338674b8ead051a33aa66dc09d260533466688e8f19c20a3c72a4cd199a20a2c1488cda99a333441468e50a6270abc14353118afe154a987c2af056a18ea986c2af05054c2e72d8ceb05223ab2984c1e302b539360238e4ca60f0864144530583c6047c0ac5303870200da980d2ff1a6230040b58d0aa5ff30cc60a81711b4930ce0b2816718654bf697389f4a5f70e3421e51078636441c18b52f98ac6157c5cb52d78dde3dcc96b52b581864ad297bc2c10d094bd624783e0a5cb4b9451752f389b213545b452f19b8e316c7568e7d0f8238ca977c55f15ed493e293924ea5db0c6c975c1230d694ba65b28316a5cf293413b8a9aa5cb2f5c13b8b02a5c718fc332828296cb0b9c5b2507980b241e2970ca0b143a14c450a52df83d6064a96ec0c5018e1a125b2c2e9006d132624284c89183157c5b248b59182156c45a52db89b2158c7bc52d98d660c5a96bc6c115ad4b562b1891496cb158c5b2495d8abe158c4ae52818a3a4a02969c55b12c515f62be81eb06294b4608d811d0d694b3e17483169d07085c74152cd89361a424a7c521129d4b2632386ea929f14bc4a752c7a592148c9635127971e148c4bc442b88ca449c2158f46a59714842978900961f14842958b0ea59325642968b18a58f147c4a448278052209a962c2910fdd4b0e35584fca583289c1168a94a57f0dfc1f152b387464aca776c6451dd94af6516822d153d4aee2ac913ca5731e7c3d452b78b4e08f295ac0c70b014ace1d08b0ca547191495152b1897a12b406d52af8b5618b2956c12910214aae1d78502a55304a4953526b8ab249aa953c3930a094a9680484a2a54746c4346828b25192c2e1d183a116154a862428578a53f059428b529d8ab21bba94dc5311f094a6628e9114a52f12742ca5295872617226a2cd450ddd4a4e116929185d61a8c2e3528f893e1a2a946c5a70c594a2e2458578a00f12ac8035289806a13a2943c22d05d54a160988810a5070e2c1f3445189361142940c5250a5225024a1c51f0a46250a93fd2590aa949f62498578a4f7048c0ae52798da61bea7c8c4191f213da626c855b1ed149de2108812a4eb192c3465273818e15fa938c48b087d49be1cd8f62a4db12542ac858ca4d7190c37c52698656065274ec021006a0f226c7c4211b1d14de29b8a5b150a14c45384537a4d23a7429b8a4ea4d3294429a8a66a4cf12142168460a377025c04e80bf019a46ea932c0290fc949862bb8ee4a4bf498428e852724bd498e930851d0a4e164c4ac5261a4c61484930526396ea14ac5884fb39b8e39f462d8ead1ae23b0c15482f702ce03a47d952618a3e2ca292fc525163149762d982350ba5496e2d586450c594966245857ea4af1494294890ea4ab157c2ad8a7ca4a714a4485525189263cf2927c52f0a56250a926c49b08ad41ae83584669f5b04d47d681f8a4970e0421f52498c322e9a7eac0671fa9491e2af8832a48b1e043a84d7d8abe35f2921c2630ba54906323868aa47f192c345523d85161a3291dc49d2473028c2295237893a1a4291ac55f1f0148ce1ed8666a4630e0422151d78d82192c8eb522f88323c32916cac522b228622dcc6d70b721ad2915cb9b1e1a2eb2914c6bd0dbd489e09681c0a44b137c27e91570702488e02e83caa4430e4c0948502a43f04a48ab521d825213fa90cc4df00be482602d8502a40f0e8c2785205874213c2901c6550d821baa900c3a309ed47fe0978922a3cb08b475b51e382660e8c75451d78abe1baa8eac6ab0df9472e3108a56a38f188452d51bd8a4e1ae28d9c6d70635469e11382f0a34704c4473519f85aa1a6a25bc4b71561464e25d859ca2ff1b3437c517d8d6e1b7a872c22d21c945e611691b0a2e7082c2cd5159845a45626fac38d1be9) (q (ReplayFast.packedGroup 6 0x22e43f3838f0986100c60c8de3124a30fc3aa871526ae14346124c1991721f9c0db80e1022e04f40bf8c190e2e4d6260cc1eb0eae07f40e590cf1c0a24ae0f5835506a2483487a49258fce06dc0708c0526ae1c5c3ab81fd0396306c6ca47e7836e058c09e811726aa378a1c7c0e1236e06dc0f791c90b3622e49a5805d0376160c60c93570e2e1d5c0fe81c50396072460d8e050b3622e424284fb00ba1f9c09c819300de433c1aa830b06220d442c0920d07061ad495880370b7a0e3a3f3c7e726a21f94495890f256246e41a8892498370d848758d96983303848db81b703de47242cd88b90b064d6c19f81cb03fa1d643bf8fcd26ba0dcc60f828d0522307460c8e1b21da306c602903b06560bdc492535f86f611d41ee4fcd9f9a4d761b68c209f9b3f3460f535b98460d84610535998424d5e01d8078a6ab05dc0b68c049bc703846138d9d007607240b58de303f947268e484fea6a7030c06b84caa6a324fc05188fea39307bc07091b7269a06ec0db809f0b06138c2cd81ad17e6347c01d817700f21c5c3ab8c3f03fa47240e2815aa69b06542cd818d09fe0c8c0f588dca4971204925534b83de16829a4c0a312154c260d591f9803e47e290dd21b21e2345a981c1e703554bfe0f5815ea43707bc693520d819a203c2c051fb861a0c141b951b783de46dc07f85a084f308541458278a3e7042c8f951f980660f2a8f9c1c902ca06ec0218fac8e8307243a08150a36f07bc8f9859b236e445c45c91e6a36f07bc8f985a10b3609ac195841100da0dcc8db81ed23f247ec1a884e302c2063a8dbc32b090a1044036837303da47e48fd88a509be063c8db83550b0147ee27d81ed028e47e60f6848523f211648fd51f983da12148fc91fb8aaa160499286f71af609828fcc4850af6132c30a9224a3e73cac2d051e78656063a8dec7930e4d429607790a4a1e3047c9844f59809e3d62869c04f02851e66244838707cd00463cc83dd0022005c7d2509387e2434a83bc38124e1414623f865ca09310d42aa50458ad61542814c56920ee153a79fcceb1c663a2e0dd81b71ae222e47044e6580be414411c4e4788da1292722c05f04710e3e35785510aaa0e3c9384db1891610f26b3c271215d198e7a186630c71273e100898b86a60dca1a3c1d9068e2faa4c1cf8d13aa18344e88619139e16942e38983045a262a5f5c0f108e23e7a46dc05f19b5236629e8dfc91ab03c482248b580ca40a2454c03d021a06d407381a3260601e2452c0ff00da07b4824489981360adc06d4893880642d2448c10d038e068a435c3fb089a43c2111c2870506088c31c485d8b0e0734732485b823e38a239bc03d0e6d212e1bb83ed09de0e9241ec5af0c75201624e85908fdb198431d47e182d636b21cbc0cf10b6221c039806f072e1f848f78f350ab21bf437c836911520da48f78029110e1fb42c48805029a188c3f2480580de47e46ee47e1910e0e5c40287e1029a486a402c5270a521ff23f0c029018201c4037806d003630546d88dc704ca09a46d68dbf007e0a74074807b0e321dfc16482910156329230ec0e900f50e5e06783970fc21f7a1cbc3970ab2033c30e87e18642477230ed1ef1e2e21ba1cbc0cf072e187440287e110ce20f2402c86710b91fb6039806f0fd91f86443852917d6216c3f047ed9b4a144472247e180de01b437e836925fe3d5a30ec887072e156c01487db0fca1fb43f0861d0c461ff230ecf570252455c84987e8872f221c8f783971dde1ff21cbc0cf10b6221c037852923e647ec6f0816b1c8e0da437e41898c1e21aa067c0d3019e15fc443806f00da06241cb81910c3a20143fe88d523dd201629493208c3b01bc03681910a4e4c8446a8ee4872f0e5c7c68887072e0624037806d0c3a157c29491ef0ffa404c0c681ef0b221474452807300da125420b83b52696224a30ec3970312034c067857f110e01cc037806d0abe47bc8fd8de11e7e059c3fe920d03190e5e1cb861d0662236a30eceef110d0e5e44388010a520cb46b3418981a6033c2bf8887072e201442580291122062437188db23de187445a88d909be457c8a48f87072610643dd88989acf1b8c46d4189910e01cc03785270a52236c40091ef031222a628585090b0e368a425c39710b6221c42585270a52236c19788009097034c067857f17d647ca402c3970252221c8b588a8872f034c067857f110e01c40378025003620140a181630abe47ec8f783971d16378477281891c8e039c0e48d071ffd20fe06f8d66900b4d2445a80d3019e15fc402883f01a6033c2bf91ef110e01bc8f9884b0ffa14a46f0814d064221ba425c0d3019e15fc8f991ef02520c8c8f3483fa37a221a402d1ef110e215429388051096033c0128f8f1c32067441f534981a6033c2bf84df2691479e408886e9b9337248f38c5c90b74d34899885aa69f106431c534d90b6149c44351f180de01b41958190a01b18dc21f48b1845a4592446c19d2019216e443888d10aa47bc366855f10b5223644688b1114a221c8b58133102d3fa607381f71bc73fa403c48b1910e22c48f748b5910e157c45a48b18d9a188c01488b091ab157c400488d910e00a444691ef0d9a188c458c55f1121223646a832110de0cac3fe814d110e14a4037888d0da6232c45891f11bc601c403785db1b6147c6039806f1bad) (ReplayFast.packedGroup 6 0xb8419c434197da0d0439142338522005c00487610e3e1c2c45d82330b520e642e24c01823204742a84bfd897611825fdc65f223d2fce04d82bb26592fb60dd8722936b25cc2918b8493630aa412249ad8d564b624d4c47d1b2125fe0208379089a483c495c0df00f524960e580ef0e6523ae33d867f09261bf2473c48307c9239699286fc91c31664081859a906b20d40dc81b5198120d665981bb1bdd1d663ac8c8c8fc3324c68f81b71a611f5668d81b71a551d6669681b71a391c8e65e81b5195d0d060dc8dea84e7231c41c822d10b106863ab877c800b46dc139834102fe00143ac87e082ff47b40bb816b1b8d00162c180e1236e05fc1398341000a01140d0872302d605b41b68c5a8e471c8c1b68c0c8e4705dc6e3836700f6373c38b81cb11c100161a0827302fe46dc2c188e50e4600141a0816300ba04f40188c1e8eb3068400282730682058c27d805d02fe04f401881191c8a0c8412883bf077626644d687d512fe4cfc2aa89a9106a0d844d88e6b136906860f791b7000a09cc1a085a10b3605fc2c183e90faa0684856875891cb23940bb816b1b7d23964958c0a8343058c02e80e106da0d8c09e88b90062042449281c703f61d4c3a481a111ca4c34624833518a51f560f780e1236e0014139834102c6166c2d0805d02fe160c2bd853b0a9624940e381fb027a1d4c084874903451d663ea81ef0b36160c3ac47238e461f8647581770fc11c8e07090591fa21c8c05b88e18eae07ea3acc3e902c6017407088b9027a24940188033038e07ec3a987590ea21c7c3bf905911c2306c47347d58faa05ac495c16d18a123861418289267e0a6415d88e1229e029c22383ca91cf239c01d817717da36e2475cc3d02da3022473cc1f1869239601d817717da371a470c08f000200ec3dc8c3908ea30ea45bc0311ecd2056018813c900f0b7417747d59b7e302c1fa8dbc8e1300ec052441f881e16821a0c00502fe0d0409488e51eae23821c7d2d102790d060f78273236e4d1a139c1ef000a166c2d084fb00ba05fc8db806f022e07ac1a08273013a11641c08cdb249616f48678b650d6a0c441b9930f20950d060f58117116d09ce2cd81eb09f609cc0a3855484e716842cd81eb022e01bc24a805d04e60dcc161813d071e0d0432182b520961a3c40a434183d612141a08f1e871f07ac037848505a21a5c13083419d221602139c5a10b3607ac08b848500ba04f4139834106a2433a1a0c59b03d601bc2d0848501b63c7c1aa92b484e702fc49582608423058c0ad41a5a3560a0a002d1b703de4d3400281a502e6166c1eb930083ff122c2a5905a834b03848db817f000a13ac2c191f3034a07bc9a681ff0eaa1ce4636859b100e0f5c60241a58b060384002804302fe05c46b081fe800b07bc00285a08227122c82d400583de46dc9a6817f000a044c01d81a50422071c0e68c2321e23482108c0e1236e05fc0f7934d000a044c01d858303f642243aa41a5834a07bc1eb88071a1633ec0bb81c71fd106960e4816b1fd1044e0f7859b07ae30046978bf102da2fec20188e6800b07bc40383e9215a07bc07091b7269a05fc0478583071e071c0fd87550ea61d4438f800517f600ec05380a50b36111c03281c7090a0f5c27f91571b0a341497d8177021e3604475841f08361c243dc821104e60a641418d58800b03840bf8583236e07bc9a6838f038e07ec3a9871f0f3e1d241a0833f0faa00141eb8d2e800b2f74601857b08f62ff41bd853d0852068c0d28005022646b405247d5a36e07bc1c781c70b3605fc2c1803b07ea46dc0f7934d07ae2fb4685434180d603840bf8583236e0e3c0e381fb0ea61d243a8808f17e6455c2bd8d2f07ea35dc6c58d0b08ea46043ea83410f712fce8db81ef269a451c1ebc1eb09fe138c0ad438f87d242b41eb417f83de06dc0dd934b071e0fa40bf90ad17e6201c68f83f51a39308e0e681c91a192fce0bf81ef236e06dc0dd880717e5308629d8f8e98370a3414d82c882ff4d2c1c791b7036e05fc0f7859b11720d844498c1b1841307e2e88e44983b46ac7b34c1b836e3a2c1fa8e069833407c1644925a6aa309c0b58d9c82ff0e3c9a591b703de05fc1b98c190b3622e424284fb00ba04141f481b701c207bc2c190ad124a04f40b1819300de07ac6a6903f05e6381c34c84cb08b2155412c85810dce306c61183f51c19306e0e58c1b248a07f260dc34d05520a946fd4925917206dc08b89251c0e027c0f7850d1e7d30660f7817f037606dc07091b7013e160c9a6921b18322fcc658803b0396353a60cc1ef100f166c0d684fe82ff07bc2cd838f07d24d2c0dd81b7236e05fc27f90ad035a0f5e68e8bf307ea347a0bfc8b90b0646dc0db838f26960fa41b68c19100e05fc1d9805d21d6307460f83d70076306a60fc16302da05dc09e81171809307685a8e1098370ecc9a5838f07d206dc07091b70b060f5c83d875503fa30fc0e58d9687af429c612417f80ba0f4c60d813d02fe0f5a60dc11707ad201e02e83e9079600cc4034c1980ba4d2c1c791b7036e0db41d7880707d2160c08b90a707af24941eb816b02da309a1ebc0e1011e249403381c903fa1d543ab8715183214341eb8e0d1c060a7c05e4c19a1c23092492cc051b3a0fd46cc47e7880642b21c7d34b03de47242cd848500ba06dc07091b70b06))))) (q (q (q (ReplayFast.packedGroup 6 0x78c0f3934b98f24c4664a850b19253ec66098c91063a08fc6f28c81038a327c0ed81df17b631ec644809105521ca218ec0eb265908fe2ea9311191a08fc5ed840d2622323406b83e4847f4d2c6f28c81055208fc64493591f620c729a5c5d52622323406b934b2122322a9a5c04126a14cf603c800907b94c4679f8c7903d63aa2609d32d1bca320403481c5182632240ef81e903ca07b49ac8c7d18f231ec64a80e701224cf49a58c8d2622321c13490ad190a322c14e80411f814c4623f8477192e4c44647534b982632240f68c9503d2144463c533d881214446465311870e211a609d311182631e40ee8c7d01ce07ac64a81c5267a07f42c38c92a67b4c446098c7903ba31f407381e318f602440f58c951bca32041548069038a1d443ab87b9267611ec2ea934b191938ee3458e3a98274c446f28c8105ee0aa4609933d18fa039c62190f926b54d761318c7e98271d147d48de519020bdc0e28d07182603a49adcc7f04c6321234bc697099d3ec67d8807ea6b3077c0f48c7d02d631e29a8d3111bca320403481c51f82024463d81e303ca4d429aad1ab05094d467028c88a69711dc3cc8c8ea67f03a4996533d83ba076c63c8fbd18f50c760ef81e903ca31f418e8c789c8f391c644532d993e2f6a993c1dd18fa321c0bb826d17b54c46649918f02ee077463e425d84ba3202975c3890a054ba612d8bdaa3db03a48f652d9854247b218ec31d18f54b4e80d8c7ea4970954643524581d622d22fec5fd243712441f3520f83d20582906c03f21c140e614f82ad190a325c0828487207147fe0809052a3e711b41bc8424a3db0964642425b84b6321a8e9cc85239309a464351bb866a069a8a0d14103f946de09092eaa303323c3cc8c8ca283058c0b5815918f1444e14d828b17d943b61f480dd1922463407f8c7d17b6324c0bb807ea1d71a2416550e1990e094463f50a98c4e0a1284ec06d01fa036a844c1cb053e1ee264dc093054a1cb2040c081193606360c18c8681030604040818d1921021e1c58f2681030614037846f08da11cc6468c8f192e02741c387991e92021c36b85fd01024ba264dc195060a326c6405033a31a3f46237846d08e632346478c971f5f17ac3cc4c9b97b6058c17980b508d6324c0ca830705fe0c0c644818d192211bc1fe8c8d00fe4a0c38885d51fa106360a98155193603fc0c64c9b82aa01bc0b182f31926326c5ed8195060a0c1c17f8c811f5e32341c5900f8812429a7e8cfbb13613ebe05a80bb08d60fd423a847d191e325c04e80db0576320c10b82411f5e01fa7e6c3871e4d021e235809d08de11c42398c8d192a325c1c383df010e43627d6cc87060a32023b6c3830ed93e761458c829e7f14346494ef589263aa664a850919253a86075807a9d230fc46494e8b85160b2a735c305190d0e36245838c9c8f0c04643401780d21ccc7d287a5002e10a240ec09310392f7e1228fc91f76000c5ef4e2d8bb611f43cb8feb07ba384600b814a9c1b03c415583f31351381e22c924a98970a747d28c4b042e31fc70e8c829013000c00788089c0b31e48c790329c071b9c2bf4dfb9b42321a6f7c251190d37ae64282a101e20fcc4d48de99902379612e8c869bc707a46e7c15f1b83321c6dec18517b636a61fa8c929b4307146d090a918f936860e3917118f533f60a58c8c993f09b46434c9b830a321a2f2c5e90bc931c6202884698cf036c33490fb090a1a6a616cc2d18ce0fcc77a4c2d87d60fbc63849f1815611a2401c341100525f67198c2d02de36824adc16f02ea05dc67e490192020a3c1458c9e9203326c1468da891f3265c4ad48df91be23e44c0813112f923e6096812f13e1237e48088df026623e26c4cdbd1b1211346484dbd889e11246474db981d6474c6bb4d9d83ba056a6ccc46f0b160fc42544d9782163f1a6cac56f21f5364606f900e9b1701540a24d8180ba05126bbc4491c8d358607583fd0952409403c49c3a01212924c7c2030b3523c647889c30262263a4cbcf9d23fe265a6acc1250355353e07f93329a5f04cc75448498b5621220c6c19522260632450c19d1d1d1f8629085271141144e28987e09a5b0efc98d4d2b9ade34ec6af8d5501e209e2691c55b0b19348617086a69a3f0334064809d01324c4268ec277251932e6147828d1a7132d6716816b1b8130de6f48d1097cb32e46f281b91a45066e23a9140833306640cd8fb897c746ec1db931a8eb332d43ac4be197c630dc5f0828b17c930de146828f186d346e04e80990d561552687c2771c9d311e04e809b0c7d30d60db81f897c72f8c61a8291188d34361df8d0f22a1341601984e519f71554981854e85bf026c04e90be82570b7c09582ec99b7183c7a449d7885e18e24c1c98313ad3306075933c997b27540998b74996704cc4ea4cb1924208b44b64967938e04c44ca484b8092212a4aec95d25a6259a636c6c506861bb2628c5b50c7531262da866d0c750e361c68547088930fe18b831b03d24bb40ad4c3d8aaa22e42a74c3b8c863a8242fc22d10bd30e6010909c984f01540584c258cda35ea611c0fb041d30661df84fc9817124c9934c098926122c88f477981d20a6c10a803f05160b243bc8230980b16240fd4c03853e3f425f6cc192035273e4e783551d220dcc10386688e47042c0e48fac8b53017427e43998686) (ReplayFast.packedGroup 6 0xbd61818c86830b1bcc188835e817b096c64082f9030a320c10b846b002e3224034811f18f6024409182a3021202f4646848f0912124464a8557191e325c0e9853d0c521cc417a874d1f5241048dc8a78817b14fc648825b19020be40c28c83042e11ac034811f18f60244151810907ba325c249848d192a323c0e980bd1f4a3efc2ec85dd1bfe0cdc28743dd842e11ac08f8c7b0546052c2ed8769103a1e6c0e983dd192a0dec2458c8e8a7f0be40c28c8308d6031c00b8c8904b6320408f8c7b054600ac241906f090a323464b8c950bb6074c40e42f9993e2f6c07491d2830b005c6448185190e0c0c6d0418588d6096c6408069023e31ec04882a30e621cb43998fa90f2e1e940c28c9705f212242408c8d1922176c70883dd88d63a441ee42f9823e31ec04882a308d6096c64080690e661e940c28017191200c414282f5991e325c2358091054601a439987a50e5a1c543cb87310f16189c8a782f50a7a32542478485191a32442ed837b0cae0f7424d842485eb11ac019801f0852109c1bd8379088e323464583cb07d2101c5ed878300fd061623580310922124c2468c8d192a323c29e837b1c8d005e12d8c8100d2047c63d80910546042401881d1030a17ec2ff8fbf002e11ac2488493091a1ccc6468c95191e1e9429e8dff06f60cd42fb8428802f17fc7df81850bf6047c63d81d104b63204048812302420a8c018823f05ea17542f98c8d069e320c14282f90c4e18dc64a8c8f08f614f400b434f83a20a8c0848033042e0cd440e8c4f034e11d43b0853b191e3f84222862704fd0be614286350c6e1ad42aa8fda85eb00ac012823f01b617fc7df81850bf6047c63d81d104b632040918121021200cc018865d1bd60bd464787d1050a3d1c641853b23750bd601981851bd6486c64685fb023e31ec04882a303a2096c64080690242048c0158025047e036c32e87330f4a17fc3c28fbf021200c41bd877d050a1a1464186e70de20cd41a786b5034e0be417a85a30a7d1df6034823f0c4e10a429d8fdb0d6a18d43be4fdb8de216026f5c1850bf6047c63d80910546074412d8c8100d200cc09081230056009411f80db0cba1ccc3d285ff1f7e04240188c951bd6323c29e8dff066a320c14286271d0710a41bd87709bd731ec3e888b78aa211123e8c0690c4e18dc3bece831905197632e8c9508f61dc690d8c8c8cbb08fc90d8c8d08de324432e8475191d19763b884bf098a49c4330857e8bff06142fd811f18f6074412d8c8100d202440918121054602f42ff846f08da323464785f30f3117fe01981210246061438b811f18f6074404882a304b6320403485fb017a00ac012823f08d6036c32e8c950efa1d940188c912096321416686870bfe323423a8c8f0ee217546278c830c6e0a123b8c67f0d0618cc37886b48cbb11c423d8c8d0bff17cc876916c8bf70094015823f01ba0c7406d848719210616012802b047e061406e831d01b6324424184851d5232322fbc627050a320a0c2cc970bf6047c63d80910546074412d8c8100d217fc39987a50e621e2c0198185192a17dc2ed8c8d0f320f8c8078c8f080a324429e889d191517de37482a320a2189c2fb41858bfe00cc8618c8d190e096c64085db00d2047c63d80910546074439687150f2e197497f8163030a36f499e8bda8cbb096c64085db023e31ec04882a303a21f422ffc47d08f246022fdcc9704b63204034811f00660094015823f0baa17ec36986d702be17dc2ff846b08fe11cc23e8c95192232342bf8f19214d17fe31385d5192e31ec0e8809105461cc405e878b0eae19743748c951812058c0e88025005608fc06d857f0b0608240fe8c7c8bef047c63d81d104b6320403482a3006217da2fdc5d5192e047c63d81d104b63204034812302420a8c01886b50b6a17de1428c83042e0cd42fb827f0c52323c40e8033004a00ac11f846b08e611f421f8c91191a401c85345f781220a8c08487711fc23efc39581a708fa11e429d8c8d1eb6323a12dce6b02460484018824f04b632342fac5f70bfe1ad212dc123024200c412785f5192e047c63d82a3116e096c5ed91ed0bf6074c64a8485192209646f54e47a15210a22fdc5f504b62f6c64b847d00d602442fd8e46916f4ba40158025047e036c06e8123024200c412785f5192e11f4035811f18f6024415185fb116e391e9068fc0916f00ac012823f01b6074c0e38c9518fa46348cd8dea8bf708fc0b1815e85470a642fd8c9700620a8c45b85ed049d22de151924b190a0a7c72345fd806617f22fdd2d9054517d62fa85fa854732041548c89054622dc64147c38df21aa431c478382c608fc8c78fdb190d0d360eb81d3039a31e463d8c7d023e08fc0c6815a860311cc23e847919223234647809d0f8509463738c7d03920bcc06e80bf047e01d40b58107190e0c046449039069a1e0c38a825125a53fde23982ad0e593ec615a8ff69827039c3a0c17700f108fe996823f182632441fe8c92847f324c6f28c811826324411f8471192a07b464481eb18f20bdc0f08c7d03ce45dc18e858b02da1d0211fc23f191207a40f6934a847f304c648831d047e4d447d88c7d1bca320403481c5055202f43ab904f18f207ac64a8589264e07f29acc02301194c9e9938c92a09f37946408c1319220c749a881c50552413a9a8c09118f6)) (q (ReplayFast.packedGroup 6 0xd2e22c84ca866f0fcc750431d892a0fe46c48db906f23a8432287110f3a10920acc16302b10c06150872c85f306ac63d42b788de0fac84342b1991a320477a8c971c1a4cb2157c32706e5054614e933f002208fc38a8feb00fe05440b1918f05e6056212ecc7903aa3812121c5af0ba5049e0ad8c788177321c12e91c9190a321c05d8c7d267e1a4c321849500d20a74136826517b631fc1098c9302ee406c38887191f761dfc1218e3b0baa32248589113192a320c0938cdf191d0a8e8d08c7a84b7072c0fe40bb9926040c99f8693090e0a8c05d8c830e223fb41578c81057e096a05dcc9f17b6121c008823f056202ec03f42b187f60fd46458c8d0bd64242157c0111f764104179906918f20bdc1b48c888547040c243823f01360aec5f9905300e631e479f8c8c84b708fc03885ed1132094c33f8c8318fe189c8ba425186fe31c20d3cf8f18f5049e0e691a48177058c0ad918e817304147d840b598fa2f6c0b580bb024e321464380b506ce322205ac0b5017201c46838c808177061411f80bb056a412a0c2c011005a0074017809d191e11d464685eb081246fa093c16b016a02e4008823f00e232043e08c4300520bcc644807f0e2e1d5c8a08583030902ee63e8bdb190a049c235823f01b6069c64080bb04a2096c89785ed0d05096e235823f0afd02ee5ed816b016a02ec6f78c7f0bda2fb47878f9c834f049c0b580b5017202ec008823f0f82310c1798c89030a160c897914121621d5c2ea933a830b1bdc235857e824f0afc1608c8118863222059c6f7256900460598c8d00223cfc63c40b3824e02cc2f88c80816702cc0088c7905ee06146448c8703920da463e4185802231e405982f71912321c0c283671909061664f8bdb034e049c2ea82a300664cfc0c2849107be0fa44048728830b0a8c0d381270baa004463c80b305ee322412d8c9700661a240c2425ba67e312c166800f19a61dea0d3c1a71fa232420d3c03308d63baa0c1cc8922f6320a093c03307ce00440938c788167004463c80b3024f123c98840b380660f7c00883e901661d0c38b8c9f17b6049c6408183190a463c99f807e830708fc0c182b10602096a093cc9f17b602cc3a187170e8a3ea41f482a302a2049c64280b50305049e1f482a3024e01ea0a8c61d024f001c12040b387d2004463c8151016602e40eb81cf192a31ec0928127034e3204157840919210abe0c18c85054600cc11f83e70baa17cc1228c970ed21a243d887870952196c2c18e0282a3004463c810902a2327c8c78bda84f320247e44183802231e403382a3006609e415882b3055e32046448c8303aa024c0c1872d063a3bac6484279802231e4151810900660094015823f01b6427406e810117b631f40b581c902a23f1c3a1809100061c5c63d8079024a049c1f485ee834f004463c803303ae07240e78c9518fa31ec8928125034d096e2fe8c96834f17d41f341839fd642341234011806609e464b82f90ee2004413c8c97056a321415f8c8100d2047c63d82c119120aec6418335042e4cfc12d809105460424643826d17b60adc0b18dbd030601fc63e87110e2e1c647f687810e8e1ee43ab877f059a0d2c0fe827f034e11d431542b7802209e464b82bf19020adc15d8c8320820bcc11f815e856f004413c8c97057e3204034811f18f60b0464482bb19060cd410b82b5190a4cfc12d80d901220a8c08480330ec23fac7f087490e5a09fc0d384750c4e0ada17cc01104f2325c15f8c810576320c10b82b5190a4cfc1608c8901b2047c63d812302420a8c2ea85f3191a0d3c3a7824284f3004413c8c85055e0ac46418c8105f21d8419b85d5189d0cde17c8761002209e464282b119020abc641821719fa004406c803307cd0be608f8c7b002209e464282b319120abc64183350562320410b825b01b20a8c08480331fc21d2413f81a70c4e18a415bc53b088a323a13cc2f91902047c63d8011057a322415b8c83066a4cfc13c90e085f300cc17c847308fa32448078c8c85f34cfc996825b00d2047c63d809105461cb400880d9006608fc17c8c8d0bb638b47e482f31b9d0be61f383df0baa0fa4394425b80220364062811f18f6048c09082a30066009401580b303a6074464a8c8921b2327c15e8c9717b6320412d8c8d017b36a44d440118246048401980bd0022323412dc5e707cd06168078c90802f323c2ea87988023061464b802b004a08fc05e80db01ba005c644825b1902047c63d82a30bb611f417c8c7d038e004217cc0dd193e463474889a917b506160158025047e02f406d80dd002e322412d8c8100d2047c63d809102460484151803305f2143c313853f191e0f740c2865d0d6a18d41af8c8305e6085c82087611fd63f843cf872d04fe067c19b4185847e005c0c28c8887bb08fc0908123002e3224287853f191e17542f983dd191914fe31981850d69143e17c80bd002e322409181210bca4bda1eec02b004a08fc05e80db01ba005c644825b1902047c63d82a308ea00440e38c7d193e4634748870517b500460488fc900220bcc6f142f98056009411f80bd01b6037400b8c8904b63204034811f18f602440918121054600cc01886f30dee1ad464a81d305f2323c23b91a50a7a1ccc3bb87a5066e0a14641881d0baa19fc34382d1059a321219bc6270b6a3a0a17cc633116d) (q (ReplayFast.packedGroup 6 0x246a3a2c955025a29aa3a1c0f5015d1cde02c90c68e5319846bd47058da61bf2332c4810879197608687368cb711dc8c3419b812a066a319c27724b518ae1038f828bff04642fec1db1f1d17ee07a85f780aa02b20bcc12d02f117d697c8bb68be300d4141828905761f4a2eec43521cd14fe24e868a8a1f13cc94f858e884f198437d43d38cca43421e8c3c10a050da6019802302790d9e1b3812f0262264a1b3c9c5025a29ba1a6ca2d143a1274507431d813a01c415f914a860f02742459198860b27b40968a9e8607157c5ca42f985f2259428e89588603079c94542ffa6420bfc681817518190bfe0b7816917f10be6293852112a10bd635586b306310a8e12c837284ff30b41fc8c6a84f316d42d7862484bb1c7438887770f7a24ac24d82ca82ff05fc4be425585ba08b4747827707a206e41774245826613e2120c6450d1508fe39c8134842f07b42bf4211886a18fa0cfc0ab018a03e42688284831b119c07c80aa830b4be437541598d621aa418b415185824672093c1191f1d02f60768300817706ec60140b581de43da040c3792305005e33d8683091a18fa008d2631ae1003e217911e800f37a46438007053a09a46424007800e00448198011193e02040038107001e323c05a8210801f003c63c8c9f08f211dc00b40b5801e31e40038c9f08de11f423d8c91231a005e64b80b51929004600b800f18f2327c5ed8011017631fc643836918fa3f0c04882a2817709946434081802e0d9c6434017801e322400380dd193e2f6c6f2825d1901003e008823f02c23eb405d8c85002e3234008823f02c2056c040816305e6001c06e80c7193e2f6c032829d017a176c0938c971922041c1f9820900fe05443888fbb1d5209042bf800f0dee1cb464481d105f102f605d8c85053a327c5ed8017191a004411f816102b6020400380dd1b821c1205dc011047e058405d82f5191102ee0038011047e05840ad816305e6037464f8bdb0176320415490f926b902ee008823f1cd6058200bc011047e05840ad808102c60bcc00380dd018e327c5ed8017192246340828c7d032a32141828303060e0bfc6408c8925060a740e585d517bd005e6498011047e05840ad808105e6001c06e80c7193e2f6c1fe8017190a040463e819504aa0c0c18382ff1902322494182a90396175413c4017993e1254008823f02b6001c161818d020d001e05e8c8d002e001c247834d1929001e64f8bdb000e463c05e8c8d23a637946408017000e31e40ea8c89047e073c63d809900e6075c64a90d9192e02ec648868922f6320c14e933f02b21c643bf8e8b190e099463f4007817632440c280bd191a01cc8e98de519020a7464f8bdb002208fc0b0815b05e6058c0ac87111f76410412082451906001c2ea809b0f32424406d8c8f19160aec18e8c9682b302ec64880bd191a327c5ed91d3267e060c03f8c8b07d2427a00bc0bb1922061405e8c8d23a63794640829d193e2f6c99f8159191601041fc88b51012025400b4159830a02f464691d31bca320414e8c9f17b64cfc032837f02b21cb404a8c8f033e175440481a787d23d220cfc0bd191a025464784892121056605e8c8d033e0f7c0cf8185017a32348e98de519024cfc2448c8f012a0f8c2ea8159189632220cfcc9f17b6474c6f28c8107d205420c1c04107f23a8205dc0bb0a1e02f464685dd07a6323c64b80bd191a120c11f80730a1e060c29f917b190618a46f28c81042e06148e9829d0022313c3b087691fc21e7c3c3827f0cae1a1c2658447084e14ec0cf81a683070f4c6478095017a3234241818500e6474c6f28c81053a4cfc11f85f1103a05640c145f1817a323428785dd8baa239a0acc18523a63794640829d193e2f6c99f8065002208fc7d28fc9000e0bcc17b8fc102b231e229fcc89090608fc0ec81cb192a31f48608f330b2e3a8c2bf450f817a102464643d3817a08461ee8c8c830b08440c28c9084230f4c64a91d31bca320414e933f193e2f6c108825d191202f4646807308e611b464b8c8f013a43620c2c0bd191a061464b8479191e0f762048f48830b0f4c64a91d31bca320414e933f193e2f6c108825d191202f46468073030a43621e9d1d31bca320414e933f193e2f6c108825d191202f46468073047e11c423f84771922325c64782c11f950ac62f591968423004411f815b01020582093c5db042102f60938c91017a084605d8c96817b327c5ed91d31bca320414e933f0179049e1e991d31bca320414e8c9f17b64cfc11f8e0d05620fcc2378c970e0a17540938c8301360aec06d806f18f208441ee80950f9a3acc64743dd80ca1ee439688b50e223fac003807f029a0902108c1d507ba3222093cde51902327c5ed91d3053a11bc99f83f30e0a17547068c9707a60ac410b821119120b0409383dd18f243d404c809d18f6323c0e9837b192a1bdc97b81510c4e1dbc3d0827f033e10a21eec2c1047e073c63d809910f6036a093cde51902085c049846f193e2f6c1f991d3053a4cfc0328011047e1ee439687111fd601fc1208163029a049a108cde51902085c049846f193e2f6c1f991d3053a4cfc0328011047e08443dc872d0e223fac03f824102c60bdc0934211993e2f6c1f991d31bca320414e933f002208fc0ea8c7907ba09047dd8711042201fa1eec1d518f20bcc6fd434f881e) (ReplayFast.packedGroup 6 0x39ae236844b094640240544e6986ee391a17cc59305f1391e035847d1fb938ee0198e2889cf139c27280369c6f3b9c3448eac9c5b010c0dc91889c2311cc34484a89c1b16840f085989c0f16bc0fe89c482a31bf42cd81510b3138166628d810ba51b4636886e49c07131434d4dff9e2a2ed428e8b8e9bf72eac2af8bc69bdf12348064d878136361a6f5c09120e537a60f28d589bcb037c4d44de38186035c2674a878ac62a1a502c5bb0b7a31fa404c4d124da4532299d2e1101214d42998a049b9f1a6c37c80ff082a13226e0c053079d359618682bc9abb001c6ae828d1ac923ce1b388f30266247a65cccb9000d15a62b485529b7b07740b04db9807a039c0b880768e5b024c14d872c9b6704142674da9a49e2ca4294894880133b9c72d8edf1da6002473e48099012284234bc7070d2d369e23287c708c136861d085c49b33089c7f94d89832e15545ee848b1ba1360e65685a09aa302141374d2987b62e52691c435223d341e1c586009a0b138c09e4d0398321abc8a84cfd8a4a13642ad8f7899bf190c8ed4cd39eae26aa120c49f048132d60f381ae993f135c0ce919509e6161c7be4c9d90222a9a64bc66d223d32561c9824297e306747fe49c982da2fc24cbc4831f1523e64cb88f9139204b45394c9382523d5a648c02b027919c60198023028907f6338911e834303b416481a103f906f60ce812d0379259e6488967025e04b45384c9192b223d40998920860b0c144bc4c8f87420912646cbaf1766480c5db4c8b880a174a644d1f919f50a9615482a51ccd321e35686b326a93216090920e99070d0c7b94c81a5f22e9a63fc139027600da3dfc1c70f7d05460818150949307645244b118d822c423c1c1c70f0518ae195862a869f12041a74c7d81de366263dc4311a09306e0718c1a98f303a403f4c6f84164d3246ac47311a921de23a887698cb11248f94231820a08c2631c17d1eb1313606f9356925700ec4954891836a224261ac6e718dd30ce36d8c6e985b01b499c438582160e12606c2e925d92a760b48c3292a3254496345b985ce16e254dc37f25d52a66592855f16392a467a490ad08c92a0e31c863f0922360a536c0f52251100e20190a28603152c1804a6180b63dd23dfc0e118691e6e09e814100ba457a3b4c4770892162444e92b9204d1c261468708866f019c0ea873080130cdc0048cea866f084c0a58fbb0e22011419b8c5b00d20ade1358eac8013084c0a587690f36176c15b8ecf044e08ec3df8edb08ba0024607826e8f7f084c0a58feb0ef60dec3df8e691d5900262ed91d91f761c443df8009066e29823dfc5db23b21da43cd87bf14c309ac62d434b89020d2a52bc0e318992926156901894770aec31b913693231aac6a8427f84fe30b41fa83f107da319213fc27f13220fec1fb8c6893233bc41fe8c6284ff09fc779491da4263b42480c4b5076e118243dc58d1f221502428c90106791b8e24f87708a1f2144541850f153a157c606450f8a1e2984371855914751b8e4288a830dc62a6424e858d24522a6c3668851150614a4197891c8a1f48a454d885115061b8c54c899110f624742948a3b0ab2163424f8a5722c229b4287860b0d8e2a4251dc87b123a48a454d8a4914763ad243dd22910f62a6a53cc49f0d1649ac2c64991932229244288a83111a29e251dc33f06aa28ea638c1590ba531ae2b990fa989f065c2aa4c4b83c2402a621c3431ffd143e26a8851150614a42874c0d981a310c52b86e315322a744288a8323ae3eda621c6e315322144541849f10a220cc5414c0d90a22a0c7778a9a90a3303452b9229153621442ac8c43153a15ac53c84d918962a4443d891d0a5a3de2625d2290c1a2a6a621d2291536183442885590dc62a648fb8a90981b48a43118a9a947728ec1708f6e9807237486784fe97e70eb427e49278496093433f48e1849a40ea428c851153a23847c68a9a91c3183489e885115221b8c54c923f1539214e8af8e0722912146371885110a623842cd8599092a082c433891d14760534493833f02a229248bf82e11a522a6a0a8c48702a1249e54c89270dfd2f7e02c908097b70e4c41146e397b6187c3718a9a97b7187c54d852b23952e562d285de84ff09fc77d4b1791c2132c2cc47618d660b9c0d593148e173a6c676828d1d611c1e3838bd10caa2f52383c6470c962f3234bcbd317b219145eb4233996a314a0b5ce371b9605ac62f4231890e1a5a095c125221901a6109806905220114047876104661c7c385870720b204ac1184b118b5619542f047018aea154c2a781e50d561c02585d1090aa5271631f863905761a0a4a8c52b0a5e14844a04943a502250c588852d12a124060498ff08e9f1d3c4808c9c932705340bc497d9c3e36bc0b58c4091e3399c19a8e72857b0af412748a98ab22f7244cc5a5105121ee366832e903b0d0c50048098a3a149450186230a4e28523e8c047074a46f405347cd84221abc82447c18caa4aba3cbcb0b162e0e745a4478b839207e23c3c17321491e160b990948f0705c445445bf86d216fc7b5877d804204f23b8c5251a451dbe26f8435187a140a0cfc5af0422090c418821900ae067a33bc6d30ade19dc37c41b1835606c40f3854e810311e4040474f813e24046d382911b651d3604f828d1c9d0e2e1c583de8e8b23c43a2812f0266)))) (q (q (ReplayFast.packedGroup 6 0x3f2e17493169f930dec7234fc3a432422a18dc11706353f061a980da9f7f135476b413f823204fa71bce371dbd3d1e24e88228e4705943914b2f86864c7a35fcf4715622cbc35f8a0a9f6f0d0c8364fb1a38a2c627d4c20b1f393e9697f8dc680df082c0374f9d897616827c8c56315313dbe17083431edd3d1e7c6825519522aca79fc19d244d3c6e8d58288989f10646274f198daa219c1918c6b0aea0b444e7498f8ae2263a78bc12d05e11afe8ac8a5a819f109c37c86bf019d264e0f98529132535e63a7816f17c11f96116880684ab4cdc7889229136e296c5748a0b1af209548b28b3d166e19b42da8c970da61f92789c8eb0df53c469148b2e9d9b137c8ab90450ad6408a765c19d09b23c6a6dacc010f3536ae012831499cf32846d5828f1b6933967668ce7089611246724ce79d96113c6734ecd99d23b642268ecc9ddb0d541308c0a9d7315c433f86fe9caf15c437e4e4b8dfa494437d4de58ab616426c9c55b10d90546366815122fd361e21a8c969af335e452d4d078d5e1acc6834d79845a282a6aec1510df1350e41091a2988b0b4c6224d3f841a168200dc01b1d7134e600d91cc9a6b006c6c34cab803632aa273c01b09cd054600d8150940b006c5024a618036298263fc01b18fd2a0e00d8a828ec3006c3b0430780360c1a1e9c01b07a533fe00d8fca8edb006c3b648db8036236a05cc01b0171319e00d8c668b63006c2d84c458036411a4e7c01b139d239600d88e49817006c9924bf780364ca2334c01b0cd12d9600d8c0a9353006c958494780362d9249fc01b1b25206e00d881a918b006c81f48bd8036466a445c01b22f5221e00d8e4a90fb006c895486f8036448a434c01b21b1218600d90da90ab006c82542d180360b4206dc01b01b5213e00d8f18806f006c01b484380363c42413c22d22ca18344a34821826604bc4874817874624fa406c56b22991396272911a8bbb198421a85dd23b6088c35482b9084d1ff669980af01ee1a6a3fcc51d0b191fd600d86d30cee2392215c4bb200a168421580f52102369c0118f468fe316d498e43d587aa0e4c43d47e984e218ea3f2cf4926391f7e1708d128fb7156444747d78a82156443e46bf8572088c35f8c1c819f439c06787ec8f8b00c494446bf8d564bec74590e88c8304cc27b46018b6a19b43204535878a234c281451181621f6402b8242894310d4108863d0b6a42c21cbc435227e154a1bbcb1925662cba19cc989045a26ca0c4c01b20c5033e2dd8db080e719b443e4071858601be195837280db15ac2cd40298da61c1437c833f0c860ce4351862c804f0ebc27e4025a36e056a00dc071065a01c4311802700e200a4355801b004a3e7409e84ff00de01b417f87e9101a1b3c039818923c2147c6c240298dca01c2013c0710c46033c03891ef10c2009c039806f0052210c413888b045a36ac2888e56855704f427f41899e7e1f92067c61900e103062d58eec804f01c400d80270c3208e2038c0c106ee006c01280cf027a06241bb82ab019e1f5c1cb91dd117a01c4037903b067e030416a80cf00e61fd436b86010c8631121cbc7db072e1f7c9328f131f223e9442f87f086ef09a406042ab80360094067813d018209a406787fd00de01b417f418986e247a2069c2ab1bc903461bb83a4819f0304037806d06e24d1a060c06f00da009400d80c1102e2154067813d0ffa0bfc190884110dd033e19584a120250306067818901a2034c060861b065618547ce84ce81a3062406780d1018201c4037806d004a006c09e87c5101a186c7d482ff04de02ac3eb87e90fca3d7c29a8d5c831301c403686bf044e09bc7d4832103121b7a3e2c02500361fe235fc0cf004a006c35f87c50ff304f41cb8f17081e14123e2c07100da006c01391f11af21f1235fc01b004a0514067849500e601c4037806d0d7e3ea41958265005218844068bf71a7234d469f8d4319fe03a414e816f13521a2c3fc46bf803601c403680270f89062635f86bb0311033e44380cf1042183c4274821910e033c4628fb10642208430d885f10d13ec6038806d0036009c137861b0471232e7698e7d0bb63b9a462cca9110f033c039806d110e105c462860f11963eb61c98824910f186c06744a180e201b4137861b0c1e089c46291651195033e25080cf110e404c78bc06d18de3c5a443c0cf004a006c6bc8f9d0279033e067886186560e5a067d013110e00a429380cf23ba3c4c43044a1a0263ea42508025003605127d4c32b1e2f3c5c93244a180de01b40c8807300e201bc03682ff0fca09bc250827e900321b4935853e8feb1ff43fc88011fc61fd27d2cf9d004a006c09e91529f3b01bc036820b03253e4629785210fd133465f08cd102de1d3a7c5c10f1f0714ec0d14f758c8a143a744c2db1d11213e1ff884e9eb307340fc4f3f82c601bc03680250036050c17f4f158a1a39f277acef51cad36862d28da09df31b3c3724ef58bb6397a778c4990ee13bae31c863f05760692643c2b9190d28d617082dd14693ae696884fb14c130de22587bc97cb2f9461b4eb388c2303a655c0991d712f965f281bb036a32aa543d255150e29d2755ceab19d203c466e4eab81c603947554ea98146001a665c28b19953a8e1bf8407018e0f7a750ccf11df211347784e9181223f52745c54709164bea741c64716c5) (ReplayFast.packedGroup 6 0x3e8c37d526d83be1bf2935c63b0c7a16ec21e4437886e19cc31c47018e022c2a934c5590dd5499665c8d36a4c71bc46d88638a48b10f40899244a4ab0d74334483f8aee20fa6a8cd5101b50d6e20984fc862f1b541ad824b062d30ce61986dea4a3137c21a8c3d22ad17862d285e0a42f124c4e2517ba2f6118266dc6d30cda336c88f40cf8cc2033a8eac4bb242d20362b5880d072e475266dccdb0fe13c0691290da9d07017402a8edc9ba33a0c5af474f8e9e059c5f04c8992ee25e4323897a928b374464443e1a2b60f8401a8f00902f250440b8944a497014c04640cb8b7a032a918d033161548362968ed2a3c34b7c78f418d831a11828d5d1e10b3541a67a785a0a08f16d40fe8f5f0c7d3ed657d827714410626881906881970624065809b237137469189077208e3742640c9730c9625ea5c0cb8b23562bba27ccc811f6a2e02276c4f909da13c22f8c5bb0be248327a6c0c5018e1a0a065c67b031218d40658f4c9e0316ec9254c8197223c045c6430386063202927cb771e1a2daa8ecd1d9249e2df28ddc63f237618e2927c39b07422d5a8ecc39d07422d2a785cf0b23b145b65e9855f175d0f861f0916d22b60364825524ba5c618e2909c0332425491633986fea4370f9c20b4185986a0612774c6971dd11f863f088a70a3a22fa90cc2832395484e21d8cfa966b0b3c59a51ef8aee47ba829d05306e53d362dd91b91e9a1a0a906c4330c7d482e1318372a1f7191487d51f1a4fe15428f7c5f51dc947b65ad829513c90c0e181855b174132061818bb08beb17d42ad8c80a15b42b45bd51e984ee26aa8f0c4850995255e4b583a112ad2a0e2d78a82a3bb21a434d4b0788922c1a8c2d05b1389377601983cc982b37748c28c148923124437c51d996822c3424e8b28a37b095495a45ed8bda09ba3e5c31f0f953a567a49197229d36a674a8da8966b2cac1b94b33966a2cca74ad24f1d29372e2bb91bc9b87474c8ec816f1b8632840698dcaa3b333ac76980d31dcd474e73e816f1b5d0f661ec83eea39b491445a80df19d11f2e76987cb18b5472e00b863aa3933d242f5914ea37f48a44a451bd95323b928ddc2bb050546e631d863d013a062283fc20d0cd13b6614e8ed89f23392466a828f1ccd3b6607482cd203e01da1c8d19707212cae06280d5041d2296452859a95333e4454c855b1655318601e803b000d2cd66308b3498ab12142cd491d923a315483f8c589d2b1494296896498af3b8c76c86291d290c7e18f8c5907e2315a18fc3f5063d09fe263827ea36f423c97f86fc87df0fbc7674b438c32095259acb35168546ae13b8a14a34712645b04c55a4160fac62a4fe781b23f9a8cec1030999466e15a867ea33305346e24d438d2e350a1f7cc5b07de3b4a8cac3a1167f13c435085c496672ccc59f4dc59b9637143448dba9ecb34341df8e5120d6015c05580c701f211147b2518f8c1e1e628a5c3b52295463612a8a5ca3133fec0559187897a16822d8cd2d1a1a454409c813b0b61460e0ca85010322077446e4b478a4e2d1a8c0c4d91f8945fe168869aa01b34b41df8c1924ba40328bdc799082d45de1df915490f7156c43d48e98a4223a28a9c2710731178e1ed85e291e709dc32a928c86cf23cc1b389569a8719ec77348219042350c4c4514b896a13f4230838d0b31424e54d83e2939f0c8c4e7486b81be21aa716c0e51c5938460788e108e13037c3844fd181de424a602c0ef1809203e4078fd0a28307940d7513f897611a2598c255166132161858c84a113138495541998122066212ec0e504b91d861748760833701ac0cd486b808e21aa1c2c03d07091d36161874c8cbb05d432e49b581da422205ac1cd016925564aa89b497db03a45f6509388de424a602c1cd180944f636380c0a0c71484297892e9a0f1aac683503fa07e10fc06b814720c5252e1d0839d1295411e06b904694af023c52b512f93521672895c6471af944960ae906109c613fa891d15f22c2137c81490db075a10fa87bc19321ee483a88dc20b197d444e293852114cd442610581948feb082c93444c382321e6a258c4b10986302c3fa85710cf2213a87dc647177d43de0ca811703251a0624386808db31b6496850f5876a11a25f9c84317e604f401b83ad1a712fce27f8bf318fd43b604582f88607158c18150e98412036a873c05b006d438617088b2a1b740fc8ab50d9a56a1672868c141000d139e0cb8e8e8353139c0d48554a15b0e6c5aa50a982b2009284ec4e3212308dc11a8036a11b0d4418a5087818a03642664e19892616626f0c3710b3931d626284b321e920fe0bf895d19f231d46f0883f1c3141ce191835302aa0c5272bcc5b1ae205c471944bf8916369a257c4bf095e036a1aec6d506ba395a4aac5210a5e25527e8d1571fa2457a834d0331b4d418e5ee848b207d414e6568314a09f00d4141504b844618f2823d15526122f7281fc4df187940e642186b4a067030c939502389be1ad280dc5a9006d40660278502a027403427f84fd075e31fa806c4e1108631fc1e08504a01715fc0f385548e6f118439b84648b5316a427f50098a4214bc4895007a1ea064a7e1c4df1f8540160a08d709fe307b406d4d3f909e34fc06d4fe390ce124c6bd4fe1841a3f761908fdb85a60dca4a9c52f0a42254a7eac4d90ac6223a7e8c3ad18fd)) (q (ReplayFast.packedGroup 6 0x18cc92d82750691423694f908d243148262d791ca9d23131c77d44998a4a126476243d589ae0f52421c2a30daa3a421c8c5af077e16c492e8237108634e41c88c7e9d233a4481f909d804e340c84e8c189f2716bc8ed4f1d84ee3a9a748c4df0b5e408c7488535128d391611c8e4524113a7674e921896ab12645aa49df93be3c7454743c387620f0c4a34f1d82662dfa6a9c9eb02662e2a69ecb850266279269bcf1d24a5344650a8133130d13b61d084ec997312bc7c9846297cb001c65c82911aa52a6e1b48a9a805b025c00e809b005a0264139883904722f9469b8d1119720cd41b58d3ca59f16cc31f51fb930e04b44854fdd833a29ea7b5c19d1ff1323650c8987145e3f545004213818e10bc109904a981b35ec1aa8c0d1fba4ba23bec95916ea07cc4e34397886a45342a986ab0d6643c41cb8318878300947b5815a8547219c7f183551af63cf4151857885570da48444185830a1b5447541858d2e17d4646818512f62f645b1852910d9055e155835326c2055c94f85b303ba09648fd415781aa05644d683152432140c0ab877c85570d4c06b86d7049a18244d692cf05560ebc1e083d100aa183c6d98468a71b287448581f3130d4aae2fa92ab176e27bc7c0897a8b77035c06a8683209610f401a85bb24313e062948f80a30b4614281536187264952963cc4b26c130362ba88668afb170478086210b8230342be86d522ae40ac2d992d10f3515f6996857d0629303626f86d7049a16d460692c719f515f62d9929e85470a8c2be4e83818e10bc2568da69a0b458c7418d04987f1abc3598c3ea65b43c49969374968f0e849c642e985d2045c5a3538d8a623d82548cf491522119a9c5ca850a3a29c29c4c1550406064a9bfd37f04dd468e25791a325ba467a8d1c4af01b63e4c6d34f0b9e162ed48d18b40a6ff089c9bf4211a29a476c10890492066079c69a52b5a56a2f4a9c3c6d5019d4e161ed8b5aa70721cc2e588250a1e08b4511537fa2ca0bc454a4daba4aa36ac92a916526fe283c1ce8a0aa7032cdc7788baea4ab49544128a26a6ff08b42e18a6310c6296a9bac4df23e13bc65cf8ef116b54aa68a68435242d495690a8825152936ae59b839d16b50d766bd83551fc60d747f092551b56036a8d9c22d242a4aa41784b47849a46ca290c521168d49469289374a6fb0d547f1835d188a01ba9bdc05b04714de6217904aa43710d426884ab138a1abc824914d03ce440a25cc0c70972486a4c5c8f906ce3aec3a24433840a262a1d7c24d0dae0dcc47092cf1b390e461d787d308660e42883c6611a32109c37c81ed095d3e1e01882e70492441a682cf871a0a458a944d02500fd485e90b8638885b15cc2164307860e4a22633c0f101d23162331c35906ae302c63386a90cc54dde20784fc93af4ba44eb5375a00642f486d53738dc22b72841c79d21050f4e10283d2a6e30cfc037536f80b6425c09e536d987239129b5d06119414cf61ed8ef2901f137c2dc880e8e0315cc21c8700a467188412a4667a3ee1424333494b8b4a48ca40bc94b102d36ae1aa86d510ce4da46bd83210cea092c99e8daaa6d30c8412688e1259e4052992c20b0656022c99253678656082c8019173090a47849b2c08b01fe132a965c2d3059e098406d4953a596254c42f9008a6c713fc2d484fd23f204f2909ce030d3612cc7764e9189be484a541c2df150506a600f81a8886f16ec21b402789c2009a12ec03b04b906a606481a8839f073c7484e0781b2381a6dacdb522ad4d860ed8bdca4f33e3447c51238cda49e24a2c4df22464c9c4a293508fb31f646998743184e02bc8aa90d8a69f192c4554e6b81ca39aa6d1c1671b45315662a85a088a322ac2288643269d4d7626a9054a07f436c8ab915f070240fa99fc323267d4d6e9688e04a6af09640ac5351a64e45529a6c57f2206124c34d534ba2e6400c86d9034a67f4cec1374b35a59e405418a48eb86aa35ec59a88eaa67b0c8435486b106aa0c5c78942af84160aba99dc32306e6060481d53398aee3b947698edf18b60fcc54c532d83d62f72994c59b06e607b42c0507f840a41fa1e9c20d07a54c9e1b4903e9e3f0cac1058f1ea64b47842cd4f1f8116263c78f51e78416479a70cc4871c314c8610082072629068614f81a09b7b06546de8190a63f10d48ed89c51e9a084e2438da68297084c034814aa63b1064321914e8ffb02bc96e87fca46b14a491a4e5587363d82293c5271ca94c5e336883ca62b0b7c974531181ae10fa984c7431a66168297cc96108422532976c487090a1bfa767c3771d9d4bae5ab8b9b08422f0a974c6750ce6036a1bec37d1c8d30ee13b91ad187618b2971c4c71dbd19e61ab8678a5c309c496cc419217d4b4e50a851d1439472630291c8a2ef213c2d051198a3a2d427b2d11916f9241636586c715ad14be8bb8f648a4f149c29789049d73035406b83591d714b1e3079224a56b0f6c5a2517f8cc246d4257917ea567147c7bd52b1817e0232640cc8112f130f661e843f24e2035c0a38550a55730d437751d9970a0f6c58c4377a3b20dda8c2d21901b2461294fc24904964862945cb7d22d62eb26c7c19d1b1d3ed67da8bc2a513123437c52838d5218ea940cb850a3a2eba93fc63f0c7219d47af4d659aca05fa41aca151696028c4e347d5906a1f5400352739e42) (q (ReplayFast.packedGroup 6 0x75c1ad418584be01fe0718623064201fc36a835510ce4da40c282f9028235c43a28f7f12cd061619086d506aa219c59a825906421b541aa8867166a092c70d93690ab23f8c311837303de3cf40f0886f1f8621f431090f511d648a48ab8cad0afa25b45d68a211af2163a03fc0e30c1e038c311832100fe055e0a080e985f235c489d896680ff01fc07181570642075c27f836306420b5418a902b265a188c91480e882af096403f412b9962242a074c32103aa055c2dd407f81c6188c1f4832105e604ac1a980e9030a0be403f902b06ca4bc203fc32118b63ab41a8807f1ae20c4401e8f870c3a407c123418581c6188c19080e902560d4c0eb84ff028e4dd40c241d78d5630fa0c2c33f18664aaa074c12b01c6188c1f483211c4a061417c814100ff316c75680e91b8e076c17f80b703ae01fc7728719042e1214249877f1c6e0b320c2c321050e04ac071862106a60d44311814726ea094c14e8e1b03090a7691481d4830b189c8e586af26ee15dc0c2428782560a1c71283530642455c0d78d72850f0d9409541d58cf615dc2fa8ee8830b0a1c3b5412b81c6188c1908373025626b418a90f1195a07748f884ff0aee0be477285f51efe0c0a095c32101c6188c095818505f23b0c7568dc703aa05040edcdc718b60bcc17f8d710cfa042c8d741578642055c9c8418581c60c8409585b305ea092c12483730c46391431084ff030a035c0ed81e1258e1a0c1b4929f1c3622dc3088287a45217d20c2c32106e604ac17a85b304963d4443e820f020643d4311862109fe48a40a3832123e24a7c0c2412b86420dcc31183e921e232b40ee815b024647c42bb812b05f23b947618ead18b638246b881d912ba2a1c074829f012200f409888b5118211dc927412b86420dcc0ee815b024632b427f40e38642038c36a835510ce2cd412c832101c61b541aa8867166a386c12593691fc60f947c3825506ba0dcc79e81e110de21f46118eab123a307c143831902561d8401c805d1a560a748ab88de853b0bcc5f08e4f19ce1d3c82b8d14850f43c4143815b0f9a47e2071c29d056e038c1748351114a168214ec2b7053a0ba41a9832506c60c8436b8f87049a09bc11c8df9183e007c02d815b0356349c4c888030a0623d465b86b911ed0a7615b80e3064a0ba41a98351053a189416c9184875f254476742e986ca0ade071832506420adc1b982d5059e16842cd885503d6238431242b781c60c8410282b701c608147f0832105d2023400f815b04be0c52174c0e3040a0c9414e83211fc20ba418a839784de056c189c031003e08e2174c24b01b6386431284b3233d0ade36b824d2152238214ec2d50c490a1e18983c0848f39f4756829d18b609bc07482c91ebe37e467040e3864a36a419082e923a233ac071835106a60a1c2ea86d7049a3e1c73e832105e60a0c74b82471fd61dec60d82b6850f36a46118e3323a233ac31282d5269a3b940e68397050e1e021cbcead07c23b4c035847b04be099c73e8e5b053a3f5a071c3211b52474467583af0c4a1a1c16a8ead06e6038c79c868500ce371a174c3251b520c8462d806505d2189434382d51d5a03a4342835106a61ddc719934d072e0a1c8d187fd0f033384914938c872f3b941f087811b6a0e5c0a083c71cae35c41f7882112811e0654c895d26720fbc0bf84af23f2056a3bbcda91ea2312c10783e502064ce46da81411ae21d9693c89668d0b3ab41798ec306e60a7c5958f5118960b341f28ee50eee1dfc76981d90f02469423d8a491db646a47738e970c6e1a12174c3210dae3e1c1d782e91ece3a5a174c3af06a60c841268e7d18b60bcc8208feb1f761dec38887651c6636e46b882e92056051c09e879b00aa20fa3b2d03d041e03d47568c1b19d50ebe190824d1cfa1b5c7c385d505e63b0c47083af136243c498687651c1241c474b436786ce23e4325874498bb023424b90188c23317475780e90c211dae7578c670ed535ce2bb8d2712ba317471a8e0b1c7a35ca308c6110ed73abc74c876b1cb934ae6b48d551a2e0cd46954e0193ba2bec5cd92eb1f6a06747005391a7222f22289c7d50a260fb43ac539b86d2473a9cccb370a3e2e129cbc55f24054e562ad91dea727122c2ce5391975a277491a896ca69f15649645253896a16648a58e0d1d0616028eec20b055e0d448bb518581b612cc8ee859c9d3b16bc74e82429e3b099c2e94ea9a1821e641f183890a9d3a9e4db89e513da27bc9a789be9bcf04f48158031211933ce754890a84eb0d7415587d90c32181c13a8b41145a25e44f6830517a22d841ed852d0146001c1b483e319e509d630c8c3505e6379c75386970dd61bb40ec8275166e22ac5ad427584ea2cf49a78b5e9d4f18642d7929f0b5e3a9c59b897313ca2bf45ad8451025a201c1c992529d4f192c91f8ebb23ee1a3424a833f0ab20b0c2ce8315135a10cc0ad90f1195a00c45ee91849bcf282c507934f144d0aae30c860706ba0efc155925d07c64e4429786970cf60a2478e8de7168a2f4c97283db1d4d379e61a8de69e3b2d045168bd116022f541ed8f1c9bcf1bac2ac88c31f32379c2345391877e49741ae85af2432423406a938fa0561412929c22704853aa64a6814112ce02bc75488f4962316bc121843524fd1d8e28e83498ab60f5213acb1124b609d43b1904084eb) (ReplayFast.packedGroup 6 0xa8c9908c0c820f0c8401686190c2a181c74a85af211a4a7c90c815302aa0d44703930f267e26b4829933b0356236c8f88184805b041c00b8107003a00ac01782df027a0abc30f86212386311c1e592290d5e140c40c88810fd600b2157c2af06a20d54066809d0136435c82541078652041c16f830ba45222041398ff310b1041e10582af06a60d441aa8321020e15f42d0904b090e036c04284c51e9a411c2f64279862a3a72083c20b0b42041c157831106a615f48ee8321061637d40a9830d06520d4463a848113524d9421e826f04f2408c66287f4820f0abc1a9857d04160c841a88355020e18ac67f41078b3a122c2c080db086a02140838c27031515f61b182af86423f842d9820b055e0b5416785bb26fa15f40aa8c450b92412c67f93928b9302e4249859c8b77026c04e93570c7d16ce1908017013600ac04e80c902b64b3a2bec321207616cc470929e896f17d47858ee088f734444fa44659cbe3ac41488cec886718648c643f387e648a45a043f38c322cb41928aaf14b2456450443ef8c062cca1cbc3f3072d0f1600e92b0877b40c42cb8bff07b10e5e63080788637328417b8cd4863320744fe4303a2322d2a0c2c50524be0612069ce7318a63afc67180d31d8d0ba610c823883fb0c6456581fd15be1774571843517f62b5c1748abf06362b3c1818d7c863727f40fe8adf086a2fec56b85a505ea17241c983a1096e1342174c9fd03fa2b7c21a8bfb15ae1dbc1c983bf159e169417a85c883fb1a1c4d2831915962b7c1748ae303fa28fc26984df157e04cc8b442e986322b2c1748d7c83fb2b7c0fe8393229a10d464b8ad7072e1bc41de90bf06350ef6824914d03ce18d46ac86b4872f10d464b8ad715be07f41c98f930637209456741fda09245340f38559032e10d4438926709a220c407c80db03fa2b5c8fb8ae30cea28fc31e827122722a9a18cc319101a0c6c98f86af229a0c6c56f880d15c60ba43619268863710d425d8bfd08ca01648408f9c863327f43038a3f159e0bd49484315a17e381c7af430f8776090a184c61b15610c0e32186551f262b6a17ac22d147d0ba632186470c962b6c6918ad685b30adc95c889c856f11b422490268557111c607429d8f3a2272143c04100f233040738e2284eb4c044ad8275153a05cc603427592b627245fa4257803e3772125c0c521b908de7aa8f3084470f941f180c726b1048e17f81dd02b6007c019812309fe0f320edca9b07c506161f78dca81070da409e8947063501a608b817e80c3121c341401780fe186c914807f0c2a0c8403f8619002e25440a089671ae1005e190807f0c0e005c0eb81d50106186403091d104d6099c62e80c5018e083407f8f4d21b216741558ea700d2092c993406985e6140c40185cd0a96271411186971d023a6c7588e5f19da01a482040838c320c846d486070c2a061404141d58daa0d5459a8866830b47bc6a185af04210186190807f002e061430c835d03ae181c30a82ab0fb23a9c0308235046e098c2e785d1086634e46f3836905120752030c3210c0e18543ec861903ae09bc167806104964c4c0ed424b8b5e486429a881480c30d8c1b8831521e2200a00bc25f00fe186c0308141245201fc00b806083b74c9c33d86971d36397c676828f1919075661e81d4802f0da419081851c3618641ae824d0496185412c825308660aac3ec8257078a13ec2e68de7002e30f40ed425784864d440eac67b03b5061630c83211b52427430a80839e164b8a030c07f0c3601fc30c832100c225446b8913b0c32259a030d22900fe020c1ae824904b20614184830f04a634343ec80610b9a0f1481c406180c234e20c2c32100fe020c70d824d06ba092c30c8373030a18541299209268619ec34b8bdf18be3ac472f870b1d3647ec3bc418586422fe46af824d0c320c84041835d1ca20f8c6b692b51c36355430a82531a7609d43bc40838c320c846d491570106038e91491ee81070c84421407f830a05040ea818500fe038c0418321011202ac311872f081a104c76e922919e6259c6b78d711ada35ac381800683ab07540c2807f01c60a1c1b180e300fe06140ea8287067e0c841ae860f0c42262c12b81850642038c307862300fe0d740ea8287067e18844c58d7112aa075c12382ff218a449c2d1937f0cce2f22143c32106ba188c18a90f1050e0a743b282f31a9235a468b87671aa90a761908315261a00c480a8c30850f0c8418a8433072d07560c2807f01c605040ea42579ae2418c7ab9008848f259c49d8f57124107560ea895322750756125862312ce09641908d710c4610cc6af884f1a7e18846b78e19224e1a246ba4185864201fc071818503aa075c2d4813d0062045c18a835106a645dc1b5835b26f609ba0eac25f03a9076e34b870b1919075603f80e3049607541a9836522ed075612c8fe1064206147cc824d0c42092c1ae86230866213c81580db028e386c87a89970b32105c17a85b32052472c914848b07264954700418589fe141435584e3077a3e1c5f9407f83aa0504071862303aa0be403f8083064235c40c286d506aa219c7c38b351fea237c12b823926150616071807f0c1e09ac19080e30c46075417c8d71030a076c19f862312ce23e47ca862106cd076e0eb8373062a056487881dd23e2009489991ee83ab0c84071807f030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310407e8e6d072a39e42258e6b084a0a4414686271c9244dc733439580ca31040448f4887230e3400d8e7b01ba1c443d384a3089e112c73a8e791e9239f42038c4100761d021c6c01b1cf6031c1f48e7d07ee0fc473a909f1ced0d4e6a4811f829e39e2081c637190e0e342f29100803703e407f8cd51882047c871801b1d0203fc6208103020a39f2191c2e91ccd0b261f482b0820b0fec1fa8e7504a239da081c1031c3e04140e381c91bfa445c6d741058e2e1d5c08f81031c3e03e466a80dd020a352410ec1bb03ed041673e87130e3e006c74080ff188203e466a81031c3e041473680c3043a0b2473b85091cfe053c82c87090645053e0db8dfd0232053a1a0cd9111760a34191ce491476399a164c01b1d020e1c2048846843b39e41648e77081239e4164821d1ced0b2673e87110f2a006c74080ff1882019407c8cd5011e040c70f81051cda030c23a935f136a14242ea8e731cfe42c437b84c52699087673c801b1d0203fc62080f919aa094434985eb1cea3d344bf85c104a9047e07f8c410206387c061811e8037006c73e411f82c625f40b882c68037006c73a81051cda0a8407f8c4100ca03e466a803b011e040c70f80dd07f6304c388811f1cfe11fc0e687b8823f037407f80f919aa040c70f801b1cea310401d83fb18261c5c3ab8177023e37f40db81c703ed047e38881051cda0a8407f8c4100ca03e466a808f0206387c06e821d136a1ee473981c91b5e047c8d0421d8186031405f847d08f239dc73c89c10a9626a47aa401b820a39b415080ff1882019407c8cd50076023c0818e1f01ba1f9c73b847d1cfa0fd460987110e3226d43dc877f1ce607340e381c91cfe37f46d7801b1c920a44164401b81fe040c00d819521e1006e08f80ff0206030c05f8d4d190a0c443b68383043a3d2c00d85490f890c560b1897d058f40ac6a442c59c3e31044be8171210a3522122c61b24bd08a60f5910283e720844a089af025a293a0cfcebd153d066620c87ba82b30d0412289e5033e2ebc513815915ae2f4418a8b5b0146127454a82db03e625cc0cc832b177a4b0417781291b56115c04583932305066630d89e5144e067c5d78bd1062a2d6c24e8bdb033107ce09681f30385066618a819f166e056456b8a9505b62ebc1228199044e0bbc09491551de106660cf8baf144e2f4418a8b5b093a2a544f280a31192090c5e68457259a1a2c1ca839f058a0b1c324923b0c522bf489c91ed0452066218ac19f048a2ebc0ac8ad7062a2ef454a82db25822f449b082ef025245548b18b9f0dc62cda18ac245119a4272122ca95170a067c5d78d3d22d5067e0cf8bbd2582056456b8a9505b60c541228323173e0e444b993251e010c8e51389e5152a0c545ad80a315fa0674913897322e6156499a4315833e2ef4960815915ae2a5416d831505de2794094812d22c625cc7d48624862b067c5de92c102b22b5c54a82db048b34f4177419f833e2e7c26c89e5152a289c57e819d048a2d6c051922712e61f6c8b94245848a2f3418a8a94848b067c5cf815915ae279451390e115f9067e1918a9513ca056456b839112e60d4c0cf911b24a20e4c122435382b22b5c5138a9506460e444b985af13ca2d6c28880a3078634f40038e0506a61b621e1c15915ae2a5457e839112e645cc766855917a60d0c96b439190822792191ca9513ca056456b832307224944420897287230c8c0ac8ad7152a2e1469e928509aa25cc88d939909e50c8e57e8615144e27945ad80a302b22b5c54a82db06462f4c2b5835312e6489c6cf819717ba2e121a9c20b00d90c8e36283430e0e1bb218bc6430fd20e620acc9e5152a0c5c096815912e50c5e57e8f571529056657e8159152a289c1a0835304160c8c4f281291a7a31bc27f8ff5062d0d4e5e88b5b05ba27945d7849d05da3fcc41181291a7a08b41c98bbd22aa186c9c0434186a62a5218bcd370681056654a8159177a4b047f98afc862b279418a8393076e0efc122cb852732091218acd990485087e13892d90a8905660718afd179a0c5454a839107962ef45138277043e23341908e9b0c2a19ec7f188670daa3c4c8cd8927062e0dcc0ac83c30c36174c74b8b371e664304133831e8797347451343918c8635ec34b8353944e2bf47f9822d0c2a2ef218ac355062a1a5c5e9833f186a1bb218ac35106a60d5446684af233e4b7497b848d1b4d087e57e8271152a087c19f90ae843f0c545e88a9513ca2bf41c886ab043e0c8c8a28972843f087c51393131e420a24983905306e61a6c0109081097613fc940930a8723087c19089ad1e350c5654a82710d0e0c545e983551af61b5415d8f12862b2f3432386e715fa279416e91c5170a0c544b98c351faa2e7c928916d0dd50c564f28bcd0c8e04b431686a305d90c3622c857b069630e41e391f919de455a157d22912cd0a8e4d28133157d09e62a58db0846b12147f8422387d2088c95f83e311ce00cc0ae8c14844b2f94932418580422052049c09321bd05561358c5f0bb6096462041078a7615da071c61b05be005c30c85af05be00b419086150c0e055494f810720e600c411a82e7044a497414081850356038c21c931f26ea09e2071c2df055e0184151839124be038a151c57705450abe2bb914f26f215ec151d229096d06166228d5082ab0b7c01683211af6) (ReplayFast.packedGroup 6 0x30c43e8cd501f6310400086ad0d660e3400d8e7b189a1c447f68127088e112c73c838104f249c46fe8627001a38ac0dc8d490236017401b8a61044239248ba8e66821f0a440874127871a3134389871f000203146c888bb021f0a347248e6704360a0a001c0bf018e031445e8e6d018621f466a80fb1882000435686b3071a006c73d80dd089e000c6fe810f1c7e36440dc82911a92392408d805b14c2422c1ba85c12421043e06180fb1882000435886ad01eb058c01291d28007030c06280c710fa335400d8e7b089e02fc45e8e6d01f631041c6800d0006364201fc53b007d000e0018e7c801b000435686b3018a0a3400640918bfe14ec2a5803f913a39e2006c1a51ccd000e0ba910f1a9100060488e751cfa043c620800d19aa03d470f8177003639ec2c580f71cda0194000838d01ba030c05f825d1cee11bc10b8e8105421a24708850d1ac21e9c6d78003007a00fc4da87b91a9a35247248e73038e045c1888dfd070629842a48126842f003466a8e7d021e310407a8e1f02ee0e3480e801b1cf6003466a8e7d021e310407a8e1f02ee162c00080dd0e2e1d5c10b825b1ce5085e06386f70b42085a12ec0911cea031c0ffc37f017b10141ef40919cfa043c620800d19aa03d470f8177003639ec2c580f71cda00041c68091050e1c6c3d88e11056e3a0473c83870bd6430a006c10f188239f4061827d001a39d40ff80bf018e000406280bd1c3e22f4736810f188239f41c6801b1cf631346c887110e360a44146879d0f623924733904d226e3a04313863718ca39e2006c1ff017e031c00080c5017a387c45e8e6d021e31041c6825d001a3642163c46d1cf109f60b191d302ea0b1a0ffc0bf018e000406280bd1c3e22f4736810f1882023c0328559071a006c73d80dd088e112c2278e791cea0e0483b82790c4e37f40ff8e8108e60a84344825d189a1c443db87b90cb2195c0e8919084bb043c6208e7d02c6474c0ba83531a9107fe2238001003639ec2258e79089e39d41c082791bfa41dc31380bf018e031405e8e1f117a39b40878c410722399c14d828d03fe09f47f6825c86a7030c81541ff866a047e1b28e72817b043c620803b1cfa00041c6801b1cf6162c60981770e261c5c38d871f0eae1ec43df8dfd03fe39d408f8447089602f208fc38d003639ec06e80c318ee029c2518d4908da047a0ffc10f188239f401d838d18261c6c3d887130e3e006c73d858b0002030c2278e4d056e31dc1a941fb829e3522087ce7d00020e3400d8e7b01ba030c07980fb19aa387c2c581fb1cea113c08781bb036e35246fe814f024e39e429d846d21062272087c0f319aa006c73d81fb1cea113c0878e7701fa39b41c68e4d0e4e1ec446a8e81081a0ac20fdc10f1d4639da087c0f319aa03ec70f8e7d0002006c73d80dd03fe39d42128447089639e41c0811304f214ec6fe81b7038e07ec44881a31a9204240878daf02fa40520fdc58b0e8e1d440fd4425803639ec07d8e1f01e6335473e80c31fa21ea438f8c771a92143487e8dae879706dc29d839f824e37f20ffc0fb1c3e03cc66a838d003639ec22780471fa21eac3c6850d01a2212c6d784eb17ce3522081cdfd017b07fc73c409181ea387c07b8e6d01e6310400d8e7b1cee11bc035838d01ba031c0628041223a01e42ea87110e361c543ce87b101221a1c3448e81216219fc73986270396326c6328e670c6e39e2048c01b1cf603d470f80f71cda11bc035838d01ba35dc2548e790b060c046fe8091038e26d405e872d1ce63a040818e668003006c73d8e7f0002161473e400d85220a347248e6700be00321c8c447089e37bc1c08e748003000418ace771cfe02d62848e7c801b17441744001803639ec73f8001001a39e41c3831519aa03cc07b8c411cda0a8414d83911d02399c3d58def0e2a117405a43159cfe00040068e79071a0e7c39087270e2a1ec41c88e6d020203f470f8c41189a0c540b88d48873f39fc000800d1cf20e1c05f839f188203f407d8e6d1c3e0a8414d8e811cce37bc31b84471eb622ec63b8e491a92300410c90e6873f003473c80b7071a03741e58e6d0202387c1cf8d4902e206ec85b8c4c87970e341c887ab07871c54495439f801a39e405b801b1cf611c41c680dd1c3e0c5438887170e361ed43ab87b1094612a42238f290a76159c32987991d0217cc73e854d10ba0e560db8dfc862b01d41c680c3073e3132006c01b1cf611c41c680c3001a1eac3d487150f3e1c7c1ca8e6d01ee040407e8cd51c3e31042258c77062a31321cfc163205625f21cac38d003639ec14f8e73072a33541cf8e7512563a8c620439f913a14ec29e91411bf90e561c680f301ea310470f8c791b72058c4be90b91a9102d60c18e74801b0e3400d8e7b01ba128c225844919aa39d407b8e6d05420032000c01b1cf639fc1c6800119aa03cc07b80f5188239b405a8e1107223a0473c8251056e39d205acc4100ca387c00d8e7b08e20e3406e87a7016a37ac0b1897d21e237f205ac0650f561e9c38a80b5000601e21c8c38d003639ec7088faf1d01000673f80011b5e01ee2858e7c8003006c73d8e7f08e20e3406e80c7018a02fc0008e1f01f647fc6208e6d007601ec743871b089e1ec473a8e11001b09447404001811e006c73d8e7f08e20e3406283910f3a02d40328001001a)) (q (ReplayFast.packedGroup 6 0x11c73d800102ee0fdc1fe8e75188213ec0be8c5c82ef39f40238e7b02e605d473b81831cfe16147a48176830742d48af8f5282ef39e473f9149163a06cc46c41759cfa011c73d83f102e604a42868daf195a387c2c58a511eae2b920b9ce7d008e39ec0b98e7522be05d473b841702b714340ad817d1b5d05d6001840d1882330438d87b102860adc73c87991e5217ac2238e8108e6409a0b9c3e91cfa011c73d8001076a0eb42098405188239dc0b4816d8bee33520b4c003189a1c5c38d87570f6214242868e7f1b5e32b470f858b0f7e3f446fe844b04f239e20b3d1e103c2408433c80da8287162c2c28e1f1eba39fa087cf491cf10146660844906f247f438940478002014402390a3021d049605a8e76808f049473a81431cf20de402884eb000600041f48e7d0bee3354023844d074a1e4c38d8c4d1882102c63180dd1ced056e2848e7f202e03720a1c051090204948af92fb09f9049620780510002100c087ce771cfa1324080c5091cfd01460288e77004e403a028c0271cfa04048af850900a239fc255857903d60372080ce7d076a0efc07980fd18820fd412a8509045239fa07ec17d1e5503ce73e80dd8a1a36ba05fc50b1b5d01468538e770a1a14246d78e7f03d64a8200dc4091ced000e00d8e1f00060142059c01702bd000e0018e7b082a39f40018e7b0036387c0b180011a9e02346a4801f02d236746d740a9a1fe0232041c141027a047427e40038106000c00d8e1f02c608147fa8c411ff642046a4801f02ce056c6d7408380063fd400d8e1f0002058c10781dd1b5e000c62081671ff63522001c0031cea058c00084970105023e07289c3014d020e00d8e1f00a3310473e91d302ea32b46a4400399aa03940b18001089e000c1f483eb07f239dc6208267011a09ac72480231cda0a4445d88470e4a3a043bf82a121d5000e66a844f008e0e4c24a80510106000c047809d1cf2118c1bc83a509d600ac00e8163108a050c0988d48811f0b0c6208065089e011c072808f0036387c0b1803703063a1c38d87150b061ec4252903d06d607147398ff70d19000e0288c4119aa1e4c001408380a231047368cd50786113c39087a10f561ef445d88d5051a39247408e67043228ec15d82851cf2189c8f9405199aa02cc01180511c92113c054826b1cda22ec39387b111aa3a044238082816733540b18001011a02a620680839cfa1c0c73b403788e611c47408b651cfd006e00d80371b5d00fe22787d08037006c6a481731cf9006e08b816300363104027800121a6023485c815d135a0d6a00dc1771cf9003622584a280071c6c4954001817e030c00086ad0152387c0068cd501e63104001816302e20b146a480550105000e0068cd501e6310407b8e6d000639fc0548e1f003639ec1c680dd016600fc73340b380ca0734238872d0e2a407201fc001018a02ca006c0031cfe02a470f801b1cf61624238838d01ba03f425187ad0eae30140068d490152387c01f80c3036e0e7a07ec01b1cf6113c07e8e74801b006c73d80031cfe02a470f858908e20e3406e80430376003473a80fd254a029a07ec03f003639ec06384470896416c73c40a98002031c06180c510fa040466a8e6d021e02a2059c221050502a6059872101860314063887d19aa03ec620803b007e006c73d80dd221630dc0548e751cf2111c82d40b38166352406180c5018e21f466a80fb18820e3438a8c4d02ea39f2059c03f000639fc2ff8dfd03a60004059821b01860314063887d19aa023c07d8c4100760404736801b1cf6000c73f8471071a473414d82831ccd02ce06180c5018e21f466a808f01f6310401d81011cda006c73d80031cfe11c41c680dd1c9224ac8e682910e260a8414d871f1d02399c61b80a9072239e201fc00300021acc2a880010186356201bc16d1cf9003622792a51c99000e000838d0006387c12d800d1cea02cc620803700823fa40068e75071a006c00180b3006e310414387170eae000470f825b01ba00fc22f8f54807f03f466a80031c3e00fc6fe81b51a92000408d800d22be362a01fc00d1cea0e3400d8003016600dc62082870e221e740008e7b018604947c78e29007d03f60068e75071a006c00180b3006e310414387110f3a387c0008e7b018606dc0fd8dfd1cf204947c780f58a762272059c00d0006387c00080c301e6335405981b7037637f46a481251f1e013c8af81448167003473a801b1cf603cc66a844f01fa39b400080031c3e096c1c68e4d0e3a1c9c3a387b111aa3a0407a8c851bd202cc6d78f8b1bf903d607e800306e5003673e80f5188203cc66a80010006387c061800d036e35646fe400d83fe03d462080f319aa00040018e1f04b6006c73d90a50eb61ec4006821706fe0e0473b8e7908963f42006c01b1cf607fc0018e1f0002096c2c580f5188203cc66a80fd1cda0034742425b839607247398c851b5d085e0798cd500021ab435980bf008a010c7248d49023630b20ffc0031c3e000435886ad0186058c0b680251b5d03d606380f51b5e39f428681ff1ced07ee0dd81fa824f1e0c6fe40f580ea000c0008121202a065400080c302420584173838d017e017467789471b020eb41d990db237900de00180010d621ab40618163004a25f2001c0010d621ab406180fb188203d40018e75017e031c06288bd1cda) (ReplayFast.packedGroup 6 0xc00080bd0e2e1d5c3df8102806f011473a800d000201ec73f85971cf605cc07e8c41006e040e7cc8cd481fb013c0c3813c81a339f445c850b1cfd02f60208c12812339f406e800d0122011427e811d22be13ac73a8e7d07da160c0018001195a06cc70f8dfd0a1239fc80a817d1882010407380790e261c5c3ae875701a21efc223816c8123024466a8f1502ee36ba048ce7d01ba02f4022809f0122119a05ece7d008a39d41f68003000217dc66a80bd1cf2113478a8daf17ce31044358c4d0e2214243ce8cad1cfe21dc70f81eb079502f600085f719aa39f406e80919cfa011473a8be71882142473f885b0121011673e800d0b06000c05e8e77020639ec83c8cd5008a03f46208c4d0e2e142428687571cfe36bc2cb81eb1c3e1efc0a38dfc81fb02f473b8103028639ea022c0bd1cee040c73d907919aa39f4006858300060fa41fa8c4101fa3d3c133826b1b5e387c7248e6d0392011414881a11d0a39cc0db8dfd03ca051a081c0bd1cee04fc08187aa827f02f473b81690ce239f41f8846f001a160c001815b188203ac0fd813f0946335473c8447189a1c5c3ab85090a1a39fc6d78279195a37f43df8e1e82b702f473b81690ce239f40a081871c3e3f44223808b266104fe006858301d607ec09f84a2820739f41f8800d0b06000c38a850d02b636bc6208cad189a387c0818cd482d300040b480330702009c73c912919aa112c01b81ff188105a673b8e7d07e207fc62080eb02ea03ac73e83f108de00342c181fb09463354223816883ff39dc0ad8e7c817b017473e800106fe02f46208407011a05f408bc0f11b5d02f605e87e71cf502f60ff8cd5022e0dfc01b844b1cf2122405e4037800639f41fe8c4d0e361ec438b87570e261c7c06f800d0b06128c238847308da39fc7408e791c5202741a08dfd1cda1efc01b8e1e83ff39f400190791cf607fc62080eb07fa4a240fd41ffa0f20034203906883f741e473d80010bee39f4006858301d60ff40c9411786fe101408b8daf01e239f20e2ce7b090617ba0bac1750f5503d60068583000603d20c9c44708ba0b1c251403b81be000c626803b0e2e39fc3ab8f588307399c3848e6c828703f407940919bfa00342c1800307f6313438b87570f7e32b470f405b989a037c8774047a2264e2a006c091001a0004023845b0bed011e0a1804700b63104045814080b7050c00684091cee0fa466a8003189a39f42848e7f0e321dfc389871f00ea024424080470002016c724817b099a111c6c888bb1f2239b446281e103d64d1c0a0417b8d0e1a643498e6d1d020a843af405b8286011c02d861b212e0512048c0911cf905de08b8d8a8123011c0bb8be71882024473a8e7906f200340a183e90006102473b847502f63354626844d0e2214243ce8e7f084612140f5910482f701540238177022e05120bbc00d028636bc20481771cf9053e620800300f90246006840f028500360238e7b1cfa024473a805d001a162c70f8f37029d05de2868e7682cf101473a400d801a32b40a7cdaf012239d473e81430a1a101473b413f88963352006c143030639ec70f80ef02ce39fc0488e7500ba050c1f480031882040c66a813f189a00ec0c9871b03d61ec40a78e7908da0032081c0ef000600042fb844708ba39e423690ba807703bc001803b189a1c4c38b871f0eae029c8c587bf088e040a0b3ce7d012239d402e804702ce387c79b80be82cf050c0238167028207bc417413f808e000c09f839511d9059e0488e75008e045c6c040919cfa39ec0238003012239fc2c284710a1636bc5f38c4101eb330438d87b102e6409a048c0f51c3e0784048818718450246000804702860e4c07a8e1f195a36bc0f08e7d1cf6000c62084171982123c10787110e7e1e740488dfd1f7a0bcc0bd8f350fc219c40b390c281eb0e4c73e8e7b0286011c001858b02ee36bc0f58be71882105c6608f53091e1c4438b853b0afe1e74867875705b23cd407a8e790fc237f41c387990a8e1efc2f38cd500aa251a0bbc14302ee31040c1c08b008e05020bbc14903de011c03a8193028103d6247830103ce39e407a857882eb3104001907c82e70004223844f02d9050e02381431cfa05cc73a804700023cd40bb894302ea39ec0bd815b1cee1834860417b8aee14ec0018c4119821c443ce889d1cf2122c81092df0afd05de73f8f351cfa05ec0bb8e1e82f732b405f417782e639d400180010a1239dc7a48e7906f211dc0bb8c4100820fec073807915321c4429d879d0ed2108c73d8447214505de023894302fa02fa0b9c1731cee39f408080471cfa497c4a181731cee056c2868daf02f61b448f041758c3e3cc20b9c05d008e41d46c092bf0b5a4b443678143a4be39f2023ce7d02e605d473b81771b5e011c1bf80f18a1642cc73f404781e231040238e7b1cfa05cc0ba8e771cea457c0a1810f8006330438d87b1056e043a078c0471cf639f40b981751cee05dc6d780f100ce3d3c70f80ef0b16072444481c51cea060c1c38027160e39e20e2c0471cf639f40b981751cee05dc6d780f11e9e387c2c58889039203bc033837f030709ac4238e6d1d02384423982a10e1903c6033800107ee0ff473a8c4104ce09ac1288f4f1c9239b47408e1f01e211cc15086890b16072452b8cd52252111c22e87a3012a39e20bbc1731cfa))) (q (q (ReplayFast.packedGroup 6 0x23c39c878501a239d43a9857b0e923e0a047c75501e9016e73e809d001a3524001808f1882037c04f8e7707ea313402d8dfd0372197407e8015012239d202dc419011e016c73f8e7d013e39dc42d80dc813f1064047805b1cfe0784620809f1bfa152c0d7409f870e00346a481b9034e046a047c08f070e3c9c047813f0912027c73e800d1a9200540dc8dfd00f636bc7a4850b1cfe27042a58edd1e79023e73b8e7d011e037400081dd030202a2047c4151cee39f40068d49002a06e46fe80dd00f7216c2cc8f3880ef106402d800d1a9239f40dd80150a1201ea02dcc4101be006e73e8e79013a00346a48c41007a0194001800100ee39ec1fe858508e201e4388871b0f6e1ec428584a31b5e111c02d80a71cea13bc2848e7721e63ca43cc86270a76455c2ea85eb011e3a0406d829920a2159400d889f0f71016e73c848900b5029e73e80a71e92016a053ce7d080a016a047c00d1a9207740f181271c3d01de73e805f8a120f7473b405b8a1239da01fc7e71ced00ee01d83e91c920a447368015001a352402180030d3209ac2638c41088e037c6f8403b9c920a44736809f1f220054000840f0d320d2c19c914f2625005602d8e6d007e310400a803b00be000c2e880771c560a341914077988239ec1fe8e7c80b7098c01d403f84ce00ee01f8e49001a352401d810d1bfa02640858daf002a39ec07280430006000413584971cda060414890591cfa387c392858b1d0a02ec3bf80b7039a39cc1658e7f10d2047201fc03f1882000c3f7403f820631040068d490076042c6d7810d1bfa078c73d80e50086027c00180011f22231403b87130e3e462c73c848909160c5201dc015007639ec0068d490086027c0018e7d007e0e04087808f1882016c6268e2b088e1c4c7d5813509d6029c0818f9102020f3c010930c820348a430c861b1e1644244a440a78ba23992047c015007e04fc00a8e7d007e00346a48043000639dc0478447014e04d439a874702020e040068d4904f2044c6fe853b11223e2470f81d1023d029e0478447002a014c01f838109d6104c1e4408f9cf639dc2378e7d007e043c072800d1a92010c00180a70e421c9c39c87b1011e04d2087c3f1034e39da01fce7d002a39ec072800d1a92010c0018e790896029c39087270e721ec409a803f1882043c1f885311cee3cec13582511cda04763448e80821f00346a480431cf639f473c844b01ca029c39387b108da023e28e84a2807f0ff402d40159cf639d400a83f71cf9005673d8e75000600346a48e7d1c9a1c8439c80e509de425400a803e807739ec072800d1a92010c0018e7d007639d41fb84ef1c9a00fc3908015047d00ee73e86871cf603940068d490086043c1bf803b1cf2112c23680a7011e1c9c1f487b1094e18242c292f51cfd00ee087837f1cfa1a1c73d800d1a92010c00181a7007639fc2c28471011e35842238c411e52014c2038cd68077043c0d38e7d1cf6047470f858b0076310409fc4071e91047608781a706fe046c62084070c12456a08dc09d001a35240218003189a016c2238f2904f214ec07e8dfc821f39f43438e7b01ca00346a48043013e000c73b83f108de023c223844b1cf202741c0810f1c3e0c5413c8e8b022637f427f853b0236310407e839682370e0402986131b81043e237800d1a92010c1f8808f089639e422380e50006162c63e87ad0eae07e43df81cd1bfa09e473f41039882392400192c51cd903f60068d490372043438887130e8e1c7c0d1800d1a9206e400081d303a239fc739848b1036221c0c140d1801a35240da810d000639f40689095188203c473a40f5800233fc240800d1a921d2c83280f51cda231415988f081eb00346a4810d038e1d2c0d1853b000603b40fc8e7d0b0612042c385791cfd03c61c080530822352a068c00d1a92071c3c38e7b01ce217432e8e7f1cea224c2bd8e770a760fd43c14087838e00346a4810d1b5e021c62080e7070a19743a58e750346024629d857a810f36bc286807b9f9a39da022c0ed03ed006e00d837f008a014c20383cd0c0e4afa022ce7b00360dfc2028f491cf2011462080eb001a352401e8583000601ec79d907b0f5501ee00d8e7b06fe10147a48e79008a211c74092bf07be19dc06b800100f62a441e38a832452180c6e8407b86fe01646a34045888e112c1e4805919a901060068d49000607ac0f081e71b5e387c6fe81b50f1500de6609025056d006e73a8e7b0b06000c00d840d1cea39ec73e83f7001a35242778f491cf211242308b0480373104660810f0e361ec415b918f1cf1003600680371b5e360c0488e770906006c1ef80911cee01141c484fd0ce1006e048801a806f024473b80451cea39f400685830006000401b8033023237f403d8087188201040688e7b029e1c5c3ab850b01e239fc25a85970bee387c3df8cd481a3021c6208037012239dc0228e7501ea11cc2fc8e80810f00dc022811d09fa0504043808b012239dc0068045023a13f40a081870b3e123c8654087806e00cc0488f271ced01ee08e811b0066024473b80451cea39f41f483f7038900de0488e77008a39d473e803707ee0fec73d8c41009e051427e84e1201d00de0488e77008a00340688dfd006e01ec620804f027a051427e86ab0d66021c2cf848f01160e2a03dce1f008a39d473e800d0b06) (ReplayFast.packedGroup 6 0x387c01d81dd003639e423a85830b2e39ec1f88041188206040af81d7007d01060058e1f003639e40068d49000600f4075803700f239d438d87b10946111c2258a6d19a900fe00684ff1cfa002c70f81dd00363524001815f21e20c946fe855512ce23a44a7819d20c500ee0798e76802b002c70f81e1003639e423a8003198203ac388871b223a1e743d88c65113a35dc322853b24fa3a02005c03b002a33540058e7500021f1a005c03b002a33540058e7b0b12006c73c8003006e31041c98eb28077006c73c8095007e39d40058477039a010473e80871882010c73e800d1a92006c73c800b007e39d40228dfd012a11dc0e68041010e310401d81e30ab2006c28491711cee120c85383e5071216dc2a791ea808b04340da853d0f0a2fa44484041807e39d40058559003639e40068d4900020a640208c410086011473b8483214e0f94017838901b639f401d91cf0c1a13bc0f18dfd0aae14f45878b68808b02d4005404388160492020c00b008210240924041807e01d46208e7503de00346a480031cfa065427783fb0a0a250201fc00b1cfa142401f400b803639e473f800b08ea11b473b8e7b0082224c73a40419cfe006c73c800b08ea39dc2368e7b08f23a041648e7d001a35240208c41007a304c389875d0e223fb400084ef06f20e94223844d083a106c66a8783012e37f40f38d350172399c736917522423922020c01b1cf2002c23a8e7708da39ec23c8e8108160ac201dc00d1a9239f427781ef003639e40018daf031e042c8e8809919a9002e73f800b007601ec73d403b80763a0473e800b020a310404783e9010239cc0e58e7f03de006c73c8095001a00040208e751e56063c0f590b51a6a39dc73382a500d61cc43bf826704d639246808e6c808300ec7408e7d00160fa41f682b11ced002e01d8e81010239cc0e58e7d1cfe006c73c8095001a3524000800b188200f40738c1300ca1c5c15287571a6a010c02081e719aa162c6fe8e7b036a197483c8e7480170204739808f0016011414f804c801739f473f801b1cf200346a48067001601ac6d78e7700b239ec0528e7509de112404f405980d639dc73e800d1a92224c20590a71cea473c2778884808b020473981cb003639e404a80010f721d44021870f19a9010e0e5800d1a92000c10e403b810239cc0e58e7d1cfe006c73c8095001a35240018643055a024c73a805919aa010c07081bb002a00ec03288931cee01ac1bd8e47225a05543a880451cd9019603280a88077024c73a8e7d1cfe0fa401d8c4107ea01da01dc05919aa00540068d49037603840498e75010239cc1568643039639fc00d8e79012a000c4498e7700d61cac84d871f0b06099c01d8e4080b3024c73a8e7f00b201ec0534059810239cc15681cb1cfa006c73c8095001a352402c8c4100ca00f407380a99f36304a02cc0931cea020473982ad1cfa39fc0528e7700d60164053d0791cf5016600d8e79012a0004077858b00b22492052c4072169027e00d8e7906f200346a4804900060e943c4878f0f3a1cec21181350a7606d40d98dfc8133113428a4093803639e404a8e7d010239cc0e582ad010e31040f7809184d60dca047c0ed0099021e03283fb01ce3e6c05e40819cfa39fc00d8e79001a352400081ed010e12144458e67011e39d402484ef06f20204620806507f6039c05e87110e261c543ce875d074a113466a809710d23a040498e2f038e072429d8dfd036636ba040c00d1a9239f40478e7509de39fc00d8e79000600040408e81185621a466a8099089a14540868dfc810300346a4808f1cea012473f81ed0002021c242888b1cce07bc00d8e79054e02044308099012e37f44018cd50f9211346924081803639e473386291cea00346a48e6d04ce392410a91751cc21dd466a87a505560202047ce7f010e023c620841103da0004242888b1cce006c133826b1c9239b40488e810d260b0437b868121aa42c2048c0ed042a006c73c800d1a9200043148fe51cc21a1c82f8cd4811f021c73e808f07ea00fa047c0e7001a352401e8e7f03da000404384851116399c73e8c130e261c7c83c8cd5037602943848f9104c639b2043ce7d003639e40068d490006000473d801501de162c66a8087188200f401b83fd182639d438d805980b21ec40c980ac810f09ac00a8cd51cfe39ec0778e7d0b1601ec000809710d23a047368e1105421a243d7877f059901ee73e83e907ee0fc473a8077a16a39da00ac00d1a9206ec00a405f8eba1e7c224889d074e14ec2e082550aed016e805857680af14ec222404d84d639b200dc05b19aa3fd40268e7f1cfa106400d805f1cf50136006805b19aa01ec22e85051cea00046a480771bfa0434223845b1cf602ac0068d491cfa13bc02483f70006008c02680571882392466087130eba3eac42583ab1aae39dc1168a030c1e430a03dc05b19aa0004057407780ee39fc2a58cb480ef016c66a841900ee39ec00d8e7d0b0a11c40068d490006303c223845d1cea13bc1fb807b09461eac3d992290a7101ee03b8e7b1cfa106400d80ef1c3e01ec05f401b988203ac00d407780b6335422d8d3280b739f40068d490086016c70f80e1037601dc00a8e7f010e37f42a5857b1cea13bc42d8daf0e46160c180408780b6387c03b8e7f001a35240dd80151cfa04340e3808703d6)) (q (ReplayFast.packedGroup 6 0x49430f89090c1a0c9448388fb05b61b1c2d2894b121a000c8648902824b46fc30c88ff0076209c072411f915a0fa41ce83a1102e26ec0968a5e823b34b484e411b8d7a241208bc0310351044e9148a9e801f19bc007405580aa4622087d245088504363549262819716d4065410b81ca18649148b4515d226dc16e8fb11eae04a48ab8fd5164504160728ab30c323e3455840e59e2203941928aaa81cb042c08285591662043c0868bdd22e60392087c1051662158c58f410d8abe2c9a085cb1314a60b6c8e289b2820b2b9c6418b308207218c1ce85a308a103f607e8105150103f607e810314fd03f62d280f5021a294441283930742003408586c722be29d426c80fd146a1a9a081d22902050436311810b87fe2a12082d2290c1a2a12081c619150903f642680fc820304cc00640f5a4522bdc07a887501fb0ca400b40f58c1a1864579862315ca2bd45228aa5104a0e4c1d0800d01e74ab428240ef868e1a32072c4c322ad01b651586451459000e2b5859901ca15ac0368205161632ec5fb86ff041a036c33a86fd0d5641148868033087e007c88782b5063a3ad4433820b000620ec25a8bff12a202347d940eb9276053455340e58ad6035c072932309022c2a072c0d70ad62c2c24683650dfd038603984b10b4103767ba8a9e81a3459405d40bf8fe6272a05ec811159502ee3078158817329ec4e58841158901e603c89fc816f189c4b0809f1e1902d62478490815702ac05a83bb0c3218541c9922900f625344a4924d12f102d628284fd015b020c35788d28157340c1df85cf0a0a234c041403b816a248c056890f0172247c01d8917093e495c762403b807602ac05b89190c1a246c05d86ab1f5a13f205dcf6d007502de055803b0172247c05b8922815b188c01d40ab81562484311890f124602ec48880b9123e126c91f80ac8177248c36180bb1242402436e40bb8c46243c05d89191676244a05dc9131246188c487851f0172247c301891b0c960f6c05e8ea91dfe02ec33d40bd92464b6c48a40bb8b5e4c7a05cc0ab0c3e248205bc617016e180c48d40b78d8602dc60c84df25aa47d205bc6c30d0e47d42ac92d5162e137c81440b581564cdc49040ad923602ac306892081571b6c01d40a987b62cf2053c1f307b61d12052c0a5185e059460840a582e2368a04fd2f912ed02667f98afe812b389c66c81bb1aa9024e28786551545023e1518a3e81032fbc0b78ca680fb14b44db407b929a4d2447a407985ea2b3a03bc027203501ce10682050cf219dc06d406b8ae24b2a02fc1fd15890166361855f09aa14748888f7b1d8a1bac37781cb01de11cc1568d970a2d014e4b390d080a34584929404da24a3292024c56f1815011671d8278807b19b433c80730da600f2021c39322bd010629783bf0276009c01fd06b015642ac0c6403d8b5a4c5c3f88c091c3606947af8c8b1a0d00ee9148920806f0f6c4db402f806a008c11c401b9346192c4d0401995c22b643228adc802b4d1462f400d94220054006801916ea1b7c7c686bb16ee30945b7401980362bb2006cab914ce00bc0068aec802b00545ba801919522ae200ccb71002a2dd400c8b731f1a1b7c5bb869d0d3e35ec533864305d648f43164015802a2dc2017cca916e9006e533800d9fe608b400640198c3e2dd4533885f0c2a2db200aca6722f2003630c8b6c80172dbc50888b114cd000e98292ff24f61542000c001002a059c0068d491cfa13bc00180191882006c73c8015000200f41f48051081239ea000c019002a002c70f800d000200fc1ef802f006600dc73d803b008239fc0f085971e663d04881820f1e3236f201dc03b1cea006462083fb1cf901060068d490032310401e800300fa006c73c84770082005401f83df006600ec73a83790016387c388879d0846196c29d85fd1bf9010601b8e7b002a00fc1ef8023007639d400d8e79088e11347108cd4806f006c73c803b1cea0de40068d490032310401e800307f2330401b87110e26160c3ce805f113a156c73f403f807639d400c8c41002a006c73c80030906123c73d8e7f198200dc388855b053900ee00c8c41002a0dfc3f383df1cf611ac2478e7f1cfa0ff42c28040803339f400a8019080e0dfc0058e1f0002014c0468181022d006600a840d001a352473a801b1cf2006473d84491cfa13bc1fb803b160a3acc231403b801a141200cc0150fce005420584830016387c00c8daf03ba060486640199cfa39d400a840b04ce392400c8ff519a900660068d490216019c00d8e7906f201240058e1f012a00fc01d8018807f006c73c8379089a00346a484ef009200fc1d4810b0016387c001822b026e00ec39e403f8016387c3c8803b8efe142c73f817b1e6500560058e1f0076077473b801b001a000473e85091cfe00fc10780151cf612147a0910322ae3cd43f08c0b0086054c4d68cfa8087002c70f81dd003623748b88554802b39dc73e803b0016387c01f8f3918820fd40068d49007a077400d8e79000603ac03c87130e3e00540b09171003e37f4716908119a9005673b8e7d0076002c70f803f1e7231041fa8003001a352401e80eb00f21c44389871f0f3a142473f80151cea00040ee820f02a6010c5ef8cd48087002c70f803b03ba39dc00d8e79001a3524716844b1bfa308443b403f9cee39f42848e7f0016) (q (ReplayFast.packedGroup 6 0x14744f18d7d0c8e27849549260829f3be400d8143023f187c5c18623028a2c5208bc14300363be43a2410994e629bc4a58a688037188c30f801b02521b9435486ab1df23cd4084811709fe003408f812f825e2e441208b8d19fa4aa45b5412fa3ae4e5c5c492a919fa2d9a08bc1090c32188c30f801b1e6a050c0068117023f2c6c8eb83f2822f04448eb8b7f1cde2d32088cb491cde2dea084c6190c461b9409486ab09fe042405381f3115a047c412410982521b9435584ff0c32188c30f801b0d6e3be479a810906ce07cc69488ac82131b9435584ff0c3e3be479a832504163a7c884900318aa166c8b8808504d63fd4994856d06e6200c68d8555086a222c837898109f21c2a053c6230c3e082c88480852356400a00dc0a70266006c79a86230c3213ac4dc8b3b13bd029e00d8f350c4618642198b3b151d006e053801b02520c943118619021204bc01d820b22123a7c8b88116821326246d0898c814f006c27586e502521adc77c8f35026604c430f86230c3204244778367014e2e52084c6190c46187c79a83250416442474f808504d60dcc801920f092a31542cd80311ece4ca426584a1247e276c1f9887913d1006e084801b0266187c311861907e6274c5a389da8037006c19280fd0a3a157c088803b029a3e9477241118abe147426a801b0dca04a435b81110a2d045e7fa8802822305240c886ef05ee097c73e41098212475c07e41099e6a04cc8eb898280370c94088861f022e053c0a981331346006c8eb899c8037044430f8325022e054c099813111c63be400d814f0dca082c0ad86190211056e35b8899133632fc694899882a7053c0a18117064a054c45889f682a7186455d414f8286045c77c8325157a04cc4d041438dca1aac90e41178dca04a435584ff064a28cc311832514622cec08ac619146d044679a86e502520c9452086ab134e04cc27f8ac0821328dc099899e819725345318b4f037a2baa05dcf4f01f60f4404640a1a2e6400c81a934b217a40fa043c209230d00fe013852f077e04ec8af803e80cf4d3c8b940658ae249b499740638cd2036c37d82b30d35004e2af86c30dce160c3438eef017612749648d7d0c961944329886d1faa1bbc62185910a5214941a281f5226a019c0098197066606dc0e781152262134c26d84190852155c3d28733115e0c9443240138abe02ec24e85830d864b246be86510ca621b43778c430b2214a41a281f5226a1b9c343864b0a4a019c065851d1faa004c8988457038210641c980871cd20de40948d970a36045c21484d3222e1e94280855711361cca009c55f017612742c186c3259235f4328865310da1bbc62185910a520d140fa91350dce1a1c325852500ce032c05080a300c601940098109022204542838117222e30a47928e12822f37647928c16822b146c1be86a68223157c43685250ca6192c36186a505c6146c734819b0f75042626e82e50229032e06580a3036e385c88b8ddf00270cdc7e387730026044413d833c8197111c22b8cf7010e303c6394067888e398c81980670afe122c24780cb036e115c1c980871cd23a846078c688197032c08491171c2a3f2470741099bb63f246ea40cb8a1a3f1c70781090355019e22381e703d6032c6cd80671b2e3f1c0e080130222028c42840cb836a06dc0e78d090bee328a05dd12b0196045c05d8eef22563f545d140cb822e032c05d86cf0abe0cbc7c08fd512bd045e06580bb029e3bbc343855f0d861b9c2c18d1f0dd6310c3239235022e183426f8c8915b616e48094117a46a157c36186eb0c8e310c05d8eef022e233c02c8b8a822f1834065d1d71dde056405d855f0d861bac6218647064a2b4a05dd1d7029e157c05d814302b6054c34386e70b0610d490d931f07721abc065914d022e06220adc0bb0c16050e05d81430c1a475c2af815399063f541928ac2828702ec0a781530d0e1b9c2c1843502864c7c357914d20663cc46d34143886a16d400786cf04221acc26f8737099e378c91840bb829e475c77781590176050c0aacd230c8635f20a1ceef0abe3f540a18b228177475c77780ba82a7186c2af8143029e3bbc343855f0d861b9c8eb86eb2256190c0a98f93111a2c8c3018b2082a70fbc59e41519ff206d47ab414f82a2157c0a791d71906182c1928ab4829f053c30681519dde22542af86870b06475c6218fd502b22adc5a79235129a01645a5880f161a3c2c419414f828a475c58441458abe050e24f8832827f00c4015901304ad040e0a28939027e03d40a18933026e185c092849f106604fc07a81030abe24f20a1c13f01ea040c49e855f028624bc09b8145127204fc07a8103127a4a6c8fb81250c1624d20a1c103127a04fc07a81431262157409b8145127247dc3068934828700ec8af8393242a23f209fc1370c46050c09f8932828700ec0928143045a33d42e5812907260e84282892e8287049c09b4103826e040c30f89388207050c0928103125e04dc59d81528207050c092814f01ea000c49881370fc6054426c803b0ab2040c496811d126646cc093410392623c8c24d8541126e1a2c20c8643229e040c49941538c3224ca0a7c1370c46051449c81370d9a04942928a78828b187c09b41438c4604da09fc619026f48a449d41358c8a1b244128fa70d16135426c913d1ce1020e0418504824f) (ReplayFast.packedGroup 6 0x188c0268019000a002c00d803b23ae03f405391730ab2480c015850e809b002c00d803b0c3200140058f3514ba0f6c00c86e50d521aac77c8a8f009a03f424f85251cde0904532850f25522a1c2bb8efd11ce3c12026c00b1e6a2a3c002804d1676042200dc00b000a006c77c8f35064a188c02e805514b901761928ef900360014005862300aa3dbc521405582c6053402a40198032002c002801b1df20c9451e803b029a040402ac3db0a5a088c6eb90611b090066311800b0c322a2c00c850f1e6a2a8400283f310f24e5c07e804d14dd00660058f35064a28f452580190056029a00ccaa1188603f2005c1050176187c00c80050dca1adc77c8f350c4618641f9805500ce147c292800b014e00ac27c8d2880ab006430f862307e6186408280bb000a1b9435486ab1df23cd40858055218245cc006812f0221015630f8019020a18640858b7b000a188c1f983db0176017437286a90d563be479a83251de61e5c097800b014e082c078826b00aa13e477f410b800a006430f862307e60f6c30c81051b42042c8568ed30032187c30c8f35178e188c05d80051df243041f1919722e61f4c5d593971781042e05d861f00ba006477c8f351de643048b98dfb1ded041602e92c30dc9040631183f28177017437286ab09fa006430f86230c32017400d80bb028235ac1f9852d12ad02ee00d900480bb187c02e8019000a006c37286a90d563be479a86230c324afc0728bc707b648344b580bb00ce36140808bab1bf64e5c77e8bc120663d1479892a916aa3bea080c04d1b01019e292851f175601345bd405d8032006c19280670c3e33d44fd401980ce0174002801923ee4aec91f40198c32017400c8393000a0c9441291d715910176033805c817704fc8fc40a7864a45cc10591e080bb186479a832500320e4c002882515a1006637286ab1e6a0c94033805d00322b4405386231565029e59d80a68033019c79a832500ba1a1c00286e50d563be42e08617020a0f6c00c851f014f13f456040199da6465c74a80191dcd017630c83251e6a1b9400d800500ce188c35580bb0b4a029c27e805d13322aa435286671dad02ee08586ab09fa4acc55d40a7800a192c37286b71a51019e00d881080bb006c176405586e63f9c84c402b81e2400c8b9848526c9001630c86e50d5600ac02a800500363be479a861f0c4601745148f351df21b94355801b000a00ac02a861f0c4601745128f351df21b94002802b00aa1aac30f8623064a006c02e8a1b028a2044556405d80ba019c67a8ba880cf33d45dd814501c901765df8bb1167208b429284ed09fa2e1a02ac61f0c460e4c01580050dca1adc35486ab1df23cd430c805500ba2eec5df80e50a4a157c24f886d25921dc45a98bb925522e6202ed21510e628945148a07144614942af849f10da1dc450692a9142d01565d49215143500ae033861f0056013602686e50d5613f479a820b20064d1c311861918aa0c3413590db265100ae37286ab00ce13f4002801b1df20c943118619257e4d8c05381ef017600ac02e8acd13b225a402a80e480bb33d44fc8985024e281c02ac14d063e05e2015c0670dca1aac311861926c6029c05d820509fe015427e805d027a00c460f802b0c3e0e4c02686a91df23cd4256830d188a27141449383143e33444b440a78dca1aac03384ff09fa017430f8393009a1aa477c8f350b42166c397830d02fe485c4b4887312dd019e77c8067014e187c5c140a78c3e019c002801b1df20c9456a84d5250a25c40538b590c3248045dd40a79df20c9456a80050dca1adc0788bcb0c324adc5dd40678c321a1c002801b1df23cd4192806715b22e1c5df84d5250a25d405385a7179e03c49008b5c81e345cc192820b23c21b943548ef91e6a4c7c741826b2651029e41485c516ba0e8488d8b3880cf1a1c002801b0dca1adc77c8f35064a019c05380f1159a276457c881f068625a4377855922e503c635b80f113420b6c26a86a705e2170c27b40f199ea03c48f18a0c81e31aa498f89ff1faa285a053c6b7014e2b3457c8bb921f631b2053d38305e233d42e1935d13fd019e5bc8cf51425001607880a71df229ac02680050201013637286ab09fe0c9489290cf03d645ca002cef90c3203c41928a39014e29ac30f8a931e6a2a5c1f486e50d5613fc27e805d0d6e1aa4033803b027a4d8c0a6852d00624dec4f980551b5a013400282911b4a0dc46df40678416400c033862b18aa0d3c4e2850e81e303f479a8ef9152e0c940788a38814f3be479a832514722a5c05380fd01e33ffc1a18a46814f0c9477c86e50d56006c79a8a97014e082c8b991e12006105430c8a5516762a22053ca3909d600ec0a0814d1c86148c68585590ac645c42a88a768037006c77c80a701e204063118a5481e3006c77c8143014e29ac28f8619232a2a22053c14300363be479a81530286006c77c80a701e2047c00640f18c3e04cc0a180a701e2006c77c89e3020226f424e855f0ff1029e07881170252029a078c1170286006c09486e50d563be479a832502a6053c080911b1f52082c74f9109200631548b8826b1fea125447393290aaa10d4078815b0266144c58a415b93c649044f0414f9e6a3be400d814302a6160c0a7415393ce04cc5c34101820227420a7c01b0dca1aa43558ef91e6a157c30f814f0266))))) (q (q (q (ReplayFast.packedGroup 6 0x43438092cb024d04363a18201041604341b58127824e09ba09ecafb045a293209bca1d069a3792095c621040e08041059087233a121467f84870f850496103820b0c4a19848cf812525da40c2087d2290c2a038c30c861b02b2043c1059321098e3c2c41e914f1dc63c3c3cc80010bb63b42087c61b0c321854914810f041a04ba087c6192452010c30d80e30c2a04ac0978003040a4c5441e8137229e3c3c2e8838104de0dac0874137907a038c82e85af048649fc7af80d9087a0da417f412f898e3c2c6d48ede825716bc24b8f1c824f386c055ce4f0156332c66e4125a36a0dac33141238ba6047e132920a822f0d5c1ac86f5225d02461368090822b1bf424986fa821b1bec37f87f7086e0432088c6770cf21b4c25e89a90ae22392085c6c726b904269be835c820b1384833405981aa03641ab866b0fed007e00f80588207007c7dc4101803e2faa07bc01f1f3d03ce9148f0a81e3349c0c5804281df464c434900081a3067410f9138819704cc17740c798a2056205dc2dd187502de05880bb016e031c9148b22818f186c0638b9b0c1e0ffc5cc40c7a452286411680d0817702dc53d86bd016e1b7c53d40b78c462d0a058c0b7174e02c43118b24816f02c4592860f07fe2e82058c0cb174e031c0658ba70c1a02c40658ba701760ca456340b1974202ec0658ba7066229f405b82db01622dac1f483db1da6404484940bb81762e9c065c0b7227502ee05d8b6b0162031e30c8b9c817718341928ba107b6258c05b8ac7029a02ea05bc0b7173a14ac92440b7816e14b44b140b7818e02dc56340c78a560ca45d340b7816e29f430680b117422dac412839301e502de9148ba6816302c43118a7d164a0e8469789cc8163273453e81331fb22e9a055ce4f0e9a0a3c729409b8572026c40d9006813f1bc431c4095911a2e6a03dc573117901765e480031759010e123809509be010c20c914900361552021c07b12ca03bc4a6805d12f2091c04a80430f75025604a897700f6259407780b680f7025406580ef01e2027c485807b0156259c0a08cf300a6031406380b101ee11040108d631a820a141458d5a815702ac04a80ef01e2040403d809f129a032c0958455199e309c9534101888600d4019802309c224fa078c0f112f2185409580f112f218544b680ef129a02544bb8cc3128a2562078c00312f602544bb864701de01ec080819701e21d0c361805311521baa080c0ef00f623d401d91430382487c4ac40f1800625ec04a89770c8e03bc36186eb0ab215442a984e50b3903be09b80ef1eae00ea077c095007604a44b3852f12da040c3ee890a80d318cc0344095819602544b68243072601744bc8247061e0efc092894d00f64932065c03b1b32040a05fc49d04860e4c3dd931d0d15025609b809512f602fc369866d0df60cfc01d8d67189102fe0ac803b1162242a04ac7ff012a005c4944095803e01744bc86e700761fec04a85b502b232048fb8ebb247e22c4077409582060c5c636405d80ba242c01d8609011b22c40ac407d9b32454203bd01122ad01a6303815880bb18544b6404f94c6265405189f4803f48a400288571b1a21fa008c2d5003e0044016805d0c3e013a02ec2611a321a6c1e983730b3a3e5c434404f803e00443108615005a1afc0b184bb098a013c7959333245214141d7404f85aa007c30480110c2a18841f08693096612ec027826f26da0f62027c02d04be3c3c31d926b0b7a0af41b983bd10760f1a008c1630c3e18846d4816300ba0074310805d02c6004400b83c51cad00460b1801f0c3e017407186210022058c00b83c5009d01760b1801f0c3e188430a86bf00220b5402e860907c2023413084ff26c601f40c2806900ed02360b1927b07b213ec17f405d80ba125c015405d81fe03ec68c8f9706e500460a082af0021013e0b18017024603249c782fe803f02340b1861f0c42007c027805d0c2a058c0918504811b058c30f8621003e013c02e808d12a235c2046c6090c42187c0b189670e8a07cc35d932a80bb188430a801d00b901f630a862100bb1afc30486210c2a0b540c2836926f609bc12780d9057e2cac6f9902f2002488c1de401d802e0074648404f803e182430a82d502c60dcc027818526f63594137404f82c6349c0f4908f06220f0200fc6090c42185430f82d502c6099c8e880bf003e0dcc19f8fa3245201740278095100601f497e81971ff22802027c5bf2666353c027838f1f2e1bcc34d401f803e097c000862102c64744133861f05aa03ec24b808d004637cc0658469227e36a43498ceb1cb63b4c756814b1dcd032e133862102c6474407d808d00420a2424b8f4f0c3e185405f86bf05aa48a402e807d13ea283c51091fb073a35aa03ece4f044a04b4973405d93d6261c68789aa803f058c30f82670c4247440638497011a4ccc00f807d03de031c046801f01b2035c8e883c505aa32e4611910d09663d0c2b48ce500b901f606b82d5035648a4401807d2616261a05fc621078a005a05ec3511f810176914805c817744941118dd6814f02f407e40839fba2932033c0bf12c1017606589be80ab47ec4fa404d921627f48cc8a2c805714140278082803706b42d4902d09fd006626f9034801707846114005865a187c00583250036045400c800b1e6a0c9400d8a41000a188c4a58a308037) (ReplayFast.packedGroup 6 0x23403d82db009a012c05586cd0da605640068b8b04822c6430d8b7d22ca08bc09a409f811a1b3404f8b8f0c2a2df457787dd1429027e026804b015600e4366809f17aa3d8430a8bc3074248ca04fc08d00f6025e36686d31d12056203dc08d0d9a00e436a8abf0d9a1b5403d404b8d9a00e436a804b157e2adc88a8acf0c3649bc558404b8d9a00e4025800d16a2025c88a8bac812f1b340258b51001a186c9378b2880971b3402580970da62d2c0ac8621163239bc30a8b7c812f012c30a809701821b34369815909aa023416d809f07461b245af40c1812e012c36986a90cc218e43cc86210d9a1b4c0ac8039078e09541bb8ef31cde4e1204bc6cd011a012c16d86d302b200e435480970cc218e43cc8621078e09541bb933c812f13540ac86c91785012e04682db0072025c02584d50d9a0b6c36981590d6e030426a92991dae2772060d16716ad012e3668b7d16961b3401c86d302b202345c7849d0b4a228c35b868b0c9e19348b3929710da171c412923709ba136c2b0804b045603b408140978d9a1b4c0ac8097171e03045c5824101a7186c58c40c18da61b3401c809716962e3c24e861b23b23a547484097812e027e01c8f60812f135404682db0d9a1b4c0ac86a90726025c3648b5f0c363c745868e9504fd025e1c9808d00721b341cd80970486186c2638f0b04ca3b7a04bc6cd09aa0b6c36981590d92186c59e404d809a1b3497980390daa025c55f8ab71caa2ac427883a30c362b3a04bc6b70d9a1b4c0ac808d25e63f4c04b804d0d9a00e404f8b6916fa2d2c2ad886d0c2a2e3a04fc04d0d9a1b9c04f80b724de2d3a04fc097011a0b6c02686cd25e61b4c0ac80390d6e1aa42ad809f16ae03040698661245e18e2069c86d1789030607486a6813f1b3404682db009a4bcc369815900721adc04f861b0d4e16ac5af8e551679027e04b804d0c3618542ad86cd0da6056401c8e95013e2c3443683f2812f013436692f3007200345a884f107460e6c5d6861b1651013636692f3011a00e402680970019013636686d302b2013406080e900721b540698ac50ab60f5455f40e98b4a16ac5e140d3811a1b3497982db0d6e1a9a060c6cd009a4bcc01c86d50d6e1aa437385c10c36030458c80b701d22ca42ad8f6909e2010c1c9916b0a2e174c094814904ce09940c840c18d9a1b4c0ac80390d6e030430a80d2818303ec0608bb281f709045c593951745034e5da8cfd1749013636686d302b200e402680d30c363a5430a8ba507e62ed404fc3db0d52156c7868419013e3bf2069c04d0d9a4bcc04686d302b21b540698adf1f9e2f12069c0d30d9a4bcc01c86a90c42198412a8639083203ec9028bac81f73c349028b9a81a7013436686d302b200345c78b690c4233f412a404d8d9a4bcc04686d302b200e436a86b7009a2afc16d80d322ce2df2069c00d16d2156c343861b1632476474a849f1dfa08dc77d404d8d9a4bcc04686d302b200e436a86b701a601345cd83491759013635b86cd0daa00e43698159011a4bcc069861b009a03ec76b89ca81f7156c8ef80e91d9226da026c6cd011a1b540268aca81d30c2456740d39dae3f4c4d24097996613ca046c6cd0da6056407e8a71011a044c04b8a8d2532298c4fa92a30a1e02ac3b18a7a81571aa435591db0de2453204bc6cd011a044c53884d501fa1b4c0ac80390d52025c27883930c363c7474a8a5b04fe127c3b88b1114f5025e4fa850f01ba16ac973862c811b1b340468615151902363668a71007246548e3407f9aa645aa02fc05f15b501ee7df89a4809b3b244ea40398d9a48a496986cd245200e47b280470da6023201cc6cd048900be290830280130024369866d06ca1bea004c36f0011005614091b880172f1495e91648013043c0178005002a0984087802f000a0054004922902b2010c008862507d2034c7a88b2b009a00e488781850282093c5ee800b04de4dbc026d15701d100e6169807b19562f740ab4015a45201fc0ea88391c36025c129825901550026087802f000a48a40ac8043002218941f480d300121b541aa8e4a801348a40178005021e010c008862502b20fa406986e7016e07bc82e8009002a013407d82ff0252443c01c8cd3132903ee33a867320ba0fa437380b72452010c0f7826704d603ec2098cab007240dc0158592802b17ec60782fe801300bc82e9229000a043c02180110c4a05641f480d3002a17ec17f8267082a104c206825f001214142c94015805e4174002811b2452043c02180110c4a05641f480d30dce02dc0f7804d002a1e642068409080a339417f8a6319262baa026d22904a6096478780ab026d005682e9229008600441f480d30002232c6e18593002a099c13584151dea013403c835b08ca04f426985d71a41034e914804303de1b9c0018205005a02dc82e8003245206bc01c89dd132a22c44c34039807228fc041880a807304b47be8841154d00be002810f024a188491482070402082c017864325d2235c44b853f117d00be0878125025648a4310808b07d20564103810d04c6094c89080011d5635ec103820102c600bc1898161024e1bec37f86a9218618ec00a80d305d21f3c01c8dbb1b8a3b62093cd7b04c20d5c605904b1ebe4a0c183410d811648a41058163021a28b41a68c591dc63964348864f17d904363a18d7b0402)) (q (ReplayFast.packedGroup 6 0x42404a8bac82472a347f78b7c822f010c546810f825a04360538a8c82072d5c051806701f306740e040e9808a2a343738095175a01749b380671e7e010a022c1030cc2467c02286a90c72106407484bb0bba48aa074c103008a27743548661233e18e420c8495144248e45ab404582060b5430481590cc2188403e83db233e239c39488c7084e034c1ac83570cc6484c242917f10de412c07c8b57008a3a2c4ee80e924de1d6460e896d16fa04e409d91b8820718244ee82d51f6a2bec5108a8d118e0564081801112da273c56786c7178616ac8c090550fbe18c403384d3189d040e546832b0642010c4208ace812b2f145ab80950206106486d4103951a1eec1c98c9322a904064ee8b7d151a04cc056c5832515029e7ab8afa8043008486340518006019a013c6232452009c05383b509fa02b48b14027804e0144053804301d2458403380fb0086022402a812d22b22692044c08905e103fe5e18a8d13ba2bec4508a20814f48a405340fb81fa26544468a4c814f0ed427e916322c2014409d818d0832134c0948067004e029c2ad854081db1b2c4d240519a0a0ed427e86af00a2452c623801481d32a345678bad13262772072caa3179228bc8bc8bd6813701e48b28ace8113204403c402781ca0ed498d8017076a4c6c045832722c6281409d901309fa009c0448249135a26447cc818d21ea10bc837809b0c7503961da915f22c6009c0448f9920d502261da80890c1e12e206cd1c91d29034e33086f8818f036410940b9a2e607ac8f340b78c8e143a058c6430c96031a055c49b00f9021e1d0807c80cf00149148067174a2bc404386151735021e50c87dd14f5019e50c8a7b00ce021c5cd80e31746181c0ac863315e1021e1168ff315e1019e002922900ce2e6c53d92931431019e914800514f62b1416d80670c3601f49148005010e2d3c53d89cb201a2da409992b2810f48a40028a191396021c05180b9172e02ac37380b72262106430388ab02b2190c322914f174502ae058861b015502e60029229010e1a1c05c80430183111c9b34087a4520304043800501a62e6a06dce6f013d034e002922c818300149148615174902ae24c807c810f00149148a7a802b404c2de80310042263c04389d725d2005406d40a9a6b6001a04fc62100f9025e28582fa80fb001403e408d898e3b8a041c64b0d821bb434586eb03b2178434682a9020101f69148a5b136e01f458c81331eae2ba203eca0b14b62ba40418a5b15d20b7403b80970b5e2ba452d807d136e282c58680a3012e14445748b23033a296c046922700860cac65781af196a4d4c8b98f0b19d1025e52d8ae9136e2cf404b8b0d013e3b2c591409f967a296c57482dd1416137c1768e8f0252362204bcc930a5d023652d861501ca282c11689b723ca0bc458c812905d61a8c94a850481071f7407240658b56042a031c22d14550136310824a8097198425d900100ca0b5c0314039a2fa1b34026804b14c600e40418a8d24de186c52d4083809a1b340258a630da6056444c8038809701340258039001a20b48be86cd01062a3459d8a5b096a400c4ca881f0085020e36686a9132a207c021911b0416296c08b8f630726048a026d17d009a012c04b82430726186c366800d0006020c97980390c82023204bc04d0c36020c366822700723adc046c9bf24de26da041c04d0c360034026804b0d9a000c97980390106010c4a88131234e090c1c984f481070034025804d05be020c37886730cea025c046859c812f012c041800d0cea013416f898f1351020e006804d0096000c36a86a90c76453c041857b0ba63c741328e1d0dfe165c8f0408380961aa431d800d01064c3c15c806e8107012c026914f085e0b7c0068083011b080c87440838b420032026c04b001a1aa404186610c72013425d842f1d1a38348bf404d8106188402640839e5e003436680390daa35fc992804280f70b6c8c0814d05fa176428c404b807201ec36680830096003436a9324810748a46bf80428097020c914804b1e5d020e0068621010612ec8e1919f0de241fc8c94083a452012c026c2550d9a013401c407b8d9a48a402586d302b2003400180e925e61adc35386cd0daa48a451f82e1149901361bb8f628097185436686d302b2012c5ea85ab0d9a003430a800302261b4c0ac92f30daa3f1456f404b809a012c03d800d0d9a1b4c0ac88130832240489e8a0a80f71b34515404b8d9a00e436a807b0dc2143c16d804a80f71b34006800325e61b4c0ac86d50d6e000c03d8083158a49dc55b40838b5608f203dc6450006020c53d404d801a1b3436a804d147e01ec28740839092298a03dc003132a020c3ef8a4c809b003400186cd0daa1b9c0269373158a1b3436a89a511422a9a026c00d00061b3497986d302b200e416d86c9009747144f540398d9a1b4c01c861522fa05645c7804b171644f4069404b80721b348be8a71001a000c5b492f3138e03445774039801a000c36686d50da61adc8be815925e629c455f8fd316f9003600680392265003601c86cd0daa1b4c35486ab011a0134025842d015601ec04f800d0182025c343931902b22ecc5e1861b167a3aa4054849f23be3d8c77d85590726133c7ef854f0aa2174c07f843122e242441328c0101e10306006807b011a1b3436981590d6e13547e9400d813e) (q (ReplayFast.packedGroup 6 0xa4302855900fa14dc7c241f3804e034e947807c809b073401f804d01a5069694692af03ba0112026c03f039a181c02640df893a061a069c627016e4abc0ac40cf8c36011204fc031030a0574078400d876e18148bd4003801a000a02cc39d00f901369468044801b35ec34a86150c3e0c841858011139e010a001c61f0c12000c0ac81fb013e00fc30a8661236a011402c85dd001a1abc35485bd01a6109c63586210aea01f41688dcf06c209bc7378e451676063a006c5dd00061fb4006930d0506013468c400d8cc218e42ee86150006033c213800d0c424892067c7ed050200c433086390bba033c37a8e8b0349033e00180d3001a46845ee4059813e00fc33080df019e1aa43f686390006467c02c904f0cc9037e04f803f236a198400182d5233e016482591070af61aac27e800c813f18240ac80030c4e16ac06f80fd039a07cc01c817103f2156428e84d51ef2027a0f9c615008a037c31381cd000603f430481590c4201f467e8e6f07b61494033818709be3aa47528f210512467c01890bd19f5037e04f81f301be18240ac85ab0006059c304815903fe0e4c67e8201a2be019a0ffc6150b8a011206fc1ff0c2a01143ee80de83ff1854022816d0006188403e8533191e05da0f9d17903e507ee3048159047618540228621023607ea0fec2dd05b604c20fdc5a50bc601f206fc0df026107e637c86430c59012e4088124800707e4001804b085507e60028615008a07e40efc18703121f7409c404b83f2000c03380050c2a01140258187270e13640c680cf000a1b4c7e781588097198425d804b0d5218e4746842f22fe15c499781df0dfd012e8da8d950095036e06d815883f30014304862102b218540228e6f00f907de8b2804483e7185402241eba48e01f20f4c85300cd079e304815883c7181c02241e1a52601120eec60702b1029e91480a683b348a465e4095a4520252022d22900890226914808881f748a407d40eda45203b2072d22901c9075e9148c9c816348a4058409ba452026a005d2290015017e914805e827b48a409e4069a45201a2027d229009d075691492ee80ab48a402a406da45201b20e9d229106903c691480f0811f48a40474043a452010a03cd22900f1037691480dc81d748a40754093a452024a029d22900a50746914847a806f48a401b41cfa4520c620cfd229033d05669148158839b48a497e41cba45247620e4d2292579071e914877c838b48a41bb41bda4522e020ddd229060906de9148696836748a41a641ada45209ca0d4d22925c9069e9148858834748a440c41a1a45220da0cdd229117d064e91488a6832348a446b418fa4522d2a0c6d229156d06269148a0e830f48a45314183a4522d820c0d22916a105f691489be82f748a44ea4179a45227b20bbd229130d05d69148a4c82e748a451f4171a45229c20b7d229157d05b69148a1482d348a45164167a45228720b2d229145d0586914883882b748a45da4157a4522b2a0a9d22917b1053e9148b62829748a45814143a4522eda09fd22915c504ee9148b92827348a45754137a452280209ad229160104c69148aa6825f48a4577412ba4522202093d2291545049691489fc824748a456f4117a45226aa073d22913dd032e91489f4813348a44ca407fa4522692031d229138d01069148b8e807f48a42878a2b007e01141168098807f48a4287803f1aa63d5c57f403f8c2a48a408b89eb15fe01045eb8bd5007e018c0098bb280c7400c30d9353014101069148aff245227ac0208bb300c622340334063a45201fc073804300822ecc03189eb11a2032c2ac8a2b0c2a45245ea841924762d7c29783bf18f6497463f407fa452143c020807f1765032e91480411766018c9a0807d0a4a18547c28bd4808348a428789eb0246010478b8042808348a403186150006143c468810915b60b6c065804126cd032e91481230a1e27ac0658b8a824748a4031850f11a2089c08b81091e3e01f40918b8b1aa64aca091c6150b624d9a08bd22900862bfc073d2290a1e45144f54063a452143c022806324522bfc7f9850e80ff01fc5c540dfa4520b6c9438044816f48a455180b70225000630d811724520c8417982d51e16131c760826b04b2098c62c80011cb204bc154816321f2039c06f8e310e8633a208bc32104b2098c08b8c70811b48a4785808c822f48a41df83b70762181c134826b04b2056492f83e300fa1f2c11888ca821f137c033410da7120282081c08b0fe904068aa806681ff153c03340e997ba019a056c39b00f9029e23d8b8125fa04cc8f48d52812b143c4fa8a4d00d2044a03bc51f00f901164ee8a8d008a2df409980a6808b2a3404a89dd15f601145e480771faa019a03bc9dd144201dc801849522be436c1c9845910462d5a03bcafb151a01dc0568042812b025402140ada28a277203bc04515f62f2403b80671faa277203bc163008a2eb457d8a8d05ba2f24621801f00ee2df204ac10f13b901760138624808b277457d81230dce011402e8067175a02544638117002a03fa022c09515f62a345108045178a0404013807d093e223429280670b1a137c2ac914d17ba139c5e14095951a277404a8b7d026602b437389dd151a02545be813314422bec02e8102812b2d5c51089dd014602540748afa812b277457d8045151a231c086813316fa) (ReplayFast.packedGroup 6 0x1403082d300324c4c1b6837106c602146ba8e9b023e12547cc81a91cbe48fc676828f02d10216002804300320db41b883631bc235d4048901702d5018616982d50c3607fc8a783710696168201bd16f00c23782012c00505aa0b0c0ac8025008a00dc4588164806f0114458927502d1009609392750225006600c8025041600141574025800a00dc00c8129055e0cac01280a500a2135c0478133034604244c7807701da166c2ac856f188a01bc77680850316052428b408f80320abc05281a7013205d4084808f0b36263c028856f067631149b840a5804a006402a80a502ea02d401f804d014e1854022928d0127024c0f340b5803200b404783430d8a4a7402940a5804a0154099811700320744052803f014e1f040ac87dd03c5029600c81d1006e00b4047834307321b1413886ed0c8620f4022808724290156093813301cd009600c81d1004a04ec0b8806300aa0b54161812f016a06e414b80a5045a035c0f18f2c816b00640e88ffd1d1e023c016803e814b0744149829704e2029c116883d0089009602a82d30032018c0c982af006e04a40288039131e06bc622856f016a19dc01281cb015e1d6202ac01902e2018c157806f067e04bc02a8f6b00a1015600c8171055e04bc16e806f067e074409d8055033e46b401f802d215e023c13880b118d9015600c82af00de01547cb8e03005a182496e405580320abc0e881710c2a0114116806f00c6064c01b812901de074c05783c7038a1f5466681e5062606aa01bc0190252188c08182ae804b00e42cc88c30dfa12b47764019825200940018037003245ca01bc0250c1200140128615008a010c01b80db025900de00280251f5201541b7803680ab00140128fa9008612ec0949089004e167485980370642475497f805504da056411180a4806f00440214025804a45cc01b802522e6080c002804302520954112825109fd04b6096818684a3043c1288ee4804b04a41018255000a095c00c804304a60834102850509fe492c35586af004a0bfa129c12904ae0064129412d825a05f205cc187009e02ac6744019a00613fc05c801884af15bc2b882550252095c01b8c031d3d095e12a81291af60d540168927135a13fa12ac36f04a909462b1825084ab04a41958253800a010c28285a10b363cac1eb82748407080c09484ff0d5e1aac002850504a60834102820b004a010c24b82fe84a713fc2718505000a166c2d0841101e231bc80a4203825213fc2718505000a0dbc2cd832b0b424054021841104e90156002832b0086197c101812d00a9080e002803f0c86185402280cb00f734740ba4055800a026400281770c2a01143ee8116806f00140288037034e026400b817300f600fc02a81db83b622cc0ba41db800a0b840ba407b800a05cc04c805100f6448c0ba833f067501ee002804302e60534365805109b205640ed802700f5076e00281590252010c0b9814d0d96014426c800900f6107c282407b844a088c28c4037800a04a4021805109b204b40d1801700fe03b40a68253008a186c1128055006e00f403d8158806f394400281a30c36005c028803f0a5e05f410c8421006e1b4c93991b7022e09dc6db4037800a068c0ac820303b600dc0598dd284a70014021812d0346005c03f915900a90946093812d01cd092e087921c84933c340ad41cf839e0592123c32b0085091608784fe8483158c2ad8142847f077c02c85c4847b084c8dd821501fe00c49814239809a05d4118c127013202047ea8230810331b401dc02d02e500ae2cc803b22e6010c3ec804f030e049c0658099092a08e41028bdb09fa00ac9c7810f0ac6020467c42399992158c22b81c3021e488201dc171009e061c0658099103e00ec0e1820b0b3e1254699882309de331a029d1470b32090402981bf095a12d446181a70222302c0ac88e7047e088c71c41bf824e1b0c83682310dd9014e11c85991a66013c8a38099024e06fc0cb9173047a014a120c4950196026430a84bb098201140c38059104508fe1058043034e219c03986ff02e6056482e9197029a088c6e6404d816e013211ed06d01d108ee08780fe8473219c11bc17302ea014419d80988463049c0898643016e192c0ac8213223d08be1098216845720940ac42118ce608440fd87c280fb100403e4229893e01f2112c52d00f9088e1ed807c8443149403e421f8a76160210ec53b09d1086e29d8440843314ec22141af8a7606ba033c55100cd085e2a98066842b15540334213886a019a108c43900cd083e21d8066841315b403342078aea019a0fdc57300cd035e06b81fa8407000c75c41ff8b5e490a082c3b3020907ee06685c883f31b5c9b441f3a1da497a067c0fd0abe044c07e91f702b216d437380cf00ce137c10840cf804e07ea014c1f90052044c07e80cf00ce07cc02381711ec20e4c2688809092a1abc66f868a819f044c07e80cf03f71b8c03e40cf82b2033c0138825072605c426b80fd008e21ea0fcc60f00fa1b4c08980fd028a14dc53c415582aa019c2ae851d07a905560aa91d702b1051607e802903f2049c0898027028a01f20fcc02700fa044c0f986e300cd07ce6c3876f02b20e4c1df8825008900a60898175007e00a43218645016e05643698d7b0df605cc19f82e1235900a60e6803f022605d402680fd251a01140f992af02b2)))) (q (q (ReplayFast.packedGroup 6 0x13c07c403791620112010c0390b5e14440544001800604d409c8175026e000401b80f5022e078402f8021247500de0008139026e04ac0018135022e023c01b861b008a04f48b280e102b100de055882308a60e4c02c84190842011401f90bf048645748a740358c3604f2000c1750272000c0288135026e03d408b8f47072600d40eb82f1006e0c841aa813d03de00041b940358252040402b4033821e16bc29a80350066083c0828bf301b1019e10a927100cd015609d805522d5020e67a804481030cac003407ba47e056203cc18f026605f202ac055027501ce0b4822902cd01b6336815880d701e402281cf045a04f41a181268053000c116802880d304640d89311028d014e0c1816902f2028c034851100a6186c07984c719d101a609a816900c31f74022405381c6048c42082468077014c02681270226018407e803b02aa05c2030c2310099014e2e080cb034e00a4018c00b022201cc2d04015819600a40188559002a00e437e833f00a500560658029034e018400a800680c3044c034803e80630774065802902260474018803f039a496a018c05109b200e42f885af00c210648dd8eeb00620872030c54100a1017e05f822724764b8414a4057822e04cc097404981fa037c089403b819e049a015c59b18aa087a012c153093a050a005c02502b201142d280072236002c0d3802b0212046c11185c50bbe021c06e801502e100ae08981270c9605d4040804c801701140ac800b22ca08b401581650342020c022402b808a056401280072236459411681ad0b4a042408d82230b8a177c043806d002a05b2012c045003200940ac8049034e00ac084803a8057001c00c8045018200aa024c019008a33d40b081a100920424041816480930064408809a8057062467a8186804b05a467a8112804700e437d4021884200fa00ec5b5047a46ec30386ab0d66043c010401ba64a001a004c0771ef5001e0028009007e001c00d80cb009a1854049807b0089006e002805f000e0014004804300320c84008802b036e19ec00e8d74800f001c0028009003600644338023004a3d5c0984025800a001c00d8009004a008e4338051007e032c0ed81728013006c0028007005a00244618e83004605cc0ba82e100920144776819d010901260ba8127009208bc0cb8ffc80470014016805e801300b400d800500320024011849500ae0184092818d05e2208c1138c9500f101860128057800e00140938173013e014a011c0070b31002600480070b35006e00280990096045a003c005000e0c8400c8061000e0c84035857102be014400280230ab2010c0b9814d0132013c72181712612006c02b8c9880d700140038321003201ac030812702e6027e1a1817480d700142ac80070642006404f81271ee605ca011c005000e0c84011817300bf00640304023804600142ac802501323dc402bc19d02e9012604c812717e205d2012c0191021008e003832100a2156400280190046189c02f8061024e320c0ba4023800e0c84002836f00a200647ce806a800f001c002804300320044012804906e607bc10685971056369c24580a5015e008c02b8213002e01aa02bc01900c200b402b40239b4e008c1c089f0815f02640938175009a00b41098bf102e5029600c80510212018404c8f7d02e901260128007000a010c008801903da01241aa83570dee057c13089a900c2044c8cc8172809300140218011004a0cfc0df80050ab2006419f809e804b15640038025018a030c106804906e5024603f8f6b0261012619f80050086004400c804906aa018411b4049867e006404f835f007700b40264025800e001402180110ab2009419f8091034e21a40248127015e013c67686ef016e1b1401d4091800a001c012833f0ab20064048809f9eae35140a540918ade3bb2012c01906e607bc01b8024811f024409b40379eae04dc09c8883022d009604c804f0385001e002801905860b5416982cf011e09a401280070196044c0578099009e0a4c0e181c103de065c01b8ded066a05d201bc0af034e07b411a91770171001e0028007005700647ab8607008a33d409b4025800a00dc00b809f000a00940f7808f00320184015409f84d2023c012800705a60b540028043013e167426593530902033406b826b002e02cc7f3823302d63724374911f0c0e039204fc60f000d023e04780c9002e00140478205004a001c16a801900d60db42da804304d6027c986863b0bd20294078927b02ba048435a40a5a0c205fa047c2cf000a00dc4d48de1000a00dc62282cf05a6215425f406b809a01860fe82ec806f00640d38f570255009600382d30cee3bb438281f900d5001e0528025006e0184002808f05a602bc00c836d009604e409580a30212001c075936a814b0094030800505a602bc1678019034e013c084800702e60db41b1818520c2338c127831a8123028c09c408f8032068c04c8109102201fa030c037000a05640218061013235fc4588063023a0112030c02506c600dc0028051008601840d38175021206740b982e1010b05d426c8f710a8a0cf42ac841904e23e840e64061809604ac084813122b24a14022811d025d012e00c8f56806f0014012801901960584084804a804b00940028159059e0b4c16a803700c206dc30d802d03fe48241b683712496027c986406185aa) (ReplayFast.packedGroup 6 0x4e5c0b34015802a18540094015808a002c00880130006056400a88b1024d005601f80450d8e195437588f303a9004e009801f0001004e00980110016007c33d81b70046010c0ac80330a4e005429480fc802b00240ac86c7006a00541d6939a806700cc7838049036600d412081071e1100d6004810f09fa0e4c1dd90e5008900ce0048e631e1209040f44023898e03cc6d48f06802700240098001023a000402e8008804301cc34540138022002c0db867b0656007c009861b0119004e0058011036e00240ac86c7007e0114312806504821bac0098fa6803f002401380328023002c0048081000e400c8b984850022008c9b3936500020432008c00722e6000c16a806f03da0282005c0110c36007c310800a803f004431080090022009c30d804502b200d400f8020806b014c089402180f6004430d8009004e000409380452526059200fc049116206ca008c021006a00447d48006802300840048035018e000c00f83e302b200bc120810700220c841118ed4802300d40018011006f049c07e8173188605d2008c009004200d400180c7005e056411181070482007c1f1801106563b52017c10f005d00460fe80430fe60042017c21300b600ba01ac009004200ce08e8624805f084c11d40238012001c806800a8043007c1f18021004600bc0169366805f008407984c7003e0f8c011832b02b2088c768402382b2001c6d484c701e6088c77d40218c2a01140ac85a5047d007e00484e109fa00241d98045072608aa00ac03f043209040838f030dd6004e210814e8023039c017817a801b03547bb400980120044343800d000205d400a803b00890036004817109aa0044343804d02ea0034022803b030e481c0238077005a006a006c00902ea0044343804d024e038c0b986c506861bb48a980b08013003400480f5025e015c8b5400980320bc4006812f026e00d4004400d85ba0034176801903b1003600682af1ead0036006816300aa007c008801300c5003601c8037007a008c19f800d0df60114019802122f209c40ac8c49007d008e00082dd235a008c109803e807b05b40e8916a804322c42d2810b02d9003619f80110d0e000401b858317c600840fd82070ab20cac622837303de163c2c8925f03e6125400640378042156401c80010022160c34384d90a861504447841902ee008c19f8335022a1bec3218033008a00dc0d2803e806f0cac990861b06e63f6c6d98da68067190c94688b100da00fa011c2dd215e46b4138803f0c0242fc01b8158804300e400886f90c860084022861b01a5008601c86fd067e42bc1388ff9032e219c0008021007e3124117815909b23f3c048402180721bf419f8ff9032e42bc37c86430c4e169c05d8fa7014e06f40bb8419193e085a008c01100420cac0a040218022008c008832b004200441b782f91a623dec0e3402386560aba010c0810023008c304802102b2004411381f680431854011401180461854022801102e205b411680210032201c097402180461854022801102e205b4116862124be396a008c0230c42004492f80208023008c31086150022008c30a8045010e172a008c0230022010c16a806f0416011404381ad18aa168424a84c5017a43dc03a807700f9008601186210c2a0084022402f80fe310c08b4023822604d402780408043021c59f401f9886007a000c0210b0600f4011806100020be2011c021007a00cc001818702e2147404c84d509e64a640e8804500be0252000c0011eae00842c1803d00660004017849d00ce15642c881ef00a2018c0da8ff9067e008c32180710d1d019e030803d00a2018c01080330002160c01782dd0072219c37e816f067e1b2c8508f57036a025c4024061807a01440318021006600042c1802f007221b494b85590dfa0cfc0a84051804200cc2c1803d005e00e428e8800805f063c01780791ef5013e7f78178807b00f426c80210ab6013c00080510006223c0bc817d02ee201403081ef0656022c30d8195008a04a43f24065821e091427e83ad00d2019a01ec03d009f00840018113030e0264032810f0496013c0e09131032e106410a40658042160c07d40518042160c00180430a5201440249043013101460218065004214a40018085025201440dd40859eae0002032c001030e04b47ab40618442364a028c86d1b261564087810101fe0e4c0cc40338042160c00080030306044c16e82eb044e00cc0208dff222a3d840228393015a090c302803f00ca0562019c0330006044c01ec00105ba092c17640338042160c0018113030609242108053007d0086010800302b6014426c8001022606440bc819d1eae04a40cf84ff0d5647046ae402180c20084019803d007e00040b380fd05ba3d5c6898129032e07640878e5100cd0186010803d02ce060401f8421000209dc3198df70c5e056435086430fad00f6000803f00a200f413b808f030e363c04c403d8032018400040338002008401f8003008a00cc0288019001619dc369821b24e6077c210803d00c33d5c065403d84ee0204749403381fa45e40b3402180020214047816700c20214047819b02ce0604001803d02b2024c108851102f6028c010803307ce186c26380f3044633c2010c167030205ec05181d90041024e042808f00021364068817a811f012c000408581fa006402880010132)) (q (ReplayFast.packedGroup 4 0x1e004800f001a0044004800f021e00340058609000e00b427e900300364d9c22c801c8023001c8b982090141003e007800d026e012c065400f8022003c009800d0032002c3038082802708e4006400f801a0204003900322e6082c9b3848500564d949c4400d802a003c1208011001a050c00b8152801b003400f8015001e00440098fb702ad004e120801304522cbc091401f802a003c1208011026a03d400bc229002500560058605001a00dc022801502ca456409f401580161814007800d006e07f4836806b05d5003e00a81290016003c302800d011200da00ac2450011003e0058009002a003c01f801707260efc4398044802f080400440158022002c07986070029003e007802e802b002c0228015001a005c02280fd02ae45640b340179d8a183c11040158022002c0a78165004a039c051860f00b2115a009c2210b1900360088013001a007c079400d8642004c00586d70022002400a810f0046005c11d800d00b63024249803f26aa315a00bc00900160c8400a86d7013a005c12690731f9606ac92c80e88047043c9bb84c6802b00440098321002a131c00fc60f0015005612081071dc1004e0058607008a00240138011002605940b3807303d5004e008800925260512008c60900170564005803f0022004c001801502ca) (q (ReplayFast.packedGroup 1 0x6b401880290012001c000802702ce088400180730342003401f81770b2a008434881f503e2192415080f6801f011400691b1007d00360038cdb0015) (ReplayFast.packedGroup 0 0xa002c3038045000e0004001800f0392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33517 : (runProg 6 (evenMask 217) (s33517,get4 s33517 0) p33517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h78 h84 h94 h96 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z790 96),(R (R Z5233 u86 86) u93 93),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6744 u108 108),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨Z2665,Z7337,Z2665,Z2665⟩⟩,⟨⟨Z182,(R Z4416 u93 93),Z182,Z182⟩,⟨Z1062,(R Z5398 u90 90),Z1062,Z1062⟩,⟨(R u71 Z2007 71),Z6888,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2875,(R Z7596 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),(R Z4774 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R Z5584 u93 93),Z1372,Z1372⟩,⟨(R (R Z2186 u108 108) u122 122),Z7041,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3263 u125 125),(R Z7837 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z577,(R (R Z4927 u78 78) u86 86),Z577,Z577⟩,⟨(R u65 Z1692 65),Z5779,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u107 107),Z7152,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4194 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5301 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z6769 u28 28),Z1879,Z1879⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7416,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z265,Z4564,Z265,Z265⟩,⟨(R u7 Z1139 7),(R Z5416 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z6907 u28 28),Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z7660,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4797 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5682,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u43 Z2245 43),Z7065,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3375⟩,⟨⟨Z620,(R Z4961 u78 78),Z620,Z620⟩,⟨Z1726,Z5831,Z1726,Z1726⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7192 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4260 u90 90) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5326 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1921,(R Z6808 u28 28),Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z7468,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4670,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5472,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2073,Z6938,Z2073,Z2073⟩,⟨(R u57 Z3029 57),(R Z7736 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4839,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1564,Z5705,Z1564,Z1564⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7089,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3425⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5015 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1756,Z5857,Z1756,Z1756⟩,⟨Z2560,(R Z7248 u28 28),Z2560,Z2560⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4322,Z87,Z87⟩,⟨(R u84 Z1007 84),(R Z5369 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6852 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2853,Z7547,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4735 u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5507,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6988 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7760 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z545 u107 107),Z4881,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5750,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u43 Z2408 43),Z7120,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3500⟩,⟨⟨(R u71 Z740 71),(R Z5047 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z6717,Z1814,Z1814⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7287 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4064 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R Z5255 u86 86),Z802,Z802⟩,⟨(R u116 Z1850 116),Z6750,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7358 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u84 Z186 84),Z4487,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5403 u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2016 71),Z6892,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7623 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4781 u86 86),Z387,Z387⟩,⟨Z1378,Z5658,Z1378,Z1378⟩,⟨(R u43 Z2194 43),Z7048,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3321,(R Z7850 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z584,(R (R Z4940 u78 78) u90 90),Z584,Z584⟩,⟨(R u65 Z1700 65),Z5783,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z7158,Z2463,Z2463⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4208 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R Z5306 u86 86),Z869,Z869⟩,⟨Z1897,Z6776,Z1897,Z1897⟩,⟨Z2735,Z7437,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4586,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5444,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z6917,Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z7689 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4811,Z440,Z440⟩,⟨Z1430,Z5691,Z1430,Z1430⟩,⟨(R u43 Z2249 43),Z7073,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3382⟩,⟨⟨Z638,(R (R Z4967 u78 78) u93 93),Z638,Z638⟩,⟨Z1737,Z5838,Z1737,Z1737⟩,⟨(R u57 Z2515 57),Z7204,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R Z5336 u90 90) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z6819 u28 28),Z1925,Z1925⟩,⟨Z2828,(R Z7491 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),Z4701,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5488,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2078,Z6943,Z2078,Z2078⟩,⟨(R u57 Z3033 57),(R Z7741 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4847,Z493,Z493⟩,⟨(R Z1574 u32 32),Z5714,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R Z5020 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z5862,Z1760,Z1760⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7254 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4346,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5376 u90 90),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6864,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2859,Z7570,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z340 7),(R Z4741 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5530 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u107 107),(R Z6996 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3231,(R Z7767 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z550,Z4889,Z550,Z550⟩,⟨(R u96 Z1638 96),Z5766,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2429,(R Z7128 u28 28),Z2429,Z2429⟩,Z3506⟩,⟨⟨(R u71 Z748 71),(R Z5051 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6724,Z1818,Z1818⟩,⟨(R u116 Z2644 116),Z7296,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4100 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z5270 u86 86),Z811,Z811⟩,⟨Z1857,Z6757,Z1857,Z1857⟩,⟨(R u116 Z2703 116),(R Z7379 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4510,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5408 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6896,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7643 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4788 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1386,Z5665,Z1386,Z1386⟩,⟨(R u43 Z2207 43),Z7054,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3351⟩,⟨⟨(R Z596 u108 108),(R (R Z4948 u78 78) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1706,Z5787,Z1706,Z1706⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7167 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4236 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z5315 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,Z6787,Z1902,Z1902⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7448 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4642,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1161 71),Z5452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,Z6923,Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z7696 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,(R Z4818 u93 93),Z456,Z456⟩,⟨(R u84 Z1440 84),Z5697,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2253,(R Z7078 u108 108),Z2253,Z2253⟩,Z3388⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4994 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1744,Z5846,Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z7223 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4298 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z5356 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6835 u108 108),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2833,(R Z7508 u108 108),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z328 71),Z4716,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1217 96),Z5498,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2082,(R Z6955 u108 108),Z2082,Z2082⟩,⟨(R u121 Z3048 121),(R Z7749 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4861,Z514,Z514⟩,⟨(R u96 Z1584 96),Z5736,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7106,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),(R Z5037 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5866,Z1764,Z1764⟩,⟨(R u116 Z2602 116),(R Z7268 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5380 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z6874 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,(R Z7584 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z344 7),(R Z4746 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5564 u93 93),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7017,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3254,Z7798,Z3254,Z3254⟩⟩,⟨⟨Z557,Z4895,Z557,Z557⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5770,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2437,(R (R Z7133 u28 28) u108 108),Z2437,Z2437⟩,Z3522⟩,⟨⟨Z762,(R (R Z5198 u86 86) u90 90),Z762,Z762⟩,⟨Z1823,Z6731,Z1823,Z1823⟩,⟨(R u116 Z2649 116),Z7300,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5290 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6765,Z1871,Z1871⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7392 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4550,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5412 u90 90),Z1129,Z1129⟩,⟨Z2041,Z6901,Z2041,Z2041⟩,⟨(R u116 Z2923 116),(R Z7649 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4793 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z5670,Z1390,Z1390⟩,⟨(R (R u43 Z2213 43) u171 171),Z7059,(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,Z3357⟩,⟨⟨Z602,(R Z4954 u78 78),Z602,Z602⟩,⟨Z1718,Z5823,Z1718,Z1718⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7181,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R Z4248 u86 86),Z35,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5322 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1911,Z6799,Z1911,Z1911⟩,⟨(R (R Z2766 u118 118) u125 125),Z7454,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4650,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5466,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,Z6932,Z2069,Z2069⟩,⟨(R u57 Z3019 57),(R Z7723 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,(R Z4823 u93 93),Z470,Z470⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5701,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2268,Z7084,Z2268,Z2268⟩,Z3415⟩,⟨⟨Z657,(R Z5001 u78 78),Z657,Z657⟩,⟨Z1751,Z5853,Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R Z7234 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5360 u90 90),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1951,(R Z6843 u28 28),Z1951,Z1951⟩,⟨Z2849,(R Z7526 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),Z4726,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1228 96),Z5502,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6972 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3069 u107 107),(R Z7754 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z540,Z4866,Z540,Z540⟩,⟨(R u96 Z1589 96),Z5744,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2401,Z7111,Z2401,Z2401⟩,Z3473⟩,⟨⟨(R u7 Z725 7),(R Z5042 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,Z5872,Z1771,Z1771⟩,⟨Z2629,Z7275,Z2629,Z2629⟩,(R Z3984 u86 86)⟩⟩,⟨⟨⟨Z163,(R Z4404 u93 93),Z163,Z163⟩,⟨Z1044,(R Z5393 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6884,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,(R Z7591 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4768 u86 86) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,(R Z5572 u93 93),Z1359,Z1359⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7031 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7818,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4901,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),Z7145,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3546⟩,⟨⟨Z780,(R Z5217 u86 86),Z780,Z780⟩,⟨Z1831,(R Z6738 u28 28),Z1831,Z1831⟩,⟨Z2656,(R Z7310 u28 28),Z2656,Z2656⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4056 u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z791,(R Z5248 u86 86),Z791,Z791⟩,⟨Z1845,Z6745,Z1845,Z1845⟩,⟨(R u116 Z2694 116),(R Z7349 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4420 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5399 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),Z6889,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2876,(R Z7608 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),(R Z4776 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,(R Z5586 u93 93),Z1373,Z1373⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7043 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3317,Z7841,Z3317,Z3317⟩⟩,⟨⟨Z578,(R (R Z4930 u78 78) u86 86),Z578,Z578⟩,⟨(R u65 Z1694 65),Z5780,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7153,Z2454,Z2454⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4196 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5303 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6770,Z1893,Z1893⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7418,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z267,Z4581,Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5417 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z6912,Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z7666,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4798 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1426 96),Z5685,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u43 Z2246 43),Z7068,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3376⟩,⟨⟨Z621,(R Z4963 u78 78),Z621,Z621⟩,⟨Z1729,Z5833,Z1729,Z1729⟩,⟨Z2507,Z7195,Z2507,Z2507⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4266 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z5328 u90 90) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,Z6811,Z1922,Z1922⟩,⟨Z2825,Z7469,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4672,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨Z2074,Z6939,Z2074,Z2074⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z7737 u28 28) u108 108),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4842,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,Z5706,Z1566,Z1566⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7091 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3427⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5016 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1757,Z5858,Z1757,Z1757⟩,⟨Z2570,(R Z7250 u28 28),Z2570,Z2570⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4332,Z88,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5371 u90 90),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1973 u118 118),Z6856,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2854,(R Z7548 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z337 7),(R Z4736 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),Z5508,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2119 121),(R Z6992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7762 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z546,Z4882,Z546,Z546⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5752,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u43 Z2413 43),Z7122,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R Z5048 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z6719,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7289 u108 108),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4068 u78 78) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z803 96),(R Z5256 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1851,Z6753,Z1851,Z1851⟩,⟨(R u116 Z2700 116),(R Z7359 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u84 Z187 84),Z4490,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,(R Z5405 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6893,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7627 u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4782 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5660,Z1379,Z1379⟩,⟨(R u43 Z2196 43),(R Z7049 u108 108),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3325⟩,⟨⟨Z593,(R (R Z4945 u78 78) u90 90),Z593,Z593⟩,⟨(R u65 Z1701 65),Z5784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,(R Z7159 u108 108),Z2472,Z2472⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4216 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R Z5308 u86 86),Z873,Z873⟩,⟨Z1898,Z6779,Z1898,Z1898⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7440 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4624,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1148 7),Z5448,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z6918,Z2057,Z2057⟩,⟨(R u121 Z2956 121),(R Z7692 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R Z4814 u93 93),Z446,Z446⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5692,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u43 Z2250 43),Z7074,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3384⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4977 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1738,Z5840,Z1738,Z1738⟩,⟨(R u57 Z2518 57),(R Z7205 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4282 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5337 u90 90) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R Z6825 u108 108),Z1928,Z1928⟩,⟨Z2830,Z7494,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),Z4702,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z5492,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2079,(R Z6949 u28 28),Z2079,Z2079⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7742 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨(R Z1577 u32 32),Z5715,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2336,Z7099,Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R Z5034 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z5863,Z1761,Z1761⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7256 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3907 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5377 u90 90),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1977,(R Z6865 u108 108),Z1977,Z1977⟩,⟨Z2860,Z7572,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),(R Z4743 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5540 u93 93),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R (R Z6997 u28 28) u108 108),Z2136,Z2136⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7772 u108 108),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z551,Z4891,Z551,Z551⟩,⟨(R u96 Z1640 96),Z5767,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2430,(R Z7129 u28 28),Z2430,Z2430⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z5052 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6725,Z1819,Z1819⟩,⟨(R u116 Z2645 116),(R Z7297 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5272 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),Z6759,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2704 116),Z7380,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4546,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5409 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R Z6897 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2910 116),(R Z7646 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4789 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1387,Z5666,Z1387,Z1387⟩,⟨(R u43 Z2209 43),Z7056,(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3352⟩,⟨⟨(R Z597 u108 108),(R (R Z4949 u78 78) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7169 u108 108),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z5317 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1903,(R Z6789 u108 108),Z1903,Z1903⟩,⟨Z2757,(R (R Z7449 u28 28) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),Z4644,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5453,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,Z6924,Z2064,Z2064⟩,⟨(R u121 Z2963 121),(R Z7708 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4820 u93 93),Z459,Z459⟩,⟨Z1459,Z5698,Z1459,Z1459⟩,⟨Z2254,Z7081,Z2254,Z2254⟩,Z3390⟩,⟨⟨(R Z651 u93 93),(R Z4996 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z5848,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7227,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4300 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5357 u90 90),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2834,(R Z7512 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),Z4720,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5499,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2083,Z6959,Z2083,Z2083⟩,⟨(R u121 Z3055 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z522,Z4862,Z522,Z522⟩,⟨(R u96 Z1585 96),Z5738,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7107,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z720 7),(R Z5039 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z7272,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1024,(R Z5381 u90 90),Z1024,Z1024⟩,⟨(R u7 Z1987 7),Z6875,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,(R Z7588 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R Z4748 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5566 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7018 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3255,(R Z7799 u108 108),Z3255,Z3255⟩⟩,⟨⟨Z559,Z4896,Z559,Z559⟩,⟨(R (R u96 Z1657 96) u128 128),Z5771,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2441,(R Z7134 u28 28),Z2441,Z2441⟩,Z3524⟩,⟨⟨Z771,(R (R Z5203 u86 86) u90 90),Z771,Z771⟩,⟨Z1825,Z6732,Z1825,Z1825⟩,⟨Z2651,(R Z7303 u108 108),Z2651,Z2651⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5293 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z6766,Z1873,Z1873⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7404,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4557,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5413 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6903,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7651 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4794 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5671,Z1391,Z1391⟩,⟨(R (R u43 Z2215 43) u171 171),Z7060,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,Z3359⟩,⟨⟨Z605,(R Z4955 u78 78),Z605,Z605⟩,⟨Z1723,Z5826,Z1723,Z1723⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7183,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5323 u90 90),Z917,Z917⟩,⟨Z1914,Z6800,Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),Z7461,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5467,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z6934,Z2070,Z2070⟩,⟨(R u57 Z3020 57),(R Z7727 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,(R Z4824 u93 93),Z481,Z481⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5702,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2295,(R Z7085 u28 28),Z2295,Z2295⟩,Z3417⟩,⟨⟨Z663,(R Z5002 u78 78),Z663,Z663⟩,⟨Z1752,Z5854,Z1752,Z1752⟩,⟨(R u121 Z2550 121),(R Z7238 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z5361 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,(R (R Z6844 u28 28) u108 108),Z1954,Z1954⟩,⟨Z2850,(R (R Z7527 u28 28) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),Z4730,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z5504,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6978 u108 108),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3071,(R (R Z7755 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z541 u107 107),Z4867,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1597,Z5745,Z1597,Z1597⟩,⟨(R u43 Z2402 43),Z7112,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3475⟩,⟨⟨(R u71 Z733 71),(R Z5044 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u43 Z1773 43),Z6713,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2632,Z7278,Z2632,Z2632⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4408 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z5395 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6885,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2872,(R Z7592 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),(R Z4769 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5575 u93 93),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2171,Z7037,Z2171,Z2171⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7823 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z573,Z4903,Z573,Z573⟩,⟨(R u1 Z1672 1),Z5776,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),Z7146,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3547⟩,⟨⟨(R Z782 u32 32),(R Z5219 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,⟨Z2657,Z7320,Z2657,Z2657⟩,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4058 u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z794 96),(R Z5251 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 Z1847 116),Z6748,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),(R Z7353 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u84 Z184 84),Z4473,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1072 u86 86),(R Z5401 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2012 71),Z6890,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,Z7613,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R Z4777 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,Z5653,Z1375,Z1375⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7046,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3318,(R Z7843 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z580,(R (R Z4932 u78 78) u86 86),Z580,Z580⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R Z7154 u108 108),Z2459,Z2459⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4200 u86 86) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5304 u86 86),Z859,Z859⟩,⟨Z1894,Z6772,Z1894,Z1894⟩,⟨(R u116 Z2713 116),(R Z7419 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5424 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z6913 u108 108),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7669 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1427 96),Z5686,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u43 Z2247 43),Z7070,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3378⟩,⟨⟨Z623,(R Z4964 u78 78),Z623,Z623⟩,⟨Z1734,Z5835,Z1734,Z1734⟩,⟨(R u57 Z2509 57),(R Z7198 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z5333 u90 90) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,(R Z6814 u108 108),Z1923,Z1923⟩,⟨Z2826,(R Z7470 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1186,Z5486,Z1186,Z1186⟩,⟨Z2076,Z6940,Z2076,Z2076⟩,⟨(R u57 Z3031 57),(R Z7738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4843,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1569,Z5707,Z1569,Z1569⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7095,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3428⟩,⟨⟨Z705,(R Z5018 u78 78),Z705,Z705⟩,⟨Z1758,Z5860,Z1758,Z1758⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7252 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5372 u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6858,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2855,(R Z7561 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4737 u78 78) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R Z5525 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R Z6993 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7763 u28 28) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z547,Z4887,Z547,Z547⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5761,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u43 Z2420 43),(R Z7124 u108 108),(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3503⟩,⟨⟨(R u71 Z745 71),(R Z5049 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),Z6720,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2640 116),Z7293,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4082 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z804 96),(R Z5263 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 Z1854 116),(R Z6754 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7366 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z189,Z4506,Z189,Z189⟩,⟨Z1079,(R Z5406 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6894,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7633 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4783 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u43 Z2198 43),Z7050,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3326⟩,⟨⟨(R Z594 u108 108),(R (R Z4946 u78 78) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1703 65),Z5785,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7162,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4224 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R Z5310 u86 86),Z882,Z882⟩,⟨Z1899,(R Z6783 u28 28),Z1899,Z1899⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7444 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z295 u78 78),Z4636,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z5449,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,(R Z4815 u93 93),Z452,Z452⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5695,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u43 Z2251 43),Z7075,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3385⟩,⟨⟨(R Z647 u78 78),(R Z4991 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1740,Z5841,Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z7211 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4288 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z5338 u90 90) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z6831,Z1931,Z1931⟩,⟨Z2831,(R Z7497 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z326 71),Z4704,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5494,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2080,Z6951,Z2080,Z2080⟩,⟨(R u121 Z3045 121),(R Z7743 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u43 Z503 43),Z4857,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1578 u32 32),Z5716,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2339,Z7101,Z2339,Z2339⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R Z5035 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z5864,Z1762,Z1762⟩,⟨(R u116 Z2589 116),Z7258,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4356,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5378 u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1981 7),Z6866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,(R Z7578 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z342 7),(R Z4744 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5544 u93 93),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,(R Z7000 u28 28),Z2145,Z2145⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7778 u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z553,Z4892,Z553,Z553⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5768,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2431,(R Z7130 u28 28),Z2431,Z2431⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z5054 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z6727 u108 108),Z1820,Z1820⟩,⟨(R u116 Z2646 116),Z7298,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4112 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5275 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1863 116),(R Z6760 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7383,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5410 u90 90),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,⟨(R u116 Z2911 116),(R Z7647 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z410 u137 137),(R Z4791 u90 90),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨(R (R u43 Z2210 43) u171 171),Z7057,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3353⟩,⟨⟨(R Z598 u108 108),(R (R Z4950 u78 78) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1713,Z5818,Z1713,Z1713⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7178 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R Z5320 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1905,Z6794,Z1905,Z1905⟩,⟨Z2758,(R Z7450 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4646,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5459,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,Z6925,Z2067,Z2067⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7714 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z462,(R Z4821 u93 93),Z462,Z462⟩,⟨Z1461,Z5699,Z1461,Z1461⟩,⟨Z2256,Z7082,Z2256,Z2256⟩,Z3412⟩,⟨⟨Z653,(R Z4998 u78 78),Z653,Z653⟩,⟨Z1749,Z5850,Z1749,Z1749⟩,⟨(R u121 Z2544 121),(R Z7228 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R Z5358 u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6840 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2836,(R Z7518 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),Z4722,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5500,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6961 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z3057 121),(R Z7751 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z525,Z4863,Z525,Z525⟩,⟨(R u96 Z1586 96),Z5740,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7108 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z5040 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u43 Z1767 43),Z5869,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2613,Z7273,Z2613,Z2613⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4396 u93 93),Z141,Z141⟩,⟨Z1027,(R Z5390 u90 90),Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R Z6878 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,(R Z7589 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R Z4749 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,(R Z5567 u93 93),Z1352,Z1352⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7023 u108 108),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3256,(R Z7808 u108 108),Z3256,Z3256⟩⟩,⟨⟨Z561,Z4897,Z561,Z561⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2443,(R Z7136 u28 28),Z2443,Z2443⟩,Z3525⟩,⟨⟨Z773,(R (R Z5206 u86 86) u90 90),Z773,Z773⟩,⟨Z1827,Z6733,Z1827,Z1827⟩,⟨Z2652,Z7308,Z2652,Z2652⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4190 u86 86) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z5296 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,Z6767,Z1874,Z1874⟩,⟨(R u116 Z2709 116),(R Z7407 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4562,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5414 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z7654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4795 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z5680,Z1392,Z1392⟩,⟨(R u43 Z2243 43),Z7061,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3372⟩,⟨⟨Z609,(R Z4959 u78 78),Z609,Z609⟩,⟨Z1724,Z5827,Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7184 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4254 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z5324 u90 90),Z928,Z928⟩,⟨Z1919,(R Z6802 u108 108),Z1919,Z1919⟩,⟨(R (R Z2769 u118 118) u125 125),Z7463,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z6936 u28 28),Z2071,Z2071⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7729 u108 108),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4825 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5703,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z7086,Z2310,Z2310⟩,Z3418⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5007 u78 78),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨(R u121 Z2551 121),Z7241,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4314 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5362 u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1957,(R Z6845 u28 28),Z1957,Z1957⟩,⟨Z2851,(R Z7528 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z334,Z4732,Z334,Z334⟩,⟨(R u57 Z1242 57),Z5505,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6982 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7756 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z543 u107 107),Z4876,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1598,Z5746,Z1598,Z1598⟩,⟨Z2404,(R Z7114 u108 108),Z2404,Z2404⟩,Z3489⟩,⟨⟨(R u71 Z736 71),(R Z5045 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z6714,Z1788,Z1788⟩,⟨Z2633,(R Z7283 u108 108),Z2633,Z2633⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4412 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1047,(R Z5396 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z6886,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2873,(R (R Z7593 u28 28) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4770 u86 86) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5579 u93 93),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7038,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7827 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z574,(R (R (R Z4921 u78 78) u86 86) u90 90),Z574,Z574⟩,⟨(R u1 Z1675 1),Z5777,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2451,(R Z7148 u108 108),Z2451,Z2451⟩,Z3548⟩,⟨⟨(R Z783 u32 32),(R Z5220 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1836,Z6742,Z1836,Z1836⟩,⟨Z2658,(R Z7322 u28 28),Z2658,Z2658⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4060 u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),(R Z5253 u86 86),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1848,Z6749,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7355 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z185,Z4486,Z185,Z185⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5402 u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2013 71),(R Z6891 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R Z7614 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4779 u86 86),Z386,Z386⟩,⟨Z1377,Z5656,Z1377,Z1377⟩,⟨(R u43 Z2191 43),Z7047,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3319,(R Z7845 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z583,(R (R Z4935 u78 78) u86 86),Z583,Z583⟩,⟨(R u65 Z1698 65),Z5782,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z7155,Z2461,Z2461⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4206 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5305 u86 86),Z864,Z864⟩,⟨Z1895,(R Z6775 u108 108),Z1895,Z1895⟩,⟨Z2719,(R Z7424 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z269,Z4584,Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5429 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z6914,Z2054,Z2054⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7672,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z431 65),Z4809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1428 84),Z5687,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2248 43),(R Z7072 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3380⟩,⟨⟨Z625,(R Z4965 u78 78),Z625,Z625⟩,⟨Z1735,Z5837,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z7203,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5335 u90 90) u93 93),Z943,Z943⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,⟨Z2827,(R Z7483 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),Z4688,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5487,Z1198,Z1198⟩,⟨Z2077,(R Z6942 u108 108),Z2077,Z2077⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7740 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4844,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1571,Z5710,Z1571,Z1571⟩,⟨Z2332,Z7096,Z2332,Z2332⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R Z5019 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,Z5861,Z1759,Z1759⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7253 u28 28) u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4340,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5375 u90 90),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6859 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2856,(R Z7568 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z339 7),(R Z4739 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5526 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R (R Z7765 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z548,Z4888,Z548,Z548⟩,⟨(R u96 Z1637 96),Z5765,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2425,Z7127,Z2425,Z2425⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R Z5050 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),Z6723,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2642 116),Z7295,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z5266 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1856 116),Z6756,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7378,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4508,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5407 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6895,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7639 u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4787 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,Z5664,Z1385,Z1385⟩,⟨(R u43 Z2200 43),Z7052,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3328⟩,⟨⟨(R Z595 u108 108),(R (R Z4947 u78 78) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1704 65),Z5786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7163 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4228 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R Z5312 u86 86),Z884,Z884⟩,⟨Z1900,Z6786,Z1900,Z1900⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7446 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4641,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1158 71),Z5451,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,(R Z6922 u28 28),Z2059,Z2059⟩,⟨(R u121 Z2961 121),(R Z7694 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R Z4816 u93 93),Z453,Z453⟩,⟨(R u96 Z1439 96),Z5696,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u43 Z2252 43),Z7076,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3386⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4992 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,Z5845,Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z7217 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4294 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5353 u90 90),Z969,Z969⟩,⟨Z1937,Z6832,Z1937,Z1937⟩,⟨Z2832,(R Z7502 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z327 71),Z4715,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5497,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2081,Z6953,Z2081,Z2081⟩,⟨(R u121 Z3046 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u43 Z512 43),Z4860,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1579,Z5730,Z1579,Z1579⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7103 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R Z5036 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5865,Z1763,Z1763⟩,⟨(R u116 Z2590 116),(R Z7261 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5379 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),(R Z6870 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z7581,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z343 7),(R Z4745 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5549 u93 93),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2151,Z7001,Z2151,Z2151⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7787 u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z555,Z4894,Z555,Z555⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5769,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2435,(R Z7132 u28 28),Z2435,Z2435⟩,Z3521⟩,⟨⟨Z758,(R Z5056 u78 78),Z758,Z758⟩,⟨Z1822,Z6728,Z1822,Z1822⟩,⟨(R u116 Z2647 116),Z7299,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4114 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5287 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),Z6761,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2706 116),Z7389,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5411 u90 90),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2035,Z6900,Z2035,Z2035⟩,⟨Z2914,(R (R Z7648 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z415 65),(R Z4792 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5669,Z1389,Z1389⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z7058 u28 28),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3355⟩,⟨⟨Z599,(R (R Z4951 u78 78) u90 90),Z599,Z599⟩,⟨Z1714,Z5821,Z1714,Z1714⟩,⟨Z2489,Z7179,Z2489,Z2489⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4245 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5321 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1909,Z6795,Z1909,Z1909⟩,⟨Z2761,(R Z7452 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4648,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2068,(R Z6928 u108 108),Z2068,Z2068⟩,⟨Z3018,(R Z7719 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z464,(R Z4822 u93 93),Z464,Z464⟩,⟨Z1464,Z5700,Z1464,Z1464⟩,⟨Z2259,Z7083,Z2259,Z2259⟩,Z3413⟩,⟨⟨Z654,(R Z5000 u78 78),Z654,Z654⟩,⟨Z1750,Z5852,Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z7232,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z5359 u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6841 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2848,(R Z7524 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),Z4724,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),Z5501,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),Z6964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,Z4865,Z531,Z531⟩,⟨(R u96 Z1588 96),Z5741,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2347 u125 125),Z7110,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z5041 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u43 Z1770 43),Z5871,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2626,(R Z7274 u108 108),Z2626,Z2626⟩,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4402 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z5392 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z6880 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,(R Z7590 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4750 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5570 u93 93),Z1358,Z1358⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7028,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3257,(R Z7812 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z564,Z4899,Z564,Z564⟩,⟨(R u1 Z1663 1),Z5773,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),(R Z7141 u108 108),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3545⟩,⟨⟨(R Z779 u32 32),(R Z5212 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1829,Z6734,Z1829,Z1829⟩,⟨Z2655,Z7309,Z2655,Z2655⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4192 u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5298 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z6768,Z1876,Z1876⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z247,Z4563,Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5415 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6906,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7659,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4796 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5681,Z1393,Z1393⟩,⟨(R u43 Z2244 43),(R Z7064 u108 108),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3373⟩,⟨⟨Z615,(R Z4960 u78 78),Z615,Z615⟩,⟨Z1725,Z5830,Z1725,Z1725⟩,⟨(R (R Z2505 u108 108) u128 128),Z7190,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4258 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5325 u90 90),Z935,Z935⟩,⟨Z1920,Z6806,Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7464 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4668,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6937,Z2072,Z2072⟩,⟨(R u57 Z3022 57),(R Z7734 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4838,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨Z2313,Z7088,Z2313,Z2313⟩,Z3422⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5010 u78 78),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨Z2556,(R Z7244 u108 108),Z2556,Z2556⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4316 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5363 u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1963,(R Z6847 u28 28),Z1963,Z1963⟩,⟨Z2852,(R Z7530 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4734 u78 78) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z5506,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z6985,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7759 u28 28) u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z544 u107 107),Z4879,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1605 u93 93),Z5748,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u43 Z2407 43),(R Z7118 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3498⟩,⟨⟨(R u71 Z739 71),(R Z5046 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z6716,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7284,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z3990⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4415 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,(R Z5397 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z6887,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R Z7594 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4772 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R Z5582 u93 93),Z1370,Z1370⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7039,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7829 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z575,(R (R Z4925 u78 78) u86 86),Z575,Z575⟩,⟨(R u65 Z1689 65),Z5778,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u107 107),Z7151,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3550⟩,⟨⟨(R Z784 u32 32),(R (R Z5230 u86 86) u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6743,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2659,(R Z7333 u28 28),Z2659,Z2659⟩,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33517 ok33517)
