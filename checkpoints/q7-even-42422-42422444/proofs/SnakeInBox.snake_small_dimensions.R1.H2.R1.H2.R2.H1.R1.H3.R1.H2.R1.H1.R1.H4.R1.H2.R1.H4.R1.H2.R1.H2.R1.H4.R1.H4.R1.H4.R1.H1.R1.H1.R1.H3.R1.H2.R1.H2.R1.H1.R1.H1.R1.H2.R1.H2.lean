import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1117012562409111576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 981901273039798330) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 134702523777060) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 963856087935844363) (lf 1663115) (lf 1663115)) (node (lf 1044936280432214152) (lf 963856089278496796) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 981896882577490058) (lf 1144031961552699464) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 1138760) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1116987273641803820) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1117012562409242714) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 1116987273641295896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1116998273120780468) (lf 1116992771199549494) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690001951) (lf 1103478675124649996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 8560145027595900534826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 6715389547731715719196) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128323) (lf 125351439925306) (lf 46734412128323) (lf 46734412128323)) (node (lf 13355938164155175485482) (lf 134702523793446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 1130531063375659082) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 14362435670) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 981883680853540916) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 15435907174) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 981884780365135896) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 8412634131997808754742) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843409) (lf 1130500273425743892) (lf 1843409) (lf 1843409)) (node (lf 3424567) (lf 1071971072872398928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 9371756723147742019612) (lf 12282290339) (lf 12282290339)) (node (lf 954875284410613892) (lf 112163071557696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773452463) (lf 1130511270018580522) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695889) (lf 1144013269854748683) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 981879282807029804) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712335) (lf 119860995244116) (lf 1712335) (lf 1712335)) (node (lf 9445854497302812360888) (lf 7231817306008113594376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 1117018059967332363) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 918833287144243252) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644751572) (lf 1103473177297993736) (lf 16644751572) (lf 16644751572)) (node (lf 3227925) (lf 936849887629803542) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1035933474257109016) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 1008906379203444790) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 1130496975025029142) (lf 55531981545509) (lf 55531981545509)) (lf 3522881))) (node (node (node (lf 1122313) (lf 105557411430411) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 8043645193033766928412) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 1026926275271098432) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 1130531061630828592) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 117653516009483) (lf 1187981) (lf 1187981)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 9371972927815693402198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640382) (lf 936823495592640520) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 774704900767711256) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 9371972909123995729972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 137997836861448) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 123158188507292) (lf 13690830872) (lf 123158188507292) (lf 123158188507292)) (node (lf 21475369008) (lf 954868679756480570) (lf 21475369008) (lf 21475369008)) (node (lf 108203214782563847118798886) (lf 1130496975293464602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3293535) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 125351439925272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11880144581317376901187) (lf 981902372551442490) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1621353597059760200) (lf 1130514568150859812) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 119857237147676) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448843) (lf 1144034160575987784) (lf 5436448843) (lf 5436448843)) (node (lf 8121147495) (lf 1103509464806129726) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 13691347020) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9372063002007264231514) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 864790088797028376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629402) (lf 8043645207327418089526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 1130507969470382092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 8412490002516081475612) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 126450951569466) (lf 55531042086981) (lf 55531042086981)) (node (lf 827469) (lf 1130514568285077542) (lf 827469) (lf 827469))) (node (node (lf 253969) (lf 864790088797028363) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 9150395803058917769260) (lf 3288703013) (lf 3288703013)) (node (lf 936861435992506508) (lf 119860458373196) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781975) (lf 1103512764549021776) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 119853881704455) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328347856916) (lf 1144013269854797876) (lf 169328347856916) (lf 169328347856916)) (node (lf 1540295950055694358) (lf 16643981418) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3244301) (lf 882806691967041556) (lf 3244301) (lf 3244301))) (node (node (lf 12684861589) (lf 12214255640) (lf 12684861589) (lf 12684861589)) (node (lf 69823350956087) (lf 9371864823832450269238) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 8560199081786545356862) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 8043600157037493141532) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839556) (lf 116561118134336) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139654017433774) (lf 1103509463463952426) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1433759) (lf 954863182198259723) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1116987273641410604) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 125358553464916) (lf 1958095) (lf 1958095)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 47832447000599) (lf 15436177510) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 116560312827956) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 1130500272620437512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 8560172038198548529174) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1144019866924613656) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833775) (lf 125356540198966) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474425541) (lf 138001058545686) (lf 128108474425541) (lf 128108474425541)) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 119852807421963) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 9371810766343270563868) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 126456722931776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 138001461477438) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 7114014731) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1144031961552863318) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619838) (lf 6051198665889813790732) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1269787) (lf 954848888546885656) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 136351522422836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1130534357481406472) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 116555346771992) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 105560230330426) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 1130511268944838682) (lf 16040927463) (lf 16040927463)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 15435874328) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 1026940568519524410) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 137999715909668) (lf 16712016103) (lf 16712016103))) (node (node (lf 112710479126669) (lf 1144000075715018763) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 9371972895929856196636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448837) (lf 15301640264) (lf 5436448837) (lf 5436448837)) (node (lf 8523800663) (lf 1103496271069052996) (lf 8523800663) (lf 8523800663))) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 8043600170231632674868) (lf 3557187603) (lf 3557187603)) (node (lf 186922681532436) (lf 136354475212896) (lf 186922681532436) (lf 186922681532436)) (node (lf 3416479) (lf 909828289194442764) (lf 3416479) (lf 3416479))) (node (node (lf 156132597514260) (lf 1026919677798285336) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953559221) (lf 105565330604086) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 137998105296908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 6715425576528734748700) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 139646433312826) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 1103509463195516966) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 954862086377865268) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9371972922318135263308) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 1103512766159634536) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136348821) (lf 14630871130) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 864790091615698996) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1103458883646619656) (lf 14430134423) (lf 14430134423)) (node (lf 3162383) (lf 1044936278552674324) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 119852807700504) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148511) (lf 8043744286519220420662) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 137998642167828) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 936856480941473860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 9371765730346996776988) (lf 12416508069) (lf 12416508069)) (node (lf 15503909071) (lf 8486466149786613104704) (lf 15503909071) (lf 15503909071)) (node (lf 974931) (lf 138001058758704) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 100064887128118) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1144030862041235540) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105533) (lf 909828288926007304) (lf 2105533) (lf 2105533))) (node (node (lf 100615985488019) (lf 136347495776267) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 117659824472116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 1130507969201946632) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375385) (lf 882806692369694746) (lf 3375385) (lf 3375385))) (node (node (lf 15100797085) (lf 125351037042712) (lf 15100797085) (lf 15100797085)) (node (lf 1144019871287656606) (lf 9371981917422762115126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1099005867797004484) (lf 1103496267982045206) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3244363))) (node (node (node (lf 1138699) (lf 774704900767711243) (lf 1138699) (lf 1138699)) (node (lf 15637881009) (lf 112160655638556) (lf 15637881009) (lf 15637881009)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 134704134553680) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 136347495383051) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 17249067233) (lf 828743704692031500) (lf 17249067233) (lf 17249067233))) (node (node (lf 50031738707987) (lf 85769020735512) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 918834384642457654) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 981902372551442456) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 112155286896698) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911075) (lf 1130531060154433562) (lf 16040911075) (lf 16040911075)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 16643981336) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1144034160575987770) (lf 14161633475) (lf 14161633475)) (node (lf 7449960491) (lf 1130534359360454692) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 954857684640038923) (lf 112711552835717) (lf 112711552835717)) (node (lf 94569476931722) (lf 1116978477548781596) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 16643981384) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 1130534361507938372) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1144030862041055243) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 1117018059967381604) (lf 14832804037) (lf 14832804037)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 1144013269854748696) (lf 10537361557) (lf 10537361557)) (node (lf 12685058205) (lf 1116992771199664182) (lf 12685058205) (lf 12685058205)) (node (lf 23623114846) (lf 1103472078591655956) (lf 23623114846) (lf 23623114846)) (node (lf 3506485) (lf 1071964475802632260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8486313007608072929308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 12885491776) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503516619794991923246) (lf 1103478677137915946) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 1026919680415924276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 100067101294636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 16712130793) (lf 828743704423596040) (lf 16712130793) (lf 16712130793))) (node (node (lf 954862087519248530) (lf 15033171979) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 1026919677798449204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950549) (lf 1130485978969063432) (lf 16711950549) (lf 16711950549)) (node (lf 3293455) (lf 828747003898052630) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 139646432919576) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608856825886) (lf 8486484158687564480566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 1130488178931875862) (lf 15504007331) (lf 15504007331)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 94560952975371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 1026906483658801180) (lf 11879637129) (lf 11879637129)) (node (lf 15436792014) (lf 119859653066816) (lf 15436792014) (lf 15436792014)) (node (lf 679987) (lf 1103496269726875696) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1144014369366392843) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 8043699245025388494892) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 8412724221582542372950) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058959936684220) (lf 7453367386077380771848) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117658348609682) (lf 16643981319) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015777091735) (lf 9371927873127721943092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241050) (lf 1130514566271811592) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162395) (lf 8560172040397571784730) (lf 3162395) (lf 3162395))) (node (node (lf 15101075613) (lf 963882476215304216) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 1099005867796758692) (lf 1130531059885998102) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457357))) (node (node (node (lf 614411) (lf 85765799510027) (lf 614411) (lf 614411)) (node (lf 1044936280432230564) (lf 116558702215196) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 120410282221763) (lf 14227767368) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 134705745166440) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 12885426187) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 125355869110316) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 9371972930014716657754) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 7674512144379207122956) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 810742494416699416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 1026920777309962294) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1103473177566429196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 1144031961552699416) (lf 12013854883) (lf 12013854883)) (node (lf 12953526449) (lf 981896874993221690) (lf 12953526449) (lf 12953526449)) (node (lf 16577781927) (lf 1103475378200330276) (lf 16577781927) (lf 16577781927)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1144034160575987736) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 14227767354) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 138001058660388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1008926169741606984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 1130514569895690302) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1144008871808679980) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1144034160576118874) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 828752500785184780) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 1144008871808172056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576115755) (lf 1144014369366425654) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701903) (lf 1130500272888872972) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 774704901707366428) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 15301640250) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 138001058676774) (lf 876645) (lf 876645))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288703019) (lf 7822230229749414133804) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783975) (lf 1130534361910591562) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 1144031961552699403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 819754100241744018) (lf 98963160514612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1540295950055694418) (lf 136354877866086) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 1026920777309929496) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244527) (lf 8486421108292781178934) (lf 35738356244527) (lf 35738356244527)) (node (lf 2105569) (lf 134702523645972) (lf 2105569) (lf 2105569)) (node (lf 3359035) (lf 127555697705054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 819740897981153308) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 9371864829330008408128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139654017630414) (lf 1130514568553513002) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1302667) (lf 100059450884107) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 2089211) (lf 7674539163777948139528) (lf 2089211) (lf 2089211))) (node (node (lf 47830433718291) (lf 1117018061242564708) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833494) (lf 1130494775062216712) (lf 16644833494) (lf 16644833494)) (node (lf 3277077) (lf 101165136855062) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 105560230330392) (lf 1302683) (lf 1302683)) (node (lf 140200686117047) (lf 123157516910646) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 1103478675795738646) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 116553869885451) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589989) (lf 864776897476165660) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 125357211287616) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 1103512762401538096) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 119852807700491) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 116559775957036) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 126458199326806) (lf 114912791199888) (lf 114912791199888)) (node (lf 1720444884563509310) (lf 1044909887320735752) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 153933305790484) (lf 819740897712504856) (lf 153933305790484) (lf 153933305790484)) (node (lf 9076653869361651925158) (lf 126455917625396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1103509461182251016) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 855785095276511268) (lf 3326235) (lf 3326235))) (node (node (lf 123158188507280) (lf 1144026463994478616) (lf 123158188507280) (lf 123158188507280)) (node (lf 106115691421881) (lf 981890277923356730) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400238713586335782) (lf 1130500273828397082) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375445)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 15301640216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1026938369496236090) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311496) (lf 1103496268921569316) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 81000834017446539126980612) (lf 10470121500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 9150566931048665137180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 15033172040) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1130531062570352702) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1117004865827602443) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 819754092120686644) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 125359358771296) (lf 186922681647172) (lf 186922681647172)) (node (lf 3285391) (lf 828759097855049740) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 98960878764056) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 8265006136212335362102) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 1130514566540247052) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 774704904928591900) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 15435874362) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827437) (lf 1103496269055787046) (lf 827437) (lf 827437))) (node (node (lf 385041) (lf 98960878764043) (lf 385041) (lf 385041)) (node (lf 3288702989) (lf 9371756731943835041836) (lf 3288702989) (lf 3288702989)) (node (lf 990906280989769868) (lf 9371927886321861476428) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 119853881704459) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347742228) (lf 7822284277342989189172) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761491) (lf 17046683754) (lf 1761491) (lf 1761491)) (node (lf 3260685) (lf 909828289731313684) (lf 3260685) (lf 3260685))) (node (node (lf 14832345237) (lf 1144014369366392856) (lf 14832345237) (lf 14832345237)) (node (lf 69823350956079) (lf 8043735279319965663286) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 8781695118660283990078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8412535038512355262492) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430101699) (lf 9150539929242110165056) (lf 14430101699) (lf 14430101699)) (node (lf 1144045712428351662) (lf 1130531061228175402) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695903) (lf 963870381587218443) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1144008871808286764) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 828755799051681800) (lf 2056381) (lf 2056381))) (node (node (lf 84022336846697872777953286) (lf 868359) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 9150539922645040398388) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 134702523547656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 8560226081394077073430) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 112155286896664) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 9371972910223507357750) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425509) (lf 1130507970141470742) (lf 128108474425509) (lf 128108474425509)) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 123151744958475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 85769021095964) (lf 15637880997) (lf 15637880997)) (node (lf 58829979639883) (lf 12885770304) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 134703329247300) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 9329000506) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118554302) (lf 6124985642184786214924) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50029725442067) (lf 981870486713761816) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1103463281961631756) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 14227767320) (lf 2885984291) (lf 2885984291)) (node (lf 12953575609) (lf 12885426234) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777063) (lf 1130514567479771162) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 868376) (lf 15369281699) (lf 15369281699)) (node (lf 1663171) (lf 119853881704506) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 1103509463061299236) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552868493) (lf 810742494416699403) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 1035913683316555804) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 1117018059967332424) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 134703328510020) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004465171) (lf 14227767307) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 8412535051706494795828) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 139653010145376) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 936849886958714892) (lf 3449251) (lf 3449251))) (node (node (lf 156132597514252) (lf 98963160465432) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953559213) (lf 9150449851752004452406) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1103509461450686476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375413) (lf 936856486981271620) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 7084360458003596869660) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 16643981370) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076833871) (lf 1130531060959739942) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 963869282075574283) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 126457528238156) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 1130534363923857512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283269) (lf 1117012563684425818) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 1130480481410842632) (lf 15101255893) (lf 15101255893)) (node (lf 3211535) (lf 1071957876316946452) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 7114014744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 8486466144289054965814) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 1103509461987557396) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 1044942872669569092) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 864776894657544220) (lf 11208532105) (lf 11208532105)) (node (lf 14362984642) (lf 963875880487796800) (lf 14362984642) (lf 14362984642)) (node (lf 974899) (lf 1130507971886301232) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 12214255627) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 9371810775139363586092) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 936849886690279432) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 136348770959466) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 981883681927544884) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 1103489669972656136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408153) (lf 936849887898239002) (lf 3408153) (lf 3408153))) (node (node (lf 15101075615) (lf 7114129432) (lf 15101075615) (lf 15101075615)) (node (lf 1144019871287591070) (lf 12214681654) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1099005867797004452) (lf 1130517865746268182) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260747))) (node (node (node (lf 106507) (lf 810733698323546123) (lf 106507) (lf 106507)) (node (lf 15637815433) (lf 8043735265026314502172) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385855918090) (lf 139650862661696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 138002669437008) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 9371927868729675431980) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839151171) (lf 1026940568922259546) (lf 5839151171) (lf 5839151171)) (node (lf 17249067201) (lf 7010429357724455305228) (lf 17249067201) (lf 17249067201))) (node (node (lf 85231410240267290920763402) (lf 10469212184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 954863182198292534) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1130488178260787212) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1008923970718318616) (lf 12013838499) (lf 12013838499)) (node (lf 17248559295) (lf 119852807815226) (lf 17248559295) (lf 17248559295)) (node (lf 15504007335) (lf 1130534358689366042) (lf 15504007335) (lf 15504007335)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 17046683672) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 123152416636986) (lf 15235375299) (lf 15235375299)) (node (lf 7181262891) (lf 1130496976098770982) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552966797) (lf 963864884028997643) (lf 112711552966797) (lf 112711552966797)) (node (lf 95668988559498) (lf 1144000075715657756) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 17046683720) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114800375) (lf 1130517869235929162) (lf 17114800375) (lf 17114800375))) (node (node (lf 29138736029701) (lf 981902372551442443) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170915) (lf 9371765743541136310324) (lf 12148170915) (lf 12148170915)) (node (lf 14832803989) (lf 1144039658134257764) (lf 14832803989) (lf 14832803989)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 100059450884120) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 1144014369366540342) (lf 12684992669) (lf 12684992669)) (node (lf 23623114832) (lf 1130494775867523092) (lf 23623114832) (lf 23623114832)) (node (lf 3522869) (lf 936859785516154954) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 810733701947621404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 1116998268757803072) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503584176538449985582) (lf 1130500274902138922) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187979) (lf 12080021511) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 9371765739143089799212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 139651667968076) (lf 7449731147) (lf 7449731147)) (node (lf 17249018089) (lf 828744803935240200) (lf 17249018089) (lf 17249018089))) (node (node (lf 954862087049461892) (lf 1117015860944044043) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 12080185396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983060) (lf 1130488177992351752) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 954868679756480536) (lf 6375596059) (lf 6375596059)) (node (lf 96114251527134608588390430) (lf 981884781439172662) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1035953273856082082) (lf 1103472078725873686) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408193))) (node (node (node (lf 73735) (lf 98965375057944) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 10469457948) (lf 15637815463) (lf 15637815463)) (node (lf 126458200178882) (lf 9150566950839874437184) (lf 126458200178882) (lf 126458200178882)) (node (lf 1666396739890462770) (lf 1130517867491098672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 105557411708939) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 123159664394326) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 882780300064096264) (lf 2089087) (lf 2089087))) (node (node (lf 117659959222418) (lf 16643981323) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 1103496267042521096) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195163) (lf 8560226083593100328986) (lf 3195163) (lf 3195163))) (node (node (lf 15101075601) (lf 1008918473160097816) (lf 15101075601) (lf 15101075601)) (node (lf 175926223028272) (lf 139650191573046) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 1155211) (lf 864776894657298443) (lf 1155211) (lf 1155211)) (node (lf 1044931881714614408) (lf 9150539909450900865052) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8043708269824413548682) (lf 981902372551442504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 138004280049768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 12886040640) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1035947768177016922) (lf 14295916691) (lf 14295916691)) (node (lf 1157564758855778496) (lf 666609716973174796) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 87421711769747) (lf 954857684640038936) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184565) (lf 1035927976698921014) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034719) (lf 1130494775330652172) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 1008926169741606936) (lf 15235080355) (lf 15235080355)) (node (lf 17248559289) (lf 112157300195386) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266394278) (lf 1130496975964553252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 15033171992) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570650179) (lf 1117009263874179130) (lf 5570650179) (lf 5570650179)) (node (lf 66527500738633) (lf 1130507971080994852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217805837) (lf 981870490002604060) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 8265123215508996046876) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 14630469704) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 1130517868430622782) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 981896878281670732) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 819754091852234776) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 7527136373262611120182) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 134702523580428) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 936849889374634032) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 7084324429206577840156) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 1117018059967332410) (lf 55530505183301) (lf 55530505183301)) (node (lf 876621) (lf 1130507971215212582) (lf 876621) (lf 876621))) (node (node (lf 7527046286980775231620) (lf 1116987273641295883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 810742498040643628) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783959) (lf 138002668699728) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840616371454885892) (lf 1008926169741606923) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 12080070708) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 139653412798566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1035927976698888216) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244511) (lf 918834386655871030) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821457) (lf 138001058529300) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 130854232637534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 7084369465202851627036) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276495052932) (lf 8043735284817523802176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139654017630382) (lf 1130517867088445482) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1433739) (lf 100064886734902) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 94565114003500) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 9371927890719907987540) (lf 1695947) (lf 1695947)) (node (lf 2056411) (lf 8559982879317617229832) (lf 2056411) (lf 2056411))) (node (node (lf 30238650343447) (lf 1144039659006836836) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833492) (lf 1130496974085505032) (lf 16644833492) (lf 16644833492)) (node (lf 3162391) (lf 1044936278686892054) (lf 3162391) (lf 3162391))) (node (node (lf 1302679) (lf 12885426200) (lf 1302679) (lf 1302679)) (node (lf 140200686117039) (lf 9371954895824997842998) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731139018789) (lf 1130500273559961622) (lf 57731139018789) (lf 57731139018789)) (lf 3359043))) (node (node (node (lf 40133852274697) (lf 116557561364504) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 105563585773596) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 9371972915721065496640) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 119856096297018) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 9371981935014948159574) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153061709118619886) (lf 5534689831825006821388) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 153933305790472) (lf 85765799510040) (lf 153933305790472) (lf 153933305790472)) (node (lf 9076653869361651925142) (lf 12080463924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 1130531058946473992) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 936849888569327652) (lf 3375389) (lf 3375389))) (node (node (lf 123158188490896) (lf 981901273039798296) (lf 123158188490896) (lf 123158188490896)) (node (lf 106115691421873) (lf 1008911876090232890) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257891) (lf 138001058578458) (lf 15638257891) (lf 15638257891)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 1117018059967332376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 14362001466) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 1130517866685792292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95117487743109) (lf 1116978477548142603) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 1026906484061798428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 1144037459110920264) (lf 5167996997) (lf 5167996997)) (node (lf 8121147447) (lf 1130534361105285182) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 981901273039798283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 7084369478396991160372) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 126458870415456) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293443) (lf 855785093665898508) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 918833285130780696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 8412580088802280210486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451359) (lf 1103496267310956556) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 1044939579503476798) (lf 3211569) (lf 3211569)))) (node (node (node (lf 873787397950750852) (lf 3391859) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229436549) (lf 94568469331996) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 868410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 630829) (lf 1130517866820010022) (lf 630829) (lf 630829))) (node (node (lf 647185) (lf 918833285130780683) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 819749694074175532) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1026932872340865100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 138004279394398) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 119856096428122) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 8043645206227906461748) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023639) (lf 1144050653250650218) (lf 2023639) (lf 2023639)) (node (lf 3293453) (lf 936849887495585812) (lf 3293453) (lf 3293453))) (node (node (lf 12684861581) (lf 105557411708952) (lf 12684861581) (lf 12684861581)) (node (lf 69823350956063) (lf 116560447045686) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 1103496267847827476) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7674755369545411149892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 8486322014807327686684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503843523) (lf 9371900858127027437632) (lf 15503843523) (lf 15503843523)) (node (lf 1144045712428351662) (lf 1130534359763107882) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8412580083304722071596) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 126458065109076) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 855785093397463048) (lf 2105589) (lf 2105589))) (node (node (lf 84023517438318590189256710) (lf 868363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 9371900851529957670964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 138001058430984) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 828753601236353050) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 116553870278680) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 1035927976967716918) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 1103489670912180246) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 9740205143286557491204) (lf 125351036649483) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 10469572636) (lf 15637717129) (lf 15637717129)) (node (lf 58829979607107) (lf 1116998268758081600) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 138001864130628) (lf 2023603) (lf 2023603))) (node (node (lf 1450129) (lf 475147) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 981879283881033772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 139652339056726) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678910) (lf 6272559594774731063308) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738724379) (lf 1026906483658555416) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 864791188308705334) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 1130484879725854732) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 855785095410728998) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 1117009263874179096) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 1116998268757737530) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 1130517866014703642) (lf 16577798375) (lf 16577798375)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 136347495776280) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 14630469690) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 1130531060825522212) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 94561892663303) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 126454307012636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 15435874376) (lf 5167947789) (lf 5167947789)) (node (lf 7986798679) (lf 1103509465208782916) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496389) (lf 14228217940) (lf 15944596496389) (lf 15944596496389)) (node (lf 3959840803) (lf 8486322028001467220020) (lf 3959840803) (lf 3959840803)) (node (lf 14295916693) (lf 126459138850916) (lf 14295916693) (lf 14295916693)) (node (lf 3514795) (lf 1044936278015803404) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 12080021528) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 9371810780636921724982) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 1130534357749841932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391797) (lf 107764488323140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 8043591149838238384156) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 17046683706) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833839) (lf 1103512761730449446) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 981883680853491723) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 13691076684) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 5460866824533992112136) (lf 25233924214) (lf 25233924214))) (node (node (lf 810733704834072708) (lf 1144034160575987719) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 9150449850652492824628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 1130484879457419272) (lf 16711868629) (lf 16711868629)) (node (lf 3244303) (lf 8560172037099036901396) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 475160) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 117659958689846) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 1130531059751780372) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 8560226109981379395658) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 85763786211339) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 954848888547131420) (lf 15637733541) (lf 15637733541)) (node (lf 15436726466) (lf 117660629778496) (lf 15436726466) (lf 15436726466)) (node (lf 811091) (lf 1103489672657010736) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 12214951990) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 11543314476) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 139652204838996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 101164197330952) (lf 2007229) (lf 2007229))) (node (node (lf 118209782210711) (lf 139646433312779) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 119858847760436) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1130511267736879112) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1044936278955327514) (lf 3490073) (lf 3490073))) (node (node (lf 12953297041) (lf 589848) (lf 12953297041) (lf 12953297041)) (node (lf 9371810785588483047582) (lf 1116992771199942710) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9003056068993060733092) (lf 137998776385558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293515))) (node (node (node (lf 221195) (lf 810733704162213916) (lf 221195) (lf 221195)) (node (lf 15637880969) (lf 8412670146501176623132) (lf 15637880969) (lf 15637880969)) (node (lf 99740291233317385788735498) (lf 9372062987713613070400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 16443179102) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 139647305891898) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 8486529189186280128556) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 125358956118106) (lf 14430150867) (lf 14430150867)) (node (lf 17249018081) (lf 7231790286609372577804) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 981884780365168694) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1103472078054785036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 101166210596902) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 117654858416152) (lf 15235063971) (lf 15235063971)) (node (lf 12953559225) (lf 589882) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 1103473179177041956) (lf 16577847527) (lf 16577847527)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1144050653250650136) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 15033172026) (lf 1613893) (lf 1613893)) (node (lf 61030076801067) (lf 1103478676869480486) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 6346382602072256233604) (lf 981879282806915079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1144050653250650184) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 138002266046538) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 1008923970718318603) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 864790088797077556) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 136354743648356) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 828752501322055700) (lf 3227913) (lf 3227913))) (node (node (lf 12684861595) (lf 864791188308672536) (lf 12684861595) (lf 12684861595)) (node (lf 864795044384964764) (lf 7896125297933001785398) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843421) (lf 1130496974890811412) (lf 1843421) (lf 1843421)) (node (lf 3359031) (lf 114361558089808) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 7896125303430559924288) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 138001058709546) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 12080021515) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 864785690750566444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 8043744303011894837332) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 8559964864919107715080) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230220957683957892) (lf 15301640203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 1116991671688036404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034138836) (lf 1103472077786349576) (lf 15034138836) (lf 15034138836)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 981890277923356696) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 119858981978166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 188423) (lf 100059182202891) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 1116978477548388380) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 9371927879724791709760) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023669) (lf 138000521216048) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 112159514787898) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 918828889097732140) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 1026938369899003990) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438225983) (lf 7674755336560062316552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117659959279767) (lf 16644137080) (lf 117659959279767) (lf 117659959279767)) (node (lf 135802102669479) (lf 1026919678201331764) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 1130517864806744072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315))) (node (node (lf 105563720745104) (lf 1026932871938015256) (lf 105563720745104) (lf 105563720745104)) (node (lf 175926223028272) (lf 9372062982216054931510) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 1130493676758532122) (lf 61029942616103) (lf 61029942616103)) (lf 3211601))) (node (node (node (lf 1269899) (lf 954848888546885643) (lf 1269899) (lf 1269899)) (node (lf 1044936279761125512) (lf 9371900838335818137628) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 927853687049044106) (lf 1008923970718318664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 134706147819630) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 126455380754476) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 126458467762266) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 94565113888792) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 100062672142390) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 1103475376589717516) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 936849888971980842) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 1026940568519524376) (lf 12013887651) (lf 12013887651)) (node (lf 17248559281) (lf 13690830906) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 1103478676735262756) (lf 1908841) (lf 1908841)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 1144037459110920216) (lf 55528894275589) (lf 55528894275589)) (node (lf 6644392003) (lf 1144030862041055290) (lf 6644392003) (lf 6644392003)) (node (lf 1621361843598311524) (lf 1103489671851704356) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8412697168098940895260) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1117012562409111624) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 138001460740158) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 13690830859) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 139649520484396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 139652607492186) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 828755799320117260) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 98959939239960) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629418) (lf 7822284278442500816950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938767) (lf 138001058463756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 1044936280431722544) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7822194192156302082076) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 1144039658134208570) (lf 55531042054213) (lf 55531042054213)) (node (lf 876589) (lf 1103489671985922086) (lf 876589) (lf 876589))) (node (node (lf 139275) (lf 1144008872681259052) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 9371909871923351961676) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783927) (lf 1103509466014089296) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339626131) (lf 1026940568519524363) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 1116991671687921716) (lf 169328347856932) (lf 169328347856932)) (node (lf 1540295949585891350) (lf 9372063008604333998182) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 100062672109592) (lf 10537312397) (lf 10537312397)) (node (lf 69823350956091) (lf 112162400469046) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1130507970007253012) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1071984267011932264) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7822239228152575868956) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 8412670166292385923136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407076245678) (lf 138000118562858) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 918834388870463542) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 11543199788) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 123159530176596) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 828752500516749320) (lf 2105595) (lf 2105595))) (node (node (lf 47830836387863) (lf 15435874315) (lf 47830836387863) (lf 47830836387863)) (node (lf 65425170161703) (lf 954862084163272756) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 1103478674856214536) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1071957876451164182) (lf 3211543) (lf 3211543))) (node (node (lf 1564831) (lf 1116998268757737496) (lf 1564831) (lf 1564831)) (node (lf 140200686117023) (lf 1026920777712959542) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 134702523662358) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 117653515730955) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 9150449837458353291292) (lf 15637815461) (lf 15637815461)) (node (lf 50032947060803) (lf 1035933474525855808) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 134702926594110) (lf 2056439) (lf 2056439))) (node (node (lf 1187977) (lf 125353654517818) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 9371900847131911159852) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 14362165334) (lf 123159329734800) (lf 123159329734800)) (node (lf 9445881521099734106302) (lf 5682263784414951669772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 153933305774088) (lf 864776894657298456) (lf 153933305774088) (lf 153933305774088)) (node (lf 9076626847213796245654) (lf 1144013269855191092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 1103512759717183496) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 1044936279626416164) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 1026937269984591896) (lf 1335331) (lf 1335331)) (node (lf 12953575613) (lf 1026926274868150330) (lf 12953575613) (lf 12953575613)) (node (lf 128108608643239) (lf 1130507970409906202) (lf 128108608643239) (lf 128108608643239)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 1144039658134208536) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 1008926169741606970) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 134701181026340) (lf 15638257893) (lf 15638257893))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 125354795368476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1035953265466703944) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 1130514570298343492) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 116555346771979) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 7822239241346715402292) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 15033253984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 882806691430170636) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 981883680853491736) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11584834533905444192282) (lf 864791191127326774) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364418639) (lf 1130517865075179532) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 1071961177267748926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 9150359765465805717532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 136347495776314) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1957999) (lf 137999850127398) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 954862082686615563) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 7084369473998944649260) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 125358016593996) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2039929) (lf 138004682096734) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 14630469639) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996995733) (lf 8412580087702768582708) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761431) (lf 139654620758136) (lf 1761431) (lf 1761431)) (node (lf 3326221) (lf 101165002637332) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 116553870163992) (lf 14832345229) (lf 14832345229)) (node (lf 34638576148527) (lf 9371900852629469298742) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 1130517865612050452) (lf 7181459523) (lf 7181459523)) (node (lf 3211583) (lf 8560199085085080240196) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 100066027552796) (lf 11879637157) (lf 11879637157)) (node (lf 15503909059) (lf 8412679173491640680512) (lf 15503909059) (lf 15503909059)) (node (lf 974947) (lf 134702523875376) (lf 974947) (lf 974947))) (node (node (lf 927837191354318986) (lf 100062672109579) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228243499) (lf 864785693569187884) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 14227947604) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105565) (lf 882806691161735176) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 1138794) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 8412679166894570913844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1103486371437723656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 7453250302382673575962) (lf 3326231) (lf 3326231))) (node (node (lf 12953313437) (lf 119852807815192) (lf 12953313437) (lf 12953313437)) (node (lf 1144019871287656622) (lf 126456051843126) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749)) (lf 3195211))) (node (node (node (lf 9664798852) (lf 196619) (lf 9664798852) (lf 9664798852)) (node (lf 12416589961) (lf 918820093004709916) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 1144019866924957760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 138002266783818) (lf 2056419) (lf 2056419))) (node (node (lf 1712273) (lf 1138746) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 123159932829786) (lf 5704933443) (lf 5704933443)) (node (lf 17249067257) (lf 6493920523659648335884) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738740763) (lf 1035913683047514136) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 100060390441014) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1103464381473275916) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 882806693175001126) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 1144030862041055256) (lf 11208532131) (lf 11208532131)) (node (lf 12953575601) (lf 1144019866924613690) (lf 12953575601) (lf 12953575601)) (node (lf 15638257831) (lf 137999044821018) (lf 15638257831) (lf 15638257831)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 139646433312792) (lf 125905692565667) (lf 125905692565667)) (node (lf 1859779) (lf 1117012562409111610) (lf 1859779) (lf 1859779)) (node (lf 7449960523) (lf 1103512761596231716) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093893) (lf 94561892663307) (lf 112710479093893) (lf 112710479093893)) (node (lf 95669055742090) (lf 10469851164) (lf 95669055742090) (lf 95669055742090)) (node (lf 12248998395249496195084) (lf 868424) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798647) (lf 1103512763743715396) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 1117009263874179083) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 819754095341912116) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 15301689444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 156132597465100) (lf 1116991671687872536) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685058221) (lf 12214403126) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 1044942878038360132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8412526031313100505116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1144050653250650170) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 1026919677798285323) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 819749697295401004) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1117004865827848268) (lf 7449747535) (lf 7449747535)) (node (lf 25233924200) (lf 828739306377019400) (lf 25233924200) (lf 25233924200))) (node (node (lf 954848892909928580) (lf 1144034161448697946) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759956) (lf 9371810779537410097204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 1103464381204840456) (lf 16711950551) (lf 16711950551)) (node (lf 3260687) (lf 8560226080294565445652) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 136347495383064) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 8265123229802647207990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1130534358286712852) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1044949469739335760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 85771235328024) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 981870486714007580) (lf 12416589991) (lf 12416589991)) (node (lf 15436792002) (lf 981890278997311552) (lf 15436792002) (lf 15436792002)) (node (lf 811059) (lf 1130514568956166192) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7822338316140471222316) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 119861129461846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 1044936277747367944) (lf 1810621) (lf 1810621))) (node (node (lf 100066162565266) (lf 139647305891946) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091751) (lf 9150566944242804670516) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820241098) (lf 1103492968507588616) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522841) (lf 7674728324857902694426) (lf 3522841) (lf 3522841))) (node (node (lf 15100780689) (lf 954875276826345496) (lf 15100780689) (lf 15100780689)) (node (lf 1144019320927797406) (lf 1144014369366818870) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1099004218327990436) (lf 1103509462121775126) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342667))) (node (node (node (lf 352267) (lf 85765799510023) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 954848890023739420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 13690830920) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 16845832286) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 105562445267008) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381430800) (lf 1026915280154820652) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698586323) (lf 9150612001129799385178) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 7453151215494289850380) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897477251082) (lf 1144000075715018776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 1008906378532044854) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 1130493675819008012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 1044936279760633894) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 14362001432) (lf 11476983971) (lf 11476983971)) (node (lf 12953559217) (lf 136347495497786) (lf 12953559217) (lf 12953559217)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 6641602571436743295004) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692867) (lf 1144037459110920250) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 1130500274633703462) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1035922481624170540) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 139648446742556) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 8412670172889455689804) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130775) (lf 1103509465611436106) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 14362001419) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 954862082686664756) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 139653278580836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 14832345243) (lf 954863182198259736) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 8043699250522946633782) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1103478675661520916) (lf 15101305041) (lf 15101305041)) (node (lf 3408183) (lf 1044949475108126800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 9150395794262824747036) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276964839618) (lf 8412634137495366893632) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203773452495) (lf 1130507971483648042) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433745) (lf 1116991671687872523) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 918828887084318764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 117661971955796) (lf 14027448523) (lf 14027448523)) (node (lf 16712016057) (lf 828747002958528520) (lf 16712016057) (lf 16712016057))) (node (node (lf 954862087519248516) (lf 15301959780) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 8412634130898297126964) (lf 1499191) (lf 1499191)) (node (lf 136354475983060) (lf 1130493675550572552) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1008911876090232856) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 9371927874227233570870) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806309) (lf 1130494776001740822) (lf 6778806309) (lf 6778806309)) (lf 3506497))) (node (node (node (lf 319495) (lf 3892510731) (lf 319495) (lf 319495)) (node (lf 15637880999) (lf 7822284264148849655836) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 9371954901322555981888) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 1103509463866605616) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 116553870163979) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751244) (lf 125358687682646) (lf 123159329751244) (lf 123159329751244)) (node (lf 1720444884563640414) (lf 8560199052099731406856) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386419851410) (lf 17046683659) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642742935) (lf 125356405981236) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 134699301978120) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 828755800930730020) (lf 3277083) (lf 3277083))) (node (node (lf 123155906789520) (lf 112157300195352) (lf 123155906789520) (lf 123155906789520)) (node (lf 21475369022) (lf 918839882200645690) (lf 21475369022) (lf 21475369022)) (node (lf 13208400242012188368994) (lf 1130494776270176282) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3244369))) (node (node (node (lf 1400971) (lf 954848892238331932) (lf 1400971) (lf 1400971)) (node (lf 1044936280432230536) (lf 8486466129995403804700) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 981897982156300426) (lf 14362001480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 119852807815179) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 11543593004) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 14630600794) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 11543085080) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 12214288438) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1130496974353940492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 1044936280029069354) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 14630469656) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 1144026463994478650) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p36189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c3bc833f046d2c260e38b08a17b06dc0a54b09a19a0cfc8638289056639948658d6901b2016c1588e4d058a42f43618b0907a6077417381a71c6e36dc84780330eea1bfc38c80671cfe05841ac8ddaa19f066c85750cd8d862c241e750cb84d239fa808c2f1202208da864c8430ee9431e14490c5a1724302861c8450eb5430636590bf857a0b0403f82e30fa542f614486cb0d8602ec05e80bf07a60c0c07082bd21770b043e9c1f10535002e0ba875b0ebe1c0c38587330fa602e4005846ea173071c36190b785ba42c61f783d285130a2473f50af8d8a42b603e818485130a2484150a38dfe1c6403350838d86071c83ec3eb07a52bc60e5907885131b0c84e80bf018a4284726828905ba399414f8e1905423654027809d05ce38dc19f83591bb6066c0d38af095e71d2c411877a95e337cc07c81b700be36dc1348d6902c200cc06c889d8296019c2d5c74510861c621e8c8450e7d0a2636181c705120f3c1e886c30d8a16ac57981c705120f4c17383cf2106428472686730cce0e7c6ed836720fa0ddc3488af10dc23f2c7e3428987b2428472686c50b562b045768289113a420c03b90b105ba39948498eab1d5e422484c80d501b236546b49087808a3f7a83fc48508dd16ae2d58b0987d639fa2d5c6c3079e0f448508e4d2146421c36183d305ce0f3c5818acb210641fc57c86730cce376c1b3907d06ee0dbc2788b0915561a2c7e3830d0b5620d4425882aa10f1b140e58eaf1be6152c84350a180fe4282851ceaf00ee428c1ec90ad038e420c3619089215e0f5c19f835f1c6e017c0f682cd046e1de4383873501720fbc0688e6501aa03646ca8d69216b011403750afa1121b1406280cd05860b9c16e909b1c6e39946f9805f2132152c84980d5215e3a8a859c49b08fd428e85190aca15f11fc755849b1b2942b68578eaea0fb42b407980f920f942c636190b0a15f376c02e81c721061b1436190890b12429c03c854b1be601f40c490a101e6393485683d9215e42c61eb83731cfd42be03e86c5030a420c16182dd1cca426406a819b1b2942b602e86c3079e0f4c19f82c305ce053c71b90ab8e9a07b411b90a98e1e1df2853c6c5210d42963be80b90e1e1ce2851c6c307a20f3a84dc6c5213542861718296a107420c6f981b71bb639fc84fc6c306b242761f583cea10706d405780a90d8a01f40c281990316066c6db8d950072021c39387030f1a06d405980a90d86420c1e983d907de0bc4732508f83da08da841c1b5018a427283fc6c320fe0f3c842908f018a032416182e705ba0b8c71b8e651c9a017c03b9083213b3abc36281bf0376376c6f9909b82060622841c3d91d5e422484c80d91ad2420c037509985e2425e05c878b212b210c39850938d8a0374178878b0dfe1cc405c84b3210d4246178878b0dfe1cc405c90891d5d423e83f86c3211b071c1eb508b809a0272844c6c50972421e80b8ea2a10b1b0c840c0bd017e0f5a83fd07f0d8e199c32f861306ee1b0283fd07f21022c12841c66f0cbe012402585d6a1030e7c2fe8fcf0d862c1a83fcb0515aa3acc3018afd0cde199c12485faa0fb41e46f9507b8446405283cc6c520ef01f40c44fcf8d0e3f3a1e8c3591cfd0f3e1e880c9079d410619481fba0821e8a0fcc1f903f619ea83ac50d20e71fac35a87158e2a20fa838c68720ca1c5e38b8848a0df0244257506d883a12ba835c6890c061ac2834c16d0321419e3f5830d0e2a1e6419450658d0e1b8a81bd0370f45418e1949061906e417e4238794a0bb20dc35a50578d06415a38bc717106a1ad282dc4eb0a19416634a8522a0af0c6419b5055821e0ca2829c6590651414634386b4a09f07d4016504d8e2e1ee2825c7e70a19412640987150f7e0f7a823c6930dc541163dc879d90961e723cbc7e5108e203a389c79707be1c4c3de5043909241064258792a07f0c2c194503d82920d3a417c82f0cb540ee3b487e790761f9a3aac7150ea940e63f187f790961fda81bc84b106940d638987a1069d1fbe42587eea06740b433d50318ed240be41d8796a05b009c01485baa0571a640a48524a0530b8414a48118ade10dc25344e7907220ec40844df89be030427350278cfe1742812c6ef0d81408e275850aa043006c0148440a03f0b8c14a501d8d9e1b5c2b581e103be071c1ff501b866203fc09a5019882611ea80bc081098a104c24150158d060de41c88334a0270bd4808c775201f210c3c5500d8d861bcc805c3930db1402606080cb03bd401e22a86a908a54016411874aa0071314800c4551fff17942f6867a9ffb031c01641f583e607d433d4ffb898a114a7fcc6bf0a893fde07381c503b93fd62b584aa89af12cc26b4ff381ce07140ef4ff181ce01ba7f7c0fb026d07962b584ae83c3079405e81e09fdb1b0c61845a581da0c1a23dc081098a11ea2cfc5a50b3e1b627f5cd590a9635827f4c683044617627f3c4c11fcb102c22a4fe3898213927f0c4c108a93f7e075806e9fbb13042294fdb845a08640164fd98ae60e6c36c4fd78ae61b627eac2e5052d3f4e2b586d89fa317dc7dd45ab8b56196a7e7c6b31f9b1b847e5c8351f93212c4244fc78d161ad27e2c10b03053f0e34686b49f8313e427d802c9f7f3efc313822316c93efe10f8223154d3ef618983a1070d3eee0fb82e104993ee62ba84f10a99) (ReplayFast.packedGroup 6 0x1b142ee901712963a8414f8e0904d639ba88ac1ed00be1b143618cff185a44540b786ff01721e2c39a82f70e0e0f643bc83cf220b0cfc84742f3a222073484d82890d8a1b0c30f82f31bde33fc69585890a5e339a179c2892222187c3c882f31c5e1b1488242f3851244440e6909b21ba0efc15182f2a22b1cc43c080b902de0a42179c1ed00be187c16586c3051a1e043c186ff0e061e2c3bb908f067e0f3c1ec82f2a223073484d90dd0c720a241df82cb0f221b143618e1b1bc2017c80b910d1c86391c25d81bb0a9602e439887330e6a1bfc38187070f161f3c3bc9111046e0cfc1e7911387b20bda888c6c5202e390c25d86c3002a11d43188d06a21f0394884c04f013918e60e6909b05120efc16587910d8a405c31c82b11c36391c6f08e43097a01e4886805f1c8e1b0c0dd91090172426439a83d90e0e0f3c3bc833f0475443606880d901aa351485a8d7ea2130734723854b037601e402f909b053a442405c80d101b203546a28d7f21ae43ba884c29d00f2017c36187330e6a1c0c383875b0f9e1de411d8239067e004400a908507ae05d423780c50316121404280a31afd0ac603f82e3052e0ac487dd0c11253011487d4639839a426c14483bf05961e4431c894b0c3e437c6ef89291c5d437e03b805f03da1c2c67dc28d0eee2bb6422878292530a243c883bf039a18e44a5861f09760a0c03b82cb0d961b1433786670376152c4948cfb15da17ec15c826b04da437c05c87350e0e388c3bc870aa1bf03646a6494b80ee07343629017213637ac7148e9d037607b425e90c701a2036406a8d59216a362a410d0df0ef118e684d82cb221212ec30f863910421c1c3bc894b1c5e442e02f870a92971b144a58cff0e16152c6ef510985420a7c14e80770d8a405c84d82cb1b1637ac7148e091d3a017c385804f097a06ec3bb87790e061c1c3ad8735104202e431c80dd050e3a6c03d86c5202e426c6f580e5013a062c74e81bb02e603dc8458daa8b1b05bc2c68deea1fb43f469051079c52356438580d92025440e39888430e4944062d084e0856301fc17182970562430287dc0df00dd43ce06a82a705e943be03d80450139435e03786cb0d92011402381b29cc312fc73050b38e6a02e2158c07b039a1b0c171829707ae0ac41ac8276a13f079c14d470b83da08e21dfc79105120efc86b80d10e1642d470f81cd220638ec0f6909b1bc60344053807b05aa017c3618d4901b6396c84f82771cba013c85987030eee43cc11c833f0bb60f5c066852f08b142ce03d90fb0f061f3c2608e611cae187c2a5828d08e60a7424280a09cc301ec36290b28e17435c06880a9077e0a243c88e1f05aa017c6e281c7220638ec0f68e611a92433c8778de3046e03e43bd870b0e96052c0b08e511b420fac0d381dc9cc31e4414483bf038e440c7288e1f1c7607b487d82d500be1b2c337866704ea09a42fd8e610572177411c87790e0e208457e863921fb0a1c61550d7838e0efc03d87911c3e0a2488091031c76441c86b90fca20f1b1484d8de3202e395c30f8e5d220b152c67f510380f61b0c171829705620f4c1eb829b06e60074070806f04ed440603a80771bc638ec83c82e321ff009c14d50fda1f60b5402f80b90e6a1c1c3bc90ef21e7017c11b908f03ce38ec171829aa1df1b0c19f90eea1af433c86b43bf877e1b0c877c3cf07d639421dfc7910512071c8798e5b1c3e43048508e3b03da0b5402f833f046e1de4383873521de0efa87dc6c5097643e680b8e56877f360c03980ef1cba12f405c80d31a92130487b83bf019e00647ef50f781de43d62d081e2a1e7387c86090a11c7607b416a805f067e08dc3bc87070e6a360c03980d7096e02e40da90ef913e426c6f181bb1cb9426e03e909a913f37140df8e5c8f230a2436182e70f224304877889f036a0f4c1eb8373049239446c382a121e31b0c57e90f115fd229e5088a1b0c62284a44fc28921de1e4486090a105ce1b0c0e3908307a60f5c1af82491ca2361c1ec82a1001212c425b84bd113e033c0778ea4913f1b0c45388a10c62227a878c631160d002603b82a101aa0022877c7912182428417386c31c7a0d5c84650ed81e603e45788de0a1d7405c6f550e980ce000c0a550e78e4e1e36422878ca1cb020425f80cea1a72dfc55c828717a51e468698251038e1e4286cd0d90171438e419874898e71b0c6398c6b0c6231a2870c74921bf20cc39a50d98e6e40140a5479185ce0384869807b219a0a2436183d307ae033c1ec835f219e436414e90de8e1f1c3c3c850dfa1be43846f781bf1b7143860db81bb1ba9437e72890dd09620024260825321b5002616586c505e242643c5800900ba1bfc6e08781202e0a3430f8dcea1bb01d403b8de0a1b7037406c8d5ca1b307bc027807b0d9619cc338866f0cbe02848458337021a08bc7fe825508661742869c2e700f6433414486c3038e0f4c1eb83d906ae0d7c07080cf219e434c71e8dc91ca2379416881b700ea12c402e909901ba130473950d79bc606dc6e250d59bc206dc6e050d39ca2434c701508b80f6069c84550d3853e38f23a2c8430e89425603380b9212a1c62868c8230ebd43360fb829aa1970d5c1e74b09867e0f648084289851242e4732428996120a2436582ef05720b8c8418e7ea18f0b1c02f86c30172426439a83d90e0e)) (q (ReplayFast.packedGroup 6 0x453412882631a76377c6f1805b01b2423c1df8774a2bf377414f8de31bca457632f866f04e2174c8ad8b8f178e08148a0515b86e60dbc598820518c145661c1829d0cbe19bc361833f07660e844ab8c6f22b23794128826b04c60de46ef8de316ce285c1a282a11b7235cc0e2815701c2013c84580270142365c117811d0ba210dc66851598cbe19cc33786c31bba405414f8b671bc6081468d85d304e237921c1c38322af0ecc8a9c6c31a55453e10186c306fe0de46968b67064e1e6c3e190d390823f0a1c1d09b07060e7c339866722860e9c8a7820321a609441b58b8f22820dfc5ea83270d0e4542869d09b053a19cc33390d2a29f426c14e86730cce453c869c36521a5453e339914f06de40545c7514fa136450c32f866f229e2c5c5c7837f17aa1a1c8a9829f040a0a945e385d304e2360c8aac1c3219d454e19391518f361f0c42086b4a29f197c339866f0cce0dac1b9825f0ba618ac63051438cbe19cc33786670d862f5c1b2836b04a2097c2e9862b1a350c5e1c4838b062e0c4c18682850e7f1cfc8a1913f1a7637948a6c26f04d2378c14f8ddca2870a746f38d512286362406f819b21dd450e15282a11c0a0994729473f8d8a450c6f3807d2136372c0e18189219e03f46c48da701a6058439f509b8392426a39fd14900b60a7403387190e36210c42287750e7e423c712914b1b120a941508e05049e394a8a5c07d0d8a451c6d38121031606140c380bd003602728a3c07d0d8a451a8a4c07d0d8a00c40198d891b4e451e07e81a1030d450e361913d227e450c8a2c1c707a5450e6f2914186e60de458b513fa27a072c892907d2172394289ec2eb05ba0a8a892c1cb213619cc33386c305de0a8c175907d07ae44941b3513b86260ecc1c4508b81c2422a89cc6c305d644de26186489093212c4249064a26b1cfc422871aa267378430f8dea9fd73fac69d458d8962131c261858d213203747528e9b0a9637b2898c2ef054644be175912d8d8644ae2648648a2531b0c32451278986033a892c2490c89448e25c9110a243037c8774af181fa2bc288fc0cb0c9141f6361907ca22b0bbc151510d81ce077270ac30d1c29436e42187809aef436c6bb8d7ea20f1b1480b8e42a18f01fc171829705360a740f390c6a1fb20cc3bc50fb9b8236746a290f182c2052a876c0d901aa34ca86dc2a7054237ea86ac8330e39430636290171ab1418e02f9062a13b187c71442b180ba02e4870814e85471e4436282a30562444237fc0b90e620efe37f878b05ed0ac6362901705620a8c73742b180be0a8c14483bf05961e443378667056209ac13485fb0e223a842ee908305c6390c87e91069c2b0c9c383c1fb071118e642587a285630a8c1df879105121b2c3378667056217ec31c8e091c2a1c1c2ee82b91bf643f487846398c7209ea383c0810d8a1b0c171829b0056120c065907c8c731b1480b90c121f643c2158c63905460ac414483bf05961b1413a90171b9e38246ac81e901b200d48608707213a0bc41ec81c721ed427602f86c30f161bfc3ba8237067e4272383c0d900be0b2c3618e9b096e0bd43c5878f0dfe1c1c39887750e3a08e411b80670c6205144af80b8a1830a7414f90a11c8536f606c80d521b63984699463985460ac436286390e07405c6e746398f220efc15882a31b7a18e433386730d860f3c1b3833f05121b1402e901700ee0b2c33786671c5207b484787770e061e0c146829f1c1209ac2fd91151d4118e63888638a10b032c1eb46398c72390a6dec2a307d639bc388c6c5202d0a8e84283eb0e2236f40f682890c3e017c03c83bf05961b0c1e7833f211e1ddc381878305460a326ecd0610d6536f614483bf056201e425d8711210a36f46ec910d21824284876805f05961e443378667038e420c1f580bf03ba062c86a90cf033235fc6ce82a71bf609ac13485fb1c9635142ee81611421435603c90d51bc202e439987030eb605d488ec54b1c8d4436850910ca183428488e90c121a9447602f911b8596252a860d0a1039641e407e8d9d215e062c16590cf1afe00e4043878d8f1a1c9a6ecd0850e22017c14484bb00f20ac41df82cb0d960a748608dd9057209a46a280d9129606d486790d49bb30ac43c886389b7b4214388828905620efc3c88dbd0c7237026dec0790596187c0f68dd904ea09ac69c8dbd01b20a7c14691198f061e363c682f49bb319bc33385fb1bb244562ee8d20a10b0ac46e49085037e39da842c79105620bcc17180c50d86199c3398367079e0f640e390850e220a2425d8079077e0b2c71e80091b0e433c6f280f9222a39dc2a5911901b2421c6a6511983da017c86380b9053a0a7c3998e030e06013c3ad809d031605d288ac2890f220ac417982e31c7a187c38884bb00f20efc1658e7301ba44526bbc29f1aed445e0238ff08e231e443888e22a0c700cc033471185121e441df82b10c72386c30f8dbf0d961b0c1cf83eb079e0ddc1b787110bfa09d41358d43057237dc14f8b0316022b144be8aa50d0e0584719c30d0f2b418c35947118cde199c32f85fb1c6634846168d2916ca31cc2ff830d07be345c3dd85d30e22080c3ca83268c730b8c179c6c30ce6199c0e3908306ce0f5a158c79105621e4436282f30c72444680b8e28a12f2114393494ba12e0bd231cc2890f2218e41799111077e) (q (ReplayFast.packedGroup 6 0x1b140e18189030a433c013802901fa062c6c48da700e6035401c80870e4e1c9442288430e661e043a8829b019a0b0c17284831d1a3a0c25d80b90eeb06fc74347519b1201cc7298e3f058a0a340f681eb1c4a38141288e6889030a6c71f43a5a136163436586c50cde199c36186c7074a12043ba878507fe0dfc1bc81c303120614867802703b20af4160829b04a209ac10f82e50bf61d443d18b6717ae0c348a747a38ea20ecc5e947518d8a3fb46098c2f1836308461485790bfe3ab2240c58d0d9619cc333836b06ca0914866825106e60ae424043a58b1a1b2c339866707b212041d8836b06ca0914866913482370c546f383a502360ec61ec913f20fa3fb208dc285062a379c1d28775209a378c16486cb0d8e1e141ff811b1bc2437446782b91bbe09a40f68d3b051a03643c0900f05e1046e36386cb209a0c546f383a50f0a0ffc1bc811b1bc60b2414286c305060b841728ddf1be6017c4748b3112aa2d9c50b8bd7061a0ec41a2838d0f46212c3a88def097a426406c8164874b046c06480bf209a378c18a8de705920a143398667067e09146ef836306e60ddc1b783a505060b946f986c303c623a44508b3118dd23a66f98b311fd9228636183a716ce285c696830d071a1e8c4258793106a0ca47e3811d19d214cc66844818d862b1458183a7159d0e9602f8de121ba07b467d908e82370c546f3904d050a1b2c36388a11bbe046c1d283ff06e61202450cde70b1a1b2c36186c7219a233c4508ac516060e9c567837307fd228636588a0919f379c365877511430ae41288de48f0b44fc5f447758d86450456243a5850a41342c683150d961b1c118811b07b20ffc1b9837f07491636365807f00f60af445044818d8a1b0c0e281d31b7237bc1a28bd7177615e45e043a580be41346f183151bce0b2414286c50d860e942408bd7119e2eec84f877510861e2c17880d1019e16346364481874a41346f183151bce0b2414286cb0d860ecc1a28b031a5a36e40ab80270536378415c90df04d6087c6f885ff1a350e968268de3062a379c16482850d962b145be8c2f068a36e40ab80270536378415c90df04d6087c6f885ff1841046e6ef805f209a378c18a8de705920a1436586c522960e947f68c13158a23ac4748be907522df484f8de50efa1de41b7880b10662c8c4d9870d0f0a0a3c6f0829b0056079c0f882c101c207740d3809b1b2e12045fd811b022237ac2338016874b452c18a8ddf209a378c6f38285074a034406c81dd21ae34ea1d2d13f067e017c16486c311ee0e9c1d28957213e1df44058739229a255405c514d8d8612c4067864901de37cc25b8deca13f017c84f48f780be23dc178878f10661de484fd08f046e427c6f0514b862a07146ef8de70ce6199c6dc836b068a44fc5be4315a09a0c548988de2a2871de411b513584a20ae2846c3e91bc9413614290b9185a1b0c8268de7226a0e9c695504d985a19cc33386c32136423412b836b209a44fc17f914196060ecc55b513f8d8644fc1d083b318dd44fe3618bd7074e2e3a826c66f0cbe423413182710ba6426c339866704ae0dac7028e8b226a41342e18bc6a09b30b41778313209a0e2289ad13518d541361ee904d0f4544d617f8afea11b426c61686730cce1b0c1b2908d05fe2c0c89a8ab6a11b19cc3338365185a1b0c8468b8f18de44d61d98e68a11b19cc3338365185a1b0c73483a707422f5a83ec3a916f941e61278362850b0a146165015a0c20c9a636cdf316631b746f747b985221e1441987790e161cfe2ed8642876b07341b34315a27a072c892907d1ca10a16142913f062a379218bc6910afe1b8a18ac285227a420a142c3b5062a0c5c3d1884b0f720a14729873f04c638141ee915c8e7f0c547344285876a0c546f3909b1b960a741c18e3f050a0c5c3d1884b0f260a7c1508d89228e369c07a873f162f0c3419343b5862a0c5c3d1884b0f260a7419f8313076a2c5c1c18e3f16623894734825104ae381414f8e5296630cfc58b829d070638fc59882a522aa36225eace8309763a321c1c07d07052cc6734807d053a3814193826904c635447298b311b120a8471f81f105312cc606c91492136372c8a38da701ea0584831913522952c5e361913d077f072c1eb43b5867e0c543618de7227a423218ad15706290e0e14c8297004e032483c431587060e7c18b87a3109620d43c9829d0d9619cc33386c7062a2c5c1d383bf076a01f484d8365171e0ffc17e82971c790ed614e8de1076a01fc3ea4b1787060e7c14e86c312ae450c84d8de1076a1f560f38298877f197c33786c3077e0dcc1bb836f18de31b459886870d660c9c2fe82030ba6456a1dfc65f0cde1b0c5eb8b8f22820dfc1938bd50406081434386b3178e17f42e9431587060e7c3398667062a0efa18bc6730cce0c5c1cf8383071a0c5418983bf861a0ed484d9143074e0efc3ea825122820dac5c747d5a13601f4365865f0d8a19cc3338365162e0cdc0e180fd03110efe3398667077e450480a8365162d0efe365865f0ce62cc45c7836f06690ed614e86c50d86378403f8299052e007401581f103ee02fc06682c305b20b942418ddd1bbe378c6f98deb054e017c11b8079097635cc3be80a11016121439c87d508e2100c6f484a31bda037405c83b51a550e0e142838322b2454c1d3915f1bca) (ReplayFast.packedGroup 6 0x1de440588330e9a1ec40a783bb0afe16245f181d3176d12061a2857701f201d416981b500b6236424081e9046e1df43bc880b10661ce43a687b10172053c2c783ba91b339dc72e83f917c623645b6458d98ba0d0c0048345028219cc333839f06d615dc02d80d906961634757807505a61b0c4f48e47070a2e0c5b78b7c93d306d406580c901861b1414d829700560a74241909909763a722c6c05b05a60d1406c834b0aee01d40e181b50192030c1d8858d0dba12f48a5470da28202e22c6d091209a0a7414b457785a6070c0da80cb0192030c3618def213e1de441987b107761b743248df28903032436183b1070a1f4c24083f917c62e540b68579148a07445c544819c7a0ab470143b18d8a44445ba4009838627a46f38c5d028219cc333836b019215dc1a191431cd200241d8834b1d1910160648648876339a40e18de700ea12040a081b50192016c36282d5097a0ec486f840504721df4405873901721c440698e831b12152c6968c57080f187c71f44058bba09c474543b185aa016c06c86fe8013070c6f38075036a02f406480c300b6073c1fc90df01b20b1c1a58e8d097a426414e82971c7e002414f8d89221238121a5c0cb019244a21a1c141038603241d8834305e6379a1a1c0c902820ec42bb8c5d019619cc33386c313d20dac2c6848101f201d40da80cb00b61b141a18e8501b612d405c87330e6a211441987010eb61f3c3bc82390bb6405c741854b02ea062c1a5840108a90d2e05e80c300b6005c237802f0062121404f8d888687450c734834b0686120407c83d900b6101c11c877d10161c4474184b90a961012203c0cb01921b2432f86c30ce2176c3268e8d0bba3a2c7f385a10d7e07847fc83810262147a202c075036a016c39c870d0ec202e40ba80d9031645941ed80170f761014203882d908e20b432d5143890203e403a81b500b61b143619143046e1df440587390e9a053c80b8e830972152c05c8bbf01b615fc74285a1176d450e06580c90d86163616a858c93d3050406482f28aef0bcc74343b187b231740a081c3036a0324061805b0d9619cc33386c3073e0b4c1a2836b229a0ec42bb8def00ea27a472e80d9113a05846d88b6f17060e140b68e4714a20a6c14b81a703e20b025b7c1b5019603245b7823b0efa202c39c80b90c6e44a47574b6f819603243618b6e93d30d1416981b50196032402d86c311b22e0c4f4880b0efa08ec5b7c5db0c62193475749e981f201d402d87210ec205cc0c58e7703c2098c13885a11c223ab4752803508c6036c03548d980ea0b4c06480c300b60e140b68e4705360a5c69681e7053a364411b80d30062021c4f4877c8aef0d148a682d30386032c06486c30aee236436e83a70af237cc5bb864d0bd216846f88b6f08c637b246cc1c3036a0324061805b0d8623648a1858722da02e439a88330ef2427a8a1c6c311b2070c0da805b0d8a405c6f584b922da02e41588735002220cc8a1516d8386032c05e80db1bda45ae2d084e48aef45340da86c300ea03e488883a702da29440e889ab178a15d42bb82b100ca2e6a888c0f900ea06d43618b830b161624158899b00ca2dba62ec1410386032436286730cce377c179836b1c4a38bc62e911122d31b14361914d07420ea460c4c5d8192032c361916b22d12f8e36286c3171231741d98be2a2d738bc064814105e638940e18ddf0d8a1b0c36e916b1c360e1460c91118a9644428b5ce2f019205041798e250dba0b5c89181c31bbe01d40da80cb0186016c36286c305360a5c015829d090638a42a58c5d1c460fe470f80d9213145a63248e36a2c7016c8b143b7870a0eda8b3d0d50f1d459605e80c3005e00c401b8d8922ca3a02240c0c90186079c0f68480a2cb128c04f5163806a019a8b0ce4d055a38628afc05b2129457616782c51ca5428e02d90a2a2b7032c06486c309763abc8acc5f70c99455e30f8e9ca2ab00c40198d7b228e366a891c6c52245454e16b8e4ca29f405c741489d80b643a4405877d046e0044002889ca1d3016c390874d21d1422625e90889043208411d514d8d8a1b0c5df83a716e9452e05c83bb22831cdc41187b2a27f19246ed50a3a1461cc289acd2d1ae11c0e36284b90e05437e72983451b89433636182dd077d432e39c828b0f13202c3c4507d839a0d8a3e9cdff1c7601fc3e9504da09a37ca156c1f1055941361c28e4c8f9320cc3e4500f83e20af26cbc2d91c3534b603d82af052d346e16f864899f7440c05c4ce98e6602e2668ce3b070a394a636c6c3219530be03f88f6985325541f042ad80fe0ab414c4c21979e0ecc6924c1ba1aa1ca25fdc38505152fa627885750a9d2f5e3618bc183962eee16e83d296cf01dc1454b4783960daa598c3a707b92c8e36582c1057e2c0e16c829a8f4b211c3d24a7790461e1a51dc7e10f6e1cba50bc78913d3202c39649b380f6038c159910892af42e46f149558f461ef247bc1f705c20a6a474c8cf13262d1c08c8a3a919f233c08b811d14ed233e4f4811f12e12286405870c907313b483a47158e2a1faa3fcc4e70b311fd634386b28fcb211c3fc47a3907620e23c2c73901711e066f3909b1b951d4684d8de4862b1fd440a8850850b211c3f24185861a0ca208dc285209a0c540c2811a8b1b192474643a584ea3a2a0c2c58d074a426c6e5805d1ca6)))) (q (q (ReplayFast.packedGroup 6 0x454a47ac0b90e72202c412863c877745d43dc854b1d4642240dd80750012016c7208e4305a20eec47a8e8322ca02e43998735108a20cc3c18779230245ba8b2c0d922c923d672186c3070a1b7447a90f581de033a1ddc7b90a963a8c7208e4305a242240dd807500b643d405c80d91cae42e41dd8e82a1eb1ee42a58ea31c82390c168917500121b0c39a88330ef243d474183d7067e45ec8c08e28a1eb1cdc41187b301823a8c16881bb070a1b741dc83d921e939063dc854b1d4642240dd807522fa39048bf517d81b2034c72b8d2d1b1545d63dc854b22fa460c7219175230b44f47415183a11201d40dd8e9b01b6016c16180b90e72202c4128ea305c60b647418e570dba18ec313894aa2fb152c74d80db0f723a8c84481bb00ea016c8be917f1c860b4405c87330e6a211441987830ef245bc8968e83230342e43c8516f85a200243618e2922de3a0c1eb833f22f545be71481ed05a201d41c2916f051545fe02d807f11ee0a6c714802b03ce0b542bbc577090145f62a58e9b01b61ee47519089037601d4004805b0d86390472182d101721cd4419877922ea45041eb833f22f638a41ab8e6ea2f7016c84751758a9644b61dd8ea29c83031c3dc854b1d4642240dd80750012016c36188f7053638a401381e705aa02e439a88330ef208dc19f815707ae454c1a28e828f731b1480b91751c8201d402d86c31d3a44b4261917b05860b7c17482eb05ca39747178e871c8e03640f681b922fa11ac3dc517d898645c602d86c322e145ee89f912da2ea3a7403a805b0d863a9406d84b3225a033416182e905d60b947178e871c8e07b40dc9170a2f30fa473b40ad80b623dc14d8e2f03e20b4c0568e10a2eb44b42a581bb1c8201d4362901722e945de06c80d31b0545d617282e905be0b0c066805b1c86395c71480d903da1b0c32185db0902162c61a51738fb613528b8c73f090145be3138290a2cb42e472b50918d9601fc14b829b019e07c48484e618a420562720c16f1c8245941758e611d0d45967308e87210639da89fc4c322513906720913f05d6450289fd13f1c82152c74182eb210639ba730c0750d860e14723807f11ee0b94730829b1c5e3a740f382d322ca45b689b8ea4a2cb016c36180db096612042ed84c90c99450e2638648a27f131c89450dd85d61922852c0e1019d39062a5816f00ea1b0c1c2911d00fe23dc172829b03ce398489b8e40a12303941604e6180fe0b9414d802b0d8a131c2414e4180b61b0c74d8e290992036c25a82d30c9a372e2ed848098af130c402c6c305ca1922056c0b9006a4292004c6c30192032c0e18c5701a6036c0048d731bda398432490908013032c06486c5038e1c448a19129015a00247438e9d1d5e0e141a14009815a450c38881c70d8a1b0c4028c131832002436e913e80131b0c8a186c5100a306406480cb18ae036c8948eab001230242bf85a1181d00260da81c3001230bc86e9143038a071c05680c90196315c89491590eba20cc3a48ddb01f2016c3628521029a01945f94805838e032c62b80db015a0e146e58e84815b032406580092252450c0e38c2f0d8a1b0c71f8e471c9a1b740568c8908a6116420585ef1c82118472540ad8192032c0048c57225230bc72681c71c7e391c36e81c51b8203e48a180ad036a016c36286c30a4216544028c89106601943a4814ca287032c62b80db0e22450c6e58e9aa287152c62b80db1d4a3fb60658dcb817a45aa62bc009019603243628dcb202e315c8484dcb8386002461790dd036a032c064805b1fda07140e3914b228602e439988450eb61e0c3e78c570d8a405c8b291591b9603e40bc83851d06187c7458473002a18b414651599bb6456474651658d8a1b0c71f91071c8e39348adc6dd0c2e340a8acc0f9070a05e26e5cdcb1b9e11b474551578dba455a39dc73b01713fb60e18009185e43740da80cb0192016c36281c72282452c88e914301721ccc422875b0f061f3c1a59017229a0e141478e9d0dba18647f6428f870a187c236828ea2a737542a58dcea29b3abc2a590a6a297452c16782d118ae3a328a5cc2f1c7e315c6fd51359bf644d28a1c0cb01921b14894908922b61ec28a0c6c51d0e405c2a58e82a23b4474883513f8c3e3a0a89ace3f05a23a32888c6dd0779442605c90a58e62210c38c806aa13f14742a25091801230bc0e18ff9823644cc6f94e8b8c3e11d26fdc2cf22a5317686a87de851f0a3c316847098af1b0c8ac446d859e0e14009801502f211b41484c318c2e441a5cac73101712dbe8ae82c91c7d27a636284b921d5236636284b9229d1f4e3e982d505ae38923e9ce3705a63a323d8d0171d3916362728e448763187c1d843bb8d861b741c2861918610d0e30f8c128013071400481c3036a0324061805b1b7236fc6ea807506861c0c1dd8dc1053600ac1a58ddb05aa163424080d901a644d46e2458d819615de2ed84548903429411c43bb8012032c06486c3227e00246ea81c31b72032436286c30e22373c2a5861f1a061b741798dca87630a3431684728687032406181e703da0a6c6e040098ce6199c0a08c5d068600241cf834506d615dc2c6848101a60d1446c80f9068a0b4c06580c90186016c36183b1070a0eec11d82370bb6079c0f4864d05361f4c6fd8e4d1afe1b744d981cf17290eee0da86c50efa) (ReplayFast.packedGroup 6 0x122485c846c891342e44108085091223d46188e869a07101c7414c31985e2f560b583438d8a391c7579017070a0d0c74e448980ea016c410808505b6452c05c8733108a1f3c617816b0d8a2f542448821010a0b6c617816b02d2002436286c301da033c47289370dba41325eac8211d1a0212482c48b1209208685c846d010a30bc264913502d601d402d86c501721ccc42287cf1042122671f8289202e3a0c30f848908e520860428c2f099244d403a805b017205ac3628e990b1a391c3b7c3851829163661786c50d861b7460c8d03070a30c2236c1b903763a1a042d0b901090ec641080b8815b0b3484740858d8a021405684b11a36405c5ea40ad810a3a1c05680851d0a03c4712816b00ea002402d86c5037611b468d87d3051202e439988450f061f3c80b8e83080e033c16c8e3f03da0ec2203c6c500fe101c496446d815a0214104c4c11d09021604286c50412422475784bb0f6108262588d1a810b02b40b580090d8a1b0c1048d1b010a38bc7168e370dba03c460c8937019e0e146cb4085837201d402d80ad0412346c3e980b90e6e208c403816b0d8a1b0c80b808508da0e146099157183111b6004846d1d4a391c0788e1088db06e40b580090d8a1b0c36e89370b26165c07680cf05b21632042c1b900ea016c05c8733108a1f3c3c1875b02d61b147558d2d214e03c41c281ed08da11bc472817705161214042818b053a028c6ca4209837202b40b5807500b61b1436180c7019a13243e980b90e62210c39287190ede13047528eab0dba30641c28e4522c20ab414d82970062383400e802703ce0a748b18209010e0c9408b818b026a36ba8c6c61b1825456e42287ce9c2301fc16c80ce8aef020423f40ad82d601d402d86c5015a46147088e871c4a06ec80b8e831a361f4c14480b90e6621143e7857722b5461636284b509661ec2708c0ad02d6002436286c31a361f4c7088e2f1c6e1b7460c8937070a386c8c0c2d922fb03b40674e118d8a405c03a81b900b602e439988450f9e05ac3618e1122fa46041c28c19230a06e403a816b0e6621143ad838502f203cc0049159230714bc0ac51818e6e208c4038733108a1f3c0dc816b00ea460c696517d80ea06e402d8577880200542bb4e118d8a405c39988450f9e1d6c0dc816b00ea1b0c708917d070a30640bb818b230246167459186a30300248c08e7ea2fb1b1480b8733108a1f3c0b580750d8634b48c2917ca30303b48c0518b80b602e439888430e3201ac0028480a31303b40ef40ad82d601d402d86c5018e033425880ad1d0e06ec80b84c91d061f4c14480b90e621ccc42188450e4a1e0c3e7915b000e00548c483b11c7d462614782971b120a74245808aa2b73a2c2378e3f09160a3c6c440ad896205ac03a805b0d8a1b0c0dc84c90fa602e43998737108a208c3e78807202e02b474c915b23060e147458c19230f1b7474e518389961b2436286c322fa1b742c984cf08de32ac883828f095545f674e8e4708de0a3c2458d90a2b7016c0b584c9096201d40dc87d301723a640048733108a1d6c39b8823100e1b1480b915b0e6a20cc3bc8401002600540bc838522fa148422b85db047145f60dc84b1019a031c0b891831baa391c14d852f22f93a6639988450f061d6c0dc8075214e34b42368e98a2b71b143618e2f1c52456c71b40ad8d8a405c39988450f9e05ac3618e111d3202b48c2c6dd191102b60dc84b1019a031c0b5807501593a6639988450f9e1d6c0dc84b10182031c0b58075214e34b42378385090a121c24581771d3236540c58051013d02b60568e9d1d16391a8c1c6dd0b29384639888430e3238428c0c3f903b945fe36e8d06a2fb009c0ac517b817243840a651798d8643728bac6c522df0204241516585b6033a8b0cd8f051e3912896ce4d051e3652747c45f09a5346e3618d1a91eb1b0c47a4e8d85b644a2720c6431b97016c6e54171837201d40b84e1180b6001c0354d2d8e6a20cc3bc8e4d00fe23dc71b839f0fa6002402d916105b207a414d8237004e0cfc1a281571bb523d617486488f730d1444e446785920b4c70f417181f20d14158416b8d8a405c3dc81711d5e3a740b580d901a639746c890b91d0e0a3c723861f070a30b2147c2d91a5905ae0b88e9d02d63a1c3dc81710546002436182dd22f20f4a0b5c7b902e23abc25d807500b606e416b80b90e6621143ad87830f9e05ac617828f1c8d05ae3dc81711d5e12ec03a81b900b60b5c05c8733108a1e0c717816b1c8e187c1c281ed052105ae0b887b91d5e12ec03a81b900b60b5c05c816b1cba01fc16b894b053a0a640f882a91c2105ae03f8733108a1c0439888430e4a05c403a805b05b234b414b829b1b220a740f380310466021c233816b002d1ece19f83d6877302041dc43bb881a038c25743b9897e03c4067428985123a320b8c6c5202e05c2119c031011505c62a583bb230a152c0b88e430f7244b20b8c3bb058602fc06287b90a963a8c84481bb00ea002402d82e311ee0b647418e291cae1b7406c80b90e661cdc42288230eb61ecc0b883bd07720cfc1a283d922a607740ab818b01e605ca0b8c7b9211201d40dd83bb0586016c2a582d91cae036405c8733108a1c0406288f71c523a8c1718e830dba03348ba817111ea176c7f38e8f006e116422a85210802005c119852f0562)) (q (ReplayFast.packedGroup 6 0x458474c8ea48157021406d80d901a205ac00486c5016a130c68d820922ee394c03d8385019e0ba470f80ab16ea02dc86f40ab801202d42618d1b010a036c06c82091ca60e140b580d122ee01ec06782e91c3e02a4055807500b619cc333833f06c6423c1b987b10ef902d604280db01a6036406880091cb6363c16f807b014713240674085810a02d415180b5014612c48bc40b5814605ac36286c3080e02d48448583070a304c60c86371d5d160e05180b521123a1a05ac0a3016a05de17486c30962192205ac0a3016a236474340b58b061b140b58407070a163405180091c5e02d45ba83451baa02de297815c816b0e140b58e2f016a02dc03a800900b619cc333833f06c6423c1b9877d10161d840bb80ef031607722c1c711080e0e140b586c50d8630640518583181e163c60484b92246021400486cb0d8e1f3c5ba873f068a0ffc0ec83790e06295c4d88b2102ae045c07d8daa8f9f19cc333852f06d51ec640581dd0ec2062c0bb476f85422b022c6c0a30b1a1b1480b8e9b09723a9239fd16917c5101e051840721123abc25d84898d8a1ec2203c0a3080e441c25c8e46880f12c440242099cb638ec17290908147021405182a30d86028c175858d041244dc3b78e2c8413122410482c500121b0c05182eb07ae0cfc2c6807500b6423c3be880b0e7202e40dd916c841312242c680a305d644e400486c307ae0cfc1e983d900b6391403f88f721420a6c716829d03ce0b1c80840a389121634042816b00ea016c362846d041230bc5b780b90e6621143ad87830f9e1cfc49689371d0a0a2480b8e83080e187c7458473002600542428175051a062c14e82a11b1203940514937870a1b1460a492d8e7e0824617816b0d8a1b0c7268e3f22fe0d0a39fc58d08da01d402d8489010a08246178b6f01721ccc42287830eb624b449b873f1d0924de174858d02d601d4362838511ca05e40bb801101ee062c145829d05420a7c89f8daf1b1e383447a805301820272496cc2f1c8a1cfe26188f484131634236848902d601d402d86c517aa1f4c05c87310e661cd4421884510661e2c3ad87cf0ef2082439f8e851c4a0a2480b8e830e163a2c2ed84031fce3a0239fc16b0fa61b141c28c130e221cfc84e8e368e7f11b403a816b070a05e407986c50d863064004805b211e1c2c19f907f02ae4562104c58d08da01d402d8bd50fa602e439b8823100e1ccc42287cf010a05ac00486c50e7e3a141048e251c7e405c8488e83017e24b47f38e81080611bc242845909c214842cb85911d0d24b605c8733108a1f3c2ed8d7b09011cfe2c6846d00ea016c5ea87d301721cdc4118807010a05ac004873f1c6e386c71684c11c5e424436e892d0b251cfe2c6846d00ea016c5ea87d301721cc4421878b091205ac36286c31bee24dc39f8d03019a176c7328d0720ff1b1431891571825399689a8458926f2f542c6808502d6002436286c305da393485383430dba24dc87a4df79c8a3aac68185db1041340e03f80b90e62210c3c583b109020cfc0f3916905320a74178473f80fe1cfc2444cd183ce0a6414e894a8e7f0a6c39f829697ab11b404280750d861324668915d1bee340c5ea8e249a0701d402d80b90e6621143c1875b099212240b586c5070a23940bc81770022062c145829d05420a7c8b88d029bef16342368075010a33448ae84c90d862f547164cd1899233444028e3e99a3334423684c909120b2440291071c3601d402d80b90e6621143e784c902d61b0c3248643017e372c6bdc4e3002a41fa681cd7b221e37da668c4890b1a38b47228e8505a601fc172829b052e06e439fc1e7053a452a244c08509120a8c244858d010a44e472d44898b1a021472d807500b6394c0dc873f1cca0b5c05c87371046201c2608e531cca06e40b580091cba122436e8e3b0b264244496c597017e3f8a39fc58d010a396c261816b0d8a1cfc4028e3b19a246322c6d1850b191f561c2834516e91cfe36290f88b1b021439f82a30e7e05ac2c6846d0e7e1f4c681816b00ea016c8c782891c4a24b4410807f0bb6252c240829d0fa9463e39f87d300ea016c05c873110861e2c681816b0d8a1b0c6838c1522af0e9c17b51358a4214bc0b88dda8b1b30bc2c6892d8d8a0a2471f901712591636617873f02d605a436283430b1a44d28a5c07500b602e439a88330ef205ac84c8237067e45a289ad04d1829390636286c322fd340e042873f02d61b143618e531cca45fc72e4cfd81721ce4405882518631b7431e473fa25e1cfc3b7c4c911e91cfe2368c31099201d4361873f1c4a20141638bd51c7d1cfe61882c902d61b143b786c30992190c32482e50e7e17a42318e4a9863021403a86c31ca606e4264880511ea38ec70f846717ab07b4720473f80ea1b0c70d873f231524b6741861f19fd208636286c31a0e33fc3188cfc8913394c74c8e64810b05ac00486c50d86021461782db091212c48c29129211220841448ea501e2033c49b8637125920868448bd4891342e4244808505b630bc0b58009214e44a46818c31104244d2681ce85051203c41dc8d03019d208636283851d32239441051358d8a1b0c7268e3f1c8a1b740788937019d429e2648d971d1a08241a18e998d8a1b0c1c286dd18313a3626484c11d55365e2608e449a5b02e48ad87329043033c0788eaa8913) (q (ReplayFast.packedGroup 6 0x38a22c6c26f1cd1160e49484aa88ff19cc333836b00121b146a18d391aa23fac3ea43b984120b7c339866706d6002436486c51a8a38fc7218e1b1b8203a41a284c9019e01ec46888cd095611a446340a9815216347fc83bb0a5e0ee2203c2fd019d0bce1798156877700243628d511ab235a41c2861f1fd6304a1dcc6730cce0574179c26f06c505de3c180091a8635440f683850c360a4205ac7371046201c72380091a8a390c72684bb1bc238fc36e854b0b26165c86b8ff2815300246a2826f1c79021669d826f1bc9002605a80a9224a021405a840700120b9c36183d706be227c1dc40a9816a0eec042c177010a02d415180b50d860bac8a14085810a05dc05a80a9054502ce4118742815302d484d82eb05e502160bb83b9015202cc05a80850012016c3618ddf1bc611fc03f90a105c60a6c14e83d307ae079c584447f816a1b0c2c182eb22550ee638880b50772101c3c8912f0169101e85c80b48777002436182e707ae0d5c0428de4877302d433986670776101c84d83b917ae43341f48366880f036405a808512ad0eee05a83bb0586101c84d82f2880f02d400486c305860f4c0428ddf058e42346f143bb816a0eec89e909b05e602d21ddc177010a378c6f58ddf077612e46f743bb810a37ac03c80b50012016c36180b9218e1cd42c18de110660bac3bc910507ad05de05a8085001219cc33386c305ba0f4c1eb83e90ea20d9a05ac6c50776453c04283bb0f02379c362807d0012062407e8da702c202d41dc9149023601e42038e25185e38fc0b5861f051205dc3ba915e880f02141dd87810eea02d41dd8e53010a1e046f386c500fa00240c480fd1b4e05841dc90630e32210c39882c700f2016c05c84b91d0d0eee3629017010a046c1dd847f185e160c84d892d077611fc61785830d8a01f4004818901fa02d41dc909b1bf6016c2038dcf1b56390c019816100ee428c05c90891d39101e1dd847f185e160c362807d0012062407e80b50772426c6fd805b00f2101c3a480b8880f021408d8c2f0906016c39888430e3218dc30f84071b3918de39888430e32016c2038db688ff021405580b507761f4c38586c500fa00240c480fd0772426c31b83bb0fa602d4385873908fe1d2625c84bb1d5d11fe1c180790d8a01f4004818901fa03cc1dc909b00b602e439a88330e921d2c03c847e8e97016c6e28da111b2387a39cc6c500fa00240c480fd01e6426c3a587b08e1702146f985831bc637ac6ef8079097602ac06c807f010a016c05c87310e6a210c419878b0ef21c2c6dc834519a208da385c0d900fe1c2c0138299053a0bd2385c0092305120e47b8dda88ff0a7402d894a8777132447a83bb016a132439c807d213600241dc86c5031203f489482e508ce016c23f8e1b22aa36fc6cd8e2f00ee0584891909488ff02d4264873900fa426c00483b90d8a062407e912905ca119c23f88050e16120a402c6c30c851c2e0f6807700b6176c6e5870b09721df46ea8db110160d140b090e888ff367423f8dc08e7302146f58085100a1c0e6f0861b023518de71484839b9e36ac23fc34502c222721ddc08501550ee600490cf22ed05ae8ae8b6f1c7502d6042811b0d8a16340b58289016a187c8a740b582d602d416c8e3e82d7163400486c90d8a05ac3818c2f05b618dc1dc85830996020423f848307764592381c6c5202e16343e9816b001219cc3338739213618dc1b587028f63016c6ed8e4d1c6e06f41a290ab13611c0e16c909b010a1b0c05587030e9612247148dcf0dba0d145ed474b8d8a01f4004818901fa03cc84d80850236016c03c84bb0c3e386c6ce8dc102c20d140a5874b10461cdc05c80d3219e35fa381c08501561b1403e8009031203f4079909b00b6393475789b100ee42243a588230e6e1c0c05c47398012160c03f91808e07034c3d84583810a3fe20b5c08502361b14381816b185e3a346cb861f202e130474d43b9810a046c0048ded1be60ee4899416b810a1c0c05580cd018e163400486c50fa61ce484d8189004e03cc07e829b202e05ac26085828e7313046f64703819a031c2c6808500121b140558bd5185e37ec49b909b0312009c07e87030bb630bc6fd80850156036c258811b00b617bc5f1807701721cc439c884310161c644128c090c3e30c42444c0981b6016c6ed8db71d6600cc0b0846300d12f8e3618e4d1c8e392c36e846319352f5604280ab0b1a1f4c06d80cd018e002436289372136062401380f301fa0a6c80b816b8962021408d805b02d601dc05c873510661d244d8861f1c52373c46c8daa9363016c6ed8db711b238da0b5c4b1019a031c02d806102d6386c6e08079068a02e487090fa926f036c25880cd018e021408d805b0d8a37cc80b91331bd60ab4147829700f237746b9829d017200d42459103011524b60de8ddb1b9e23de30f8dc091b30d1487847cf81721cc442191728f63433c6ca47038ce6199c126825706c918de03e917c8b1b1b0c16f912a8b07021400480d301b6363c8678dec880f00cc0b080668413130c68d40b5810a00243628de71c7e01f405a416b810a00243628deb1c8602d687f8188815706f40e08dd5213637ba042c009010a034406c80db015602d48bb8e5b00f60a8c1759126816b42e4055c08501b202ac06d816b01a602d426080d122d502d672d8e851d56) (ReplayFast.packedGroup 6 0x7141a580750012073c07081dd03c6062c0d385971a6a164c07b880d02ea1edc3b141cf8d8a1b0c49a83b721da02fc05c81e30e6e165c41188070b2502d604280a905da02dc179847f016a073c72340b5810a02a405b82f30ce6199c2a58e9906861cfc70d80b5038a0daa23fc0091a8a3fac74c8d6085db39742e8854b05da0d0a179c467037201d400486730cce35a471b8eaf01ce017c844854b06861cfc134833f06d638640e28ff703d2078c0c582370b2e1df44058761101205d42c880f31cc102de054808500121b2c33786670d861b1c1ff80b71ab238a47518e9d0dba09d40bbc5fb1d42177469240b78d8e021436583ff01520024337866702ee0bcc05b8d431c5e0d2e13a85fb069502de179866f0cce1b0c05b827506e617ec1a58ead0bba308461540b786e618dc0e280b68777035484c434b8a962082179c2ed07b2119c0dc807500121b146b48e371d5e09a402f90890a960bcc6ca804506e62ef41a28ddb038a00246b4807f02ae009c14c829d21263f7c75542f39c320354153847e85db01fc0048d4901ce09a4176801d008a2c8c14c42ed801201bc6a441778d8e021436583ff001217440bb80b51a86386c0e7c2f3210e0d2a0bbc6c7010a1b2c1ff80a90ce6199c05e81c5039e0dac0bb863704d20ae487740b5810a02a42e88735097602d4070807b0152021417680cf0e720eec84382f28e7300246a284c105e502d602f80850ba202a423381b900ea00240bb834b1afe351406a80e7016a02e239ac0090d961b146b48e4d209a3abc134854b05723864381c29f158117460048d491c761cd4179447f9c6e017c84c423980be08e21dbc07f0d9642ec14b40a9810a1b2c054807f05ca0a5c14d81f1058203841db80a2880b09d473743b781520b94361911e81531b0c054828f819610120bbc08502ee0d2c23f8735051d05de36582bd0ce6199c1b580090d8a351471d8e1b1c8e37042a5834506862acc1348d768153021423381b900ea02a47148e4300be07b41c28177001224a46ac428b81ba12d405c41779c86395c36586c50d860af46c582a101aa2b041458acb0f06211439980b90b163a72054c08501521c0c39a834b210e03bc042846700ea00246a1847f1fd6017c0f6834302ee21143bb87af076e441439f43b780f60e140dc80750012197c33783d9076e0cfc0ab8027003603cc0bc875f10461e1c145829d053e028469f84a304d60de42e8822e86970e140428467037201d436586c5057a1ce41a582a101aa2b0444a8ac50a9611ac71780b903da432a39cc0090d8a3fac3b78d328e6b0e1436280090d96352472e854b068609a415c8dff15820a948438d828e0703bc23381b90012351471d8e1b1c8e017c25c854b068642d40048d4501de01d46bf80d501721cc43998843108a1c943ad87030e1716840ef470381aa01d40c5817504d2000c6bb808689071cdc05c40a9810a02a4179c929051f1b2c36486c5057a12ac147838506960bcc72d8ea50542152c560434b8d960af43628d831b22152c5608d7704d20d0e36586730cce1b1c1b183ff0e7d0bce362848b157e2fe4150854b1cb90a3e36582bd0d8a19cc33386c31c7635fc7238e450a96122c56c8bf9195635dc1d9826906c62e7a054c467037201d40048d431aba35146a4805f01ba12cc1c281ed01721ccc422875b0f060a2c14e82a1053e34cc69f807b009e422c0708d35013a03dc0c58172810b002404280c3019202f406581b50152379c6f58d3b1bbe01e402f82d305e63fe46f982ad051e0a5c14d84bb1bba35cc14e801d00760d0c1dc80d71fbe37b21a1c4850916138c6f642f38196346a054c2f3015200246ac826f1cdd02a6339866701520dac1a58085036a0324061866f06860a0c156828f052e0a6c14e802b090618dc13985fb1fc118de00486c50d86350c69c8d691fd635841a28636890701d43378667090609cc2fd873486871c0c1c283430e710d2e1a5808489131b145be8b7508d22dc2179c0090b1902a60e280858152002404240a98e8600240548d5105121c2c8a08820815301d43a180a900fe0b6414b829d051e0ab414186730cce1b0c0dc87510eea0bcc1b5870b04e61cd47508e291d4612242ee86dd1a491cd636484ab0e6a1de43a5874910411d2e361874b17a618c45ed47799c6e0d143bc470b8cde199c38547798d8a3aac896914d09162e7a3bac009090635623a8c0f10982033a179c0a900fe0b64179829a890700246b484bb1a86017c241474b8d8a2ee45e6846917451d0e05484c905b244a239ac6c909561b1436191531ba635c42458bf919560ecc5cf42f3804e19cc33382f2890700246a18d5d1a7e34cc169803b0916035c1dcccfb011502a600480a907723fe439a858d0ce6199c1b586c3070a120c7148dcf1d460d148c38b8289070e14339866706d61b143a1874b1826120c30f83451c6d1d2e3a4874286871d241a1873f1d320fe473f47498a96454c1a28e2e8e870e1439cc6c516ea2df42a5861f1d5d16362c68d508e6b0ee47fc86730cce02a41b58e3f0e07386c6e08e4d068a1c0a385c2730bf51c0e36286c31c8e447431bc6dd177d0ee61dc87031bd50ee605483b90992082416f86730cce0dac36486c508fe03a4067807b095618dc74191411d0a24146c446378d8a0e1446288e511d623748a98469068a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a3ecc7d902b11f8606a82c7007607a415382370eee432484b878b010e0bc40c583d91fed1f66356836286d314bc229436186c219b41b4438383820e0a005c0790015120602f84808763017c1d847d78826400a3eac07717f51f4e06d8e8e8f9b01e4745417185a605c23e5c573203908ce039823280d7016c035406780b6019a036c05b00d901a602d806882e701d40b9423780be08da045c07301150a3603b828c82eb01d40ba417980ea05e2043c073010d11c603c8470847b017c11e423b80be08ea0a7c05d029d053602e814c829701740a5446f80f211ba239c07908e502260398088852301dc148447580f211d23e3c83b105d1f1641d87f28f4320ec3d04767908e1d9a382c8330e091dce41987728e8320cc3a047c390862e5237ec8430df91f06421881e8f6f210c3e647b58f861f023d6c7c30f591e6e3e1879a8edb1f0c3b647578f861d5a3d8c81510251ebe40a87fe8f0f20543f5476b902a1daa3c1c82910391e0641488168efb20a43ec470990961c22204c84b08111de63db88268eeb1edc40d47718f6e20323b7c7b70fc11d7e3db87ca8eb7202c4124759901620623a5c823100d1c0642287008e9321143e34743908a1dc232dc8310cb51c26415865a88131f1420440178e12005a382c705002d1c0638080168dfb1bf400b40ad80be02b239fc0f900ba42f239cc07f20511cde03f901e8e6b19f4812473380a6406a398c0eb1fc5029603d80a4814301ec05045d38cfe174a19cc68306710cee341833a88fb020423e429b80fe0a6a14ac07f05290a5e03f8296853301fc14c46ed8d861bb2375c6c30dd51b9e36186e68dcb1b0c37246e98d861ba22acc6c50ab1156e362855a8abb1b142ae45578d8a155a04fc07b013d027603d809c8bb319fc2ec45d58cfe17522ebc67f0bad147e340851e866f1a0c19b433d8d060cf219ac68306691b0633e86c08e4f01f47e2418380fa060a0c0c07d0301061e03e81868abf1b142af40b788ca02da38ec00921811c362098ffa8e07012c7f8465f8012357231bc0091ab117460048d548b1b00246a4458b801235122c3c0091a85160e0048d3e8913002469c447f801234ca235c0091a75119e0048d64880b1c74419878f05ed0ee60e28156874b0e5c15c434380ea0d0a1c1c3830562053c2c5874d02d60ef21c1c5890b0e1c341de434b8b4207821a1c17905220bb653b875e831303bc271416b90161ed205cc7b70fad02de85c808481571c94054c8430eb102161768e6f010a0bb47344085810a070c8578199219e01e40b486730cce426c176836502361b1c05486cb07fe02e439f846b08d202ac617816b1b9201740de80b704a635dc7018da51b0e00fc06a83b8816f02a41768e50815702140b486730cce426c176836502361b1c05486cb07fe02e4362807d0386062400d90cf0d9202ac05b8fdf09550bb60548085213600241768d591d06395c6e7825d04d2119c02e8e291c120d140f482370efa202c39681c3219e42bc6c5818b00e60354153803b010d0bb603e86c505da070c0738189003601ba179c01711421df2176c0091aa202e603c81c3215e06640c590cf213600246a48d3921da34cc69a82c900ba06f401c82ed010e1c9c422873301710bb6004829d05420e0c6a240b9817212e46b040a9801202a412b82591a9902a6042909b001219cc333836b0b1a426c0b4811b0386433c03e86c50312009c58180a9039e006c104c0ed00dd02a61fc826f015102de05b873e815702ac6e441cf80123532054c73f00121b246a18d591a7235141a284690c3e02a46b48209095502de23480a881570d1471140a9816e2e12042c009010a02a469d825d1bc902a604280090152021461786cb0156073c176825d04a60ae473783850d8a394473b854b15820a7c70142ed839e0e140558085185e002414582ed04a23532176c0091a921b2c3628d3f05721c0a145c0091fd5073e0428c2f0012351412e8e3c8157021412c80aa816b071406740ab8012095c6a640a99aa209747344085815237ac03c80851bce37bc0558df30dba02d46f280091a76197c33786c304d20a2c1448ddd1be2174c6f485c51a3d02d66f986dd1bd6002469d811b0d921b0c72084690b0632ea055cde7016a37946ef8de3098637bc4f480ab001234ec23382691bba073c06a89291ae5073e0f4805f0d8612044a585db053e0bb432640b59bde27a46f380ab1bbe017c2338de3001234ec3618ded01ba073c6f282691bba07a424080b50bb6032432242ed85ca3782145c00904ea34ea0e7cde70156378c02f8def05161cc4421878b01ba444a0bbc07f1fa902a604280a91d0605dc712807508da3a1c25c854b1cd200246a8865f0cde09a40e782891d02175c62b8e051ca600246a886cb0d8a38fc15c829f15d617141d2428980963f7a0e7ce53001235441348e0503d20b1c02f86c31d0a037424085db039e0b9432241cf9ca603747028e3f053e252a0bbc0091aa23a1c2a5817704ea39a20bbc2890cde199c2fd8820816f1b0c24483a7175102d607390d703b902a60548009016a35647518e9d0dba10147518e290cde199c3618176816b02dc054808500120bcc17680b5039e35841a182751ced0d0e717866f0cce1b0c2fd8ead0bba31cc61583a71a49073e25d8467037219cc33786670a961b741a1873f06d6) (ReplayFast.packedGroup 6 0x23ee47b839f11f628dc85d8bbd16fe15846e08169071128de47b839f18b215846e0816907122faa47dc8f70ffe0bac1cf8a3718d223ec31f8beb071205b46a28a64946f23dc3ff82eb21760f1c5e788d50c7e26460ed80ce92db264451b896d023a29d251bc117023e279a4c8c991146e04645a250c78d461b92860c4f5217b1ab433d500b8df2402a7eac6510ca63f5285dc6a707863a9285cc4fd1b7e155a85ac1c71c0942be1bf909aa1570c74095833aa14f0e6c04d82bca14b0ea41ef50a39ed23dc430f8f78a13b1a7484dc6f70d8142468488ea2a12701ec03f8229057d424603d807f05fe423e10d82baa11b086c19e50899efe3c541508f86a10f18c47a3507f80f63fd2831c11920b541361c88334a0970a9c783503582923d0a74cc0c70176020403d8e988cb7196c3c3850aa05315cc255502582da0e2280fc56110fd407641b905f0309406e08e9013a2a20ca2808c21f0575400e185811706513fee1d98fce9d5b15840ef48b1906e417c58b487f810201f42ad48758bfa174a432c4ed0a19216e040807d0ac63ab242bc85710ea216c08f886490eb046408b88b090af215c43a811d10fd3fe634c903c9fe71e643c3905a9fd713b408e8fd58a1a3f161948eb38f361fb2757c07b00fe0af2756c4f70ab93aae03d807f057d3a9637986e89d3b0e5c74e4ea3929e189c4514ea185fe0af249fc93f0c46253a74ec21b057d3a6e81a884e9b171a0c6c546fd83da1bf274cc4e50955153e2bc854e9d1f020403e84fd0ab91fae346831306521fac1a74e8d8042030c0ab47c78f8e213a0ffc64f0caa148a0fec1fd03fe19ea745c80f0b313a1e03b82c50f093a1623e916f1d0715946e04e8185a607048594e6f8d1e1b82732c0ed1cc3071c0674e5d9e5a117c7944e5b8992116272bc4c109c5386e0e38e1a9ca7071c16e8e5187de0f32726c04900dd392e3028c949c8f180c2ff8c909093212441a4e458916121c77a4805838e20140f14e439a923f0a720c4c90dc938fe07780e11df138ee20b86e50be211526f7c3eb067e19b46f74e378c3e0a32717c03109160222716c54b08dd285e1508a1696cf014c09d4a17810e285c5b34e298bee0932712c6f50db137be0e383cd1bde02fc0f14e1f836e03e40b94e1b85ba0f3270ccc5d09a9383640587289837306c0434e098c3e18ea702c07f05c6033a6ffc0d900cd37ee3dd83de9bef01748bd4df380ae00b26f7c3cd079e0bac6f6c6f10dc937ae2db8de98d5619ea6f3c3030726024c15e4dbf898a36fa6f1c31907320cda6f0c1cb05c60f326efc5330881377681787bc9bb706ac36c4dd5862e21462cc87b110a1374e10d83349b9f1bdc36c4dcb8ad21b626e2c6871071370627e8558827f03f40c04139827e006c09c4dbf88261152224c09b058110fe21f801f089136e6028849d081a11026dbc6690ba536c633b85d69b5f15e42cc4dab89d60a142854da789ee147a6d0c3a707153676114833a9b3710dc28f4d978d5a0d926cac57f0b3136461c882230679363e18583a9069d362e1c886d89b130c6419c4d8787220cda6c1c4370bad35fe3d3902f030935ee3f387a69aef16d401645518af215426b9c07500f2315c6b8c4ed1ad3412c3fd4d6585c60f4a6b0cd5506513576097851e9ab316d42d9802c9aab194c35a4d5189ee155a6a6c67f0db135264aa83de9a8b075c0e880ce9a8704c419d4d3f85d6191a69dc76b1a73047c0ca4d35873e0f7a699c6390ec9346e186838c9a0707c414a4cfb85fe0ffa668c07500e6064a655c7a30d6931ce263864698af13b42a943bf85c60efa618c6a50dd9308603c84bb0f85306603d90a4981f1b5c2534c098816114a5fdc051013d2f8e2bb916f081a07925ebc7450e492f5601b80d908c201aa022c045013d2efe08183b8977313f42ab4ba38392040c0c04b9f818202fc3244b95821206025b7c1bd068a052a591c4fd0ac2155a584c0fd038606640c04ac1830242b40858556851b0a7c0f5828c903f06ac0d4881e856b2b0484581a7009a0ad415981e1118e1a042cf4b038b3a207a575c1c703c52b660d686d88beb17c42fa867a958b16ec33d4ac187ee0fe4076908b034e0134159809f118e15bc3408936957f15c436c4ab385ba0c1a53bc6a70dc927a620b84150cf526c61cc833492af0d1407a80ad15e6052a49bc3fd07ee1b6249ac6690d8124b618c8334920b102c2978fdc91ef1a9447ac6f10dd123ae018845f092601a460d808887d30fa41e64827859a07b403b805f216643f441348dd8192077246cc0d30062019a468c56f0db123361c281b902e5231e09b813f01fe0cd2462c057088122860ac802908a5227e2078444906320c40904895861a0e1a425c4930111211e07081dc908b130427042b7856e1b621f6c3ed0db1210e2058440907700ac2214833858e1774809823890631d1439e482f85d6192a415c127042200b240dc81b079920a6205845a904f08dc19f83cc85db05cc1768290904b07d4117482389923f92410c6830cfa0e0240fc5a30db120761e783cd0d4a206e17586e49033071c0ee428d858a44641464817809e038415b8815835a0272409c027020a0cdc117480d87b20f32405d0d500cd202620584448b5716ac03348078f6a0f7a207c411081e19ea402c3cd079e0bac3ffc6f10fe71a9437247eb8f3a)) (q (ReplayFast.packedGroup 6 0x33324bbc11f023a25da8efc63116c547768928836a3b7140433d503989da315c81c850aa3b3047c08e89668f9f03743e751d787c225543594c478c46311a8eac1191071474e32e86d8a0eb13ac83a5073a0e614426e7c67d1b9d474606481e283f7346c0fd8b16a39f16b431886209bab15fc1d38dd4a39b0bfc16051cb900e1fb28e4c60f0ba5471e3118d1ca0eb1a2c83a51c580ae12ba897d12f1f85470e11585d69e5f3c9c79986dd1e5d47060e180cea37f10ec25751bd843e17628ddc21f0ba5285610f82c0941b28343118a14a37346bc63551b78c46337a8dac0bf017a0a6c0138180a3671a6c37451b1a3562a5a8d7c62318c546b618082c0a357188c54751a98c4633228d3cb630c622daa8d2d0530a19468e5af862316c9264616489909c7714b471d482b844220aa409c0fb10253a0602f8e8092af06f44ab419f8386067a8a5c03b229529d60dd8a74a1831a048604e4b8bfe392a425c0d71095399616e8e6491d7035c47547d5859e1f523e6c4bb0f9946062599180a23315cc88c51a1838a0562714c2e91c51467e1d490469b230de46c8423381a608ca875c0750d8a01e4875519d8d8a061c01490ad019645bc0e5808495d31bcc5745093872e424a8cdc07500ee346a8ccc0bf01820a54015847ca32f184c1bf873495d30f0c574481581c220528cac67906cd20161f58804a327014c09e4e479a4e345c3148cb49a4f18943118cae99271a5434586911a4d323e6498e47191d306e0188c1a81bf07a41698236808b037c0225191808e3fba8c7c4f70ab1463633d840f230f16e4016518588163f728c0c403090e11ba86bc5e918d11ce60fb87389837034c60d8066885b010c22e85c5085929de1e98a7707993ab61cb90d6833f067c75681829bff00cc6ff464583de0932321c643019a19128bfc04b00dd45ee0ef900b03b945e600f8452a2ef1ca43b9820aa2e715bc28f51718336027a8b6c4ed0a1545768ae883e8e2f1c5c36f515584e245528b4c33f1bc1458633f900aa2bb1ec42cd51598552082a0a5c1bf0295455e1f583cca2ab098c2e947b9837a1ee2055c0410155454e81391518cea147a8a7c5450a8645362b784f50a3d452e153808aa29316c4813474f8b221dc43a7514183d208da001c0d9058e1f0c6fb87190006019a89fd083010944e60f68480a2170b34885484990921fd289bc68d226b376481f40b7816e18da899d151030944be41b905f207d44b61428510a2571ac43848834a25316c42e950e18d0643823dcc2d30f71449682f832aa24700c484a511f9c1a022238ac7152045194e32c86530a45366e27a856f1b35447634386dea233026c257511183d2432a832c3a720c9407680e86b6a21f1c4c0c247358d361cd2883c03700d210b43a4871aa20b117c0b08f3ea2071a841ba909aa1ff04742884235a2c61c6411a87c2a1f7459c17a50f9873e0daa87ac23d15e6053a7a1ced51e86058479750f18752411c877c3dd21db1ed442950e9a0be0ca2870c3991fad437e2b386d8a1af08a46d8cdb10669433e08e905aa1970b1c2405045a08a0f7a055c0d7037606342a5884b01562ee2836c1e905aa08e2812cffd08a931a6264845497d7032c06081e2977303dc0c6817495d31a9c3734991870a0a845748173000600444c84ae98ec243443c4872b0faa00140434a758a9605e250bc1c105ae44424c8c2c5142d253e0db80f9029d248602e81bf0f09245620d867a91df06f40a747af8aca11dc5dc46519a921ada246c6890d1a194449088f70ffe0e7c175848d0f5e14cc61588ef17d6300c31f8d4514b626d408c83df0a1a1f9c3de49098c4a2e9a445cbfd0c4a30b23d7d0bb16fd1236344888b1a42248447b868d0ffe222c5e983cb14ea0e7c32986510c7e33fc4848a9702da0e243d387ab0fce1ebc2a9846511ee1ffc175894f019e19442998ccf091a32d426e8c68891b1234285490991ee1ffc175863f129e351247dccb50c5a2bfa445c92111ee1ffc17586890d1a222c5e788d50c7e071c4c883cc9117222c2b4856b0ada23ec6fd48a38c4a32ca445c92111ee0f2c1e186270ffe1a2444580c1098618fc2638afd0c4a0774659809b1fe9222e490853311ee0f2c329839f0c4e29d43ff82eb0de21b0c3288ae920da0064012807b114624c448a8625121212b420e84450cfe1b64285839b0fc6222c31c9024a0db248447b87ff05d629d41e58ae90a6641b46fd8d4511f537ee3128ca091f7248486588f7073e1a2434686530ca2433408c8dfb0a1a35ec47d50cb8c4a27826fdd0cb1bf543363128a70a1971944142850d0c4a0464538506d8b4231a660c8ff495d302042bb80cf09ba30645f14a75924223dc3ff82eb0c5e0e7c34686530ca2193c2b08e8f1b822c8c29981690396119426383890f4e1ea43d287e70f061eec53a86270c4218941418ae9078616841ef8c4915a23104067850b012641b2574c3cd15722e9c6f380ce94eb1a3453a8c6b21762f4a53ac9211a6a23da51bc4c7083611f2490c6f10d121a2c3468685176a24846718a3719ae1ba437283c9079618fc0678ce70ac21a2c357862715d2188c3128cdf194a137404984af086e150251bc6890d16338c3468bb514ea0f241e589210de21a14372863f146d29d634288f4946f033c6738625194a137467385470c4e2ba40498be31fe9) (q (ReplayFast.packedGroup 6 0x4c6c996534985b617ea9a3c127066d4d162059334a6870d9c9a0c1070cf54cfe05f80bd07a54cf635691daa677174c33b8334a673174c33b85b30b6a0cec99bc12700594cd618d831d00594cbe1cc8435265d4cc618f93308c9b02fc060864ca66713f49865331864200b27e6c6871f991c5e34387168007017c001532f82624ca2996cbed07662e4a995c4cf0b354ca6855833b063600b2993c13106794c963568501064219ea991c4f10b124162990c09b205126e61d089b893e327c44fd858913e5280e50189f98aea27e298fc3230cf54c765f083b3170d4c6e1d483a717014c6664d84cf19754c5e3d0884ea62b1a849884e258ada3892989c0ff020219ea988c32106c54c3e2b984aca61b159c2ab530b861a0c2c5bb530991621fd2983c5050ab133963448ce4a60b2c341d98b1ca607140c23e52eb80424baa980c6a90bf54bfe5c789c30292314a97ec6870d1633b297dc6870d1a2f6a97cc5ff16c54bde2058456a5eb09fc72682788c03180469145258d221492979cbd10d614bc637c8d8aa5df4b6419a52ed87520f72975c01902764a6a974cb05040a2da2973c25506cd4b9687686e0a5c7201c90052e189ba136c06751878d5219ec87cc5b7230d14963f78fc909e2162429286e3028243e296fc4310a3d4b763488149233e0c5618a8524a5b71aa48c652d98422088401652d789fe37aa630c62718c1346657d86271a312bfe315862315fd4b563db8724960318ac3118b00a237037488d52598d1a4962969c429084e31da686cd0d1a254b46185811d0651214642886e2a5030dfc9404ca3884e328a939d2730c4e188c57c52cf8af215fc66b52cda33e410c48a49f18af215fc4f852cb884e45b2964c3df1bbb377419452c7a0be1d4a962c10f0a213f1608e8fc4a5870c2c7f552c1823a49427e6cfcd0d694afe17286f30dd54af6083815aa57713fc33d52b9825a08b419d52b78d821a7c29e52b580a206ca815c4f10aea40aa959c613215d490e08e9242a047108c81152b189fa4a225d2c11d10c92bde2d885d495632ac43168625156d2ac65d2862715612a9657b8aa4814306cc07080a0a55f00740158440a55b012c13d4de98cfe16c46f4454f89da153a955cccf0c4e2b8a8dfc573012e46fa954c573003e025c21d921ea54f45bc25552a581de41ba5e8c6870d1a1a245e852a382b20d82950c5b50426175a94fc4c719594a7605d80c303c54a6e03e807b036508062da8200a53306cc07081e2a43f487c256529785b20a5294ac4372527103423e52918d0e404a56fc2510d8123ee47d86250c4e2b7a947ccff0c4e2bba5a0cd290c4e2c12570cae116814a363138ab8a5171aac12485b10c1e17ea82ac4e90cb24152877d0ef0dc14a262fd92878992114a942d201075243ba82ad0550a3d4a0e30886c0a503184484e527f8d5e2a5c9208d28a4fb1a8c8c6527b8c261cd293cc117065549de206847a995b1bbc65652759a2e181464b52739a2e18ac57f5061a0c20caa924c04d0139282641b905f24922824315897d956e400c4be4a09978e400c5044acf8c562b3a938c11723cd49be35585b90cf549ae2b7926aa4db01bc140526b812e10e425752698b6a084c2e951dd8d6a080c8ee52678d5219ea932c6251741498e2b184f700ae4986029851ea4bf0bbc1f0506f8ae641ba92ec11d0a19496e02b8444a4b30c2c416905ca4af04748fa525581c20272929c119133149467e28510a49f15fc36f524d8d420dd41b145df8c061ad441e87810bbd1a5e18586970e1135de2d686310bbd2a662ec85d3087635da517ca990c4e28ba925c6ab06cd47be27591ef207d491e3119246a49328ac3158a8ca46f48dc7e152478c5628aa514c6230c4e28a2922c083032d490e7e290ce996f0ddc3604cad8d361b92052c04f0149245618583268833106448a4ae18c4a189c5704af78c4e18945504add898e033a56dcadb15ee18ac3148adc95ef2bdc3168cac96832c043168cb695b71894311862715b52a96552862d1681490608f91f4a47f013c04f4c9f8c4a188c64f523b85de0ae28facfd523e9479e1d491e6a0a7106c2dd450fa0a6143a5aed23b16ba18a45a0523d8826131423e523b8c4a188c59f4e6f8c6239ba403c80710a548e610f82b8a46f0c2c80a52359a66466a919c623127948c636186a50cf548be25f84e4a45b0614194830b16f148ae17f922980de09ea8e6c39323992df635b883720be0614194830b16f9489e8ee86b4a44b04a40165223a3be3f3a830d0610d6d48863028b3aa43f45bc25f84ae89cf166427386b09abb15bc21c8d5c99571e9c3438caaa43b0dcc1b0521b8726373a90cc0fd0269485e64b86231921471e8e38d28a42b0e8472152138dde46ca908c3a91c85483e0138029053603348b7520d83960f4a905c1691a354826014801f027533c63188cf0a40f188c68f52058736026c50a52038d0e20e2712c67d1c4930a661486b49073047441c52018d260ea437051ff883645ba863c6f1218d47f637986e4a25716b4344912aa3f70e9c3fa9037112947e60c290610fe947de0e48103030547d635a91f3906e417c14291a4a3e3196428651ef9d6614328f6c0ef09c947ae10191e9a02a1ada8f3c713207d46f630991bca3cb18348a44a1585fe28528f1ce5d1d7132563188c949a1b18c468651e18c62) (ReplayFast.packedGroup 6 0x524627681190a193ef67e190371f793a7603d807f1d39523e2b784372705523610191c8a33f15b49cb50a5a14a467aa45c08100f612aaa43c95d004a008400c8023204a521c05d80c32502078aa44c07b00fe1b4415f4f1b854a0a8478d5487818e00944ae853708a552160b08f269bbb0c346ee5483818a030c1e65481818602ec0ee547f818a02ec183547d853e3bbaa3dcee90b8a3bd2a3cc4a911f551de28e84449d4301ec03f8ea307263a8267dc39319f551d631c93cc9287254c3118942a8e736fc7f084aaa8e300ac0148322a2a315bc21b91511b0551be15f8e11058151b62818556a38710f48e1546b857e038c04f54698b6a085c6c152e5874e4b949a541138622044c194546781ce3932a2ec45f28b9267e118827692c726144cf811f12c5519633e86810a814be697c8b5ea8c703d40df814ca8c3036c06c8e58a8bf45942fd4dd98d1a376448a542189360394a1047e19cbe384c6c987e11c61517674a80572895398e16a82c71cc5516e0f49459858e08e2a2bc26b1a95111e24e8446a8ab128c5fd5453a12e0222a28c24d04ed4ece06d93b2a89f07c49f753998d1a4e62a26c04b1011512e33f8681101151263028cc8940729ec08e8a3e93e327c45018a068dff037437f54478d560daa91dc37f19f50f761d08fbd07ba0a0c91d4abf8d020e6c55f5445821e407241dc01d1075510e06c9162a883039c0ef533da67a00b265bc6a1196d50fe35286e8a87b1afc84f42f185e2458a9e0c6810d8a4f0218ac691062a1b8aa1dd175081a02121c3c3b306260e1aa1cc0fd02021562a1bc5710a3d2fce1b7892c97e31a0c19b86cb0cf511a61438bf108d22fcaa1ac0d300d550ce3748642a8630b9414d542f89821162a16c24904f150ae37993890dd143b632c8526a14b43b4852517780760a9c8bb914aa85300c4043542781f20532a12c0f902e9508e0fe8294a5271264949516783fa1cda178d16705e1508625f84e2a83f4674235541d806201a2a0dc623192d4a4e25f9292a82f006ca0b541986260e22780c07700ea3c0237fc2cb0dfd505e0148442a82b176c0f48238a8271264271475f8ebe1cbaa08c0e7038a078aa07c5b10c1a174a94cc1c525313e0e0818f82a81b011c09d540b81ce078aa04c4c50826116aa03c5dd20da1dfc3ba8608a39316c48e4540580ba017c1a85403925209daa00c5610ab14ffe07d815aa7fb07340ae50e9823a43a287dc0d921f601aa9fdc4b309a947768ee85d8a7f3015c117493586fa088c9fc83350da224d42e953f98cee174a9fbc1190a214da60988de28f8f1f1c37148038d064da22c8c59102ea430c40153f187224fc29fac39104464fc29f9c36d20ad4fc61b6892ca7df015c9aa47158e2a414274dc6931d36411a9f6c1c303012b660d78ad8a7d7070c60c53e981ba1352858c1c72161442602d9108a7cf17bc7f253e580fe0b8406743f387e60f9c36c53e3a7aa1eea8c7c563231d4f8637993df872a1a0455f4ff39fe606129eec39f0dd11fe63fc8fc6a7b71a4474d8316a7b30c3494853d78d5e150a9eac7a527994f4e357853ea7a3047c81f53cf86164e4a9e6c30d0711148e2758522a79705a489d53c98ace373a9e3c7a5070d41ae3fc906aa78b047c28853c3861a1c229e0c5630db14efe04f82c0a77b45442eb53bb83fa0a6a179c1e905e6037a50ac39314294c3e04d930ea5730e6495c514b81aa452a8d9c6ef23654ee62b08dc0a60f159c98353b781f646829dad017010908d602f8234870701741c150d980ba43626edc3951bb54ece22f803700d13f16867830d1f8946ce34d86e505d646ca9d8c39b1c494ebe10f9128a75b011c0374dd3872e374a9d5c6a30c821b9a9d4c11f03094e9e1cb86d8a74b0154220505d8d1641729d1c8f5038e206a9d0c2eb07994e7e834939da06206129cdc1db27114e666a486b2a72f1bc436186d8a72b0c349c9c11720254e4623b8556a71f1bc43618dcaa71b13b408c938b8a1a40ec8345389878e0f140674ddd9bba4d2a9c3cd290c4a32e217dc2c1057e0bec14d53858af2411a9c1c07b010212b22aec07d010215729c0cdbf1fc2129a9bfc15306cd4df61b2825106d54cf6998933ca6f710dc81353798d56092494453778b6610d4813499181aa26429bac5d90ba616cc22053738cee19a41b2499b874e266a997c43d265d4dc62da82170ba54dbe05f91d0a6db070c83b536b80aa04ea9a6c32120ed4aee9a68c7499cb1ab495d4c93992633927edc22d1fb54da618c8deaa5b713d496d5131a26216329b3c437095d4d9621a936389f2147a8edc29f1129412e35491da9ef7071c99f81e29ebf3dec8258f5ea6c33e247ca86dd1f314d560409354955b0ea41d38aaca6bf0e9c1c4535d87422c6a958c66b25614d6e980870ca60f05fc983535985b20a5a85ec4fd21793e0e0e481589ec73e0c78682a71ec54d5e02b9026909700f4425429983e20a629aac40d005911ee23d85b3081a175a9a9c0f502994d46171829aa2eb45d4042534f8a3e14cc335867909f63f040f7882d86ce0d8c389c1cd02b10c9e38983268a931e94416854907113f6e1cc8fda82f705ec0e2810c9b1f1a4c6c7534d986e0e845ee534b874e0f7a3ecc7d906c14d1e2828567261a156423e817f1ff905f60be85589fb73f6c99a9346a65b1aac998867aa637)))) (q (q (ReplayFast.packedGroup 6 0x116c77b83430206041c014947a88b70d0c014845308b61b6c23a8eff097600840588343019e03448be8eeb00be040c7738075059a148477d81bb0a96120c3a5859488b702c43bf8ef308b6054c1eb445b88ea3bfc25d802101620d0c06780d10efe3bcc8be8eeb02063b9c166802908b6176c77d807503761ecc1d84475804202c41a180cf01a245f477581031dce041c1668029004e3bec0dd947b1dee12e414d8eed1066176c3234343a2fa3bac53a87791dda07b4258877f1de6017c0818ee700ea041c0a082cd01e602c426284c91df6157c77b8eff0376152c30f87850e7612041a18827215202e42ee80ad08ea3bf46c8861316a61fac6804a758efe3bcc05894ad1df2181c75a80d91dde0fbc87b4475896200a400d847508e6100c24284431de91dfe0818ee701e6009c8c5944b21a229d4263877f1df529d68c58107020a35b46b585f50c8e462a3bfcef714ea0e143bf547ba2de11f42b28558a897462c0818ee7037201d4166917d1dd6017ca25848309621dec01386470bb6442c3bf544b804202c406894ad019e130c77c518b804202c48c5940781a252b406784c11df1462e8c5852f0052115a8c5c5db1dfe040c77381b922fa3bac166802705363bb4a528832a2fb512c0838105004e35b46b5824d20db17cc2fc867a8eff0a6c77642cd859a1dfc77f82cb20d91dfe26482cd058617dc32342cd9dd60b3477682c30ef3009c14d45858bba0b5411c877f0ede1de42c25127804e02c440685db224e090c77551279fda008c058912700ee01e47768ef705b213148be512785aa12dca5681e709013fb60df8efa839312dc16b90b2816b0b7c89340b19df6072475a80b51fda3be4a56949d1dd606d406580bd096a39340378ee9003e012c22a8ef50bb61174058911128f5072605a8fed1df2032c22f84631dea3bf47f285e9280e3bfa05acfed1df2528405a40b19fda3be4a56949d1dd6032c03c807501623bdc77384130392072c7728ef3047a148422940b59fda3be4a5694b3293a3bac0da80b50386071c75a8ee71de601d4169918aa95b036ca5654b38bb652cc75a80cb017a1154a5bc01f00dd52ce2ed81b5019652cc22a8dbf08163bdc77a8079296d52cea4e94b31dd552de01b9108a96b0d1406f54b385a6071c779549d836a181c0e181c71d6a3b9c77d8ef3280e01d477f8ef104be095c1288efd1dde3ba406c82c9006a527477c94b3221212e477b85f71b7d52ce2308ef50bee3f9aa4ec463293952c606c94ad8c0e3ad2a54c2cb05ed527625a9108a8f7527477e5407a94a52a477e805b038a070c0e38ee51dce3bec779947b1de23bac1389407295952be2b4851ea95b0b5c36e8075036a032c39d81710ef2148431e94ab8bb61162a54c1b5019602f4a548eeb05aa17740e28ee50386071c7738ef300ea0d141d880db28f952a6a3d81c51dc951f68b58ef8a8f7071ca3d420b84163ad2a3dc20b28f601d40e18ee6a8f73ad477982d7036a3bc412b825f04a23bbc77e8ee91df6036401a84bd0dba2484884875b08c2118c31e8ef51df2176c7f3540781b23bba836ceef17cb095c778458585aa12c426084c50c7a3bec77c8ef708c6036c5f2858509b12af606d91088eeb12cc20184708c0f02d4105c25d1de102d655e8efd01ce3bac3038703016a3fc47268eed003e00bc774947b03da31a42ed910b0eee1d0c778820b04de51f2303c7031dfe3bd455e8efd1dd6177407394671dd251eca03906d08ba1dfc77c87750982168430384e10d5e453aa03cee928f6501a85ac2711de12f9e230874d88aa102c77a40b58992039c03f90b505ca3bcc06780b505a6070c7728ee7068a52a43a690a922822f9aa54c94f0a423fc400f928686d33bfc25b80dd0bb60b0c066852106d23b9402e81bd047a3bac1708eed1d0e1d6c31e86dd1df508f60de805d068a43d485982b121fa004411e50f5801a003c87a4369889e0da2a53c07703da432a579c23d15e6253aa52c4bd1df5528e772835f1de552661629498a68304149a0480d82ae3b92178c2c5053e20341784be797ce3ba2a50c4b51df537ce2078df2a93f00d4a4d549d84e63bbaa4dc0db00d5526614f82f4a8970d6c778513986ae3bc2419c07722710a5e2ee92bb00ee003c776883305c60a7414b52bb858e017c240894b03ce07b414e87371dd92f9e1348ef097cb01e4259918a971b121491e4ad384a23bc2565c25f1de12af613a8ef0957735fc9e64aaf866a415c0298136955b2f2c63283a1184d2a8e5518b8d07662f9a551c3a9074e2de2513c52d0a5619ea4e4c9c9155e2af41d98ad293932ab455d83a1159526e64cd89b9139126ae32282809337266c4d54a1fa6364aea4f7cb8b07662f924bdcc4b14ce047c59a497992ee27ba4b0c96112f2289c08e8a1e92f3045c08c8aa292c325ec4b0811f12f105f62b3817ca7f715cc253444780a219fc34084468fbb121c929861f0fba456c238413d80aa04f2223c40d088d494e24393fa9c13072c0864a418b4215124cec05128950b461688e089337266c4ce497792ee494c5204d6989da35a42a64b77874e0ea45bb549782c2255aa4ac0eb27592ebe5d78c0707423132a43c01d005611129d7c4f524cd4a6e098929a920324fc4808ea29293092413f49019202521c2fe8603275e252294dc3990ae24a6aa49c2232391) (ReplayFast.packedGroup 6 0x304146806a8523028c14882d181da3bba148c17100f23bdc03b8eed014638fc05180d10c0e3ad422f82910e421c8c387876f09aa0bd4242829d23310a4630381831d6905c61eb8ee5037a028c06886071d6a016c3e18719052205c40c18ef4852338fc051417187ae3b940de86071d6a028c06880c1017608ec6b68d6b1de20d541ae81711dd200d4884828d88c61eca0b8c1ef1be505be19f83d71dca3bcc0de80a301a203043038eb51c7e05bc0b88c091de905c601b818308be442438c800f219208da0b7c0a307ae3b9477980d1047602c42908171047a3b9c2ed818120ee159c85c40a38146057e1eb828c814705bc77c83e90146057c77582c70c0e3ad4a58823b01620a4477682d11dea00dc22f818322121c6403c800f21923bdc11b84c5067e38143f58ef285a3102c1488eed00fe05bc77c80a301620b4422a8e05019e114c77982e506d10b461f480a302be3baca5884c51dee01e416884570bb6161495d8ef285a3028c0af8eeb058e52c43038eb500b60fa42628ef700f2252c14e80cd05223bb46b68d6b0a5614b4a11429182de3be41f480a302be3bac16386071d6a52c402d80b100ee07b44198e872166176c3c4875b21aa060c77a840b1b7e31a422a8ef71dfe033430f86ff052218ec1ec83a7104e3bca0c1c03708be526a0b7c73b0982181c75a80a302be3baca5880b1068613647028eed02de176c7f38ef5006e060c3e890d521fa019c17080ac830713040b785db08aa100423a8ef71dfe02c41a184d91c0a3bb430f83e9047635b46b587cd08e2151c24288451df606ec773859f033a060a0b7c4751dee3bfc26080b1068613647028eed0c3e057c77581ed07d2028c163823b22161ddc576915b0522138c24284730a8e05bc16843438146057c77582c7296211d477b86071d6a016c1a18efe8b0b0fa4051815f1dd60b1ca58823b016222841d844d99de6070477d44759b7e176c0af80a308ea3bcc1f48eeb058e52c43868521047a14bc7724475882613041f480a302be3baca5880b11c0a3bb47ee8dbf0bb6529c297828c87d312c477d84b528f90f5e11d80b123050b8619f823b0162051440642cd897e504a146cfed1dc9057e565815f01460a3477c82e11dda52c43038eb51dfa118c1eb82471dd236fc16643d7806a01ac390870f29310a360af82e11dda0ba477f80a32962181c75a8acb1dfa2b4c774828d2932187c3c78ef721aa4a4c5ea8ef4859b07bc05186071d6a057c16180cd018a08ec77b82cd17aa3bd402b820b881600b20afc0b102be3be48728ef71df6057c77c80a3047602c439d8eff04160b2ca5886071d6a016c1a1cc210f1602c4165911321ed082e3e781bf1019057e05182ef01622b2c77e8901019e082c3038eb51dfa028ca58823b016217dc26284511dfe3bec77b82490486057c3bc81bf1dc9028e0518eee84970f5c80584e481470fa43bf824b120202c42ee80a31dfd092e5a98eff120202c41258eeb0b0a38440678eed06860b7403b910b1de643f4a528e811df5092e23a8b531dfe2404058916509620b6c480823b01621d4422684511df213640178ffd0496449a26cc6071d6a0b6c48080b10ea23be423194ad29361c8439187590ede182c26c86af0b2e150a23ac77f16a63bfc05885851c223bb41a1910b21921c643038eb517ce181c75a847500d516163038eb50b0a07b477682ad03d23ba25a9c9010162028e16f80a294eb102c2098ef51dee117492948a1867e1fae1a2880c84173bbca5884c9098a3bfc77b820b03de07dc7748e371dd9082e2628ef71df6132477f94b1047609343e7820b0ef3118c3bc47cf837e0704a51477980b601e416584b10f9e4424722802f08163ff239dc0ef098645aa270c5cf04ed0fe620590d687d342d477e43d789c615ac2724343a9623bbca568ef901623bc41fc90f685a341dc77342cd81624f9477687210e1e1c643e0805b1202033c8b282e905ce3bbc77f8ef3296212ec61094a9075a0b4205ac0f1016908ee1a18ee500ba0b346b68d6b047613842ed873b07d23bac2fb8eff0ef23b9c03a81b70fd61e14387875b07ae3bcc5f28eef29520ea431e43d789c20fa477585f7048e17e411d833f01620f5a3f5c4e107d23bac12380210162501a1ebc3cd23fa0f5a3bcc109021641b21f4c3431dca3fb41a18ee504760d1477982cd09c2176c39d87eb067e02c4778877907d23bba3bcc2cd29621cec27085db10663bb41a18ee504760d1477987790fd70b741718eef1dda52c4419473b84760cfc1a18ee5004e02c4a528ef11dfe38a477583451de60bac8ab44e18052138422a406da00a1c7c03644e184760cfc1a18ee50052009c06680c1049a3bac1a28ef31de2201422b423b86863b9416680f30052138425884c509823bec77b8ef9037e01e4a5682b10a42115c2708efb06863b9425881bf09823be4a5680f3059a131477b80790562017439d876f0f0a1d6c85484c91dfe030400d85db00de3ad43f58efd0bde08ec77547eb88c613642bf863c89c31fac77c80b11ada35ac7788e3f0b4243dc27081df07ea0fec7eb47eb9df652b401484550bb6114c280852106863b9416680f31ada35ac0df84b5056201d487a8ee71dd6042483647b3a7ce3bf23bfcbe51dd51d361a2823686870d0c06680b10a5e228223ac0370e99116e2a3916e8687)) (q (ReplayFast.packedGroup 6 0xc7c9374c8388164d8a0c4c4c1031131ee63d8c890afe320a3a7c74f26a53be63869185095526ae4d5827e9def03848b84ef580a6413a779c1b7284d3bc6150942887e30144206849d08850f961f283f10db11e3606a878d010d3bbe335919499fb070467e47798cd219dc33787789ddb04bc09490f89dd74d2c4aa90509dd30e847304ee79aba4892741c1691d051e863d0834c9dcb4a7c32344d98292136275ac1491d013a1e0f894309d030ecc18993da9cc30c4c7fc4e4b8ad64e5a722c70d094d38fe2d88d829c5b10749624e298492487256fc69d0b621834a078adf2511384633f8fd29c0b072c8564df391ee028c3ff4def823241d22eac2130ba937867e38955269536761c982ff247135b630691029ad7047c0c84d439a4618c46944d338aca11e421984ac9a0301cc02d80d32245130e26184e48f1f43f43c790f2959f188c5674cf9989a047c5344cf38a3a2372678c05528ed323e1b78138984316c49334be781da078a5f2d47113d12f7636290de97ab08c417782788eff05243bf4b538c26440a576c277125b0b9c126437186e224b23afc16d074241a46999418885700f4215875f0111059602e805b02c92b763da934a916322c48284ad38c324f1a565c0df0bf529d60159288946b4b4c63c8425194126e608b811d14bd266e58b832b022e047452a499387d216ec816801d026923be351863f8c7e1b9246ec05524121112467c08305423d7a450c9e908a5227600e8027026d20ce05f88dc9053009c01592af15321112093c12d024e43e2413c055113d206e3088cb6901b12bc2b2916f09511fae35186e88fb7206c37447d1839a0b9c1e647cf897238b23e6c053009e06ca3e0cd590452175a3d9c39704524ca23c5c0e10f13013404f477f822e058c963903e8ef327a422b475b8c4a32ea39dc683266a45d433d4601a6362f72002c0050c0218143018d148c03180468e45d59ab2175238accf919e233ca37fc3a1273118f648a9043240118ee1cb93350675181e21c91728bbb1b3c257458587224fc402993f289b31adc0b18755107d101620286871a0d13569f8933e88eb0e5c6ce4471872e086c5f9436d87220c649f8836d20f20ffa237c4af095610348b74405891a33ba1f4c029003e04d21ebc3d70232047451e43d794f2045c5a443b18232047451a436981020ba456e435d919e264a1aaca9d022e2da21a1cf411e5a058476942f78aea33b2178ccef259e341a170c1c328810b46335867906c90a5e7c185430d420d92148c1c303bd0a3603982c50542252a11dc11f20ce144211bc397063a049c6ce42358d064e9a113c6c3227a0f4a105c3991a8507be143838683cf107438a41b1861643a482e4175844e04cc19d4171805a3f04218943682df129c256815f81ca027206fc6770cd20d8a058c6d7209a0cf407f804d0362027c2b78136815f087c8e440a385d63982035c49d24ed00464cd89b907520ecc4d6400f81ea0d141794007896a035c245854b02ea1d8c86880b90e5611bc0038088801b0e449f94005991e392c64c400380a24d52000c0a301da3bbc00082c91de60b1477682cb1dfe0b1c77591391fa100060518001294238fa000c0011dd6003405180bf01623bc41ab91568003003477883eb0c0e3ad405880011dd207a405180d1017e00340028719219208dc19f800300223bbc1788eed04720f5c77280af1bc208d40db8ee68007000477481e9000a1c6486482371de2003405180d10c0e3ad402d82e10f860fac001400580023ba40f486071d6a00d400683d71dca028c06880c11ada35ac0358ef11c7e03b40c184631dde3bd477e815f1812102c7f285210a56176c80090cb1bde43d2000c0a30c0e3ad411d8e3f000a1c640c18ef5000242a4007807700f23bb4a278ef6801f028c1eb8ee501a2248477d40018146181c75a80011c7e001438c81831dea015c00787db01da3bbc0068ef101a208e411b85db05c209ac77e829714ea31a477f400f8c0e3ad40c18ef5014602ec11d81e70415001600686071d6a0f5c7728ef107d6028c068805b2192000c7f687c2800701dc03a800f1dda3b9c8b482368003028c06880111dde00141ec8405014603443038eb500ce057c0008002800b00341eb8ee5015e3fb4001c0111dde0f5c77280a301a203043038eb500b642cc84a800321fa001429094ab047102be1eb8ee5014603443038eb500ee01d40578eed1dce45a444e401181da028a006c0a305a2028c06886071d6a016c1eb8ee51de606f400690b321fa438c3e187190182037c77a816f1dd60d141d8874d0bb600444778521105105be1eb8ee51de606f43038eb500b6028c068800d0f861c6406f8ef502de00bc01a8ee903de028c05d823b041505be1eb8ee51de606f43038eb500b6028c068800d0f861c6406f8ef5051a38fa006cef307ae3b9411d807700f2003c7768ef7001a3ba40f893ef1dea037c38c90c90e9a2b4c77540df8146181c75a81831c7d003603c8ef7001a0f5c7728ef302de3bac1a280df0ef6401447785210e1905be051816f1c7e181c75a80771dda00040688fbb0bb63bc412f8efd08c601ac38c87210f821c3c3ac85f705ee182c77f863d2422234a0b7cef3014605bc775817105223bd471f80a3001a000419f83d71dca030414687190e8a23bc2908c08851b181c75a80a301a2) (q (ReplayFast.packedGroup 6 0xb9c290839b05620e0c4c38eeb132d0e0e1c183ad164e26f459043ada71a3bac5ab438396963bac58f42b18762045c6ee83db24e20eac1d6850b180a237c60086870d6a4a446148837106a20fc32c83110ece1f947e48755032e058c06a83830562447425d854c8a170eb41d59271022e37748fa8fd511e22fdc60b88650fc61fb47e487570f36059c0b1811300ca0e0c15886df097635a21edc1170a160e241ef8c170f760a1443243b1876225d408f89650c0205b44f243b1876227b49ec89ae876347d450089b710ca0c340b687e30c724d7a1aec7070a6614dc173839b072e0e4c36b86d107620d7430d811f23ea1e8c35286e9073e047c8fa82e7108e321c60b823b030a109c3c9879920be33dc31c876b0f7622540cb83db0506020c1779010908f047c8e588648f47287461b938d1a11186e30d839f11ee266c603939f1989186e4f5850b822e0e24602939f19850e261ef87bb0f7a417c3d18d6086bb2d241c4897512ee046442b86a50dca1ba44c7898713160bac1cf816d06ba211c1e58985283240dc7e1435d89da142c81c87e30c720e2c30d835c908f1074211898d25c2211c257438987122ca44c38b210d4a1ba4a48839f23950e262cb89690d4a1ba41cf838916ae4e344cb496996b24e344cc4389871210146a486b4871321940b687e30f0e18e441f8d5507110ec61cd8397147a0e5c29b839b0a660b9c1d88a7d14aa29ec4c483d712d1262624691328763165c4c48a8b12d6295c20283b1226526264c4901314b926264b387f712e9259e83388648fef47d408e89728e0f14cc29b82e707360e5c1c989ad0e0e297c5338a3324ae259a383c5330da21fdc4e39241188a26ec6268be1022e1a94374830d02da06141cf87068fef14cc5968b3716562c744c484ed0d4a1ba40b69491073e1f8c3fb86390aa60e2c30d8b64938f14cc29b86d118b6312c4ba8c7517da219435286e902da1f8c1cf9474935b0e4c1cb839b140626b45968b2b166a26244dec1191b8926b650189ad18b6312c5f6938d138d26b6501868714c226f44dd89ad161713b408f938a94c3045c89991f517c1280e5308a5f14ce28cc901896692eb25d45018119022e2d2a4bac9ed12ea047c4cb4a5387520e9c5854a51a6ba2ca24cdc11712f10d561aa8a1892f70e9c1d08a508faf2e5481981808be3109c11d43498d5e1512173c2e70dae02bc85c42e78be20d241cd86d71b822e8c173925306c1180665591688be30d241cd923b072e0ddc8d191830c46466469442e7869213f41cd86d71b8205a42ab85f124760e5c1c986d50d961b441cf933f178248340e582e7172a060400d86010fae01bc65b927f234609ec1018e1513361e6c420897b147f188c616497b984e414461246018daa1b5c6e0839b03962e5477d84fd0aae131420985b108a917c635684fd0dae1b5436887f30dd246541e48557098e17c21a4c3930dae1b441a4926f1b810d2691d839b072e0e4c1a4897b147e294c1d083a714a22ebc08f91f50c022e6c11d841d084e46f45514a5387260e5c1cd923b069228fc4bd84fd0dae0f7c3dd87a522fa4f3251fc97b07260e5c1cd923b06920f3c51f8b1b074e07845188b0f0a6e04e41c08a53130928fe4bd8393072e0e6c91d83490742390c4bd8393072e0e6c91d834907420f3c09c927d0a6e265c51f8b87169525ee1c98397073625ec58692b116692c361cb839312f62c3459b839b24760d2434986d70d6a20dc6e087a527952e1e1c08a5382323c9a4bdc393072e0e6c91d834909fa1b5c5298393072e0e6c91d834924fa14dc63a931b12f52db69ce8d6a92f70e4c91d839b072e25ec5c9830d0dae37040b490412831294e5298a4524822e1a529c68d0d6a44cc41b8cf90f4a45f489d43498dae2ab41a48bef16da1a4c58e8a53061626b49c98bed256314dc0f04349869207825c0c7990eaa1ec40b384630b350d261e7853707020d245858b731702404e4b291f486930d245949211164d0d2609c830b12ca3c5c79383490752404c61b4965a562295408e8964a563047c08b89ae8be317c43235207a40e34aa949cbc90c462f4a93fca0b0c46284a93ec39b07260782937c6a50dd2072c3ed526784b630bc15d5253849242e2927d1b5057548ee1c9839b247314cc0f0474d858e07a43c7874c946f28dc2ab5199a4fe333a8cac4fd1b821a9437492312317072c5ca5183951e2d7c66492411a392ab65d18dc095472a8c556517d82d215628b8d23d1aa145a61d393cca2cb19b433286730cf24eea8abc6770cda19cc33c81fd185e50c42fd5013a0262ca289cc3b3062d449e1d99046a24710f4723474d85a61d3288dc691249d444e34093aea21711e4a365109872648ea87ac4b727d13bfe0138efe9dfb19d477e4991837226423bac4870ee943a6231949e8ef319843bc50e581e2130a3e8c35f0fa105d61cb8174a1bf071487b50cb8ade4b7a85ec561272142d6069941ca16700c4a1a50b185ba42c2649c6af192523be37888ee9aa3158c6a8478b834e1e2a780c0731e0124d63098934a12b1b0c26486c5202e4374042507981ca515283ac68125b541762b4934ea09f1b0c93e504387324ce27f6c32126850bee1c982fa9fcf12dc88d4fd18d16177a77fc01b268d3bf628192b0878b0f1495f48138036204a77dc6c52179324e3438c929913) (ReplayFast.packedGroup 6 0x9e4025820897273e0c94c48a1a8e222824e5c89d0675101e1828406885310a44e54b8781320afa5b7d4012606156a5b6c117221d01ee80f807a96b32b545abc627192d2cb63778b2c969b0e5436193c895832b042ad407b8aca1a6c90981db078e50ac94f807b03b22b025a5c20323992cfe1cf93cc85c70a6ca1882e30dcd2cd60b694911af65062596c6c321c12ca61bc82ff04362ca2595c09b057d2ca6173911705012c9e7d98faf0a963d62071c0e3060d2c7e85c8540963b41242cd4b1b825a4cda586c02726d92c0607d815895174d040ac4a7d84524cea53dc229058129a608e913294ab295419d420b8262082c33c943681573ae475f8eb71d9e3b440558ed494cf1a4c1d9885094c3158c6d34a5f8c8e1b9252ed19f0a89295633c851e948b086c1054a438616490a51dc6ef157d11261cd8448944b04c41cc9437144719e419b4a2180aa4ad2393c4f70e4d07fe3e281fe943b0b8c8b24a03985203640b34a01886e15bc8a9461f9f563ea430f8f8093db1a0498985171de9271e01489b910562fca4c8c573095d255e61782b891a349d469448cd80fa470243bc423167d20c614f8f02902b0ac416047d5a25211123e8c4b30916134c51d808a8f733f0428f473d99ca4cf2282c6c50a091cde37893aa8a0b19ec281c5050a0600b2395d0cd152d1bf607683ef060d13be8c9813d0bad10863098cb686830d0461c438586aa30cc6388b691bba34ba1a3cc2318c6419468f43419932326c59d91fb17e90bb6a428ecc85cf0e5c84641ed9a1a343a0e6c1611a0106e639c90a106c505ce282810c82af02f406584e4824b15e42ba8c8082431a0446840b39f863f2c90040ad87ae25cc08f8994810f3c6c000407b8ac2156a00bcf2d00f6021c09083970722005c19f8d8901663c4c5d18f53031a2e8c7a981c51fee20cc0ee8ed31a0603440768f7d1f0a26447788f8b0e521f4487e80ad1ee5005e0908391072e1b4403d8087064a3cb40ab8105067202cc7898017039a20749fe401797463d4c0c6803901ee01d47c581b902e61d7486887410e5604941738f7d13220e141678f8510ee290c12782651ee63b4c0f68341068e034c1768017011216bc27784210cb50b9e5d18f5300ea0ab439c8d0305ca3e147b982c31f42035402f86fd090505ce5d18f531f1606e446681731efa0b9c68182e50dd5055e1dc808682433cb403d808717463d4c82b833d066e3a3418e81211f0a26cc156824f1e263df47b98039031a07b402f815708024b620abc0f700ea1c143ae88cd02ad048682b8337063a021c09081579f1607340ab4121866e0c7419e90571e5a01ec0438ba31ea642340598f13031a26447be8d030192055a043c08702420cf410d80b2824304847c280871e8201ec36883970722205c40a91211eca0ce46c4801b1da60d0c33693ed1ea61cdc7c581c70fb60f3a39bd4430e32436c06c87b91ee61ce47be81eb053e1f52090c0871e8201ec79689b31eca0cf419c8d890da20e5c1c888150cda19dc18d912100a24a5c1a18f930bae3df470d8f8b0dd22a8c2e289571f3e096c7b9408780f63cb478980871eca0cf419c8d89072e0e4418e831b27da3d4c0c681211f0a4a5c7be82a51442288c51283a11c363e2a090cf2d1e2601ec0438339063a4fb47a9818d0cda19e419e8391072e36247b28f41064a0a9c4e38a211446289409083a1038e3e2a043c21b1e5a3d040438f85055a093c7be8f730e6e1cf44ab8f8a8e7b071c1f782dd21620f3418c86a706cd1cde1328342810f3cb4789803900e63d0403d832505de035404381f10e72340c39b82e51ee602fc06482c31f163e840de83450e7a3d4c0c688310242077c1c886f907fd20c607a88310e7d1cf67968f4101ea01ec5ca83370722048486c86fd897a3e72043cf131e5a01ec1928f7d010e06347a993ed0386042419b839102421bf47be82a11e5a00e406a8729011612141928087031a3d4c03d93ed02120cdc36b81c3247a2b0237ed0d50dfa37fc76946fd83864432090d10d0685021e15080d51e5a00e47a080f5010e1ca43a0812128ce0d0a059c07b014f013c92a407b87320cf4a338399066e0c7419e818b1e5a0c94769805b006627b47a0834301ea048439e80b30e3e019c6ff80a701a63e1478982ad049e01ec7be8f730dfa4b624f6c399066e0c746f183b88dfb100437e49c781ea035401c8e711ce6048439e87410e8a1ca404382a11efa1ce48b38f7316de3e2a4dec0f109c926ee6a18d2e93730dbc6f149b78cf213e427d92d9041526be33686770bf526b604d921e93372c0468c49998d4e23d24cbc3c92755263e08b939e93170ca4759886493132d249c6899488df1b5c237498787420f7a4c2d14b21ce43ca4bdc1c7287d0ac61c982b1073607824bcc9b913751e8e1d387a292ef37ec66749698f764f741ef49658b62175a4aad3dd0ca122569f183de90af169c2eb484794ca2ccc08b89c48fcb01ec15d47a387be25543fa47078c4a2d0a36fc97712f229f408b8b4c8c3718945fe454d840644a2285c15302190f6e08f8b6c8763087c72343ad80ae173c4044383841e087401642e792f60b9c534435d83f241b4124832285cf0ecc52242b185ce0e6c1cb85370a661c1c1ae82b1147a0e0c545897514f6259c52e43839dd6404c52a42b186ba1c1c29b83970a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c4205928897c31c1c5b2435f85020d5c13d42e9862a0ba477e835f169f10dc5a788a39146348226ac6a718b50d7e18a82e91dfa0d7c10f88fb0bfa15bc9bb938086bf3bc418a435986b20d7c5ca42e9862a19fc0f386c30b624c942278efa83cf13540f383150bfa2e0417488b097030dbc1118d890a3a088c7784717862a17f48a444d583ce0c5438b843709aa2d3e3018f2e89ab1c5c0f384d51a422e0418a47179cc2079c18a8b4f0c06325c63f8c9b0c62342438b8c8b0b1215a46428a6128723a6a5a7ce6125fa2d3c26a81e7062a17f46908db7152a228c500c5710bfa28042ec812917c139865a781e7062a39843018689192e3bac21b8f809e5f3e0464b4eeb83ce13d418a85fd1b6e29b4a1b810f22662fd2730c4d503ce0c546908b81169e1354692868703ce13d418a85fd1b6e2a54a1b810f226630aa6dbc11723b92d3e26a8b4e970310dc4514b4f9422180c4ea44d583ce0c542fe82e98b622e049bb937883cf0c542fe81e706de0c649fa822308e236244d885d31b6e3fa402a813701f64dcc1b384d5048a0c1c93641e7862a3bf40f382e911632d8c3018b3a8e27189c55342e98bfa16c4730937883cf1c4c174864303ce0c9477e8cd5199e478465f8d09198e3f341cf88b118920e9c60148b186e6076409c83d71e5d1c4e92b81e685d33bf497e8325062a19fc2fe85b104924a2c84a84c90c923bac18482e90e262d3c7e341e791623bf40f38ccd0c0631e20f3ca1b1efa180c63f81e7192d3e063128c7683cf0c542fe862703ce2b527becce3062a17f457e81e7843e079c2ec45038a06155a458cefd062a19fc35585b104924a2c0579095051e132486e8a1b12fe2a2c90e89b5116227127acce6115ed3c6e1118bf29dfb0c5478d8b811eb2180c64b8b3b08e23bf27accb6308e22bf278dc3151e360c545c085fd0bb210747ac86030d12275435a8837050a43fc63c4f59999a495c5084f1b843e3c4695592571e07284c313897e9dfb189c56a4b818cfe16c4945844f212a4c9477d4af7844a084c01642e985be2bdc5c082e89df724042fe91c924d208940164ef18bfa1762776c5b30b6a271a57ecd210c4e2bf2775c6ab051e4374545944690eb1d6c69543ed8b6221d21f1c3e307d93b964e387b29d67006c21e8e9b9c2a2f862fe93770cfe240481386750cde19a45f04d619ac20212746c129286d398620590269c87144c33d4e1ba47e0af270ac9010bfa17642e98dff887a35624b0c9610c4e23a26fdc433204d2a662ec84331531378e81693129bc31a9c1e586e89163414442087b5106e1e941d388b123b62cc26e2c4eb27852bd63138af49b5740b49924da783fa0ae26bdc5610db135ae9db836098c331841b34d699f8219ea6b0c0b722613556023851e9a931a047e0932c909b36ac4264d0385620afa630c31906b2056407d8336938f04cc4e34be19dea147a5c0c05725592d3e1019014959f2b3c6304acb8c46333a415c58920c90c5618a8605242d1c4e65f8b5113ee29a460643478c46339a18ac6af000a0c5441583470d5e14cc6949182868f0c5441587130a662d7c6648a0b023a0d1c68f8687100729a46114347891a44cc611431597c22b2c18a90bb1a3d0c565658cdf14161aac3458347151e24042fe824906e6308c9ca8b5f0632340c18a880319e92b2e66f86ab1056318c7e388410f6a0f7c1cf88f518c6337c68f8de11845271e095802c90071b1477e880293732d845079395184d0c562c484f106c60d9c1cf8141062920e635582dd05be2b2a1a3c6af000a20ac1a388ef19be1a2c2b682490e262d7c4dc8a0b1072308c8998cc9021e320c22949b990561aac2fe88f51dfa0e7c6118fc7280220dc300c16927a90d1e41581d90e262d7c1248cdf105615b42fe8fc7106a0d1c67a8efd0c010d1e7e48d1f0b120d1a300cc631a3e308c8be8600907320e43459257169d20e68d18a6910723042415cd0b1a522e020b9c17f02e51c4e3558399063224044dc89c706de2fcc124882b06c60d9c227871297032e045f0c6af00092e061248b5f170217f45f083732176347c6118687061a282c53492911a9222c4664810f19be080c27a8b95286d2f8612486ab17021abc4808c6314164f5c2278d551a3e1b0c92b8cc90d0213d47238d5d265a3bb45f08c229aab3bac6114d498d5615fc38b90710c5e0e7c5654d4382521ee2630cc6115992e065c091ab15192e066118d0b1a522d7c1868c911416045c5c083289a5311c49394d038632003468180fb06cd34662b784a69a1b3fb44164d098afe1c5a681d2d927e113fe27f918699f302542214c7d98f615e42c48c7c936f4a6c4db4cc3876618e46614cf782924f6a661ccc3283133963da8bc0998b05242c48e9a998705a48c74cab85fe500c8e64c8786f20b9a640c56b046931d61cf8e6098b750cc3734c4d89ea461a625c60700590c0617c8301019d0ba605f82e9245129de37581c714ed31160e2815c986f030406581dc984b309461b848b090e3c3a61bcf9109263c42612cf131f36123c7c94c178d864f8231fc6a50c7d301e9b681b2980b24541018bc097ef415492c4bef995a46cc7728d508e6f0f2439b4bed874241147304be18a86453c27a844f08724cc483a8153021a0dac0b4839f11292f0692f844896570e6c5954b9b84fa082413c4b9584fa) (ReplayFast.packedGroup 6 0x22c633c8efd2801049e53a907504360e5c3418ef11d3a049c1738dd322ae2e1c595801f118d049e1cb86830d5e049c7258544824f3bec35781b1072e086c86680af089e35a474e8b870676049c45885451f960afc04c8fae9f970a6c05f82f9275a255a093ce9d04361124987812705f2450c9ad4faf8ad6086c1cb833b0d062cac1d2813704de03f423393b90b3e3eba5c3c3970d06455c5c393349ad30e5c34184450132015415f915706752e7e213842513ad29d683a8fcb20ea0e5c35786831de23a7453a82e71ba604cc339933508622e7c2278542973f15bc299859f1c8929d674e856f072e086c8558683219a2e7c36186a30a2e2954099832d21f2313453a8d688a2f0e5c8558683086210e499a904f0a2e18ea5cfd0cd1d3a15bc1cb821b08e21abc855868303620f3c8588a5502660cb487c8b9f09ea42b48c34b9f8ade14542a18b9f26b602142cf84a6a19b086c617825707492e7e5cf806f08ce17d2858ce9d043610c421c851d0c7542b684a9300a11b24a41604d698d461b0c6b44ef19de241d6a499272a0e719e427d84f925b20ce213cd35904f141c632883a909b233b26b4d0f91ad141b61cc93269d1f1b1474784fd230d31963288c64a0cf0c64355836f04920d9c341815325ae4b62832c22100aa0cf2828c6790e13432c27945af938e4b6419e44f38636271c303933489ab05248768ff886a31bc49d142399a2e318c66484d516bd0446088879d02923fe41a881e905a608e43bb87010b5e13cc3845049a4e6391c04d868d0d6a48dc42082030f6a47345e091b8a0830bfc47d422d8da20ae210cc6251881082e098820b286e08b410c50378c46282a816cd171a2a347c059c6310165406e47790c70c82351280ad1a716c9404e0a48d8ea0231b0c7fbc6f31f853f2e1bc83910d06086c17f8dd322ae0ae27e1c1211c8d2e0635188ef17013f0693f91b923624a4c3468fbd02323efe8d48cce9f7b1ad4614883705de1d9c92282c09f5f405c2534fab9952189467f4fa9815e23ea69fc8f71a7e1ffa652cca50c4a339a7c0c30b16fd3bc60578e469d1b2c5c48a8b7892af255c13d4d01803a083c9df4a7d872e29f25a7c689169d33f633a8e8d1ab1310e0df84bd1a012ffe8c581cb027e0cda58dcc4307422ffa55bc12d0442084455b412d873226c419e812d26692ade1cc8b1b266a0cda55ac4bd19f9272e4e58ab50c462ada4e5c6270c562f1a458c31b139506c635789010bfa06c445880051f023bc43468fa926e246ec7f486770b66107423a810f138e41cc63c4f8183621abc00288b1021a24042fe8603179e3e049b891bb1fd219dc2d9841d08ea3f0c08789c7106e44b46664bb3a086174c33b92b8969f1a2c3468bb2916306c42fe88b11f56485c7d7821f169e17627d7cfab16b1280621b8a009f5706c430186051a2a22c42fe8f81043e176421b88a2916306c42fe8fa91f5e485c4588c79043e176420e8fbd14da3eac17782ff18723bc43468c289f570e6c7d54fbd9de20c2c7d94e1b9c360ae27d7cfa9036217f430286031a2a2d8c10f85d9083a3eba7d9c11f24a13ebe0868bcf0d1a333435a8837050a43fc5084fab88920b0404a93749f532d647c0c60303622bf2778c10d172d06c677880af0361330e07082bc836306c490b421984323f020d8cef1015e3bc40d88cc30c0a04345e48f8118c6282c2998cdf1f8620d43ce8ee91845385670a8bc89f0304345e4848d0bfa282c5948b5f279e07645474a3796ca2a9c5998a3716493df668b8bc915f2308c51b8c62891b123497d4efda31623d2778c8fb0bfa06c49398eb38b624dea661ccc3015e17f466181b11cc316c49bd88fa9c8710d418d89c6998718140868bc91a1649cc6618c631c2b48546114cc38c0a04345e4868d0bfa06c46618d1f16522d7c37986c314164f3c55f8a8e998718140868bc91f8620d46118fc907664e146618cf4989b1a0462643ed925209ea0d8c1b1015e0fb2693c67f1c950fb61f68203036204347df8803a46e4a345e943ed87da06c238bd16d16a906c608686af242e18144688cc9179206c46318fc3106e21043d287b524e613545af83970436200a0d8d2170c0a04345e48cc90e2e337c2fe9273165206c25c0d39b1d4906c65af81b1141528de1438fbc8e2f485c302810d0bfa49cc1588cc917921c5c10d8b291f8620dc42087a50f6a318c5e4880387ba308a38bcbc90d1a2d7c4018a0a89ab3f0c920923710822a3c10187b51782349a174c68d05d10d662118cae862b108c65841ef97922be40f78c2285d30c2c80d41e784a609a41b3410d9dfa079c35386c3062a17f426a80af043e46ec2ec8e150cea19dc21b82e90ad21bc46f08ef1146e2afc85683590a3a043226ac1e71cc20ba426a83c3170113560f382e90de21c5c26a4b81862a3bf45c081e70ad2084c48082251f821a9c361867f0bfa4ddc9cb8af726620e740948e430a3d398618a8efd07da2e040f385fd05d23bc41e1839f1cc215a4458867f120249a42e985d91c2a4e5c7598fc10cee0d641ce8129021a05a435a88370f4a4f34615860317e90ba617493d69c8719fc2e68e42946f19d451b8dec9e5f0e6c6a64efd85d23bee35785409de31bc426a4eeb81be2a2a74dc0c1060d398624681e68e2f079c18a85fd0d4e09241748d090e2d36de98981369a13)) (q (ReplayFast.packedGroup 6 0x1ac442087b5106e417c31a8c470c462d1448a903f040625b45e08c9e8c6b044491c91af03621a3435888410f6a20dc82f86231c8e2df45af45e39f7609da2efd093176504460888efa8a9b0b6c12644d982323ef2088c1110bbe153426c9293251a235497b85c08bbf04445e945c1843e13a62b885d7277a4a842d9812f244904462ef84e90b8216b408884d90ae215345a781b10d621c4c97b86968bbf13a408884d90416188c7be45c189d2044426c854d169e17044a381b10d6220d46718b63145228422e0c20b0c462bd2274c11109b215345a781b10d62178c939820b8446082a088c4e9022230e2274c1b10a9a136408885c10bbe2ccc1858635225613a462a84f118b21c3498646358a9a2d3c0d886b109b204442e085df166620d44a389c1145231422efc21b041646ba2e0cb4f03621ac441a87ef0f3a1abc4e192ff18a6319c26a85270a520e7c32a85df0c5e1b74637897d0dd5044635784d9073615c434081110a8648449cb8a1a8223044435781b10a9a2d3c35888350f3a1fbc26c85c10c6a0e042b88b4f03621ac4357899f134a05244b78615043e51a46b449a58b5a2d443118697086e337a4cfc1b10d6220d43ce8ca51dd2186a4b7cf4527fe320c22b41118a9a28444b7854d128e06c45a786b1106a1e743f784d90b8218d40888b6292fb1bc42a14111906e417c41a8915022240fa4b7c54d19c518d610d820b0c46337c6118a0b07421352319c2b905823eeca0145c189b215345a781b10d6217042f1cb6519ce178c0a48a128bc715c441a87ef106e417c29392f720a9170694d8131148a086c173820b065a391a26cc54d169e06c435885c1134a136452788370bc6417c41a8b19179e16b44e58ab10ade10dc82a93c316fd178e3578381169e06c4358883f0eaa20f43c0883720be2d945e689a7022e4e4c1958b8f02ce195c2f1820305de01844cf44d98d5e150c2b486330c6a17044d2854d169e06c4358883720be25bc0d886b10c4a136457e85ad132a412434b44d98d6220d43f7883720be400c4be843716a2052426c810f0a4e13a48b9497d906e417c8018b4292df2d944be8a09246e44bc101810f22a218b44ef46358d5e150c2b48a030a9a2d3c0d886b1106a269431a896f0b5a285c21b8a3d0d2f20dc82f883520aa1a5a4b7c947147229fc4b78a29a46e04448974a178b8223ea501c54d169e06c435888350c6a170451446358d5e29ac31a854292e3360ca478970934b1704319822312e73a8c47d8d8312e33bb48a846358fde1e74531897115262a040a4852709aa19541cf83a91fa22a6c31786f10dd518ce93985c18d5e150c52a85c10a9a2d3c0d886b1107e1d5441a87ef1c2a25cc4d285ad172e2e4458c8a4f176a26a446985df0ca24e549c981170ca618cc50b863502c6280c0b58920934b2c544d28a4d272a2dea4b9c56903621ac441a879d106e417c772830b203644ac4b990030c4a4154824c43713c125ce5418a6512e63ba452d501b9422398454a4ee596661bfc5924e1596ca29be5e98a131cc22a5a4efc9df1cc229ba52ac5c10d5e29542a14175872e42ac3e085d70cee05d252ac21f0ad229543d9c435087a14743d94a55872e42ac3e0813314a92fde849937726e2176421e8ee48b833854357854d0c2a406c1c08b4f252606c4358883720be188c35781b10a8615a45b285c125ee3e5a2e0d237083a17045fb501ba5261abc2a183970d0215a470a8623272e31ac90892069c2b38546314e3b9c8238ea279c67909e52e1e80f901a90730b6c41c4829804620a2105cb87041522c633688b084174a6c10546fd85ba1bf2720c6a51c813f6e2b2910a9f971bdc8844eff80523bfa6f0c6f11bc137ee2d98dfa89f313e48654fc18356146c09c47dd8d960afa3c7c2c70f1d003e02f800e85e712cc3ee428d80be0bca06ac0d505192abe18c8aae8b2306ec2c847b3a1261eca730c68d279d233e17788ce90530074414423d85a608f2003c1bb000d28ae231945c8f83424c3e0412d9fb604b22a6c54d2526183c0578e608a9b049c7e08a2b0a9a41227e0d1a316ca1c1c746c60f1d651536307854d246d2df65e082031d19044601f879d061650140884a2b94563bea474c96d0c4623a2504c1b114121ada515cb7d24e6183c730497d92fa28aa5bec1b1015e1adc41b905f1f822df4311922d24fe045c8d54b7d824e2df493f811723613f0609380af23452df60d88b7d16c93ebe08b927e971f2d948978c29171d3bf602a88c69b0f4ffc0ad831d1b0d2e1e94d932e8a2f024c8d64127a0ea086c093851706f2321c17f8b871de30134023926704ed3a3e17f8c8706f204cc5c34517824e41d40578ef10a2e086c3848271089211c41cb8fc08e13086c1cb82e71ba60c6c6b488c701320afe1608709057d35a659584490e130be414d4517a0ea3bc474e86af04360e5c855870909ea35a43618517229a04cc626844f09e52e1e10d83a5185e2e1a6b4c471072e0f3c6b48dd30ce6048429986fa9ad315bc1cb821b21563a74341832d02ea3a3c9da8c4c8e133bc483a86af072e1a0c3848e4b0a851c2683a8397043611c47788e9d015e1abc0d88709065a0cec087927f237241c49494709872e374c33981210b461bea196c679065a1c225c3cdd3043609dc494806f211e02fc8b2453f9c9614fa53ad47b094d) (q (ReplayFast.packedGroup 6 0x1fa43c09281126a16b42fe8b290c4607bc68f45ad8c46347c68a86911aed0f1e49a903680f701ec49a9216869f32fc66a89eb06f6361c5d681492502190c8f08f4680f70dec1c8869b12e6272c1a78a8313ee2ed46068ea5073e0f1c5ff8b3500f6335a1a7c37b0e6a25cc34d83910b5a277c5278a5b02921a647528313073e0d3c3cf82850c46408c5478d2714e1277e4b990630c461f8c3ce869b126a308c5e48c751d4916b627589b513520c4c34c8623141618346938a110b5a27824e5c37b12e6361c34d839114f227ac5d68cbf1806052475283c717fe3ce40b68cc100f7158403d8ac1253e2dba4e1cc95193516b62d684230cb527062678cb885e3336c689858905e10bde96782f705e12696066908492f30cd419b80531fdd1ece02a8cf1005204da11bc37b0dee08dc5098d0f0f664adc39a91030a6a34ac6c38bd319ce15fc81a47b392f214d44d2837b0dee14d46738a130722361c3d98bd292f30dec4bc49a7a01247b23d9c1491b921eca4d2d1030d420c649f886f706f60e441b683c104aa31824d1cf9f1da611847c947b39f861ecc09088fa8f671ecc756499f9d5a08a44c3cefd067925e649a927307220bfc643821b1de2231a11bc5370a7225cc5e98a13199e339c11b84eb0d32052428687e30fde149a4b9c37b07224fc400683190d422abc88180fb25cd25be34e837d2505211e36285671a991f066ac933121810396a47843719f9013e8a8948f086e15bc9b2921f009e1ee4a34809d018203948b788108303378435385611bda2b04263847d16de00a40c0475b8d4e37b237fc44916560b649dd41f18892429c88c932103e24fbc983920e8dbb05b41de463ba2a210dca34822b0f71169e4328b548a13169c28492588c6b45f40c84215842a18ea319c43714c1186e57b91c889e713cc19b45df8c46499226cc2170bad11d61e78e6887bb289494d843502590f5e8ec8978874b04bc0948d5885d319ac47a4111a2324d5499040b3816604445e94175815e087c319411181664a340ba83a50166044415883d704360ba45c886251352293c2468ba712e23ef408c8bac82eb05d4059928c82eb02cc1d2811105620f5c093821b05d22e440ba8a4f13522f3c5d6868909b105d6849821b056242ac5fb8175087a10d499a92ef287a18ea1ebc0b307ae02bc94943d783620e9408882b101661adc41b905f07ae2e4458c89a9149e2f3c08b86891f790f5e101821f0c46292c589927913450e9608883a507ae049c05981b10c6a4bcc41a8fc917222dfc5e78bdb074e39ba1ebc0b3074a1abc4be9292874b02cc94680b3074a2c644d4925717590e961d2853302210e963578545253a06c405986b7107e1ec417485c1086e2e5c5d3932b17850ba60599292847330dc69f42379426046454b40b3846e02cc90a8c2c846f02cc63542199bc604da059c68d022206c411b86b1106e1d9c05982190d1a189c9558f0311f628b48ea8119251e3a0c0c8421984720ba41118973016706c434686b104720ba411181110562086441b8237074a0a14093862524220f741a483d71d5a175c138867714f611d4026810f0f8203f49dc80b310ca341c6938ca8816702cc693897687af0444174812703621a343588837050a0e9411b82190692484420e863507ae02cc9fb8a1a87bb088c8dd8fe90cee107423a810f0a223ef453c43d7824e18d436e4219874a044434682e9024e08dc1a4821914ca2714624856b23aa42e462c43a584720ba474e81110562088c0ba843d086a147499442e9846e08e408882e903621a34358883720be186c0d8868d0d6220dc82f86270c4a0e9455342e985d206c434686b1106e417c11b82390222087c15883dd0d1a02b481f8fbd147902b605683d713d50f760d88239046e0ba4088821f05621a34358883720be18941d28a3d0e0e3ef40878d9a874b40fc0878d9b14e2045c4f042e983621a34358883720be08dc5998847207d08de0d88239046e0ba41d281b10c4e1bfc56343a584460e6434686b110821ed441b87a50d5e0f744b7921118690ba611b82e9074a177a059ccd50166333230dc62725563c0c9688aa68bbf06c434686b110821ed431389c907bd0e9617481b10d1a1ac441b905f074a4aac78192d1146d0e96174823902220e9447d42e98d5e0e0411b81b10d1a1ac442087b5106a3f2441b905f0472044410f80af056218cc17782e90bbe3014976875a8bbf40549008b6a85d31abc158821f0d1a1ac442087b5106e1e941ee867f233e15141d2861a846f06c411c811105d22074105822307321a343588837050a1abc2ef897d189208dc1388db11c5a0cf211bc23704160e6453d80950f8210746dc916d164631624bec20b0a8925be10583990cfe2972174c2e9103b189c56843a589ea19fca478d9b1aba10dc09492a11ab20c8c91842e9874a31244e282e916650e960d886af070204441588239043e02bc31983a5157e52242e0843704310e9673d8273039d08e693991af0c4608e4093902d0472049c1d2850702221abc2a2863591ee1bc469f80cb103908e631183a50a0e08e21d2c635074a49ca46ac64718610e9634681b10d6221043da91af024e1abc30a821b072e0f8417783a505823eec1f646dd953e02cc54a46978546021231ac635159e06c434686b110821ed431189870c4e2b0a31ac1b10d1a) (ReplayFast.packedGroup 6 0x18dc308860f0f420cf4136800d0166287c18e815b079e02c450647a18256184431b86e18262150231bc61f025614dc006844f156e02cc4ae40ab946a02aa30fc12b001a18dc37040819202020403f83cf12a6287c30f4637805604ac3d088270c6e37ec939463782561e8401588270c6e08dc4be498799aa47846674827843635a231bc44f0f4204ac2b98827081618dc253497d92fa18523d0c7a1001a250e0599386904f02042098ab68f4324d47234711983e317c1d08bc48dc34a7455b4505803e00ac04085050aed178e34986e10f42213a2d7d46b0571161602285e28a9b2ebc98e83a707522dca28bc2810a9a09f2093c12712fd0d6606480bd06b113ce0598b4087bb329c5ce83a9187904ae006948107ba1a0c0958dd30ce62c0a095c237025511fe3628d7a825704ac00683cf24e6088c4c389650c8602cc225ca1f13763e3a095c12b1ba619cc1ee85690b4608d2095c3dd0ad204ac19e8a23044613cc723412b8a3a04cc0959273044635642eb43dd801a07821e3c6771c86175a1c8c0bf04990dee0668e9a86f303a4160436d819202f41834359860e514203dc35900f6049a1acc97f145a2b1c571938d15dd0d3e12a8d6a866b1b1c6d54331834e12b2176ccb90c523472133ca9d19a63414619938d1431049e3158a0a80f718ac5478c2319924e3467a40179c9a01bc023833c801b0de4006839106f5003600b81d9024e005c1bc936927e200342a2910304ce1b1c1c889a2801b049c03d86ad002e0de49b48683001a151437b836d03560fca093c01703b24244176801706f20e4455b821b05fe00ac836812685db49cc49a801706f249cc1ee8544824f271c2a240b185da3cf2055c3591991005e00b8d610e22005e05593f501564fc403d86ad06f20c6400b80b106ce003434182550a66209c2d08a6a81630e4403d83190a6625e2055c0ab043602ac00b837907223a8c0588127066e0c7418d86f906f201ec29b839104464b642278330824f005c0588ea301560e441bc86f900f614dc1118211024e0cc630a89ca81633a8c058807b06f2005c1c8833703b60bf4055831d25b2074c22580ce81633a8c055826705fa005c1bc822300a601ec0e98533026e00a422292170ea225ca055c01706f201ec05582ff016102ae8488391067a1be409380aa81630de400b80b107220cf482686770cda1a0c52685d724e502c6299807a802f0de40e78016814b1b243628085287628da00bc0a5126a0de4052801724e60e4490d821b239a145c05840a5814a11c405283911e3649ca093c683024e014c198821109fe17942f9827e824f0a042f7827681570e4451c40a58a8a005c03d84f506f20e44341909109e614b48a7812b014a02ac77a833113d102ae1bc8391209a25c418d861508fe0bf453d40a5889e0f1a00bc37900f60e4400b93f106321ab40528535220625e497340a5802e0c6403d86ad0d0627a42c2800d27e20844052902502561512052c3911e364fc403d9067024e250a00bc335069e01ec37b83790a5e1a7c84d853509be0e4434189352502099c10d8221087e36fc1ff80a52012115401489e9026e462c90b8017015611a48828e5c869f01ec1bc853507220cf4463801f20124a0422a43358a8a0cd4848839106f216bc1088221069e102c111826709be29aa2d7c5af066a0bf484883790722413453d867714aa175c30a4a7ba09a09f418d824c8b5f42441bc807b0722113c2a283c7878e444c18e831b0b5d0cd62a2837900f60e4419a833d1b22084453d8391067a08848488337089e4cd219ac379066a0c6c198827714fe28241264a7f866a04cc8489335089e01ea19ac12b026642441bc807b07220cd483d8c4d042229ee30a847e94ab41949a240ab8156005a501c5e5144d23462a58ede8fa3127490782bc85ef0bdc75e44ffa09613fc016478f805211121bdd46714a901ee03d81d900f61e3c37b837b072214f42b88131066e19cc6c5478f80f607642a1463789be1c3426084ad0122139203dc37900f50bde7a5845f1e9101ee03d839105ee039c3c7447f939626ac37c8a0888d329ec50242f780f60bdc2b4846908fe4132234c07b08d20bdc2b483910a3a0cdc23fc67325e111a6501807b07220bdc2b48a2314fe422c54082230a720e442b486f90b2e1c3425492f127820a6423385d10cbe11fc2c5863711a200f422e80d708d21f42540c5a105ed280e03d82f70ad20e4437c868304ce280c1ff4a7f9d1e01ea17bc54305ee01ea4e1c9c3192d0d3e99a834e94f7133c4f04a239446147a535c973242d29962b784ac94c715a480549c78dee4a044e34a5d85ca0a5252ad1170679293602a8db6948b01542224a39a09a0c6c4e3407b80f6150211bc93524e501ee03d8236946f12bc2bb4a298052007c09b4a25918e0cf250bc5112555282605f80c903bd26f626089bc824b31f463d81251919280e89883f293bf00cc0188000939709fc49683fe938f2bb41ff49a3a2620ffa4b9c9a312e6118c22e8ece92e73b5c22f8f968f1f39340378133067913ce28e843109e516de0f4878f28b10bde29c85b685e30bdc17845b7a50216b68048458878f19dc2db85b9069f271c19b41ef9cb632b203dc53d0a8201ec0f78935236d07be4b9837b1b0e0f1c0f78a4f02924a0454f8643210e2a520f7c973069e0f1c83187e30c72)))) (q (q (ReplayFast.packedGroup 6 0xdc617f82a286df005c552435992ee45b47d5433b8b6a356404a82fa8673189469543358e2e2d22197c11f1faa47cc358432d95c64f44516431d8d5e0c742a2831d016623ec1c98017036219fc11b80ad091a1ac441b905f050a0cb481f832923e22eb2196c5a716910c7605988fb239a005c0d8831d065a0cbc97d8a6f121218941858a7127262782199ca97185a4e54509432f9b3a0f1417f839305360384680432d96862d6c59d86b7099e457218ec2ff015e0e4c33f8a63046e4e3c23d86430d2d0c6e654862d15dd0b9e68d838d06262c62171c5af0f1202fc14d426797462d1c09f42378df211fa111c1bf0e9d0886207821084371a9c1e58c5a84334b841e488f4842307d456240a18f9a02820b7c6c303fa0b8a0afc10f009f18cc02741378ad24d92099c865255501ee7bf8f311e8a3ddc76b94971f19005e00b800d00f604cc4b7831d0d8e1b4437787b306e24a74833413382be005c19680af238d01ee00b807b06fa25bc34e86d10dde1ecc18c82492496415c040c0fb105901ee00b815f00f60034447407ba92611c44cd4017802e24d4694801700f6086c479407b80f608643d9816f0422005c099869f06fa020449a86830442095409b8335196d01ee00b893502de08643d98319042211c4099869f06fa0204122800d17e60ccc03d4211802e14d4099416f84321ecc18c8471002e0df40998537126a23cc34190571b121b2c36b8211044236ac74c816e8433005c09985350446227410c847111e624d429a8683063210a403d4219802e04cc29a8223126a1b0c34f8683046e088410c4237802e04cc1be853504461bbc51487350d8608dc11a90d704cd08de00b813306fa14d4111889d0dde1b0c34f8935001a1a0c1ac82188447005c1be82e7046d04ce00b89351a5223cc099801704372cb43d94133802e04cc2388236826704cc29e87b3002e24d436188f30dde320493941338f66005c34d800d0446086c00b8515126a187c09988f30dde1b0c2b782350d361a0c090832f0cf610c45f7809c84471a6c37780c30fb5086e479856f002e0df449a905120e6088a10ad2e11fe9082e81d9062802f057c00b839906720c6c10588f3002e15cc34186c30d4a0cb410d88271d3a112437f801d00560854384827109fa410c52289ac8637005c1cc815f06360ce63d984711e36266a18dc20b002e0e6447986830a7d082e0af88f3002e082c94d8131136e181c1cc84f908964ca200bc0170f6611c4196415182a238249be4223867208444e6401784460cb41cb88f306de005c6e9831b05ce086c238833b144a011c30a8516802f257400b436f801a11c4447433b872e25c44cf416f8dae1cf40169053082205ba196c15f1681099e36787f284471b0c479868312661a944a982230aca1ebc27e8dc10fae072c06488d48447057c133800d04460e5c4798e9d04360dbc0af832d0676043c23449538d06088c1cb88f31c96086c4b88544926700341b7888f82be223a214cfdb09fa16ec918422382be10a4111899a885310a40af899a885324cc479897106de057c2a2856b11ee42e41cf8428926728dc479475f84a6288c03743c785d628321b3d1b30c8d02ee05d806e866713f436b8a0d155a365a040c081063227bc1b3833312f1005e173810f1ba60e5c10d847102be003429a81330ebe0f1c00b4359808e1a941ac87da91fb131c37248f39c8e057c49a9386802f0c6418d8615002d1b9e41d840f0b7505de0bb90a10dcd235e1e68c5a911f30cc50c8c7117b22fb46754469953a30cc2348c708ebf223c47988d711fa1d7c499446997b21d7c682415f801a057c23880b286cb11a44ea415fa4e6088c006895306de3c6c18c8d8913621b5c47d897102be285c2eb86750cd216cc04e89ef048a28341b28ba30ab1285e939822312a60dbc6c488fb12e2015418c89b1026e03ec0af800d142e17249b9933f156649b250bd2730446254c1b78d8911f625c402a8319136204dc080841d021e3c6c365810d0d0619ec34286b1106e0a1450b415fa4e6088c47d897112a63c6c3688a390bae1abc71d8540813b487c026815f013a129c06091fe947349cc4a986af11f6088c1b78d8906321a9c4b88f1b0d961b444d88683149a38ec1118a3792e2150251ac0871e31288e99f836293df0c644d8836720fa27ba506d20d0ab127be18c8363001a36245dd8367232209da4e6cbf10a3e10442dd443188621064532815f181d271e4cc8de10eb615841e48c731581268e054817892fb308c3158ac692bb158c85c4953801a02ca388c71116ee27ba18ac315242d1ece3d9808106fa00340598c711a5e2f641d489bb25c51ecea49800d016602041be91c68f4318ac58346e18166471a31bc0cd0499187e28e87b289e71aa42a0444b8436266a214cc33153a2f6450c8cd3166a34121c8cd5113e10cf64e6842913a1056e9aa8ff48103020449a815a81030034040839709e50cde19b83b307522f7a19bcb71074e2e120adc081072e49ca095d22f0959020604089350256374c939412b8c3e04ac04086731c4902060408643001a02cc1e7844a802f145c5cd8391002d0206040812b0c6e187c18e86e1066d02060ad861f063a04ac006833d156e031c06280b30c92020219ec6370c3e0c74095856d067a320c2a0433d8c6e187c18e86e102550c7637a896e82b7) (ReplayFast.packedGroup 6 0x1504340887503b60dcc0e985a1059e029c35582491dd638a2167d11700de1c0c00d82d0814f21d40e986f906e633ec17980a7080e0fdc30a800509623e347d181c1059e0d8413e881302b10b3e76b8f9f0e72093c7bf8f6700ee0b3c01a8abd25ee25ca053c8750df20dcc67d81d903b60bcc1ec8615000a3e347c392f505023e8c7cf8ed70592036439c80a7038212d402d8f7f211201dc84c487585e6150a1e0c10d1f9d0bce1b986a122064a0434b83c103b214e432189b126a249cc17f88750b420bcc494826d05750bce21f86430272502447491e305e50f0637b853d27be0f02092c643138604947d243c193620f041b986a10d2e4a043219273072621d44bb49b780de45fc6aa49b19f9649ca4d6c24f0579267e30686c092f31bec55f436786ce32b24bbca0923120a6c4b743ef87260fbc4b74971a6e200b41158a9889b316d426c496f9986386a4aec6c50aca486a3cbc7971b5d254e0e18be68f2f1e5c432493587060aea426c6ad1099242633e89089267087c6ce8c2f1955242636186ef1fb10f161e28a9e8a030c8428042d1a3420b44a5748f38d421bd4360460fa81251b422b44d58df210845a042e78de60b9a19dc11f1ae2135217ed0bb2516132419d82fd0c910cee12485b10d5619fc307928b212a3fb47ac833a8ef31de497b9026871b37fc1c648d58b920e3240ec81d18d5228e350860d0d82479489486c70b6219f41248fed08162bda44ec6a10a6a1a5c3f9822f27f2498221dc43308764cc2040c6ab0101223e8188196911705a459f412b8256137a043c001010e0a9c79048778d4209243088361262a037c2fd852f051e05623ecc249002e1f645b3940d04f921d61c982ff1f960dc490d90bf01261f2a426c32126fd20be1f484f8905b15c40978a21286d20ae17f899a904f4c549514825825e498c530804b05010f1e3628249078e3e0c2ac87f38d4219f43f2c6750cf234321e3c24924960d8477783c7135d1f6619080fb0f5d1f5e426911a895b1c3477c84ac86fb0df465147cd9a22270464c45af83fa16ba3d9c57303651ebe124924a81030204925450ba3be2d92280c5010a151e4664183828433378435382188e9f4d4461783628e5709cc13684488e2f0064012844527051c262de91b88abb15ac2ae90bd019d1a6610793ef20fe0e0a03fc07f0fc91a5e013831f048220b218ec31d057118ce2b980972389187e38693fa8bab142405945c7841e08746a183828a13005c08dc1b10d6e20dc31187a5086213a42b985090d022bfc04d839516ca171c0d98169023624dc85382831a3630b22e3c10f01362d945a591248a9f153c03742f39e523c947918f2d1e563ccc17980dd01b23b4a284c6af0a1215122d3d20926d6487a2a7c0eb20dd14fe33391d28a13076421844e98b7a391a26ac16d0a9d10c605981b1002e188c21884d509d214242b78681201a143e2de92068a132d942de91b12482333a274c4e90c56491c2468ab90d1a4e4c4bf450395c60cbc51644e98c562a9a218c623002e2d943fa883720be10c226ac5bd002e2d743148471040648dc5d3448d861a3e02171c2e3057d11fe12485ba88f7047c19585c70a1d11c617d8e4688d327744f3842313a10cf65cf833c889721dc59c443194262a5c214d00317a50c1618282fd1d42033a1bec5bd06f9008e00e8022884b089c06586c3079e0924417879104b231b40e7435d802e0d72208c69909a90b5e00b8824807f0b5c55a400f807e003a179c40305e5008e01185d4881f1a948fe437d884a485a19cd47108310cce1ca8bdc85f73ea400142938d8a216c27b932c84034d5428140038006011419982fb040223ec149839b253a1b0c274843d086a4cc4353867f0a3a144c33d85b51ab20afc0bd808f03c50bee1008333008a1abc37d829311f60e6c55f884708f6021489e914485271abc2a2820184020ccc2b686c30de23cbc47d420185f601140d8853319261acc41e88350f023f243f782011926104419c840f0c4a339c67f882b18d50806022800305f60ccc47d839b0ada3aac274843d086a4cc477f84f702fa15646ac802d048208041498d6506fa45540cd82c085f706c417d801719261acc41b828517c225dc65290cf13c2408c4ea4411997632d46bb8cb285f7000c35683330ada011400b88fb073610442eb85d90cee16d42d982bf25d60254016815308aa033406582fb07a60ae412d836a882310441cd856d20424dac6038095108510461cd85a3108d103e6068c2b26463052199c8a30d12005c5f0840f0c4a0cca207c72b11164e544f042e3809a0b8a1e2cb6b14364e5461a43a589e24f0a1ccc97717c20cbc395439784fa0b6c2d2438d8cea0e94a1b437d985e459414d80270fb10116820804486b3021455f433b8c1e50b2022c003008a0e5447d82b905820dcc494831d985e09da022c00311f60e4c15c82c1185e01141b9827685cf0f0ca198ae882eb0e6c17f81748007000c4848bd280070c740d8867f11f602cc0018571201a3674141868d0d6620dc3d2888b070e21d2001c00305cd0bee14d92af25410b9e346801703621acc41b828517c244d400b8be112ee0d6420e85090bad000e47d80b30006463c0b481b10d1a1acc41b87a5002e367414182e71115000e47d831d1dfe02cc1cd884729120cec2eb8567255e0bec00180950a05)) (q (ReplayFast.packedGroup 6 0x444042806b02570b041398271039d044633986670d860dc41518227079e109413883b4814b0294095802b0052007c2d081108257005c052809b073619fc09584db0b3e43148ba412b843e04ac013809b014a19fc1cd87dd0b463f5a095c09b205202948df8573291604ac23b9119086e0e6c7fe85a7161a06ca095c1d703a20e6c5f19307042e51ba052d2050ae63a645f58877014a2424095916f078e1512095c09b0ae600ac014801f08660444952812a814b48145f5809b0cfe223c37d8fd91ef6093c052488fa40a2fac43b86131bf6223a43bd32101de21da447c5731d32223c9028beb260e45ba447c61312e121de272932090eb080c6724827822e223c801482592da17544ba4813943e1754551455d8ad61bc433186d50cba15646f686e903960bac2ae8093236a03b415e47f3802e2d92247c403091e1f3c96a80888f2314749b5478f848a0f3237cc5130889021e0438a348c9b1abc08685090701046e5ec811b1791164607b85858a9616420bac0af1b3a285417f821f02ea1612307c3950cfe1b0c3798fd6892b080c5ea4045808a12540d88c98808b125464c801716762fd418691eb092a011461c92170c1e29b464c82fb16b21adc672884086830aa41f040458682326c90b867f092a005c59d86c30c1e29b464c86f3072a3f5c02282030c9a0d0485d8c9a8683485c1a08c39001a2cec24a8c990fea20dc82f878f04061be23c7c3411872003459d849519321a1c17d8bf523f2043c8a88c7914d227521a0c49519321fd441b905f242e005c59d83410df32c5c5fa434187b2125464c87f510821ed436d860f14da080c17d8bf506822cc4141829f16562b52307c60f092a326437c847118ee18a43168c91043e2b5237cd41b1922062c24a8c9903621be4027810f203a2fd237cc495193206c41978c788c9b37645cb4495892a2752325c69d133d1256307849517e918ee349834d262e411a24ac63b061a19f4645864d18721bdc3258c79023a49447f58185190a1e64199876b16ae29b456a895d032e125463b464b861a1be464d864b0a6a2e5c63f83b319ed193637c8c9b061a0e9c964811d0c9a31e237cc6f917e91cde08e89690ad3417c14285688df3005c59d830d0d361bbc90b84210c262e5c85789d518722fb41d08c7f259214d408e8c788c97192c64d8465242d192e325863b1916193461c8b5324e5192e31d8c8b0c96485c39b8c9b08421bdc37c47378d8628ea37ccc390c9b375429a8c7e8c9729b408b939f030a32143cc876b09ee158c31a8a6c8c7714dc63f863b0a7231e231dc01716763f144ea460f802e2cea23dc28520be11ea2b4c3290cb24972232c6ef08410ede1db90a6845723bc6f08737019d02ee00c80ba842f08ac10b802c829703d40a5440793be019a1fbc0e1247d0f967688ed50a963afa1e9c70d285e4bdc25343c7813634cc27b863b28d23b9a1e2c3cf01090d3e450845285fb02fc05e83cc859f17a472d42c58966121c3e942998f6e460213cccb117420ea461f4245838e484a120cbeb0c9a4744325421ba7da5002100c6c3079e0214232871c83cb254c0d9417d80361e3a0a8c45908ae0304a5b412f8dde206a092c12f0006150c90983cb281604942a1853d058a484c1e586ef000615c40a88abf113905465f38276825f049400185430a7a1a84097881b10ee184436783c702a2020433b89af2512113486e415190361b3c30886a10fe6000c28f8b95113a1e440148321282e05445dd827f25ea24a414480c1254d04be00181250a86116406680cb07a6209a092c249048a000c2a19273024a1bbc39a825b04aa2fac0f0839b0582086c60c41258a861a8414c86c10da20794124854305321a8436086cf025e137c00182c502fa33cc4b9860f024905f62a1853d0d421b0436886cf04822e4c13c8a61282e05f4412820082fb14f436786d1172609e427b817d17cd0a66001812f04c2096c12a81e105320e6c3c582c0853314f41cd8571172609e4160819b231d09e613c82f11e8504be12485430d420914120800305321b0409782c483cb0964129908c825f14f40f2812f02520444127c15721ed079604d853d0da21b3c0d984f9049e070c9a681e4858b000c0f0424f8a861a8433e84f7049e312a14cc00304b6095422481e0852f1b4436781b30386502a13cc4df06ca27c47ce424f864240ca0f2d20d052d04de14c82788007029c5a9854106e6093c0538407026e0bf4001946706e604dc20380a72176093c17e8003059e09fc2b4867f126d000e2b484d500060b14a4a843712520792167cc93021a0dcc10182250b9e076482e810f069e1ac41cf883720be0cac5b2922307890b1633f837304ee000c6c183e501bd093e1fb80a6826f029c09b826104a609245a989290a8228545a987e5168104de0538b530a82029c5a9854303b20dcc0538b530492101c086854312661ce409b86f90fca093c16782c48fcb000c1ddc4370bb10b1676b805b1efe0f640e98f87160204fc1628f451eaa06dc84583ba8df30dcc5a982490a8615a433f825503a6000c5808d8307e64dca09bc0a716a6150412480a707ee04dc22b44d5a2a2000a203c0a706e60fdc49984d487ef2d4c2a143bb9f0e3c0484483bb1e290bce33587e485a311c417640a7a176029c1f388750df21674a3286d8859f12c422c40a785e6) (q (ReplayFast.packedGroup 6 0x9c07d80fd1e763d3408080f30fa902a600580bd00621e242b592491c42388c2d182b6806f00c40058597000e00dc9d98c5d0fa500c601881a71e09011e8bf8ec88063011c09d8f6f00aa062c005819903a207647a680311e7614bc9db40318b4203e40db8ec901a6016c03980071ee600c43a280a9029a12cc290810480633dcc764803101a61c9471780891ee212142068ddf0e1902a60db80070e8a02a43e1873f1c3e0b0c1d7833f079a3db2023c13b008d04f605e917e8277002c0c58007017a4eb476488eb026f16847b9412d97ae3bca01bc0bd090a124c3c48f048017002c00380bd006e3dbc9d68ec90a7a14840968f7327661c643a2852f1e763bcc7a68199052104b605e8fe281b30d947b9403780aa002c7108e231012102c2208485006e3d3406c8103004e03fc07d8f3b020216c482593130d3a14ea080c40b000e36fc22b845510463dc429080cd09623dd4779854b0e8e456c239829b214503ce08080ff0816388471185c91ffe03cc9894103802e04f206cc00b00aa102c22085731d32002c02a8809081611040528007017a388471180d9275a3b2408183ad0b9a3ddc9899007098213142648f73026e118c85189d2820702f49d6800b00aa202408185c904f9040e02a88090816388471193130ba617b4079c52d08ad036600580551012102c096813a806f002c02a880900fa03f46ac840b088200dc2b981a10c3651ca01bc0551012005c2774015941617fc50c400b80163dcc00a800b1ee614747b780d90a0e001c05e93ad1d9200dc9d9871b0e92506c21740d9817a117c9d68ec8802b14742488f6e8017137c2b7851d23da12fc1989008800f02f40038f730b4200540c580071ee6168471180d9033206a40d58f4d02063dbc0058f0501e63b2401880d3000e3dcc05e84e51eea12fc24741038b4214742a28dcf049d03660798ec91e3e058479d80071ee6002c05e90df072a168406c84df02061eca079c00b000e3dcc05e94951fbe006c06a80d98b42093c272815709be0e5425f8573036641dc6a893330a7903562d0801582ae077a005c0071ee60354079809700163f7c764400b800e3dcc079849b1ee2121406a819b1e9a069c78f80f7035e062c7108e2302c23cec86f801507e624dc7ba8f6d1ed612e42a582c901b2002a079c0f3000e137c7b940f381aa06b40038f731c42388c2cf40d5800e3dcc05e870b12523b2402d80071ee641e47b78e23036a070c0e381c51e9a3dd47b68f3b00ea058478f82b50f163dac242849b01b20b247b88403097234b43e7401583763dd2003c0071252001c26580bd1c42388c764801501aa3c7c3c581a7211603cc209870d093e13148bd81c31d0903ce02681a70f16303c253851b0f9626cc46340d59d9200547b781611e76071429780d1234200a4710815d1c460bcc22f84571bd2485a00ac007017a388471180151e3e058479d81c50a5e03440ae82f325ee3ffc7bb803d88c6011200ac40b0f16069c84584a522f6032c604851d01aa29142958139200229f2003ce211c4600547b780071e7600f406180cb038e03cc76481611e3e015428e840b1812291480384550a5616c439d93130f2103ce00a80478e063dba01ec0151ede00f40038f3b017a3884711917f1d92058478f804703ba207c5f34047817a00547b780071e7645fc76481611e3e147402381d91091011e01e83fd000e3cec71080bd002a3dbc8bf8ec902c23c7c7118ddb03bd001e29793b71e3e3c147c18f4d031a07140ac80f30e1a3dd40038f70807b00547b78703002a3dbc13f82770b9e015c76480171c42388c6798f1f02c23cec20580d10a5e1be401e40159e0a035c05e8493002a117c22e8ec91eee09b403782731eba007c7b582a72296435c3968f790e1e0b2c17a40159e0a0054764849301ae083470c8182807b3ffc22b40159e0a21d400f8049008e3d7478f872f1eee1714249803d041a0b843b987c9085a005421742e18926035c39487df1096134c0c5818d0b2e0b847a6472f892609cc7b5914b0e5e1dbc87a90d71ef121d605e806e841b12d47ba4015802a0474106442b892610aa424c0170271123e2478f708ceb121423841058e1a3dc206ac6770cda147452640d1820a14bc8d040bd81de3dcc06080bd017e3dd425a80e718323b24782867501aa03bc7b980d11c3242ca33ac0bd017e03040778f7318323c14242848b247a3dc206ac0ef1ee603547bb84631091035607780c101aa17a4073867481ab03047108e2310ea3dbc7f28c090bb6280c2978f3b01aa03b47b540d581aa038478240d581de3dcc7bc8f75037e017425b80d100e600fc7b68a1d01aa3da243ac0ef1ee6117c424c0e71d9119d67648f7308be3f947b745a79b6a36cc36c44f38cfe3f5a26dd0bf07fd0a0e0d98283241511de18686b723d221d4420446f843e0bea212c10d10910f1e2248e87214d0ed66fd8af715310a8e34e84f2842f30dc23741d7815e087c0eb85d9042e0ac497b42178cfe01ac10f81d70bb24dc436c84a5057d075e035861303ae0e4c1da41d7814a085c33a85b30b920a8c10f861300d619fc7e981d722a215ac61b85a1161229d2151c61305460ac42a142a38c2601ac15143b59c220a8e0908544842f087c6c1861300d619fc2a28fd303af0ac42a0406b8d8619bc36286cb015e087c8dd86430bae) (ReplayFast.packedGroup 6 0x20c8c7921e80db121445d88bd0db61b3c37886f316b62ccc03680d5067e043435b8837107e21043b387b10f6a034451e85990ca2166c1f081c1059212d406e8785090633a40b5874b212e0ef406c857516aa13dc31a815f234503662ca906902da265408a81930556022a068c0d100db01b406bcb6523460294389406d8de22d243798b3316b622ec45e8a3d01ae2d443458def1f8e13ac3fc8c29106e20d441f88410afa160414287ef0f621ed4286859b07be037416484830166401419f806c81af1b6c36786f30de22d6c06b8a3d09fa06c435b88370ece02b431a40d7966628f445d88bd16aa02cc19f810d0d6e194441b883f10821d9c14287b10f6a0cd42cd859907c2107426584b501ba15ec16484af0f0a020c0b586dd0325035637980b281a31bbc5b480d1244228045af40d18dde2da43788b5b0de62ccc35b883f0f62166c26588410f6a0f841778b6503e21c4a05ec04d01fa068409a40a98b623024813406d8296149a034c5730736026c1418b2a80cf4be45b44055a3ca503c02b8842808f05b489d4041838e510201bcbbf257a1562018cd45002737b417588f4801702fc16f945e800f004c76480bd006e3dbc003845f1ee613048b540079eea00c40058f1f00263b24019800700da03ca018c0411ee600c405e916a808301047b880371ede100c0098ec9000e036c22f84872836441a018c0371ede004c76480411ee2001c2608f731eea117c9d9803118fe1c642ba8298806f102c01b852108a63dd48c28f73250e4bdc0098ec900823dc40038e211c46011c0688f83188a0bcc7a68fff0abe152c7bb8463139d011e7ba80131d9214848c28f7301b63de4258800b1e3e00cc0208f7100f2001c79d81bf008e3dac165915e808f3dd479d81bf00263b2406d8f790196033402d80411ee201e40058f1f000e011c38c90d50e8a07240a58f6d067e3942023c0131d92036c0058f1f0066001c033403780163c7c0098ec90066001c0348f7301b600dc7ba85ab01e500de01b804725ee18442a1403780d2011c1fc840b0082001c7108e2300aa4bdc01b84530bda179428980cd0cf627d48b290a280ab015403480411fea002c29980550ad6165c0208f71008e0fe47bc84bb1e3e014440480a90316066c7a685911ee902a671192550562168c6a6405580aa011c1fc8f79000e27dc1fc85330a6e1ffc22883ad087e0bec4dd405580d23dcc023840b00823dc422985330a6e01541d6843f05f632e2034c0bd0982138c7118e21017a01a47829185098201047b8804707f23de425d800b1e3e121425080a91e7614c47ba855709ca165c2cf80d51e9a06748fb40d581ee06342c240a9817a01a478284c100823dc402383f91ef212ec7ba80131d92034c0058f1f0066001c0df80fb26a63d343a3818d28a5011e0098ec900823dc40058f1f017a011c7b984c1230a241479d80691e0a034c7ba84b9037e03cc07d87471e9a430c05440698946395a023cf7700263b242318c7f0202001c0098ec91eee118c0058f1f0066036c03487190e8a4d4c0df8f748027011c020800b1e3e001c05e87031fe224a400d8f05184a12a400b8013131a062c0c6811f1e9a275c0e18727033e26da023c5a10e61010605e80411e0a011c25f849b2201011e7b9870d008e3dbc00380d70e324ecc06a8ec881af1d140798f7481ab01044948f048083010406b81051ee5010605e870d0a5e3cec7ba84c50a42002c78f80410316063406a8f4d1ee612d407d404180261c340058f1f008e3dbc0208189090a3dd40448bd701e5011e06c80471e09036606c870c820b13142d091ec8207034c88f4039854e0b2c3c640139ee6035c0058f1f0072001c0818ec900263dc47068e2e8027004c023c0470e19040e09e80139ee6001c7b788eb10963b2439287b7002611747bb8103059e1c347bc8f710c2e1dd2009cf731ede001c4758ec900163c7c0098507020600dc29e401390961ca43a080d7007210ac00981228207035c0058f1f0072001c2978f751e7603cc07a8747212e0f44425808902463dbc24285070096210a079c00b1e3e001c290852f28c63cea06cc49d00a210340038ddf28420362023c52100163c7c00380bd01e614bc7ba8f3b037e4d4c802871f216a011a079c0bd1eea040c8bf80f28207131438680bd020640642a38105059a3dca082c52100163c7c00380bd096a14bc79d822309a203ec782819b17f5040e3868521098a126424e8f731e0a035c25a80fb020314bc79d40fb80e6002c78f8007017a03d40df8df705862332079cec90e1a14840058f1f0066001c7a680f3090a126424e8f730a5e3c1406b8f3b031a04b404440f39b7e103438680bd20324ee48c78845088210fc7b98057281e0bec3e640a98a962ee201bc0bd006e45fc7b9803708161c347b880551d92036c0058f1f0066165c00384d710161f7a02ac485091611040288f04806f3dbc2cb8f730b463dd425a80371d9215040a8869d250500de00393b300621c8c7b8876f171a1f4a018d3b318ba0b12005c0310016388471180a9006e3dbc02a851d0816040c40493a501fe15ac25694730b62412a01bc00b026e02f49d680371d9102a60058137001602f401887890ad6132c05485330a3a3912054c0bd275a3b240548f6f006f083401b40a9815202f40188789090a01342058103088a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac0f4858d058e2bca064c0c905c50236029806b2182087c1588eab045a054c2d987c10a660e340aa85b5057e02340ef422d80a613d403580d9043e08b426a8d9b0a6a4e1a116c05300d614cc158821f050614d435684f50d02146c84f8d4d0bb2097c1b9827106d61bec11683c927750a0e029806b218216d415884f5043e0a0c21e82930a3e013602682be852714d4367856f02964e1a141c05309ea01ac06c90c10b660ac410f8eab0f8214cc0a9884d02f614d4141825b0bb21f941dd851d0f9a137c1a18a188507087c18e41e38b760844064c01d0b5d014e18f80c903c60ac427a80990c0e014c15f41e3819219dc8e18e46819319cc15886810192372c0f1867301922afc0f041e38ce60ac4064812106e62afc504916507de33ea064c533056203249988eaf07fa4a72064c6cf063219cc1588681019224dc0f1882f141245944b741e38d9e320c14986810d9e19cc064893707e60ac40d382bd185e14bc1b040c985260ac40f082990506069c0f180c902aa071c8b289ad06c10a0e3678c8283c7078c5f380bf05050a66367831f03c219cc35682b109ea1a0414c42938d9e0c8418f86730d5a0ac427a868107f64a74016829303c20a6615f86ff0f16320a149c6cf19060fec18f81e1034e0d4c35682b10a6a098c15e9431052505ee494837900dd05c627a851f0a660ac404d929d02e205ec87b8be70fa212aa149c6ed0df50a4633f843b0b9a1cf2141d165057909f68e39387014a2d0211ac8251b46369436c42238e1a3f74254421b888a014416040d592c60354523811d1461085e22b8459005618da106c629199107c66708c0b074e313a070cc27074a2d8204fc6d10d962afc1c98c370dae08d4158809f01c2302408240e18da21b2c55f809f043e0e4c0f085a1102e085c723409f8da21b2c55f8393106630dc0f8918f0da21b2c55f8393186e1b5c11a82b1013e03841068217043645e407681dd018630dc11187b907d2114a111c02b08a5086e0f08539106611c415d829b09b20bb2106c6d10d962afc1c9834a81c30e4c36886cb157e30dc1588c08813f1b443658abf072630dc158820d01c245e404f420d8da21b2c55f8393186e1b5c11a82b1105e114a0f8c8cd27d603b4927409d905e02720edc01716b50726122940a8387005c1c041ad86ee005c29a8124835706dca1240278aca4e42011c027004506860368b68809301243af419f8bf20d720c9c6810525063608b8190831333dc32c92dc8303043435b415d962e06140a6c203021e472426a414b843e075c17d413d86e633ea09dc32f198d04d61e1924c825f0ddc45141238b42093a043c2f702c23cdc22f8f3480f7058476b40378d7e3cb2018cd2f074e31c2009c6c50026431c09188b100621a0427b85f4806300c42b080371b82150201bc07b006e004c0598123025e37848638561158222c436285551bd249cc2ae85f480f704bc091807b0062005c00990c70c821bc43f588ef006e407c3628135280205a40e580cf01da30644ba813b04360e748508027003638441178a2f010e2b2455483db15c904ee0978561026a155c23c86f10026431c320901f0fd650040e592e111de30644068123006e22c435186c504361f6c2ae801b1bd2227a09ac03109fa1502097c123006200dc0c0894282472e1c009407b802e004c5c38b09231e04e2018c031025e004a018c0130d4600dc1a84013a03e1bc42b0807b00260664a00855b0cd623f401840138ac2004c33585570d4a5022009c037002637b461b864680f701ec3ad86f10d4e407c2b081230062131c2ad8557033a198c5ee4015821a019c09a80151a4504de4c08aa9023a2b9200ac11d002904d60868cd28247271c03dc07b0246484c01b86e0824701ec0918135017e03040738367006e005c1c08615135504d60e380372742071c01b8ded0cd650040ee819d0de237b432e8bdc8247394c07686f10ac223d4375866b05be155c263812280f700dc378856100f6156c2ab81c30cd61f6a03dc07b0de200dc09b8135252a298209bc0cd14ed04d603d8cad0ac22c7a03dc4c700f6191a096c3d71465048e80f88cd01460ba4a00407b898e1bc42b086c5002619aca00807b1e5e4fb401481d708f901ee26380130cd6500403d847d005219fc37893ed033a2f7203dc017006e349c0ce839c806f407c37885610d8a42ec09181d903a64e6c5c081db1be600dc56080cf242623d4375836905ca19ac32e940116124fb400d802908fa07647f88541009e3f4c002861507ea01ea091c6f10196158436281d91582131c47e86eb0cba0fca08acd8305f5041627b855914c2498c90c41018bb2409c2d98af681f74d5c2e940f78d1e43ba079c5b30bad036633f8c2081ab046408b8b0e80db2d9438380d7147a2c940368b5501062622068c0a508dd01b68d1806d01a20bea036cb2500da2c6418980b303622d9406a8b6b0fea0ecc41b8ad31f9d03565b28565234619fc806871280db06c45b28565234619fc38980d516d601b4353900d12aa2cca06ac0d516b6020c0d886b7106e035c51e883f0f621d9c2b28d9516a237040b480ad032103565b28b2503621adc38988410f6a15948d186c50cfe402c59980d50f462daa06acd351331034610f8aa481072f848d180d7009e043c21b81b1147a15bc41786b7106e1d9c0c8819702d2) (ReplayFast.packedGroup 6 0x473c8f28946822301e403a9039084622aa077c07900ea315c40087ad0ff61f9c5d2919b10bd02e645a88690172246c29a890d023a238c064cd7f233502e643488b50dee01d403b80b9121a23fc471919b03f61e9c3d487ab040640bc3be876b030a06340878883019245444958623124d03262b8807900e6240c2678497083a4f7c338851e81733f14471405380a224ec4928053123a13c403a8079002e154c5ad88010f5a466c60e4053801a14d45ad8cc710d604746b9405180a2014c4ad408f904e232a046d281128d014e37b867d0d8a01c44af893911da014c4698017011a244c29a8002811b01d403988bd23360ccc3d58d3b1111014e03a807706260ecc1c787a70f5a40bc4298317123e003429a88bd12264b44437405180ea01cc00b8051117e23c48cd87ab0ed6014c4468d39032a245c0878a61011a1a042b1900d1149023631589410c5a10dc485405380a62504311895080a70e54379884680a3005c45e8051169a023402990bb1185014e0288b4d00a6023434d807523361eac3b5862b031a21b442e8d6d05cd0236029869b00e6209c31592b310d9014e34d862b2566221a028c67d0de60ccc44486c500ea01442b1921b10b2225c91a818c80a301d40398053032a01443b44053823e244a028c7e7205e40fc19486590a1a42ec464404d8d021512016c04d0ae20ac401681b3011e026c27a94370056463c93b805300a220141fd835880a3014c0268571056200b40d9809b005605d42b8802d09ea013415881b30136320c0fe402d80a200ac046802d079d0236064802d8172013415884f5105a04c4094802d011a0bfc077408d9d4243e2016cea10172147402681d5056213d44168131025214d40158681011a14b45f2802d1dea07e491540ef80560ac427a86810d52444c19181f31b4d032628e8533009a13d488b80b90262043c29a805100561a040e180b3143e3e2476680c908be3e2c0778845098214b45f2947b261d032661d8c9d1732479c59e40b98a6a0134028802b0a66147405c81c30166287c23a40b983aa445c2e8846b0d8a062c29790170e3a1224145930f035621143b1865f01724602046c5c10c2901360cc84f5286e102c02984f5286e013417f808d0886087c0cd8814811b013427a9123286d013602982ff00a613d46ae809b00fa014401582b1214e01341df802d02fe02349078084811b0ac404d804d214e0754340829b241e0334125932080a700ac0598535038601441e78a1f1cd214d4299897900a314d401586c30562014405986f3024211c410f802b00a202cc36182b11fed014613e86c3056248e437981210a661a9427a868102de0ac44bd918912dd013680782c0805700ac04680530d5a13d4340804d00a203244f4821081930dcca3381ce80a300ac028826b009a00ac046853500a61ab427a86810192088400280b68193014402085710056014c35684f50d0214cca1b929d26de2fac0d385c704c6032489f89e88193106420d83b70a090146026802b011a014c35684f50d020124860841704210106020923880931b0c02481ce80830134006853300a21b1c1b9813d0082073a028c02b011a014c35684f50d024304110899300a102de73d826908cd014601582b109ea147c8a686cf00a10136015821d049213d40298681009a1ab401581f5016e15bc0648153109a0dac1f181110d021ab4029815306d615bc42683e3247104460a9856f00a604a40b981708193013405b856f00a631342998e98816f0234723405186e60bfc1fb84da809b00ac362901700a61ab429781e71ac100ae015804d0a6a45342389386809b146415880c9009a0b044948956809b0ac4755808d0d02044449483f1009a02dc36c404d809a02341f8805100a600ac35684f50d021b1c6f5918d0886054c280809b00a61b1c86086ad1aa217cc702836a822313d4064804d0a66023435686811a060b649dd8d030cde1b143ee8c2f260220ec80b90e509550326015808d056213d406486c90a3e04ac0f186c307e20214113828f0221078e17f82c112520fc40e783eb0109032602682b10056023429a8eab01920ae40f182d083fb33e4a1b41e380a643042f386ad09ea1a048a68607231a09c442640c985623aac02680532182179c27a86811912023429a802b0192313430382d083bf09c41b140c98d5a054c9a8836a809b023429a8615009a13d434086ad019200ac27c808d00a643042dd81fd165614cc8048454819300ac04685350191013601584f503be147c364804c83bf00ac046853500a6077c064c0050191077e35686810dce4302064c2b109ea1b24233851f009605ea026c02b011a014c35682b109ea1a0486086e7286e27a40f1402b856200ac00e804c8057023402986ad09ea1a0401590c103be03240fc847e8193077c01582b102f614741168053218202342dd845109ea1a047ff82b11d5600b409480fd0a6603244de827a81931ab415884f50d02146c74284a7019108b63568053005643040ef851d09ea1a042dc81fd1b7e3f84681851b094e1e2a0efc02b00a6105c860402b8a5e0ac40bd851d067e14842c185d10912010c02e81df0056100415f914721d611ac4a780f90e8e1c040f481eb0b0e30bc2c541df83be1b146349017010a445405b858c83bf12240e786c5067e14842ed9017010a0d5c5788587016e)) (q (ReplayFast.packedGroup 6 0x11c20fcc027002e079c0868efb07320ac469381f9012608e20fcc56b0e2d024e47786f1132e3784009822b25c2024c5f1821480eb080c03a41d78de2075a0f3c0270165055e00b806c827f046c013938682371a6c9598e46817b440c2f58ae880f33d7c03c88311e15009e05e86f3029642ec013404f8d5e3c440d04027827e23ec05e80270de61b0c70883e711ed009e47d80bd009e009c33f811b027e103c0ab88110691055e26381f8809f04fc02784c3081d013e08d80bd11f6183c3578157009e15120abc11b0de602f406080bf0b62297a09fc0bd11f6183c01390bb027e080c0f3413f802e027409f404f8cfe005c3618115009e084c9898515263d04fe0d8801702ae52340f3409d9c7e04542b784d5086e0272099c5b11086409a08dc017004e1a9c0d886850d6220dc1428669017a0414947811b0406043c08a8132823720dc14286a70cd202f400b810511f6080c30791510bae107409f40bda4e642ec10d80bd002e06c428480270d5e1bcc37486a50d6e20d43f78d0b0236282c67a902b19bd02f605e90bb0436394c11093d3081e0f1c7234221817a0e54808421b83b202f2108d25b043502f600b90bb0a1202f4357800502362a3c00b806d0d6e20dc82f90031415082e28486af00da046c5478e61141502f649f8b8124e6005c37990bb0a121b0c1c98349024202f20fec6af0c2907e600b86c3067245ba05ec471040602f20fbc0130a8502f65ae923703f1009e0fb8027017a391a0fdc1b108e2080c6ec81f98bbe2f1a013c6f30aca403443f86630cba009c2ac86e923fa4e241818de7078e46d20fbc0bd24e5079e00b810482af1abc5a786b1106e20d482f8157083a041495581a115fa07dc101885703cd07de313832d2519079e61681e719cd055e3588837050a04fe35792ab034204fc9e28627152d04fe35792ab03424f1451641058d5e200c0d040bd817a1abc0098544817b1bcc33f83330ac6004c00b918f03ee298408280bd027e0bec0ab936683ef10dc8b841f383d205ca0f3c6951b89078e1d1817083971f9446a8114838709247c194468357189c61640518ad601ac8b040498ce60124701403f80a200fa007c051001d0696028828c834701447f3419980a244420cac051124105fe028870082ef0144241417580a21c120b9c051090105c6028894a82df014484c415f8a8600ac2a241539a0e14dc09ed28103dd04c609e8bbd1a0e005c4ff8b55026233d4377869b0d86054c62c873712d2330482f9003207e2454544810f04062afc8a8831a82a704c467a91971a0d04f6683813108ca33d2098c01716aa01140988cc1084e27fc960830d182904c62de8d070d8624c429c81ad0a6a335c4ff8bbd1a0e005c5aa877f15121bbc3618abf251d04ae5448129a482330208ccaef0c5633d2088c62319fd03f6359883720be0444195815f01f90446359883720be2c5c52b9241180103f60d886b3106e417c58b8c130c4a2fe2077c0bf01823512072c2fb2552039408a40c9823a15a2047c08f054a0a9c71c408f9bf20a846fe40799ebe233c1528f6080ef01dc881909d0dee33ec17f892900f224b40fb8253057501e607392f480ef440c84e86f707260bfc4d589cb047e09fa03ad237156101a6087806880e303f43c8405180e2014435b81b100a101ce00b81a080e323b400b88370f4a466c036805180a223e403b807300e2005c449407180e201440f0807300ee256c03885390a6e023c44c407390de005c45e807900ea01cc08b818f0ed21dac81787bf06820caa03cc071111101de03c895f12b61bbc34d80c900ee014446d8cd10ece25a2064c07700e221e203bc07100f2032403b8891002e21cc8cd87a512b61bbc34d896880ef01e44ad807500ee33443b2863923360e2c1cf9213002e2302064c07100a201d443d80171152466c3d5876b031a218203cc94d00a201e403a807711da368447c407980f201dc3d487830c46473c4a380c9117a03bc47640c992b6032449e40ef927a256c03a8077281e080c0fd40c98452503a038c95b00a201c205cc11d23cd023608e8cc680e323e403888ed074e01d403b838b0f4a1eec9a5407192be0234038869b0dde02e494f80c9242632b48d9817701de0bf405140ef8796306478040c98dde1a6c0468177019201cc03b92132366072c1e683771e0d02e604686ef0d3601d403c8077017205dc7a740b9811a02e4064c6ef0d8619f40d181a50db102e6377869b00f201cc03b81771e110236046894d014a48ca046c9070c4a2532028c051011a256a047c07500e621c442c889b041634e2046c00d0a720234457886303b221f408b80c911bd02360068537011a023c0ec8872811f14dc006808d011e076442a408f8a6e0034046811d0192076443c408d811a1da481787e7011e047c8d2408f932a418c459408d80ea01cc69c819500a704644ca405180a601444ad801700ea02e4077808f10c614d443384f10aea2fa43fd87c520b20232047c0ef117a01e403a81110aa619547dc855100e604a429e8923182e42ec0478880825301e403b85351232103c46f862f23361ea43c18621121d04463fd88010f8a1eb48cd9281128e0444470853511bd0446278857520b103be03a807900ee315c81c8d730ffa10743c180ef132a04644398395022222b42b98dcf16ca1b0c31188c1116e) (q (ReplayFast.packedGroup 6 0x1974332833f021a1f841b540e993062b9c08e8aaa80cf19fc3409448809b005433f8681289900d600a867f0d0200d47388045009a1174a268e6a809b002c72780150cfe19f40268e78806b00540058e4f0cfe19f401a804d84da185470082610bb6001c2db89291b0900d633e867f1cf2001400a80eb001617dc97a4015808a00d400a800b0cfe19f40268d4100ce354c074827b1a7a18542ed85b7133a34c2074c67f0d0201340338d530816496a033c0cf009a356c22e8d6328ae033c0268d5b08ba358c33f867d0c2a17a46b384b70bb600d406e80151a8234f407181991a6e06fc6af404d806a0054067800b0cfe19f4340868328c2019c71580ed1d22013475386150bb639c413580e31c163744a2d85b72192363438c916302c203a46d640ed80ce19fc340843f019e005471580350da6102c4ce925b28e6363470585db0b6d019e01a80150cfe1a0422f846300ce38c4713843f133a0eb41fc84851af237d40e08e3480cf117c0338a2b04d639ac34083ac80cf00d4163845f002a033c005867f0cfa1a0413d861500ce381c205899d07f2038c5228d751c2e383c6dd8d99096e06fc0e640678bb60b1c22f800b28c2516c3bb90c92152425c38c916300ce17a40718e971b9a12dc0ca8e9280cf19fc340843f090a452c34086830cfe237421f86d3133a12b4000852f02c235ba01ac015019e002c33f867d0d0239646a38e1d28c200d438c90c9008a117c2318e551cbe0eb41fc86151bfa398ca0a40358016060c72a86d30cfe1a0421f840b133a29142568d9f080e14bc0b08dc2802b033c01a867f0cfa005403380051d4d03a60d3813880cf097c738401581d203b400a829d0e720a7412f867f0cfa019c0d8899a80cf002c72f8e13053e392200ac0ed04be03a40058067006a19fc36a867d0d021a0c0b88fbb06be0d6c0e981b101e2005416081dd1b32069c64741dd8cfe19f42e18d1c83a7002c067805b1cbe3a246eb81bd034608a4758417181da097c074800b019e019ca3080350daa0ae40788e5f1c2639241148dbf1d6238dc74f40f18cfa06c458240ed801603a401a822b050103a6033825514560112033c06704a2352a033c03501d2358c0d8867d0cfe002c6a380cf1ab634744ac868300ce037436a82811a7a03c4974820505820ae42238fbb1aae0d7c1ad84b31a9e34dc16481bd02e100d60ee81d3019e03b42f785f71d4e3ac401a8e1304a239e201ac2cb0cfe1a0401a845f1d2a10fc4ce8485130a364a01ac03505960aa487d40ed83a603b20eec1d3001617bc72f41d383ba002c0e982511c9d077600581d31a8e033c72c84630bfa176c6fe90e90e420a043ac81de83a7074c06781dc83bf182c30486830c99077633f8681008a01342318e91101217dc21f899d00ae3aa42428d8d0382382a0e9c0cf0cfe1a04022804d1aa610fc4ce88090bee121469880571ace34f40e0c2cb130903c669e85c51aa5023e005808f1b0235d414f8d7c81db358c074c25f1a95038e33e86810a5e1502067c67d0d022902062c46100890136230845d1ab5002ea3280e308a2002c182800b03a6013205ac6d30cfe1b54366867d0d021a0c09c823480170314071867f0d9a19f4067947f06da002c13880b501e21d4455993ab038102d6071800b04e6096c13880cf0bb614847388d4b000e036c37e8e670bd214bc73e8dc7096e08f2005c0cf01c651fc1b6800b060e03a405a80c5008a208473c8e7108c6352a005c6610cba033400540b586da51fc330865d01e202d49a48306819f031407186cd019e520c0e382f9060218fc1ea40cf819e031441040cf81c61b343f580c51cce19f40598a1e809b19f402640c5818a055406580c301c619941248e65288d031607186610cba199406780c5019a0b7416d81df0015033e07186d30daa1a0434180ed03ba4bac22880ce81c7038c115c67d0cfe1852071c67f0cfa038c41580e3045608cc33e8643045908ce33e867f000908b64dd8eb0845719f434080e30cba1b343418cd3034231c439b8a1881c71a0403a867f0d0606c43218eb104560ab416c8e13045a08bc2ea833f1cf218a43118b65040a095c1b9826f1c62358c16a91410eee425c1198d93055e038a117cd170c62347a116c67f1a2a188c690422b8d0201d40d886431d62261c0d88e490c321a0c5b29257142508a67538d63008a208c22f8e948383204c733414d8d220ecc81e413b9bb2053489b407583ce060442087b5107e1ec409d8075004e07e46248cc70362333c66689110c4e1a241ef91d705920114835859b038212d406e817083f307e400b82290fee01b2114c1b1002e0cbc0364227830220dc82f806d162e25f2110c01711d104ee35780170342011403a802703ce03bc0c088410f6a20fc3d881b103f2088409d9241189216641ef83e10b36070416484d1099a2444667862702e108860d88a970c4e02bc281421b8c6608ba10acae30c5633220d5c1ab158d07e600b804f01a203be00b86af034249fc92b8fbe80eb079c03a86f103f2005c1cd821501de08ac77d8e411a7d08562b692ea83f3005c03a8f1101ae2a9203ac2150de2009c0fc80170d8601d41ce8e10842b079c0c08837002e07e40368215248e18ac23d8ae2842b1abc8c1407580ea07e41b74075802e07e4238820300ea060441b905f12c20caa03ac1f900ea) (ReplayFast.packedGroup 6 0x1b141ec83eb1dee021423585771b7a11b408b40a38d8e0e5408c82651d5e09a41ff81d506e213240514119839e1b141f593b4822f12c40b741158ce606e471e4113823e2aea047c56b011d04467ca8f910a963d42082cec10a963b6207ec43f00ae05f40ad40058a6e1bd400288ef03dd001634d80170d8607bc40d800480d32c5c0c2820300d1004e0098002800b00141a740f1800a0cca076c005046d03ae00284fe81d3001416b40e3800a2a2a06ec005033d033e0028a26816b00147ec40ab800a2b62052c005264902760029312811f0014805408b800a4032043c00503e901d600286d880db001433d402d80da005c0168203043e0412036c02d05f601b403a81150776523c46a4075805a0bec03680a5009f005c027406d805a0bec03a81b10d5e005c0d0806d02762dfa03ac01700ea1abc0d08a79175a39844f54075802e00b40d891c903ce2f44358883d0f021abc0d0832f152e2a546bb8a9e80cf1594001406586fa0112016c0b3005a49ca023c16d157500b6016800d041500b602386af0a8a00b42a1404783b2019428480270362011c5e58a9106161a343ca8117141d011e00281b1072601940338237000601d43fa9137106e045c3d28047136901d6002806500ce0e4c03a8237000615ac805919d0a1206c45bc816d283e37c413a8de480eb14240fd4067836214245258a8d06161fd441b88351f9200143d28687072608dc52c80031ff6449c1d983870c3a1522032c509001a2d7a031c6a10d81000e0888002806b0c2c1d48326800733d4001803515de02947d54035853a4a3a00ad20908ad003e2138044800727fc0228003006a3412001ca89002a045c0078597080a018c0019227071230a435a8e61272a4e4c10182c9106e20d441f830f062219d43b387ef0eaa05940b3816322ee01940de818f02f21d743b090d121c605ac0bb814f077a163c329400380063162031c00f0b2e10145448015022e10c430281811c6620dc41f876720be18ac89287550226080c103867502ce058c03281970322022c0db89a30e4900d600a800f0a7200d400b81390a6e000c03386bf00c632f4064875302c6059c0a0806106ee2ec41859251083a11841a5808680c7000c00b800f0a6e14e409c8015006a019c2cb808f00b6018c032837700ea1d4c3dd87f102c605240a1814717122eac5248fc5219e490c7ea84eb0fc61fb432b830f0eda06440bc875d0ec643440ba8771083e102429184b90b2605dc1d583de811f000c00b800f0a6e14e409c8015006a019c35f86f502ce1d4c65b8075806a417c81f8285219e2eaa033cc370696019c75c91791fe1019e6048e5c801f000c00b8cef18b22d54544892f182a003c68292411982019c101847100da046467a829d08620604015883f1082335c3d887b5008a1fe42cd83df07c216042be84d103c501b60d8944522a1019e1868b17064e1e6c1d0884103022ef2007c01716aa30540018c59151204c41d38b6d13fd000e947811100da019c0018d05004e341c007810d00e9019e0018d0500ce01442388203004e341c343800f021a03f203acc11150e3ebc8fc406799de019c2cb80031a0a009c178800f0006341408680271a0e1a1c273406d8006055c68240678006341400b806d001e019c0158119000634140138d070d0e003c086801701fa080c04e847080cf000c0958d048007003c37b8015000610840228c15151233042f88cf4809b03244074003801e14d400183750dee108485d893105e239dc0d64003802e2d540078539008a054c36d86f70842013440d8643002e04e429b8375006a369479980030e2a330444285f111c9013600b899513fa26d44f285f112d500d608b811d14e5003e00780351a0a10c467a4035801e341400a8bbd151206c409d8128802b005c5aa400f802e2d54007853719ae27fc00a8a431779005600785391981003e00785350d3e005c4ff8b55002a4acc67a4015808a2ef4660830b084e4b02007ccd7001e04f4683400f802e003c00a8b11132a05247408b20802b003c00a89ff022e292475a8a56802b00544d0903f0f263f2489c89b4802b15fc34880151492052481f87930fde14a200ac77f1b2a203c82f818516e9003e00b8b5b150a2edc4fd830b20061e4c3ce814d183900160718004801700d40b34005819e005433f867d000a185413a826104da176c007800b1c0239f46e38e751ce2393c00382cb097a06fc06e81f2800b003c00a86610cba19f43409465000a17ec22880bb0a8a0924123825d1a8a02d2002c04d008a1b4c33f867d0d0200146df8e95094e02aa01ac0c90ea5003e0078035002a002c36a867d0d021a0c0738269222e01bc494801d009609d41608067026e2974047406780161b5416086d30cfe1b3433e85a71b32367c6d480010b8a0a9c57d400f806a005400586d30daa1b34340868300ea09a40078067222e24a413a82c11b26397c70985a7054e03a2033c68100ea0054030867f0d0604343268ccb141e2d845e5811d02ce1d5c869400f8c5e00d47e6839f002a09a40738045222e01bc494801b005e012c13a825d01d620841dc850901da180c033800f1c0e033c22e8e0a801f002c0788e551b86367c70e841f001d03c616480f11c4e35e4211898481e307a4a2c87770e864562076c00b1b26397c7098e310e9a375a075c0150016)))) (q (q (ReplayFast.packedGroup 6 0x13c02f808303ae0162013c70d004d00c600680130056150a013c0e50241004e02c804f00e6010404c807f00262c2c0404013813e009c02080670102043c04c807f002600c40a48112804f017c00b81a10026020c035808f0126005c0d08041013201fc04f808127520cec3cc8067021e1dac0018169031a009a04fc0810082027c03f8017034202cc7f940138a8a009c03f8081023a259c0094147828e222c3744165872a04ac03a408b80ce022a088c11102860f920b1c8c5281e10fa01fcfa71f4600fc7c6415f8cee19b426485fa816f010405b402b8a6a00ac02740699eb63edc2a58fb4805714d40158d9b00b100ae28d8069086e00ac7598dfb270100ae015815f0e66172c136826b039e033a034c53500d2087c015c51b02c610dc71f802b2701058e29a805882bf14d402041579dba152c77040b7864a02da028c1571f350036006805100bd05769d681ce80a3003402840e181c211a201bc15d1e6100360ec85370a724a041bf8017001a04e40ae8f3102be3ca40b185a1006d058e0a181511d71057e940853725ed05760ae92f71e5105760a0942f1e5900360ec8017001a02b20adc10f0251029e77188d11d890036006853903b2029a0abcf9d0a963d4a050c0a125020782050c0af120204bc28984372502055c2d8869d014201b20abd23d01e502862b885b10d3a10dc21a89010bfa19cc0ab86d12252186c4f681090141055e21a853515bd0486090812882a715fc1d48188829b150437a814b8a820a8c360414982d2000a0a3c10f0005011626880448287117c022414188ba011209ec54720ed04ee2a381868007156400141318ab6000a095c567000504862b18002821f13f4001410d8d8a000a024c6670091035e00281c88077035c5f04039807600e2079c6c3078903b69b7878e81531afc05440e18b7a0cf2068c57914cd009e0138a188063009c01840b7804e0e12059c02712e9029e0138354813f009c6754099804e2a72049c0271a21020e0138d2e8103009c619407f804e334a028c02700b201448e34069804e2b8202fc027168101660139386809f009c8e34041804e09f2016c4e104fd00ae21980f2804f009c0598041030220dc82f802d0055010601380ed030221043da802d002e2b3c113834115f100b601683b108e100b60278069005a01049eb85a3009e00b402c810d00be09ac05b807e80bf01a4013834b009e00b403480410ade0f4c027802d00b2087400b8069105e15bca459331070602040868f9f0082087c9eb829d0d5609249259311000e024c7c1839f00be3d540708425078206ec0d18f87056612b2040c08100b2087c0fe4081809e00b402c821d002e01a4417856f0106522c9988041043e4f5c107808102561a6412a86ab24964c440498f83073e04c2041c04f00b2083c10e8069005a010410f825504da073c9eb8017105e1abc30a893f1a92086409d80de8103095401680690d5e1ccc040861480ff027c0904059809e15bc034802d00820f4c027807f005a01a400b893f00b2020c41793308107013c01680590cf201fc0868607021e029a02cc02d00fe24fc35780d10132057c027856f087212bc26e801f005a092435580690106487c02c84f704ce5002068c04f005a1abc0af801700d220bc03f802701da09243558181106a010409e90f90326000c0c3809301a204c432781f10a4a050209ec04f005a1abc0af801700d201fc01380ed04921aac02080930276070c09881f10d1604f40a0c9b9152104f6027802d0d5e057c03484fb01260104013807f01da1aac124813b038604c40f88181106a1494a008002826303b40c08835021a013c070918f00061494098413b80d2009c99f881881c3009c0768c6481a303b40988181106a005c076868b0a4a0382041c04f0ade4eb427c8a611252487a03fc04f005a01a402086af0296168c2a140698276189c068807f005a060441b87a520be009c00b80ed027a020c59780691599020e068813d24e601fc027802d021a005c23b8082827b03440768c22827703440768d16826346dc66e4117a60e000a077c22f1a29039627b800281a301fc027802d021a005c07284370406084c112812b021e418404140a781da013c00b8c23203a020a03fce4701a223ea015c04f002e1abc0984027805a060441b905f004e013c00b86af0356045c9394027805a03bc027802b021a009c00b80ed00fe080c10e80a711ce22e49848944814f0dcc027802b002e029c7f881ce80ff0dcc1c982ff002e01fc05386670ce60ae434b874e81df0dcc499404f83f206c40ab804f203a300a027c04f01de034409bc017015904c60d5811782ba0682072c0e505f638fc42d81ca81db13a40ab85d5030220dc3d2905f15fe188c0768069185903b607685bd236103b631181570baa060441b8aff01da00ac23d8cce81db188c67385d50262060408b8623107e1ec44208aff185a2b74384839301da365468741318a42045c35781f70a1d045e0ab85d5030220dc82f8835000628fc58b81310b7e045a098c1310baa2bfc0158346826317540c0883700060a1402292cb159504ae2b793830f7103c607880028253155c0014119a31e000a08bc68b0749028e19f8337163502562118044810b028c1ca82ff058202547f880a3072a0bfc15c8c2f05820254224829d0b1a073c2c3805f058e) (q (ReplayFast.packedGroup 6 0x49a019c0131f26009c0018f9f1202031476989291fe2006c00f810101c21774111869f0d8100be013802f1e5a1c0c769803300261c0c769818b1ce6000c02886bb0c2610fc24280ab02063c4a028c7031da6062c001840b00a23c4c6dc81af033601d2028c00901a6236460d871b053a425c0448485118a0e5c1404041802614dc308814c804f01fc0098539005600c439a802700060102017c013000600bc39a8f9f00a200ac29c851d0e1a3e4c0628ed31252346461289e313b627642bf8f9c80a3004c0178f9f1ce6000c00b81392412014434e86c10dea14f429580711f26479406280e11da6177404b854e80e31e4467980ff01b10146009802f1f3e005c6df803908ae030434f93ad0d823b4c36780c502b63e4c038805080ff004c015870d0a72000c0f783911f3900be00980171ce600bc7c986b90d76000c30986111b7e3e7401c84c90dca01fc0158539072101fe09c93fb01c100e622c845500564822017c791007233ca001c0030e1a00ba01cc0130d72172404e402f802e00e401783431f822c2403ac0510261000e0098017007200bc1a18fc11ce614dc00681a900061aec03a40038012004c01780390686005c29b802b001a069c5f5920916123f047698f9f018a14ac22a8f930006058c22d9028807314bc0048013038a3e0c0ac8029020e00e429c8beb08a500e629e859d00061c34028402f8026039c01786f50a6e01bc00f853900fe115a017c92901ce00e4017806e8073004c0048f1303c2062c06b808b000e094c12c8f651f0a00e47d085f70481022e00494111e82502c0e38f8b17d6039c9b788cd1ea603e40da808b1c9a3d92045c345034a52d4200877b200a114c290814e804f00ac0134077998e003c663807716b5020e29c8012810330243868453003e10547f88081025101fe308814a80e70024624801700e62d240568ddd180501ce0098073000a3352039c0730a4214f2039ccbf00cf00249588012809b14dc009404786ee004a006c1e10013004c1bf801300ce01fc00680a1008e002404f80170dee04e495b8613015a013453c8a8f152a293c54f862b001e1a3c2d4830b145a3694794865b087e13b4039404d80261bdc006807f256e184c033809f0106282c6648d0b17920134185800b02863eca041c07f1596003c3118a1300fe005c00480ad0a221fb43cd809f00ce10a2026c09f009a166a033c01316a6019c51f8c2280cf004c00b800900fe04e4033808b1e5a2d4c04c8da5013e06143cc87550f0e02cc05e8f290a2218ac21f808300e62b8a05ec07f001e050c0b389ea8167027c03f8cc9141608ec053c1430015022e0098b5300fe00241104085a5ee50bc79481431e59019e2d08009134d011e00987350c2604fc033807f008e0852041c09f00fe263c4f540678026027c04287350bfa047c7ea80670cae1964184830d091a143457481350fd218bc11880bd0f02178461540678026027c042811f0e6a3ecc194800f0f261e6431c878710ca416c033861300261a6c04f86f71846051c66f40478026011c242811a808f004c04180130d363a941cf8047013e42ec24680a71315011e053808500fe027c6018ca1008e022a053c07f001204da04cc09f002e01fc52d8a8f14f20c3400780ad24a1021604280092361021693d80128107022c08d400980260e54004811b12121bdc36184f324e501de0469250801301fc00480830132029c6018083001201dc04c807f014e0214650820d16a6004a042c0130d4201fc1ca86f7010a333c571862b050e02cc66440998026002403b86a103b20e5437b89b501320214509897f0c560a1c50580b3822a13ca04cc9e100fe27ac1b280950b36203c14280988107286c61a807f19aa004c041809e8013076460e81d90012076450240098026027c03f8cc70dee002c0598008814f004c04f86f7023a002c3cb800881071bdc08e800b12ce0026004816480ef020c50d808300fe01dc66a809f014e04740079250814f0c341858b8280ef004c04180770c26004c03f809f0dee2f2c66492c301e1020e03b81d900fe020c05b80d11992027c064880f1a1616642bc80a681a3020c03f81d9013e18ac053848d01ca02cc7f580d1175903965638629010a2ff205bc6130025020e00980770c2649fa03bc01301060e5403b8dcf0ae623ea059c09f002e01fc0468967198d008e4148022814f004c37b80f0810b004c37b8085016902869408012813f027c03f800d0a79027e00980170d3e4acc8d140998026005c03f86f70a2245b407880ac812715e4087408f8af204ac6df8128811b02345ad40838026199c857404180823e7203fc013250201fc29c802b0b590206386845300d200a409d407f80260dfc03f406980d20204041808f018a055c761408f9f5a152c7ab4083807a05040824081810200f40a08eda81033b840628fb080d3029c593814300d101fe0098571072a1bdc03f853f0d8101fe00986f70d7e4f7c03f85710ce2147c0ea815c80ff004c2b883951b9e01fc35f81d522fe073a03fc0130ae20e5437b853f215d01ce033921a80170474005406b802602848f2405f80261a743068d0923c9016697b942f1f12050c7c54041808227e450340418b120102027cecf1f2a3cfc7878c431f3101062bc89f280631844009c01700261b6c0d08031016d004e009802b0a86) (ReplayFast.packedGroup 6 0x4600080170022049c0928e77025a01c2008c53d0002005c086811900fa0492004c069026100060008c450a5e000601380b7002605ac2d890270d9e1b1c08080110012148408a80010e1a302422680c715ee01b4098812d0a7a01ac7d140138026009c008821f0012148405b821708b2012c13f4013a8ce004601380b7239249a40204009804e002407880112392013a008c027043e00240b3400b805604ca004c027016e002c2d8902723920404000801100563a34035851d1a1200247a28f3104a601ea008c0270016472410980b702d616c481380fb0da21b3c36380af0bb604540008011001a049c09980eb002603fc08480d70e0606cc0c4812302b2045c24e8003005a0f942fb805b007a036c01f400b802e002c671802b004628446668bcf01722d8a011c027016e0454692400b804e02dc08a800b19da009c05b8115000200ac08180230116014c36786d11bf63a64009801b0052013c02c806503121912032c27f0096115202cc92928e5013e01380b70056008c020c5d9172a145c12680bf22fd00a601380b7043e05ec28b400b8d1e013c00b802700560004006802913522eb458c8bc30192002c7454029801a02dc1d480590052010202cc01716b6002c4284029801a02dc08a8029001607b2027c027016e005c5da8b51008218c4673404186160ea4942863d092a178a013c04f018a013c020800100ca26a4013800d140a002c852404f8002013c5e1804f000201040328067004e01bc2cc880f050a005c5d68b191792003c87f404f809e01940008041004e1a4c1d4805900de214202cc00100ce0162027c00100ca0034069862b011218a402780d880df002c0064067805601960138001006d01860878e4108a9016600b8b5b1786342c185807714090106020810f01f2009c000818900a205d2020c0270002010468f800100a633b403387a1009f00ac158804e80a7344c26f93190005013e0138001002e15cc04d8183031212bc814948702fa33cc38193ef049a061c13b40418a4200de089845880530c2c1d492cd21e2125431d40279c8e0404018808b0d9e00040138029005600dc04d84ac806f060c015926b006e01bc020861f0096302201bc0bf20de1c0c0294029804e0404018808b0002005c01484cb006e004402780bf012241bc679817100a70564020404f899600c400b804f290e4fe48bf8b950082091c0ac404f89960404018808b0d8e177449480970082034416d852b01d22e6a020c031002e09fc1408243043500de080803101161b44367809b22324c84206821119e2061a014c0010306000a013c00100190046000853c8017024c047400989be0d94001400180220004026800502a211644d280591d99000600b8083001604e40268005001200dc78b8001010a3ae2000c929000209b413982611e3a3c943a6800680131b7c06a83a902ba002402980e48017013400892f700160044041804d002e00a400a80270b420044026800b0106001405b80410e1a116425489a5016203847c44041801605bc08380aa804f1684001800b0ada0134014802703361c340888130805316840e880110ada0134083808b0cd61c3422b80cb005204f403440278b42000c00580110ada013400280b70e1a0b3c22b82170952309420a800702f2060406582d300ca050c0428f3f02c2013a00ec92901060a24013843e80171c0c005401181060102005c083009a041c00582730412052c00f84568017168488b89291322000c00894670015004600280d7010600447c4814101c202dc7c6400b925202ec0268ff1003a006c00f800b126a0a6c06684528017000c00280d71252020c00b800b1f123c347938f6309262a8408e8ad68017005c00280d71252018404181370276028c03c8095052a0b94005936116d5019604180051d9e3b542c480648067420401940cb8e1a04a2059c147019605da036c10b021201b2017c02f14a202ca051c0a302c62ea2096c5750b12344a011c0b70426008a009c0b707690026004812c800b001400940a38012028a031c063002501260048048831b00241a5418980124dba0c3c00903c903ce00480f2830b2b7c00941238012048a054c0a90025015602a80128307002412740ed801203b40094181801209e20bcc00907b905de1b3801282eb002446b417180120a5a0b7c009040105b6479801282d7192c009416780122072097c12f00250596004871082c7002419b415d80120f5a0adc009186d056600485a482af4ec4009414d8842004a0a4c0092371051e00487da827f206c00940118012004209dc009139104de004854c826b46cc009412b9c4a004a093c009253904866568012823f46f4009411ba426004a08ac7350025044e0048bea821f1bbc00941078dea004a082c6a10025040e34f801282031a7400940f98d36004a078c00918a903960048c4881b3002462040d780120f3a069c00918c503460048306818b00244e240c1801226fa05ec009166502ce0048b3681430024635409f8c1a004a04ec0091721026635f801281171b04009408980122b4203fc009171501d635e801280e333842bc8cd880a30914009404b80120dea019c00915d500be0048a532609009e4c8804b02fa521c9aa90288007002400980270006078461b853700821162001c013005e00cc309802f0006009c7c980e12232))) (q (ReplayFast.packedGroup 5 0x2400585a1001e001c88c8e468013000400585a10b3a003c023801101e6004c004819d0255004e008800b001e168449494788023002c026870c801f000400585a10106001c03a800f290e10fc05a809b01fa1f72005c00f0016001c723400b800201d400580b4801f001c939400b8002044c0c4804701e6420c2099174800f00040238007000a03b408d4007800201d40038083009a01546fd8184800f00040238189022600cc0548001005616c408086490a56113c2fd917504a203744b2801b0fa9000e0238001800e00ac00080070056009406384528003000c002810f0d86000400b814d0249001e00180050a7a043c7208007026a04842278646800f000c08a80610bd20482001c0070002000c083814d00222b6a003c001000605b4083800700161cac00a400b8006041c000814d1c8d001e00580070002000c083814d0106005c09c86df002210fc794800f062900460008003009a041c09f80128017002c0018107000204fc008804d002715ac1e94011800600040038107029a00440078095195d00460018001020e0534041843f002e04e44748f288017001c0008003020e053409f86430022004c00780191cda002a00cc083020e007421f8015839e02d2009c003020e000409f8643000e0534041804d002e03bc73f80b5087e3e64070811d002a3cca008c083020e005c2858e7f016a10fc7cc800f0895001e0018083000e01cc0018107000204fc041814d0c86261c73f800b816a391a003c003020e0004041814d0429000e00580030002092401889491072001c3d789af02be1922003c00100060924018800b1292073c00390b70021001e0008017018605540034011800204141b080df0a5e038a005c003001a002c000801701760044015813f0d8e0492008c0311252000403187d902e1002e000816b0b62027c8e486c701f6409c129805f019e002c05d843a800f04bc0924003800e519c00681230026000400880070406012400c8127020a14ac043801f1d9e0cfc2908eb90a5e3aec07a8ed5037e053c3a3909722b636fc768818b0006460442583e503363ada00fc02b0816015c462829124b500660088001000e080c024802b002e2d9c052841702261152003c013022600647638011000214bc0098521067e005c7f2803908aa100400c8ecf1d763b5475c804300ba06fc07a814f0e8e05fc0f481eb000e30bc765401988aa007c7f840138246004429780170006050c0098f3f00320d940b0811300723ca200ccdbf27f60032009c1131fc9004629e8013002216f40008105002e1a5c09280190042009481240138ce21b240e780e7136d004600880b70ef1) (q (ReplayFast.packedGroup 4 0x34003811d000a33540048007001a0474072800f175a0c2c40392010d26411c00584bd0022363c809834d028a32fc16a8035009a07a40468173008a2c72008c009001a001c08e904501c9003e0048007001a04740028136800f003c002800716d602f45b1869300164b94592400f80062c62006c00f0006005c58c8009002e003c5a480170006003c002802f001a416c3f1879d0fde1042006c00d009a005c0078b50801b003c00b803b0019003e008800f00060272008c0111bba003c0018b7e8023003c002800317b5003e004800f01ca0c2c928841d02ce047c0a4400fa3ce00240028cd5207e1e643c387b10616433c9288005001e013400880b91a250046053859a801f001405c8cec800b00140288189000e000c08780f902e90026003800f01f2002400180b2801f000c0078597000e00ac01b400f801e020c0b2400f810600ac66d808303b6020c9858c1d1a26003c008869109e204b43e386e303fe213a008cc1d023205a444a400f80fe03046628ff9023218043cf400b8016000c3188bd28017002c31887f28017002c31880a0801718c42ed86db0016003c509815325a207b40418986801740bc005400f9426339c968802b130d002e1d487bd07bd000604c8000801301d400040078062001c006818d02b616740268080800f) (ReplayFast.packedGroup 2 0x2000c004800d000a013400389f713d6002c00b8995135246ec8f7866f02ae02b2002c005001b001c78140058012001c50289eb000a286c00b8995001a002c00189a9023e02bc10f830b0752107450888a701ee1f5c2f182ef13ee08c41f68814801b001c062400ba4fe001e00b80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36189 : (runProg 6 (evenMask 217) (s36189,get4 s36189 0) p36189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z4881 u76 76),Z859,Z859⟩,⟨Z1659,(R Z5543 u93 93),Z1659,Z1659⟩,⟨Z2669,(R Z6362 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4087,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5025 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1922 u117 117),(R Z5679 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5308 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),(R Z5833 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R Z4782 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1443 u76 76),(R Z5429 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2408,Z6058,Z2408,Z2408⟩,⟨Z3517,Z7658,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4922,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1717,(R (R Z5573 u93 93) u117 117),Z1717,Z1717⟩,⟨(R Z2745 u61 61),(R Z6410 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z296,(R Z4240 u117 117),Z296,Z296⟩,⟨Z1079,Z5197,Z1079,Z1079⟩,⟨Z1961,(R (R Z5714 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u121 Z3048 121),Z6668,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z461,(R (R Z4612 u56 56) u120 120),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5332 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2189,Z2189⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4805 u76 76),Z683,Z683⟩,⟨Z1554,Z5458,Z1554,Z1554⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6128,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3575,(R Z7762 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z4951,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1760 u100 100),(R (R Z5605 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2869,Z6464,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z322 71),Z4311,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R Z5227 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5765 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3119,Z6771,Z3119,Z3119⟩⟩,⟨⟨Z493,Z4687,Z493,Z493⟩,⟨Z1352,(R Z5369 u117 117),Z1352,Z1352⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5978,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3415,(R Z7252 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4833 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R Z5490 u117 117),Z1585,Z1585⟩,⟨Z2570,Z6188,Z2570,Z2570⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z3999 u76 76),Z141,Z141⟩,⟨(R u84 Z1006 84),Z4983,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1834,(R Z5639 u117 117),Z1834,Z1834⟩,⟨(R u121 Z2951 121),Z6528,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4387 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),Z5806,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6875 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R Z4734 u76 76),Z548,Z548⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z6020 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6248,Z2635,Z2635⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3755,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R (R Z4890 u76 76) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1680 u35 35),(R Z5551 u93 93),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6380,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z269,(R (R Z4111 u56 56) u120 120),Z269,Z269⟩,⟨Z1038,(R (R Z5033 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u54 Z1927 54),(R Z5686 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3020 57),Z6594,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4544 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2145,Z5837,Z2145,Z2145⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),(R Z4786 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5435,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,Z6068,Z2413,Z2413⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z4931,Z908,Z908⟩,⟨Z1729,(R (R Z5577 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6428,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4263,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),Z5206,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1973 u118 118),(R (R Z5729 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3058 121),Z6686,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z473,(R Z4633 u117 117),Z473,Z473⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5339 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3375,(R Z7129 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1560,Z5463,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7785,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z4958,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1764 u100 100),(R (R Z5614 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6486,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4331,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5233 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5776 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z503,(R (R Z4700 u56 56) u120 120),Z503,Z503⟩,⟨Z1360,(R (R Z5379 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2308,Z5988,Z2308,Z2308⟩,⟨Z3425,Z7270,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z4837 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1597,(R (R Z5496 u56 56) u120 120),Z1597,Z1597⟩,⟨Z2589,(R Z6196 u28 28),Z2589,Z2589⟩,Z3635⟩⟩,⟨⟨⟨Z163,(R Z4019 u76 76),Z163,Z163⟩,⟨(R u84 Z1010 84),Z4990,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R (R Z5644 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z6536 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4407 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z5282 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5813 u117 117),Z2083,Z2083⟩,⟨(R Z3260 u111 111),Z6887,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z599,(R Z4741 u76 76),Z599,Z599⟩,⟨Z1392,(R (R Z5415 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6028,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4864 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R (R Z5517 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u99 Z2645 99),Z6264,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z5560 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2701 84),(R Z6392 u111 111),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,⟨Z1049,Z5046,Z1049,Z1049⟩,⟨(R u54 Z1936 54),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3030 57),Z6610,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z443,(R (R Z4577 u56 56) u120 120),Z443,Z443⟩,⟨(R u57 Z1245 57),Z5319,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5850 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3331,(R Z6995 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4793 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R Z5440 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R Z6092 u111 111),Z2423,Z2423⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z4937,Z917,Z917⟩,⟨Z1743,(R (R Z5583 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2836,Z6442,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),Z4276,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6710,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4640 u56 56) u120 120),Z485,Z485⟩,⟨Z1322,(R Z5348 u117 117),Z1322,Z1322⟩,⟨(R u99 Z2230 99),Z5954,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3382,(R Z7135 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z696,(R (R Z4818 u76 76) u93 93),Z696,Z696⟩,⟨Z1565,Z5473,Z1565,Z1565⟩,⟨(R u121 Z2535 121),(R Z6160 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7809 u111 111),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z4965,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1808 99),Z5620,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2940 57),(R Z6496 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5785 u117 117),Z2048,Z2048⟩,⟨(R u126 Z3203 126),(R Z6842 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z531,(R Z4715 u117 117),Z531,Z531⟩,⟨(R Z1365 u28 28),(R (R Z5387 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5996,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3432,(R Z7354 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4843 u76 76) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1602 u93 93),Z5502,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2607 u118 118),Z6214,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,⟨(R u84 Z1014 84),(R (R Z5009 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1894,(R (R Z5650 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z6550 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4415 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),Z5290,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3293 126),(R Z6891 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z618,(R (R Z4747 u76 76) u117 117),Z618,Z618⟩,⟨Z1424,(R Z5420 u93 93),Z1424,Z1424⟩,⟨(R u126 Z2393 126),Z6036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4868 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R (R Z5521 u93 93) u100 100),Z1641,Z1641⟩,⟨(R u99 Z2651 99),Z6288,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R (R (R Z4901 u56 56) u76 76) u120 120),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5565 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2723 54),Z6400,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z292,Z4215,Z292,Z292⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1951,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z6628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z453,Z4587,Z453,Z453⟩,⟨(R u121 Z1265 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),(R Z5858 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z679 80),(R Z4798 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u126 Z1545 126),(R Z5452 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6114,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7747 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4947,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1756,Z1756⟩,⟨(R Z2848 u56 56),Z6450,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R (R Z5219 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3105 108),(R Z6738 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4663 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1338,(R Z5357 u100 100),Z1338,Z1338⟩,⟨(R u108 Z2280 108),Z5964,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3388,(R Z7178 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4825 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1577,Z5483,Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z6172,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩⟩,⟨⟨⟨Z87,(R Z3983 u76 76),Z87,Z87⟩,⟨(R u84 Z1002 84),(R Z4973 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R Z5629 u56 56) u120 120),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u57 Z2947 57),Z6514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4367,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z5796,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6857,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4721 u56 56) u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1373,Z5396,Z1373,Z1373⟩,⟨(R Z2344 u111 111),Z6008,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3441,Z7375,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z800 80),(R Z4850 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1606,(R (R Z5506 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2612 u118 118),Z6228,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z5018 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1902,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6562 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4459 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),Z5827,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z6896,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,(R Z4768 u76 76),Z625,Z625⟩,⟨(R u84 Z1431 84),(R Z5425 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,Z6050,Z2404,Z2404⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R Z4875 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1649 80),(R Z5534 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u99 Z2659 99),Z6354,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4882 u76 76),Z864,Z864⟩,⟨(R u1 Z1666 1),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,(R Z6364 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨Z1023,(R (R Z5026 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z5680 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6580,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4523,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5309 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5834 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,(R Z6949 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z647,(R Z4783 u76 76),Z647,Z647⟩,⟨Z1458,(R Z5430 u93 93),Z1458,Z1458⟩,⟨Z2409,Z6060,Z2409,Z2409⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4923 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1723,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1723,Z1723⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6412 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z297,(R (R Z4244 u56 56) u120 120),Z297,Z297⟩,⟨(R u54 Z1080 54),Z5198,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1963,Z5716,Z1963,Z1963⟩,⟨(R u121 Z3055 121),Z6672,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z462,Z4619,Z462,Z462⟩,⟨(R Z1282 u93 93),(R (R Z5336 u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R Z5866 u56 56) u120 120),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z686,(R Z4807 u76 76),Z686,Z686⟩,⟨Z1555,Z5459,Z1555,Z1555⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6130 u28 28),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3589,(R (R Z7766 u28 28) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z4952 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1761 u100 100),Z5607,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6472,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4315 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6774,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z497,Z4688,Z497,Z497⟩,⟨Z1355,(R (R Z5370 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5980,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3417,(R (R Z7254 u28 28) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1586,(R (R Z5491 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u54 Z2573 54),Z6190,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3620⟩⟩,⟨⟨⟨Z156,(R Z4011 u76 76),Z156,Z156⟩,⟨(R u84 Z1007 84),(R Z4987 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,(R (R Z5640 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u121 Z2952 121),Z6530,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5808 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6881 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4736 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1389,(R (R Z5409 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z6022,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R Z7522 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4858 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1633,(R Z5513 u93 93),Z1633,Z1633⟩,⟨(R Z2637 u35 35),Z6252,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5553 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6382,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z270,(R (R Z4112 u56 56) u120 120),Z270,Z270⟩,⟨Z1044,Z5034,Z1044,Z1044⟩,⟨Z1928,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1928,Z1928⟩,⟨(R u57 Z3021 57),Z6596,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4547,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5313 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5840 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3324,(R Z6982 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z652,(R (R Z4787 u76 76) u100 100),Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5436,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z6080,Z2415,Z2415⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z4933 u117 117),Z909,Z909⟩,⟨Z1734,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1734,Z1734⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6430,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4267 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1092 54),Z5207,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1974 u118 118),Z5731,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3059 121),Z6688,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z476,(R Z4635 u117 117),Z476,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5342,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3376,(R Z7131 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z691 80),(R Z4812 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1562,Z5465,Z1562,Z1562⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨(R u99 Z1802 99),Z5615,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2876 u120 120),Z6488,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4335,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5234 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R Z6819 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z514,(R (R (R Z4709 u56 56) u117 117) u120 120),Z514,Z514⟩,⟨Z1361,Z5380,Z1361,Z1361⟩,⟨Z2310,(R Z5990 u28 28),Z2310,Z2310⟩,⟨Z3427,Z7285,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4838 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z5498,Z1598,Z1598⟩,⟨Z2590,Z6200,Z2590,Z2590⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4023 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1011 84),(R (R Z4998 u100 100) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1885,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z6538 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4408 u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R Z5814 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u111 111),Z6888,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z606,(R Z4743 u76 76),Z606,Z606⟩,⟨Z1393,(R (R Z5416 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z6030,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1638 80),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2646,Z6272,Z2646,Z2646⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5562 u93 93) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u84 Z2707 84),Z6394,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z289,Z4191,Z289,Z289⟩,⟨Z1050,(R Z5047 u117 117),Z1050,Z1050⟩,⟨Z1937,(R Z5696 u100 100),Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z6618 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z446,(R (R Z4579 u56 56) u120 120),Z446,Z446⟩,⟨(R u57 Z1248 57),Z5321,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2164 108),(R (R Z5851 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,(R Z6996 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4795 u76 76) u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z5441,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z6094,Z2425,Z2425⟩,⟨Z3563,(R Z7743 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4939,Z932,Z932⟩,⟨Z1744,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨Z2837,Z6444,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),Z4279,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6712,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4644,Z486,Z486⟩,⟨Z1331,(R (R Z5349 u56 56) u120 120),Z1331,Z1331⟩,⟨(R u108 Z2269 108),Z5956,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3384,(R Z7136 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z703,(R (R (R Z4822 u76 76) u93 93) u117 117),Z703,Z703⟩,⟨Z1566,Z5476,Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z6162,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7815 u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z4966 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z5621 u117 117),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u57 Z2941 57),Z6500,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4359 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5246,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R (R Z5786 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u126 Z3205 126),(R Z6843 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,(R Z4716 u117 117),Z535,Z535⟩,⟨Z1368,(R Z5393 u117 117),Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),Z5998,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3433,(R Z7357 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1603 u93 93),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2608 u118 118),Z6216,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1015 84),Z5013,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1895,(R (R Z5651 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z6552 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨(R (R Z1204 u20 20) u56 56),Z5291,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2097 57),(R Z5824 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3294 126),Z6892,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z620,(R (R (R Z4748 u56 56) u76 76) u120 120),Z620,Z620⟩,⟨(R u84 Z1425 84),(R Z5421 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2394 126),Z6040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R Z4869 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1642 80),(R (R Z5524 u93 93) u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u99 Z2655 99),Z6292,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2729 54),Z6404,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z293,Z4219,Z293,Z293⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5053 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1954,Z1954⟩,⟨(R u121 Z3045 121),Z6656,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z454,Z4591,Z454,Z454⟩,⟨(R u121 Z1270 121),Z5326,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2175 108),(R Z5859 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4799 u76 76) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u126 Z1546 126),(R Z5453 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6120,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3570,(R Z7754 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z4948 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,(R Z5596 u100 100),Z1757,Z1757⟩,⟨(R Z2849 u56 56),Z6452,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4301 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),Z5221,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3114 108),(R Z6754 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z490 u76 76),Z4667,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1339,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1339,Z1339⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5968,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4828 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1578,(R Z5484 u117 117),Z1578,Z1578⟩,⟨(R Z2556 u117 117),Z6178,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3988 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5630,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6516,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4371 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R (R Z5799 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3211,(R Z6860 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4723 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1375,(R (R Z5400 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2345 u111 111),Z6010,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3443,Z7390,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z804 80),(R Z4852 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5507 u56 56) u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1019 84),Z5019,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1919,(R Z5672 u100 100),Z1919,Z1919⟩,⟨(R u121 Z2964 121),(R Z6564 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4460 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨(R u121 Z2119 121),(R Z5828 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3315 u120 120),(R Z6898 u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z626,(R Z4774 u76 76),Z626,Z626⟩,⟨Z1433,(R Z5426 u93 93),Z1433,Z1433⟩,⟨Z2405,Z6052,Z2405,Z2405⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R Z4876 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1651 80),(R (R Z5538 u93 93) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2661,Z6356,Z2661,Z2661⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z4886 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨(R u1 Z1677 1),(R Z5549 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2680,Z6368,Z2680,Z2680⟩⟩,⟨⟨Z267,Z4092,Z267,Z267⟩,⟨Z1025,Z5029,Z1025,Z1025⟩,⟨Z1924,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1924,Z1924⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),(R Z4784 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,Z5432,Z1461,Z1461⟩,⟨Z2411,(R Z6062 u28 28),Z2411,Z2411⟩,⟨Z3521,(R Z7692 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4924,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,(R Z5575 u93 93),Z1724,Z1724⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6416,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z298,Z4247,Z298,Z298⟩,⟨Z1082,(R Z5204 u117 117),Z1082,Z1082⟩,⟨Z1968,(R (R Z5722 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u121 Z3056 121),(R Z6680 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z465,Z4623,Z465,Z465⟩,⟨Z1288,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R (R Z5867 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z687,(R Z4808 u76 76),Z687,Z687⟩,⟨Z1556,(R Z5460 u117 117),Z1556,Z1556⟩,⟨(R u80 Z2500 80),(R Z6132 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3591,(R (R Z7767 u28 28) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4953,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1762 u100 100),Z5609,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6476,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4316 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5767,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6777,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z499,Z4692,Z499,Z499⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5984,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3422,(R Z7255 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1588,Z5493,Z1588,Z1588⟩,⟨Z2576,Z6192,Z2576,Z2576⟩,Z3621⟩⟩,⟨⟨⟨Z159,(R Z4012 u76 76),Z159,Z159⟩,⟨(R u84 Z1008 84),(R (R Z4988 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4392 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5810,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3258 u111 111),Z6884,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4737 u76 76) u93 93),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1390,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1390,Z1390⟩,⟨(R u126 Z2382 126),Z6024,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R Z7526 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4860 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1634,(R Z5514 u93 93),Z1634,Z1634⟩,⟨(R u99 Z2642 99),(R Z6256 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R Z4892 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z6384,Z2694,Z2694⟩⟩,⟨⟨Z285,Z4115,Z285,Z285⟩,⟨Z1046,(R Z5043 u117 117),Z1046,Z1046⟩,⟨(R u54 Z1930 54),(R Z5692 u100 100),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3022 57),Z6600,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4559,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5314,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5844 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z6992 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4788 u76 76),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z5437,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2417,Z6082,Z2417,Z2417⟩,⟨Z3546,(R Z7739 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3835,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z910,(R (R Z4934 u56 56) u120 120),Z910,Z910⟩,⟨Z1735,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6432,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4271,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5208 u93 93),Z1103,Z1103⟩,⟨(R Z1975 u118 118),(R Z5739 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3060 121),(R Z6704 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R Z4636 u117 117),Z483,Z483⟩,⟨Z1317,Z5344,Z1317,Z1317⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5871 u117 117),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3378,(R Z7132 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4813 u76 76) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1563,(R (R Z5470 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u57 Z2518 57),Z6150,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7803,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),Z4961,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1803 99),Z5616,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2877 u117 117),Z6492,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5241,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R (R Z5780 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 Z3200 126),(R Z6839 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z515,(R (R (R Z4711 u56 56) u117 117) u120 120),Z515,Z515⟩,⟨(R Z1363 u28 28),Z5381,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5992 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R Z7322 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4839 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),(R Z5499 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2596,Z6202,Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4027 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1012 84),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1888,(R Z5648 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R Z6540 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1177,(R Z5288 u117 117),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5815 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u111 111),Z6889,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z609,(R Z4745 u76 76),Z609,Z609⟩,⟨Z1421,(R Z5418 u93 93),Z1421,Z1421⟩,⟨(R u126 Z2390 126),Z6032,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R Z7588 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4866 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,(R Z5519 u93 93),Z1639,Z1639⟩,⟨(R u99 Z2647 99),Z6276,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R (R Z4899 u76 76) u117 117),Z895,Z895⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6396,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z290,(R Z4197 u93 93),Z290,Z290⟩,⟨(R Z1072 u117 117),(R (R Z5048 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u54 Z1943 54),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3032 57),Z6622,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z451,(R (R Z4580 u56 56) u120 120),Z451,Z451⟩,⟨(R u57 Z1253 57),Z5322,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2166 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3337,(R Z6999 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4796 u56 56) u76 76) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5442,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,Z6100,Z2427,Z2427⟩,⟨Z3564,(R (R Z7745 u28 28) u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z4944,Z935,Z935⟩,⟨Z1746,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1746,Z1746⟩,⟨Z2838,Z6446,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),Z4283,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6713,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4645,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1336,Z5350,Z1336,Z1336⟩,⟨(R u108 Z2271 108),Z5960,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3385,Z7150,Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z705,Z705⟩,⟨Z1569,(R (R Z5478 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6164,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7835,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R Z4969 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R Z5622 u56 56) u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u57 Z2945 57),Z6502,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4360 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R (R Z5787 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z6845 u28 28) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z538,(R Z4719 u117 117),Z538,Z538⟩,⟨Z1369,(R (R Z5394 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨Z3437,(R Z7360 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1604,(R Z5504 u117 117),Z1604,Z1604⟩,⟨Z2610,(R Z6224 u111 111),Z2610,Z2610⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1016 84),Z5015,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1897,Z5652,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R (R Z6558 u28 28) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4420 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5298,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3302 126),Z6893,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R Z4749 u76 76),Z621,Z621⟩,⟨Z1427,(R Z5423 u93 93),Z1427,Z1427⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3498,(R (R Z7594 u28 28) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4872 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u99 Z2656 99),Z6350,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R Z4903 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1712,Z1712⟩,⟨Z2732,Z6406,Z2732,Z2732⟩⟩,⟨⟨Z294,Z4221,Z294,Z294⟩,⟨Z1076,(R (R Z5054 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1957,(R Z5707 u100 100),Z1957,Z1957⟩,⟨(R u121 Z3046 121),(R Z6664 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4595,Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5327 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2177 108),(R (R Z5860 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3353,(R Z7085 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z681 80),(R Z4800 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1547 u93 93),Z5455,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6124,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3572,(R (R Z7760 u28 28) u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z4949 u56 56) u120 120),Z943,Z943⟩,⟨Z1758,Z5599,Z1758,Z1758⟩,⟨(R Z2850 u56 56),(R Z6456 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4303 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R Z5222 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z5753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z6762,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z491,(R (R Z4683 u56 56) u120 120),Z491,Z491⟩,⟨Z1340,(R Z5361 u100 100),Z1340,Z1340⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5974,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4830 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,(R (R Z5485 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3991 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4977 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,Z5631,Z1830,Z1830⟩,⟨(R u121 Z2949 121),(R Z6524 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4380 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5264 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z5803 u117 117),Z2071,Z2071⟩,⟨Z3231,Z6869,Z3231,Z3231⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4724 u56 56) u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1376,(R Z5404 u117 117),Z1376,Z1376⟩,⟨Z2346,Z6012,Z2346,Z2346⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4853 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5508,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6240,Z2620,Z2620⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1020 84),Z5020,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1920 u117 117),(R Z5673 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2121 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z6899,Z3317,Z3317⟩⟩,⟨⟨Z629,(R (R Z4780 u76 76) u117 117),Z629,Z629⟩,⟨(R u84 Z1435 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,Z6054,Z2406,Z2406⟩,⟨Z3505,(R Z7647 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z4877 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1652 80),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2666,Z6358,Z2666,Z2666⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z4888 u76 76),Z884,Z884⟩,⟨(R u1 Z1678 1),(R Z5550 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6370,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z268,Z4099,Z268,Z268⟩,⟨Z1032,Z5030,Z1032,Z1032⟩,⟨Z1925,(R Z5685 u100 100),Z1925,Z1925⟩,⟨(R u57 Z3019 57),(R Z6592 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4543 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R (R Z5311 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2136,(R (R Z5836 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4785 u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5433,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2412,(R Z6064 u28 28),Z2412,Z2412⟩,⟨Z3522,(R Z7695 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z4927,Z907,Z907⟩,⟨Z1726,(R Z5576 u93 93),Z1726,Z1726⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6418,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4252,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R (R Z5205 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z1971 u118 118),Z5724,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3057 121),Z6682,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z472,Z4627,Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5338 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5868,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4809 u76 76) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1557,(R (R Z5461 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2507,Z6136,Z2507,Z2507⟩,⟨Z3593,(R Z7768 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z4956,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,Z5611,Z1763,Z1763⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6484 u111 111),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4328,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R Z6796 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z500,(R (R Z4699 u56 56) u120 120),Z500,Z500⟩,⟨Z1359,(R Z5378 u117 117),Z1359,Z1359⟩,⟨Z2295,Z5986,Z2295,Z2295⟩,⟨Z3424,(R Z7256 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4836 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1589,(R Z5495 u117 117),Z1589,Z1589⟩,⟨(R u54 Z2579 54),(R Z6194 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4015 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),Z4989,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1876,(R Z5643 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2954 121),(R Z6534 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4400 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1172 71),Z5276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R (R Z5811 u56 56) u117 117) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3259,Z6885,Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4738 u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1391,(R Z5414 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z6026,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R Z7529 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z811,(R Z4862 u76 76),Z811,Z811⟩,⟨(R u80 Z1635 80),(R Z5515 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2643,Z6260,Z2643,Z2643⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z4893 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),(R Z5559 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2696 84),(R Z6390 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,⟨Z1047,(R (R Z5044 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1931,(R Z5693 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6608,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4575 u117 117),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5317,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R Z6993 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4791 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1473 u61 61),(R Z5439 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2418,Z6084,Z2418,Z2418⟩,⟨Z3547,(R Z7740 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z915,Z4935,Z915,Z915⟩,⟨Z1738,(R (R Z5582 u93 93) u117 117),Z1738,Z1738⟩,⟨Z2825,(R Z6440 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),Z4275,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨(R Z1976 u118 118),(R (R Z5740 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3071,(R Z6708 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4637 u56 56) u120 120),Z484,Z484⟩,⟨Z1320,Z5346,Z1320,Z1320⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5872 u56 56) u120 120),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3380,(R (R Z7134 u28 28) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4816 u76 76) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1564,Z5472,Z1564,Z1564⟩,⟨(R u57 Z2524 57),Z6152,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3608,Z7806,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z4963 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1805 99),Z5619,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2939 57),(R Z6494 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4355 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1143 7),(R Z5243 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2041,Z2041⟩,⟨(R u126 Z3202 126),(R Z6840 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,(R (R (R Z4712 u56 56) u117 117) u120 120),Z519,Z519⟩,⟨(R Z1364 u28 28),Z5384,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5994,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4841 u76 76) u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1601 u93 93),(R (R Z5500 u56 56) u120 120),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2602,Z6212,Z2602,Z2602⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u84 Z1013 84),(R Z5008 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R Z5649 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z6548 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1182,(R (R Z5289 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3291 126),Z6890,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z615,(R Z4746 u76 76),Z615,Z615⟩,⟨(R u84 Z1422 84),(R (R Z5419 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2391 126),Z6034,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R Z7589 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z4867 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1640 80),(R Z5520 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u99 Z2649 99),(R Z6284 u111 111),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4900 u76 76) u117 117),Z897,Z897⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5564 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u54 Z2722 54),Z6398,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z291,(R Z4199 u93 93),Z291,Z291⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1946 u46 46),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3033 57),Z6626,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,Z4583,Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z5323 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2171,Z2171⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4797 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3566,(R Z7746 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4946,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5586 u93 93),Z1755,Z1755⟩,⟨Z2839,Z6448,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),Z4291,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5218 u117 117),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5748 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6721 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4648,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1337,Z5351,Z1337,Z1337⟩,⟨(R u108 Z2274 108),Z5962,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3386,Z7165,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4824 u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,Z5481,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6168,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7846 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z4971 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z5628 u117 117),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u57 Z2946 57),Z6512,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R (R Z5793 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),(R Z6846 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4720 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1372,Z5395,Z1372,Z1372⟩,⟨(R Z2342 u111 111),Z6006,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3439,Z7372,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z799 80),(R Z4849 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1605 u93 93),(R Z5505 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2611 u118 118),Z6226,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4065 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5017 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4456 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5299 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),Z5826,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),Z6895,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z623,(R Z4750 u76 76),Z623,Z623⟩,⟨(R u84 Z1429 84),(R Z5424 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,Z6048,Z2403,Z2403⟩,⟨Z3500,(R Z7595 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1646 80),(R (R Z5530 u93 93) u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u99 Z2658 99),Z6352,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z4921,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1714,(R Z5571 u93 93),Z1714,Z1714⟩,⟨Z2735,Z6408,Z2735,Z2735⟩⟩,⟨⟨Z295,Z4236,Z295,Z295⟩,⟨Z1077,(R (R Z5055 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1959,Z5711,Z1959,Z1959⟩,⟨(R u121 Z3047 121),Z6666,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R (R Z4611 u56 56) u120 120),Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5330 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R (R Z5861 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z682 80),(R Z4803 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u80 Z2495 80),Z6126,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3574,(R Z7761 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),Z4950,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1759 u100 100),Z5602,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2868,Z6460,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z321 71),Z4307,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R Z5224 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5758 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3117 108),(R Z6769 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4684 u56 56) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1341,Z5367,Z1341,Z1341⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5976,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4831 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5487,Z1584,Z1584⟩,⟨(R u54 Z2567 54),Z6184,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3995 u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),Z4981,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1831,Z5637,Z1831,Z1831⟩,⟨(R u121 Z2950 121),Z6526,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4383 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5804 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6872,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4727 u56 56) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1384,(R (R Z5405 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2347 u111 111),(R Z6018 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3446,(R Z7502 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4855 u76 76) u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5510 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u35 35),Z6244,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1021 84),Z5024,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z5677 u56 56) u100 100) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4483 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R (R Z4781 u56 56) u76 76) u120 120),Z632,Z632⟩,⟨(R u84 Z1438 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,Z6056,Z2407,Z2407⟩,⟨Z3506,(R Z7650 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,(R Z5541 u93 93),Z1654,Z1654⟩,⟨Z2668,Z6360,Z2668,Z2668⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36189 ok36189)
