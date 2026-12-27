import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36060 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 936859783905542218) (lf 155653)) (node (lf 56628540137507) (lf 125357210992664) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 8265006136212335362102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 1103512763877933126) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731907717) (lf 98967589650443) (lf 1071971072872398928) (lf 9731907717)) (node (lf 4228259887) (lf 1035927976698888220) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1144039662160953402) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 882806691161735176) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252833928) (lf 981886979388424203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 981884785868357686) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 1117012568046501978) (lf 2040033) (lf 2040033)) (node (lf 3178765) (lf 8560145011103226118156) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 136354743648267) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 9371765743541136310324) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 134700913033236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 101165808402454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 98965106622488) (lf 7305703377987562766374) (lf 1335431)) (node (lf 15637733541) (lf 15301509144) (lf 15637733541) (lf 15637733541)) (node (lf 12027628456416746422278) (lf 981884780365381686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17114718415) (lf 720657313366704136) (lf 17114718415) (lf 17114718415))) (node (node (lf 112709673787525) (lf 136350985551883) (lf 8560289157077627813956) (lf 112709673787525)) (node (lf 16040583343) (lf 1035933474257109020) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1008911876090396736) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 7674737322161552801800) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 9060384840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 105564659679296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 1117015860944044116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 855771900063236116) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 123151744991256) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 8486367063997741006900) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 134701181567012) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 7674728322658879438870) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 123154362794008) (lf 891813892698193962) (lf 4630618117)) (node (lf 15637880969) (lf 1117019159478976536) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 9372062982216054931510) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 981883684142137396) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 15301509148) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 9372062987713613070400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 98966046916740) (lf 126457528238091) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638576050203) (lf 126457528811622) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 9372063002007264231514) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490077) (lf 7231916391796985692180) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 139649520484376) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 1008905279020630068) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798918) (lf 1103478676869480486) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490139) (lf 7674728324857902694426) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 102258473926667) (lf 1044939579503476798) (lf 73735)) (node (lf 6862972516324592599178) (lf 864790088797028380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 112162668970042) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 101165808287752) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 100064618512438) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 819754099771097140) (lf 101716973740197) (lf 101716973740197)) (node (lf 186922681532436) (lf 1117015860944044104) (lf 186922681532436) (lf 186922681532436)) (node (lf 3252619) (lf 891800696545394700) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 125358956036107) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 1144037462198173792) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587295) (lf 134702523547656) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 7674728321559367811092) (lf 3309867) (lf 3309867))) (node (node (lf 1315079680977813508) (lf 112162400288792) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9445602263833815416992) (lf 1144039661758300212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 134703463465030) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457393) (lf 104465953980478) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 828753601907441700) (lf 286731)) (node (lf 10847144912192639614982) (lf 5637734424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1459212463588810756) (lf 9371810780636921724982) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15235375275) (lf 1103509466014089296) (lf 15235375275) (lf 15235375275))) (node (node (lf 221195) (lf 102266124582923) (lf 7674728344649111994430) (lf 221195)) (node (lf 4228243495) (lf 102259413696540) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 105558754000960) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 999900281473581064) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812127763) (lf 1116994970222805003) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1116992774689718326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 126459139686502) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 720658413683654676) (lf 3293453) (lf 3293453))) (node (node (lf 156132597465100) (lf 1117019159478976523) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691405495) (lf 837768492375031860) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345375905) (lf 134702523645972) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 936836693490270230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 105562176487448) (lf 909828290939273254) (lf 1597579)) (node (lf 12416508041) (lf 1008926169741606936) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 1116992771199762486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144045712428351662) (lf 828743704423596040) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 918813498284261508) (lf 837768495797583924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 119852807815196) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 1144019866924777536) (lf 16040845519) (lf 16040845519)) (node (lf 140753864720572) (lf 8560199052099731406856) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 46731190542357) (lf 15301926984) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 1116998272247857216) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 139653278580820) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 999887088139354132) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 139646432673816) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 98961684234292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474179749) (lf 134703329050692) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 738678310154043418) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 126450682494987) (lf 8560145027595900534826) (lf 9463472261)) (node (lf 1044936279761125512) (lf 102266124582940) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532530700077006856) (lf 8265006138411358617658) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023669) (lf 7674521149379438624776) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 1035926877187244043) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 1008926169741606940) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 119852807913544) (lf 6107603027) (lf 6107603027)) (node (lf 1153061708313116862) (lf 7674512144379207122956) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 30238650343447) (lf 119856096297044) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414162721943142426) (lf 123156845822036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 9150621011627589025888) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 855785094202769428) (lf 3227941) (lf 3227941))) (node (node (lf 6644097059) (lf 98960878764056) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744817) (lf 1144013269855010868) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 1103496269055787046) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277151) (lf 891802896910827556) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 13690437643) (lf 936856486981271620) (lf 1122439)) (node (lf 95119232770189) (lf 1008905279020367900) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1008908577555513402) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 909815094786473992) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 112162267037748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 139653278580808) (lf 1827015) (lf 1827015)) (node (lf 3326211) (lf 1044923083876270092) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 1144034160575987719) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 1117019162968784998) (lf 12685107381) (lf 12685107381)) (node (lf 193520556818512) (lf 1103496267042521096) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 8191246162823429537812) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 1144014369366392856) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 7084387493895012302902) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 134706147819630) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424627) (lf 122058140024926) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 891813892295540772) (lf 548899)) (node (lf 12282290339) (lf 136347495497752) (lf 12282290339) (lf 12282290339)) (node (lf 112163408068740) (lf 125356539969590) (lf 112163408068740) (lf 112163408068740)) (node (lf 15168258218) (lf 5460866824533992112136) (lf 15168258218) (lf 15168258218))) (node (node (lf 1269899) (lf 13691617419) (lf 8560226103384309628990) (lf 1269899)) (node (lf 11879702695) (lf 125356808290332) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1035933474257174592) (lf 6375989319) (lf 6375989319)) (node (lf 16712130793) (lf 7305766411889671651336) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 112163071459339) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 102266124795962) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 1144050658485190776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 720660612706942996) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 11542954008) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 8486340042399976734772) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024035) (lf 134700913049622) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 828753600967917590) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 13690404875) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 1144034160575987736) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944113) (lf 7453151213295266594824) (lf 7449944113) (lf 7449944113))) (node (node (lf 253969) (lf 98965106786356) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 136347495497756) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 9150566950839874437184) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563640382) (lf 5534689831825006821388) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465157) (lf 136348502523976) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 15302230088) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7674584206371291693076) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 105564659515416) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588483047582) (lf 1116991671688036404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099005867796758692) (lf 1103478676735262756) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375445) (lf 891800697484918810) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 139647037456408) (lf 1044936280431722544) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 11543412764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 9371810782835944980538) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 7231817306008113594376) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1144013270459334708) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1144034160575987740) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 139646433132616) (lf 1728707) (lf 1728707)) (node (lf 17249067201) (lf 720658413146783756) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256632915856606773254) (lf 15301959764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 139649520484436) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862863) (lf 9372063008604333998182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 936849887495585812) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1008905279020367896) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 9150566944242804670516) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 134702523875376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408225) (lf 891803996422455334) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 119852807454731) (lf 936857586492899398) (lf 1122313)) (node (lf 846773498580123812) (lf 1144013269854748700) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724033677) (lf 8265123232001670463546) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 828752500516749320) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 125356406571060) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630359) (lf 119860458373204) (lf 1630359) (lf 1630359)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 125359359058016) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 23623114832) (lf 1103463281961631756) (lf 23623114832) (lf 23623114832)) (node (lf 3522869) (lf 8191291198819703324692) (lf 3522869) (lf 3522869))) (node (node (lf 12148056197) (lf 981886979388424216) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 8264979114614571089974) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 1103496271069052996) (lf 8121032807) (lf 8121032807)) (node (lf 3424633) (lf 1044939577892864062) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 1879244811) (lf 8560145024297365651492) (lf 1204357)) (node (lf 8486322024707295297670) (lf 136353133035544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125358017388676) (lf 112162400534582) (lf 125358017388676) (lf 125358017388676)) (node (lf 13503584176538181550126) (lf 6272523563778688778248) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887580933094851559428) (lf 119858311290970) (lf 7674755369545411149892) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 105558753935388) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 1008918479602712640) (lf 14027448519) (lf 14027448519)) (node (lf 16712016057) (lf 7453367386077380771848) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1116994973712973882) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1117012562409111636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 747685509006147604) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 105557411463192) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 864790090139303988) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 891813891356016662) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 119855827861528) (lf 7453376409769309945894) (lf 2483101701)) (node (lf 15637717129) (lf 1144037459110920216) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 1117018064128245814) (lf 57729796874311) (lf 57729796874311)) (node (lf 663601) (lf 8781316786604770230280) (lf 663601) (lf 663601))) (node (node (lf 385055) (lf 98965106884660) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 15302492188) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 9371954901322555981888) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304358887647) (lf 6124985642184786214924) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 83418980732527781374738436) (lf 13690896395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 13691617364) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756454942) (lf 1117018066544164954) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 7674593213570546450452) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453079184) (lf 119858310889496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 1008918478797406260) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1103496268921569316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 882806692369694746) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 98965106622492) (lf 8560181059691454447664) (lf 13221666949)) (node (lf 11611234467) (lf 136350985551900) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 125356808405050) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 8559982879317617229832) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 864791188308672523) (lf 1695903) (lf 1695903)) (node (lf 169328347856916) (lf 126459138850844) (lf 169328347856916) (lf 169328347856916)) (node (lf 46734814781461) (lf 1117012562409111624) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 738678309214519308) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 136347495596043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 1117012565899018330) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 134700912934920) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 7305766418486741418004) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 1144013269854748696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 9150593965840568942644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 1103509463866605616) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 855780696961564720) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726492) (lf 936859785516154954) (lf 79791760533807327459983364)) (node (lf 846773498580074636) (lf 100061195714588) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936861435992506508) (lf 1026943872825819194) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 7674593206973476683784) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 102263641669690) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 864791195556511798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966907031) (lf 139651667968084) (lf 14966907031) (lf 14966907031)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952621706) (lf 1144037459715145824) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956091) (lf 8264961099116549947444) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 1103490769752735756) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 720660612841160726) (lf 3522871) (lf 3522871))) (node (node (lf 125906229502117) (lf 1144016568389681176) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 864791188845625398) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 1103492972668338246) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 1044942876427747396) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 1044946174962630730) (lf 286725)) (node (lf 56628540203047) (lf 1035933474257109016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1026926280371077174) (lf 1613893) (lf 1613893)) (node (lf 16040878283) (lf 1103496271471706186) (lf 16040878283) (lf 16040878283))) (node (node (lf 79174032212100) (lf 98967590363188) (lf 1044957171689521246) (lf 79174032212100)) (node (lf 7449485359) (lf 1116992771199516700) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 9150620990736868098106) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 125356808290315) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 1008906383632629814) (lf 65425170161687) (lf 65425170161687)) (node (lf 2031840) (lf 125359359623264) (lf 2031840) (lf 2031840)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149))) (node (node (lf 156132597514260) (lf 136354743804024) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823216705583) (lf 7084387492795500675124) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821457) (lf 1103472078591655956) (lf 17248821457) (lf 17248821457)) (node (lf 3522875) (lf 855771900197453846) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 98965375057944) (lf 855785095410728998) (lf 1597575)) (node (lf 12416589991) (lf 126450682986520) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 1008906378532257846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 6051198663690790535176) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552868493) (lf 136350985707640) (lf 8560226107782356140102) (lf 112711552868493)) (node (lf 1450033) (lf 1116998268757737500) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 125357211156544) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 8191246156226359771144) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 119855827861576) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 981890283426496576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 1144037459110920276) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 882793497827508244) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 15301050392) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 9150449850652492824628) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 134701315784742) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 123151744958475) (lf 936849888971980842) (lf 2483200005)) (node (lf 828759099600830600) (lf 1144050653250650136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 864793387868880954) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1008905281906409524) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 126450682986524) (lf 12550840499) (lf 12550840499)) (node (lf 123159329751184) (lf 15302492232) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153061708850118878) (lf 7231790286609372577804) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12080816260) (lf 136353133035531) (lf 12080816260) (lf 12080816260)) (node (lf 1414164371814629418) (lf 136353133461624) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 1035953273654001760) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 7305703368091958116372) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 819754091852234776) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 125356405850164) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 8560172040397571784730) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 102263909990428) (lf 1071961177267748926) (lf 188423)) (node (lf 97318390292645) (lf 98960878764060) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 125358017298490) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007221) (lf 855771899257929736) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 100061195714571) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 837768498280611892) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827027) (lf 1144037459110920264) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 909815095054909452) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 126459139424358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9371954918371161129118) (lf 1103489669972656136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178801) (lf 8560172037099036901396) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 100061195714584) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 9150620987438333214772) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 134704134553680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3482023) (lf 107764488863812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 7305658340891777351716) (lf 548875)) (node (lf 10847144912193109417990) (lf 119852807815192) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 112162400436278) (lf 125907840311491) (lf 125907840311491)) (node (lf 15973761226) (lf 1103512764549021776) (lf 15973761226) (lf 15973761226))) (node (node (lf 352267) (lf 102266125246522) (lf 8560172060188781084734) (lf 352267)) (node (lf 7449468967) (lf 102260219002908) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 1044936277747367944) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3422740499) (lf 1144016568389681163) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091763) (lf 1144014372453990454) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 136354744336504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 8043618184630142189620) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005126304) (lf 1103490770289606676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 999887088273571862) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 105557411430411) (lf 936849888703545382) (lf 1335443)) (node (lf 15637880999) (lf 125358956036120) (lf 15637880999) (lf 15637880999)) (node (lf 13893165251) (lf 1144014369366638646) (lf 13893165251) (lf 13893165251)) (node (lf 909417) (lf 7010429355525432049672) (lf 909417) (lf 909417))) (node (node (lf 7527046280383705464964) (lf 837768490630152203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 123151745351708) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 8191291192222633558024) (lf 2089087) (lf 2089087))) (node (node (lf 29138736029701) (lf 15301959752) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639157) (lf 1144019870012129344) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 1117019159478976596) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 1044923084413141012) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 98967589650456) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548590) (lf 981883680853655604) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099005867797004484) (lf 134703463268422) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244363) (lf 101165808435226) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 882806693846089776) (lf 10000343173)) (node (lf 1044936280432230536) (lf 105564659515420) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663051) (lf 1026926280639512634) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 8559964864919107715080) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 1116991672695062580) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 125358956036124) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 15301509192) (lf 5704933443) (lf 5704933443)) (node (lf 1148553160883421374) (lf 8191020978444014092300) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 84022336846697872777953286) (lf 123154362794068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834533905444192282) (lf 15302230100) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321423) (lf 1117019166726881382) (lf 15101321423) (lf 15101321423)) (node (lf 3309861) (lf 882806691967041556) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 112162266054680) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744801) (lf 8265123228703135580212) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 1103509463195516966) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 936838893184614436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 9060384796) (lf 999906881764573252) (lf 1237127)) (node (lf 97318390243469) (lf 125356405587996) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 125356808503354) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 936836692550746120) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 125356539822091) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 98967589912628) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023647) (lf 1117019159478976584) (lf 2023647) (lf 2023647)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 1144034161180262490) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 1144040760733057126) (lf 12685107373) (lf 12685107373)) (node (lf 23623114846) (lf 1103503963624030216) (lf 23623114846) (lf 23623114846)) (node (lf 3391797) (lf 8560181044298291658772) (lf 3391797) (lf 3391797))) (node (node (lf 12148121765) (lf 864793387331960856) (lf 12148121765) (lf 12148121765)) (node (lf 5570617411) (lf 837769591081353270) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266164902) (lf 1103490773108179006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 127555698163816) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314187) (lf 936849888569327652) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 13690896408) (lf 12282355879) (lf 12282355879)) (node (lf 1026932878448541828) (lf 1035927976699035702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857051963562) (lf 5534653800828964536328) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1400971) (lf 11543412743) (lf 8781695118660283990078) (lf 1400971)) (node (lf 12819243183) (lf 1116994970222805020) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1116998268757803072) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7674701293364533772296) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 105562176651328) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 981886984891613242) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1008926169741606996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 828747003763834900) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 98959536390168) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 9150422829054728552500) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 1103472078725873686) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7305658333195195957270) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 9060384792) (lf 7231979452087373643814) (lf 1089541)) (node (lf 15637815461) (lf 125359358738456) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453701) (lf 9371927874227233570870) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449747505) (lf 7674512142180183867400) (lf 7449747505) (lf 7449747505))) (node (node (lf 647185) (lf 98960878764043) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 139646433034268) (lf 12953460881) (lf 12953460881)) (node (lf 5436416017) (lf 9371927879724791709760) (lf 5436416017) (lf 5436416017)) (node (lf 1720444884563509310) (lf 5682263784414951669772) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801187861) (lf 136348770959432) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 126455380754504) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 9150593986731289870426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 8560027921910960783380) (lf 3244315) (lf 3244315))) (node (node (lf 105563922088080) (lf 11543314456) (lf 105563922088080) (lf 105563922088080)) (node (lf 9371806279240076607646) (lf 1144013269854912564) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 134702523777060) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 936836693758705690) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 139646432641035) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 1342097980609806346) (lf 119858310889500) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 120410416455883) (lf 102260219117626) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7305604282303086018568) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 1144013269854748683) (lf 1433735) (lf 1433735)) (node (lf 6863008549520194945170) (lf 125359358738460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 1008926169741606984) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7305586270103599759372) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985488019) (lf 126452897726548) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916399583387) (lf 1008926174841929818) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862815) (lf 1103458883646619656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 999900282278887444) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 125356405587992) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 9371927873127721943092) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 1103489672657010736) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 936839992696242214) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 123151744991243) (lf 999907981276201030) (lf 40133852209157)) (node (lf 792728653582860428) (lf 837769590141796380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 1026940574290886714) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114800375) (lf 828753600028393480) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 1116992771199516683) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1116991675178090548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023575) (lf 123158993305684) (lf 2023575) (lf 2023575)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787683500) (lf 819754093060210740) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025212065) (lf 1103464381473275916) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359031) (lf 8560226080294565445652) (lf 3359031) (lf 3359031))) (node (node (lf 15369412773) (lf 1008908577555300376) (lf 15369412773) (lf 15369412773)) (node (lf 14161584323) (lf 1026922981836144694) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 1103503967650562116) (lf 7047274569) (lf 7047274569)) (node (lf 3449251) (lf 891820489096872004) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 9328361496) (lf 7674737337554715590692) (lf 1335429)) (node (lf 11879637157) (lf 139651667968024) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 125358017265718) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 828739306377019400) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887580933094851559428) (lf 15302230151) (lf 8560199085085080240196) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 981890277923356700) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 125358017347648) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360888) (lf 7674728314962298044424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 981890281211904064) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1144016571477246010) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1144034160575987796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 765699907515662356) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 4832067608) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 8043645206227906461748) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 1103490770423824406) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 936849887629803542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 119852807421963) (lf 7674737338654227218470) (lf 4630585349)) (node (lf 12416589961) (lf 126459138850840) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 1144039661892517942) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047094321) (lf 720658412878348296) (lf 7047094321) (lf 7047094321))) (node (node (lf 647199) (lf 98961684070411) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 136353133035548) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751244) (lf 1117018064799334464) (lf 123159329751244) (lf 123159329751244)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 98966046916740) (lf 119860458373131) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711688377) (lf 119860459044954) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357932669026334) (lf 1144039664308437082) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3375389) (lf 8560036929110215540756) (lf 3375389) (lf 3375389))) (node (node (lf 1008911880453079184) (lf 123156845821976) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 21475369022) (lf 125358017249332) (lf 21475369022) (lf 21475369022)) (node (lf 56631493189671) (lf 1103503965503078436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 891813891624452122) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 98959536390155) (lf 882809992917844030) (lf 13221798021)) (node (lf 12550774955) (lf 139649520484380) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1035930175722291258) (lf 14698520779) (lf 14698520779)) (node (lf 1728691) (lf 738678308946083848) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 100064618414134) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 136354743648284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647172) (lf 1144034160575987784) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 101165808320524) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 139646433132555) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 1144034163663290458) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 1103472077786349576) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 7674701299961603538964) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 837769590141796376) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 9371954894725486215220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 1103512762401538096) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 882802294725836848) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205138888510980100) (lf 126450682527755) (lf 1044946176573243466) (lf 9740205138888510980100)) (node (lf 1433647) (lf 981884780365135900) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 9150593969139103825978) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783975) (lf 828759097586614280) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 112162668757003) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 100067101442102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716375) (lf 1008926176989413466) (lf 16577716375) (lf 16577716375)) (node (lf 3260681) (lf 936849886958714892) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1144037459983581280) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823350956087) (lf 1026920782678638644) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 1103496267310956556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 738678309885607958) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 105558753935384) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 918839889314185270) (lf 15235342531) (lf 15235342531)) (node (lf 15638257893) (lf 1103496271203270726) (lf 15638257893) (lf 15638257893)) (node (lf 3187075) (lf 909835987118014534) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 1044949473497514064) (lf 548869)) (node (lf 10846928735012479320070) (lf 1116998268757737496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734143692867) (lf 8486367065097252634678) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040878251) (lf 1103509465611436106) (lf 16040878251) (lf 16040878251))) (node (node (lf 1138699) (lf 100067101294603) (lf 1071984267011932264) (lf 1138699)) (node (lf 3154468903) (lf 1144014369366392860) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 9372062984415078187066) (lf 5436465223) (lf 5436465223)) (node (lf 2023607) (lf 909828288926007304) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 125356808953914) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 125356540788790) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1117015866581385312) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301))) (node (node (lf 156132597514252) (lf 139653278580747) (lf 156132597514252) (lf 156132597514252)) (node (lf 96111964126363120197550110) (lf 837768491569725492) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 1103473178103300116) (lf 15101206689) (lf 15101206689)) (node (lf 3244351) (lf 882793497961725974) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 100064618266648) (lf 882806693175001126) (lf 1204363)) (node (lf 11879637129) (lf 136347495596056) (lf 11879637129) (lf 11879637129)) (node (lf 12027736542807803314182) (lf 125356540067894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773452495) (lf 6124985639985762959368) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835717) (lf 819754097288069172) (lf 8560226109981379395658) (lf 112711552835717)) (node (lf 4362477615) (lf 1144019866924613660) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1035933474257272896) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 8560181037701221892104) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465171) (lf 119856096297032) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 125357211877440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 126459138850900) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 891800697082265620) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 126450682527768) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 9371810779537410097204) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474425541) (lf 134701986873392) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 8191246163922941165590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 15301926936) (lf 1044936280029069354) (lf 4630683653)) (node (lf 1044936280432230564) (lf 98967589650460) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 864793388674187322) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 125356405587979) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 136347495596060) (lf 12148170915) (lf 12148170915)) (node (lf 123159329734800) (lf 136353133035592) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153061708850118846) (lf 7305577262904345001996) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1237015) (lf 139651667968011) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 139651668344958) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 1117018066946818144) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 7674638249566820237332) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 837768490630152216) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 1035926877187506228) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 1103489671985922086) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162463) (lf 8560226083593100328986) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 105557411463179) (lf 891820490707484740) (lf 319495)) (node (lf 97318390292621) (lf 98961684070428) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1117004870257147962) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023543) (lf 882793497022201864) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 981884780365135883) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 864790096044884020) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 126459138850888) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 936836692819181580) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 136354744074360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7453376399873705295892) (lf 3211569) (lf 3211569))) (node (node (lf 12148056227) (lf 1008906378532012056) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 134705074077790) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 108864000491590) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 9059893259) (lf 855785095276511268) (lf 286739)) (node (lf 88859811120685952352403462) (lf 123151745351704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 100061195862070) (lf 125907840311429) (lf 125907840311429)) (node (lf 15973761194) (lf 1103509466953613406) (lf 15973761194) (lf 15973761194))) (node (node (lf 614411) (lf 105564659515403) (lf 7674737351848366751806) (lf 614411)) (node (lf 7449600047) (lf 981886979388424220) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1008911876090298432) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 1071957875511640072) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570224147) (lf 105562176553024) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 864793394579767354) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 139653279219838) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1144040757645852683) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 8264979113515059462196) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 1103496267847827476) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 1044923084547358742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 9060286488) (lf 999900283486847014) (lf 1597587)) (node (lf 15637733513) (lf 1035947767908483096) (lf 15637733513) (lf 15637733513)) (node (lf 15503777987) (lf 8265123229802647207990) (lf 15503777987) (lf 15503777987)) (node (lf 909361) (lf 7231790284410349322248) (lf 909361) (lf 909361))) (node (node (lf 918828891648401546) (lf 837768496066019380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 15301410844) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 1026940574693539904) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438225983) (lf 8560226073697495678984) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46730922074117) (lf 126452897726536) (lf 46730922074117) (lf 46730922074117)) (node (lf 136901614297269) (lf 13691617352) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 1144050653250650196) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 828752501322055700) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627843104918) (lf 100067101294616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751548574) (lf 125356405751860) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1099005867797004452) (lf 134705073881182) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342667) (lf 855771900465889306) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 136347495104523) (lf 891813893100847152) (lf 11074084997)) (node (lf 1044936280432214152) (lf 11543314460) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1486230763019452426) (lf 8486367067296275890234) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007251) (lf 720660611901636616) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 1116991671687872523) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1035947767908483100) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 126450682986568) (lf 6107586627) (lf 6107586627)) (node (lf 17249067257) (lf 8559955859918876213260) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256524826167014998022) (lf 123154631229524) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105016045559979) (lf 126455380754516) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603743) (lf 1144040764491153510) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 891813891221798932) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 98961684070424) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 1026940573888233524) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 1103512761730449446) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342687) (lf 101166211137574) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 5637373963) (lf 1044942878038360132) (lf 1368199)) (node (lf 103915728511117) (lf 1035926877187244060) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 1116994970223018042) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 999887087334047752) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 981883686356729908) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826967) (lf 1144040757645852744) (lf 1826967) (lf 1826967)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 102815008776339) (lf 1144034160575987723) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559221) (lf 1144050656337707128) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 1103509461182251016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565))) (node (node (lf 11611185285) (lf 102259413696536) (lf 11611185285) (lf 11611185285)) (node (lf 6644359235) (lf 837769591886659638) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 1103509464806129726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 882809991307231294) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 123154362793995) (lf 1044936279626416164) (lf 1106053)) (node (lf 15503581351) (lf 123158993305624) (lf 15503581351) (lf 15503581351)) (node (lf 125357547602052) (lf 1116992771199664182) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 11543412747) (lf 7674737355146901635140) (lf 1663115)) (node (lf 16040468655) (lf 1144016568389681180) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1144019866924679232) (lf 7449862223) (lf 7449862223)) (node (lf 17249018089) (lf 8560145008904202862600) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161191059) (lf 105558753935371) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1008908582655885370) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 125358956036180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 8559982885914686996500) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 100059182235672) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 9371783757939645825076) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876195) (lf 1103478675795738646) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 5637341195) (lf 7305766428382346068006) (lf 872488965)) (node (lf 12416491657) (lf 1035951066443415576) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 1026943872557383734) (lf 57729259987013) (lf 57729259987013)) (node (lf 860241) (lf 8191020976244990836744) (lf 860241) (lf 860241))) (node (node (lf 253963) (lf 98965375221812) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 13690896412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 8486511185782886891584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141304358953199) (lf 720657313635139596) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 46732801122309) (lf 139647037456456) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526453) (lf 136350985551944) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701903) (lf 9371954915616207143002) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 123156108132496) (lf 13691617304) (lf 123156108132496) (lf 123156108132496)) (node (lf 1581121) (lf 112162266316852) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 1103489671851704356) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 1044923084815794202) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 11542953995) (lf 8560145030894435418160) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 123156845821980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 981886979388538938) (lf 13893214411) (lf 13893214411)) (node (lf 2023603) (lf 7453178234893030866952) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 1144013270727770164) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 1117015860944044060) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 125358956036168) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 720660612170072076) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 126450682986507) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 125358956707930) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070927) (lf 1103463281693196296) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 1044936278552674324) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 1035926877187244056) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 1026943872423166004) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 1103490772168654896) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 1044926383753330726) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 15301050379) (lf 1044943977549987910) (lf 40133852274697)) (node (lf 846773498580123788) (lf 864791188308672540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 9150566947541339553850) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 7231871349203642138632) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 1144014369366392843) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424759956) (lf 1144013272942362676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967005383) (lf 15302492244) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1035951066443415563) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 819754093865517108) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1103472078054785036) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 8560289130689348747284) (lf 3408183) (lf 3408183))) (node (node (lf 15369281669) (lf 125356808290328) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 1103509465208782916) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473785) (lf 936856485370658884) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 11542921227) (lf 828755801064947750) (lf 1597573)) (node (lf 12416508069) (lf 119852807913496) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 1117004869988712502) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911055) (lf 5534689829625983565832) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 15302230027) (lf 8191291225207982391364) (lf 1206973497100812292)) (node (lf 12819226791) (lf 1008911876090232860) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1117004870659801152) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 8191237149027105013768) (lf 2105589) (lf 2105589))) (node (node (lf 12013756563) (lf 125357210992651) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 105564659580992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 125359358738516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 792721505279934484) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 5637373976) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 8265006135112823734324) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 1044936278686892054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 119856096296984) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 15637881009) (lf 136354743648280) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 9150620988537844842550) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657385142991847472) (lf 6051207670890045292552) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 647215) (lf 98965375320116) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 119852807913500) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 1144039662563606592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310388927) (lf 6493920523659648335884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10000416900) (lf 15302492295) (lf 10000416900) (lf 10000416900)) (node (lf 1116998273120780468) (lf 123158993928288) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658228184424664121374) (lf 9150621008329054142554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 828755799856988180) (lf 3391773) (lf 3391773))) (node (node (lf 123158188531856) (lf 15302230040) (lf 123158188531856) (lf 123158188531856)) (node (lf 175926223028272) (lf 1117004869854494772) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 1103509463061299236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 936849887898239002) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 98965375057948) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 12550791339) (lf 819754091852234780) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1116994970222919738) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 747685508200841224) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581133446) (lf 100064886849590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328347742228) (lf 139653278580764) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681647124) (lf 125359358738504) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 855771899526365196) (lf 3195139) (lf 3195139))) (node (node (lf 153933305790484) (lf 1008926169741606923) (lf 153933305790484) (lf 153933305790484)) (node (lf 855787295844221098) (lf 125359359361120) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202699612319) (lf 1103473177297993736) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244331) (lf 8560145015501272629268) (lf 3244331) (lf 3244331))) (node (node (lf 1315079680977813508) (lf 864791188308672536) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9445602264933595480224) (lf 1035953270701211700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 134702926594110) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260783) (lf 891809493980594224) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740205143286557491204) (lf 136347495137291) (lf 999913478834339920) (lf 9740205143286557491204)) (node (lf 3288719403) (lf 1008906378532012060) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 9371954898024021098554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089207) (lf 7305703361494888349704) (lf 2089207) (lf 2089207))) (node (node (lf 14027071633) (lf 102260219002891) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 112162401255478) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 125358956970074) (lf 16577519767) (lf 16577519767)) (node (lf 3293449) (lf 1044936278015803404) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 126459138850827) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956079) (lf 8486322028001467220020) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305041) (lf 1103509461450686476) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 747685509140365334) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 981890277923356696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 864791189650931766) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 1103503967784779846) (lf 16712016103) (lf 16712016103)) (node (lf 3219847) (lf 936857584882286662) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 1044957170078908510) (lf 155659)) (node (lf 10847144907794593103878) (lf 1144019866924613656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459205866317692932) (lf 9150449851752004452406) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040681643) (lf 1103512764146368586) (lf 16040681643) (lf 16040681643))) (node (node (lf 106507) (lf 100067101990966) (lf 7305793463174249873470) (lf 106507)) (node (lf 4228243499) (lf 864793387331960860) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 112163071524928) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1035930175722176523) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1035927981396901942) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905995) (lf 1144037464345657440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 8560226075896518934540) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 918836590645035060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821409) (lf 1103478675661520916) (lf 17248821409) (lf 17248821409)) (node (lf 3309887) (lf 891800697216483350) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 102258473893899) (lf 891813892429758502) (lf 1335435)) (node (lf 15637815463) (lf 139646433132568) (lf 15637815463) (lf 15637815463)) (node (lf 12027736546106405347334) (lf 1035927976699134006) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 140203773452463) (lf 6493920521460625080328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774698310208405636) (lf 819754091852234763) (lf 8560289163674697580624) (lf 774698310208405636)) (node (lf 1369129474381430800) (lf 5637734428) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714439) (lf 1116998268757901376) (lf 16040714439) (lf 16040714439)) (node (lf 1810621) (lf 7674755336560062316552) (lf 1810621) (lf 1810621))) (node (node (lf 29139004497941) (lf 123154362794056) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1035933478955040832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 136354743648340) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 936836693356052500) (lf 3408153) (lf 3408153))) (node (node (lf 12819095703) (lf 136347495137304) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 112162266218548) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 16443179168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 8560181045397803286550) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 126452897726488) (lf 7231979454286396899370) (lf 4630814725)) (node (lf 1044931881714614408) (lf 100067101294620) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101532530700077023300) (lf 8043645209526441345082) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1666396739890462770) (lf 7305586267904576503816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 1035926879402246196) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 139646433132572) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 139651667968072) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 7453151215494289850380) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 30238247673875) (lf 119852807913483) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814563866) (lf 119858310889556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862875) (lf 1144039664711090272) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 8560081965106489327636) (lf 3195173) (lf 3195173))) (node (node (lf 3422871587) (lf 864790088797028376) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 1116991671688134708) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 1103490771497566246) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211615) (lf 101166076919844) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 9060286492) (lf 909834889216999492) (lf 581639)) (node (lf 103915460059301) (lf 981883680853491740) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 981886979388637242) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 891800696276959240) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 103915996995733) (lf 98967589814324) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728663) (lf 136354743648328) (lf 1728663) (lf 1728663)) (node (lf 3318163) (lf 999887087602483212) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 139653278957694) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818512) (lf 1103492968507588616) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 7674737328758622568468) (lf 3244337) (lf 3244337))) (node (node (lf 15369281699) (lf 125356539822104) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 9372062981116543303732) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 134705745166440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391859) (lf 114361558630480) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 98965106622475) (lf 882806693040783396) (lf 548883)) (node (lf 11745419427) (lf 15301410840) (lf 11745419427) (lf 11745419427)) (node (lf 125358017388738) (lf 981884780365283382) (lf 125358017388738) (lf 125358017388738)) (node (lf 15973564586) (lf 1103512766159634536) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155211) (lf 11543830600) (lf 8560181067388035842110) (lf 1155211)) (node (lf 11879702699) (lf 1008908577555300380) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 125357211058240) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 7231979435594699227144) (lf 25233924200) (lf 25233924200))) (node (node (lf 10134659219) (lf 105562444988480) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 102266124697658) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1117019165116268646) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 7674521155976508391444) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1144050653854679160) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 1026922981701926964) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913024067) (lf 1103509461987557396) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 7305649325995941199894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 13691314200) (lf 1044936279760633894) (lf 1597603)) (node (lf 12416589989) (lf 1117012562409111576) (lf 12416589989) (lf 12416589989)) (node (lf 15503843527) (lf 1026940574022451254) (lf 15503843527) (lf 15503843527)) (node (lf 7449944145) (lf 7305577260705321746440) (lf 7449944145) (lf 7449944145))) (node (node (lf 918828891447050372) (lf 864790088797028363) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 126450682888220) (lf 11879686289) (lf 11879686289)) (node (lf 6510223433) (lf 8486484164185122619456) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884563640414) (lf 8560289124092278980616) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801155093) (lf 126450682888203) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 11543412808) (lf 12953526455) (lf 12953526455)) (node (lf 123160135155916) (lf 1026943874973302874) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162395) (lf 7305649324896429572116) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454623) (lf 102266124582936) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751483038) (lf 1035926877187407924) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099004218327990436) (lf 134705744969832) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 882793498230161434) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 136348770959384) (lf 936849889374634032) (lf 13221568645)) (node (lf 1400875) (lf 13691617308) (lf 1400875) (lf 1400875)) (node (lf 1486237360290619402) (lf 9150449853951027707962) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007219) (lf 828747002958528520) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 1117012562409111580) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 136347495596104) (lf 1794259) (lf 1794259)) (node (lf 17249067233) (lf 8781316788803793485836) (lf 17249067233) (lf 17249067233))) (node (node (lf 10256632912558071889926) (lf 15301509131) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559963) (lf 136350985551956) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321375) (lf 1144050660095803512) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 909828289731313684) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 981883680853491736) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171361) (lf 8486484157588052852788) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 134702523826218) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375457) (lf 882796797167697958) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 9328820252) (lf 909835988728627270) (lf 1630343)) (node (lf 103915460010125) (lf 1116991671687872540) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1144016568389894202) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800631) (lf 1044923083607834632) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 1035927976698888203) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1008905284121002036) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 1144050653250650184) (lf 2023623) (lf 2023623)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 1144034161448697946) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 6863008549512073887796) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 1103512759717183496) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 8560199058696801173524) (lf 3506485) (lf 3506485))) (node (node (lf 15369347237) (lf 102260219002904) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 8043618185729653817398) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1103490773510832196) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 891817190561988670) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 9059926040) (lf 7305766427282834440228) (lf 1138821)) (node (lf 15503646887) (lf 15302492184) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 1144014369366540342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735143) (lf 720652915320127496) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 11543863380) (lf 8560181070686570725444) (lf 1155085)) (node (lf 11745452199) (lf 105557948629020) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 112163071623232) (lf 14027448523) (lf 14027448523)) (node (lf 17249018041) (lf 7305793433487435923464) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403111059) (lf 105562445086784) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 125356809224250) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 1035947767908483156) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 738678309751390228) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 102258473926680) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 864790089333997620) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 134702523662358) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 882806692101259286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 9328820248) (lf 8560145025396877279270) (lf 1409359877)) (node (lf 15637880997) (lf 1117015860944044056) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 1035953270835429430) (lf 40136939708425) (lf 40136939708425)) (node (lf 860209) (lf 8559955857719852957704) (lf 860209) (lf 860209))) (node (node (lf 385035) (lf 112162266054667) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 123158993305628) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 9150593972437638709312) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358953183) (lf 6051198665889813790732) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 83417800140907063963435012) (lf 139647305891912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184565) (lf 139649520484424) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451407) (lf 1035953273251348570) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 7305658332095684329492) (lf 3293467) (lf 3293467))) (node (node (lf 123158188531870) (lf 11543412760) (lf 123158188531870) (lf 123158188531870)) (node (lf 175926223028272) (lf 981896881033134132) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 1103490771363348516) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 11543863324) (lf 7674737344151785357360) (lf 11074183301)) (node (lf 11745468587) (lf 15302230044) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 1008908577555415098) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 7674539163777948139528) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 837769590141796363) (lf 1433759) (lf 1433759)) (node (lf 169328347856932) (lf 1144037459110920220) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 1035947767908483144) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 6272586616372495335436) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224791) (lf 136348502523988) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 1035947772606201946) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587355) (lf 1103464381204840456) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 1071957876316946452) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 1116991671687872536) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 8486511179185817124916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 1103496269726875696) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 891806195445710890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 15301959708) (lf 1071965575314260038) (lf 9739988966106397196292)) (node (lf 846771849111306380) (lf 100060390408220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 9371927876426256826426) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2040055) (lf 7305658325498614562824) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 11879456905) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 837769597792239670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161600663) (lf 136353133035604) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 891813890684928012) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1117015861950873696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244535) (lf 8043600170231632674868) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 134702523580428) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 8781695095570539806740) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 1116994970222805016) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 9371783759039157452854) (lf 13624729795) (lf 13624729795)) (node (lf 8121032777) (lf 1103512763743715396) (lf 8121032777) (lf 8121032777)) (node (lf 3506553) (lf 999906880153960516) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 11543863320) (lf 828759099599880230) (lf 1204359)) (node (lf 11208532105) (lf 123151745450008) (lf 11208532105) (lf 11208532105)) (node (lf 56630151028807) (lf 1144026467752984630) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911023) (lf 5682263782215928414216) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743109) (lf 126455380754443) (lf 8560226106682844512324) (lf 95117487743109)) (node (lf 16040452263) (lf 125357210992668) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 981890277923520576) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 8560172030501967134728) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 1144019866924613643) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 112163072344128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 1035951066443415636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 101165808386068) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 119852807454744) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 1026926280236859444) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007331) (lf 1103509462121775126) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7305766419586253045782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 123151744958471) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 15637815433) (lf 139653278580760) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 9371981917422762115126) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 6124994647185017716744) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 981883680853491723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 123151745450012) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199888) (lf 9150620994035402981440) (lf 114912791199888) (lf 114912791199888)) (node (lf 140204310257855) (lf 828743704692031500) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12080816274) (lf 15302492171) (lf 12080816274) (lf 12080816274)) (node (lf 1531963) (lf 15302492332) (lf 1531963) (lf 1531963)) (node (lf 12913288357932668928030) (lf 9371981937213971415130) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440925) (lf 828759098391920660) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 136350985551896) (lf 1335331) (lf 1335331)) (node (lf 21475369008) (lf 981883680853753908) (lf 21475369008) (lf 21475369008)) (node (lf 65427854647335) (lf 1103512761596231716) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 1044936278955327514) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 100059182235659) (lf 936853188446388286) (lf 1105927)) (node (lf 12550758563) (lf 837768490630152220) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1144016568389795898) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 792721504474628104) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 112162400288779) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 1117019159478976540) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531270608053633044) (lf 1035951066443415624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 882793497290637324) (lf 3227907) (lf 3227907))) (node (node (lf 153933305774088) (lf 1008926172627337306) (lf 153933305774088) (lf 153933305774088)) (node (lf 855787295844221082) (lf 1117015864433901664) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587343) (lf 1103478674856214536) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715))) (node (node (lf 160531180961796) (lf 100060390408216) (lf 160531180961796) (lf 160531180961796)) (node (lf 9445602264933327044768) (lf 1117018063994028084) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 936845490254381104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277830) (lf 139646432673803) (lf 1044949475108126800) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 125356539822108) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989720716) (lf 1117018064396681274) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114783927) (lf 855785093397463048) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027202705) (lf 102263910203450) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 100067101540406) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 1035947774753685594) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 1071957875780075532) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 126459139154022) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 9150404814656219037748) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304993) (lf 1103512759985618956) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 792721505414152214) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1103509465343000646) (lf 16712016101) (lf 16712016101)) (node (lf 3416479) (lf 1044943975939375174) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431e02790c6840f019410347118b0a06d205fc711017d487e07f849901b9487607f921b8936037290cc74d0139485e539837b150d485615580dca427022c8d552118f321bd2907c7310f3548361f48450a30b461405f5163850a458a905c79b0f531ff43d4520581260a3c06e470b80c202fc38587fb0dea01ec0019164a30f03ec0da479d817e461c0a6470f817e1c2c38787fb0fd61bd43ce92050841482618b83b2a40f01b414880dca403063c0449200a40b001403d520386021bf2900c10923ff0c048d551fd806a02728fdd1ad0eb947e6073848b23d547d6241806107d247d28fbc06123eb10ec21151f381b203148f347158e2a02fa8f8c6ad070d47be05f870b0ff61bd403d51eda35a1eba8f5c43d0dc3018437051e98e1602fa8b2d165040d1f9e3ff87e70c8d479e2c284c2a31b01848c6407f80c201fa8c6c03900ed45b6030803b088601e237ec0610dfa1f2c3aa8205001a000c8b646fd80c21bf4391918ca30b46141055175802602fc8ba86dc8ec31f2c3b051e5834e0c7a8f1c0db09850e160c7808907091e5e3f587968f471e243d14385870a059c3c387cb0e6d1d363a680be8e1b1c3405f5177868202fc8bb8166a3c347441df51dfa35a1c12128c34104a1477614983aea3b7022c12851d986f20ee28ebc8050efb1ffc3be475f8fbe1d7a8eac7610f961c228e9c6670a661de28cec08f01e209ac8ce51d18fe21e3a8e7c7cb0dc9451e26491468ddf1bbc3db51cd898a15aa8e5c6670d1544d640287bd8ffe1ef23bdd1350ef51fc63f987f08e271c4c05f47b38ffe1eca87fc2bb05b11d663ac90ff054d1e2e1dc878b0ef547268a482d6a38f0aec16b51c583460eca8e1c7710f2a47063fc90b2a37f1dc43ca87f90d1946f615f8381068946ee077917e9003200c400914aa373127406e51b78952158a373c0ed0dcd457606280cb22b946d603581a7062205628d9c0f5036546c605f91750eb546be3fd87588ea31fac3a851ad8fd61be28cfc065233d46ae03180bf230e05428d4d12b0689469e401877aa34b03641d951a3a2921a2a8d0c04b21c1467e01b80768e071ff4381519d80a6029a8c9c08b00ca07148c982530e9e466e3fe875aa30b46143a8518180ca464a3a6c70b0ff61c02373c08f0092029a36dc74d0eaa1b6c37386f50f4246028ccc70f017d1b8605f870b0e1e1b6c37086f50f3a46068c0807aa32f1fac3ce51958eaa1f2c3d05193838a081a8c8c3e90851463e07e85850375463603b80010295026604c82a70e061d963fe8764a31702548c4c49701b9460e8c180be8e3f1fac38f51878e3e46163f5870ea3071c44879814aa3030014211517f811e457238dc7fb0e35457e03b80bf22be1bd28bec7df0e6945a68b4874ca2f71fec3a647318ffa1cc23ccc7fb0f3145e605f91778e6245d63fe870ca2e70f1c1d74179812205e28b8c3b305260f828b7c10f02b11c8639087df0ea545b60a5807722d71c6c8b4c7fb0de91c5e3fe8716a2cf1b9c3aa51658eaa02fc373871282fb02440be5163838a08120bec11702f9458615380bf0ec6457e3fd870aa2bb0144053515b818a1f8606383b28ddb1bb43f05159a1721a2285ec09102f90eb633390bc87570eb406b83aaa21f03641d74779895e17dc88746f18de21de28abc2d9225744ac3bd5155895e159a8a3c4dd22671edc34686ef8dde1fda3ddc6672296451c40046f3a2661bcc3bd87bb22a70d14322850ea2a319a42fa8688a29f058c0c1514d8f6e0aec377876f05b1452e33386b2a23344643bd51498fde1dae3ff876aa287198c8a146eb8fe21bac3c783b8a28f1bcc3f6868ca28b0a8c1dc514385820bd28a0c64505b144fe333868c8f171bcc3c5513d8f6a137289dc7d50dde1e441dd51398992143a89bc66f0d6544d637991338f160eea3b9c8030ee544c62b3912f8f661ffc3e8476d8eda0eec375878ea25b2004895c8030ed144a615c82d8a24f14ac35447e98fd2191a892c73f0f6b1fcc3da51238f76200c39d51218ce61b12395c6ef0e55447e3e087d70f0144763d8911b90061eea88cc8030fd9445e39f91158fe61db2889c29904c14446295845b08ed443e344910d8ace13163f887f30fa512ee25d80c9098916ae33085aaa2171b3434d5109803200b42084267839a099c130510789f213d409051058d3e1a9c29681b7036a06741ec458987ee1622881c663066a0db41795101821e04ea684cd0b0be2342287fc7fb0ec543f61b58362a1f71b4487cc36f0d5143de06480d9036943d63cf90f38fbe1c82878c4310b8e174432e50ef86d20b0c17950ed819e035401841d1839e074432e50eb8d32140a874c0f5033606ca873c4a901b94396296847aa1c703d40cd81b4a1c303d486fc06901051f163fd87c4a1bb043c09e50db8a5a11fa0dec0c301a206e20dbc1bd018a06da86ccb2906d6313a86bc57b21ab126c26150d381f60ad2868c2950c51162604a849f08c116062c485810d51433e24d84c3018a158a862c09507e24312866c499219701bc1f78430a193126426150c780d203e404150c588c6125c23041d383a60982861c52d0d5143062ef90aaa17f199c2f485ed0bde185485ec68b21771ac485cc7ed216f200c40050b5823e05da859c66b0d1942c634690af8c820b5a856c2bf06ee0d0a855c1d3052e0862854c4af1a09) (ReplayFast.packedGroup 6 0x22c15b82c925e54c1e044808d098e144c3e1874325cd4bf626788c90d3e4bf428f53058cc21aa2981c36b0d514c068e883baa5ff04cc0c352fd88b6250297dc089011a4bea464c87b1192022404692e90e76446c4a0852b12c64bee96f8954a5ef0dd41dd48c992fa4bdc483887b0112022c33086a9113e0dc446482bb25d20d2497cd1a70e754bde4be86610d520dac44f52f584b61832979c349120d4bc62ca85aca5df096c1ae52ed85760d22975c2ad07b14ba6044808703094b9e0448087030a21ea972c12910914b8e3f8868ca5c30afc1c0834aa5bf132428951c585320d648e252dd8cfa1b2a96dc0650f42465c8b391990012081a96cc08f01de037296bc6a708ed4b562958524a5a7015405452d18e061e6a967c3e9087a4b3621192cba42201ea90dc19f01fa486a87ac0630fc643d40a852c98e361c02963c59b0c15012602480a8a58b045c3b252c3803e05da960c555099e147a95fc1a1022e05d228cc51921694af60d08158a577064c180814aa573133c29485430a3d4ade0cc8174a56b0394020809ca56705d40bc811f0a3d4ac63aa8206a55f066c1e381baa55b15fc91d4401894e1002955c49b24991d9e2d18766a55317542ed865c84d70f441e991bb00a209ac93752a781f606ca952d18106824a8e94e874ea5430a4c15a43f987f60fe432e529f8f4610828bbc08b050e45da12ac08b050e0d0412a529da336476a94dc04b21bd4a66180810522c61c840a5529787ea10421eac3d507a21aa294ac49908614a4e264850ca2d307048c6916904094a46328869aa51f0b04179517f81e245fa946c06b034e0372945c67d0d9e15343635289a3be026a943c29505694a161e183a8a50716542d55281855a1b9a8d8c06b236149fe06b81b2a4fb038401a8076a4f71b4436252798682063c0b3527787620b241b15275871a0372939c29303564872873c1ab21cd1d760e182530eba077a938c0f721bd49be09e814302260bca936c62924d7166c308526987ca1082933c05b082149961fa8414a4bf12a492f431586360c5432e50e78542439a931c5950c2149862cd85e8a3db47b425a525f8d82493a92ec2bb0685496e16b876b0f1a0ee292cc0ef0365495e24c84bc84df09bc354525581e611cc054525387de1042928c65f0d51493e1508628a49b15d42615235a46a0ea2925c6110b2a168c0fe5249867e0ea239ac1670e6a476a923c1d103f949168d6807aa487129c8655241833a48fe1e281b2a47b198c32f833ca477161c3545239809a437a91bc3ab075219f491ac2a10d8548ce33e86c2a463069c8b7522f894e0372916c05301de09bc053521f8d820a841d852198b521052906c33f076a0ea2900d1ad00ed47f60798471015547ee2d491f987de10528fbd1fb00ed1d6604581c30eb145ae8b58076a3d31e4c1dd43f587ea0fcc32e51938d9e19f42a686c28ebb1d243ae51918f96159a04cc0e3007e02623b1c0e304fe0704102917b0ec60a9c1da90e8a30b1d4c8798150a2cb03cc05350f18d0a0c7a192c75104090c7618e86550649200e0848150870f065c1c3475984fa1d6204cc08701311ffe04392188ffb01948b247fb80ca46123f9c06f21e11fae04691f88db7019c36d4251811609423f4c08d24191f9614492008fc712348c847df80de487a3edc48523ed1f5e04391fc8fab0a148c9407b80c201ea03bc06100ed01f6030807c80f3018403c41678112059a102c06504090276043809c84a7022c1294169811205a20b5c08902d5109603384248847019c211444d811a1132210c067084110a60338428884f019c213420980ca0822106c0650419082e032820a82a3018c0a8414d80c605320a7c063029d052e031814a889f0234227409b810e026a228c08d08a11f363f987e88eef1fcc3bb47298fe61ca239ec7ff0e791b7e3f586de8e931fac3a447198fd61c623d3c7fb23d11b663fd86d88f2b1fec3d347938f2a1e4a3c1c7950f051dc63ca87708e871e543a1472d8f2a1cb23e5c7d70fa91f063eb87c08f6f1f5c3db47418fae1d023e4c7e30fb51e963f187a48c8f200c32347898f121f323a5c7cb0e951d1e3ef87c88dbb1ff436e46e98ffa1d1a323c7e50c8d004e37480128dcb1b9400946e38dc6004a36fc6df00251b7636e80128db31b64009516380ca458a889c0932225442e32f910a84cf024c13350c981f2432286bc0fd21ad118604a8460815f023c05740ab811e02aa2d6c6610b590bde33182f685f3198c17c50c180da430210cc06d04310986049826083a7024c0e9443180de10c20acc06b02b102a604780a8814f023c05340ad811e02b22d8c6610b6116be33085ae85eb198c17a42fb8cc60bea179c66305e51a6e32f869aa16b024485a4177812205da0bac09102e905ee048817aa1df198c877522b809e4382855c06d215548a636786a88eb31d64129519f833645be035916e8ecf168401846f98df21fac3b382a68f0f039c8cf476580d6066c0ac475b8eca1d6a041c04900d203b40414537803e00b42184387a356054429b87230f0e0e1a913c19f0af206d2912c0fd09851e1638f8784a447158c3afc4cf0a491cd63af87348f0f1f2c3c343df8d3e1a9c1ec43d787be1a841eb47ad8f121eb28e7c7010e5f1fec39747558026473c3aa52218122069490e51b18336037212ad1b104a9)) (q (ReplayFast.packedGroup 6 0x1e29fdc27f0ff91b6e36d8206a7f30b241b5835ea39f03940c8817f0a16026c8e78760a7ef0a2c1035245896a49143d753f5894e10c29f9c59b0c254fc67e8843b1fa5482614e9208a7df11ac8eac3f108c11d86083817f02d11cde33f86c48e0f0d043838167000200348ea47078e6e45f43b0870704a2000c04d53ed8a1605aa8f8c197051a47c28eac27d23a9200e0c68802a7d7018c0ca8712a7d303bc05343ff87fe19729f3c28504194f960c98150a58314ac22992c0a7c74c0434753e18c36464a9efc1b10972162a9eec61b0d854f6e30d86c4a5cb0d9c97253d7a7ae4f644d1812f15814f66093813314414f5e4e98a6b02522f0a435c817106604cc4104859a7ae2164097886aa7af04a409388b8a247448c0c253d586ce1aa29e9c67b0d854f463348688a79f1a1432e53cd8dae43e29e5c63f0c824eb29d0c67f072a4e829e4c4cf0a3e106427f53c7833a4d1a9e2c33b12bd4cae2ca92632656182a9e1c45b08f94b9e2d685ab00b64b9a9e0c5330a194ede1bd83baa7470154057526b812a024c935539f9ce6409421b9026a72f19d44afc6d50d35225e44b858c924b023c04981f904ed225e0478093055a07ac139488b83d60bea41ec5310ad91636445883d0a021634451483d8b1a20f4451485786da0bca41ec857103e033c06580c1004a005c44b81b5027a4e5c0b1895f129220f44928129098612bc793539da73a11e2928c6d524a14e7606780c109854e562fe8218920b033c0608095011e4e5244bc6d5103e033406580c127224e7435383b3036a0f6a448c0950126498c0478029002e4f02443c0950126498a2c6c887112e0afc335809501261a343f78891120a1f9c2c68610920b025404884c709924b5444c48838fde1dac87f481f86764e8c482939f110e0cd4441881f057e4edc42b53c1882a11f29dfd1bf05b14ef61b793a6920b023c049888b055a24149ddc1ef04e54ee615c812705b14ede09391c3a3860b629dad1c321fd4ece1c083aca7631fbc3b591c6917b19ac8a3486f8992137242ec85d10de208c099883690df04a409388bc90bb206c42e812f10dd4ebe264812f275b13749d5c2d927531dc43dc53a7811e024c13a53a5811e024c13b53a39146023c04993a311460dbc0478093045e09d29d1c2ad04e54e8636886c68b8b171432e539986e24e629cfc36f011e024c9cd52cf89164b3a9cec0950122133c2ab8526a7370ab413a539983d609da7d6cedd1f591bc633586f09dbb3c840bf8edca72f02447d546f186121a3437887f8a63b198c98e5395898611ea9c9c5330a1d4e4604a80910ebd4e3e01280cb02b14e3637784dc92ab0dbc4aa538b8d4e0f820eac1d503ae19729c4c7bd0fa215aa9c3c48b07d210a4905d20b08a11b6603281c10db14e1624783e90b7a10a29c1c1090f394e06144819723314dfe0718e16a6fb07040ee537b83460d640ba53798cda1ac29bbc0fb26eb067406e537381f64dc60cf80dca6df3d442208f4aa6db126425f536b851e098c9b4c1cd04c14d2e0ce934aa09b3f94826905d033a0a4c1e383a8a6cf04240c691aaa1630eec3c6878f0ed61fc4858480190021fb29b2d0ab048d4d8e9a380dd01220d8a9b0d30121654d7e25386c2a6bb03f40778ec8a6b7121421d92cba596109a9acc4e907f61b0c2ea8430a6770bf41e2865526760b0c9a9833ca6af00d404d53558a16114239ac1c50e694d4e28081b6a3ab026c8ea91daa6a3177c10c534f8da61aa299dc19d07524cec06381baa69b06340848166a6970a4c1d45349a4021c129a3c093053203729a2c0e700ed4d0e36e86f6a6831e341dd479d80c61e7299fc1c523b54cf602d8030a6770ea41d582a10a9a1b3c36153398a9a0eaa99bc59d0eb71a0c32e42b185620dbc0518274854f09f4153875b23b5094e13e81c304a5106624f8418a66b068c1ac829907514cce1ac9112a66344543c752e587120b241ae498985260eca4bac4a921a1255615683e0925f07ac179487b8cce451a424c4cf0a41050e0888174827f050c00c813e8d6f255435b8989109214044ba484990f60224043884925ca061a424c7430fb21cfc3da872910f615c4424892f02521384220815ea65f1cf43e8432d865a0c82996c29907614cae14d8266a65303cc260441987ee10c2207c40f003a106297dc05508d64b9e1f88410931b19642d7497d8a6615aa4b1c45b2571250616183628d6f25f435b898d25ce1fbc3f687b30f7a42dc4a092fb12c625542ca931f08b6131c931860b053618a424e84db08064442993c379068d4c7e29586670b2a116c28f931f0c154c9630a86aea6471a1427f53218d0a0c8298fc6150a621aba98ec36d0d514c6e16082f6a6331dfc88a90fea62f096c87e53158a621482989c7b50efd4c462ca860aa61f14ac22d851ea61b166401853098a661442983c089011a4b7c97ec4c9227b44f43df52f38c8a0d22973c6b7227e2632477c299075d23260f582f88d6f1adc3c0874125cd227e98582d88d7316642cb80308d6f23bc35b855712c51ade46488ef0d6e1ae434e808901164c1c44f897d0b2a197430682b704b64bca477d2fd0fde23ba97ec73d25cd241e22c803091df4bf44b1930711921b344c486a10d3a42cc477867f261219749868907073e1b2c302835ca61b022404583492617190434653098112) (q (ReplayFast.packedGroup 6 0x515c01180150822118c17f80d501863d3c2618585283a4ae496188390a163c4aa2bd45728363d42a2bd45900d210eca2b545980de506c7a65457a83638a2a2ac65b0caa13fa377c6ef09b50006073827f0f4e1e7437a800100ed51466fd84411bdd4d2600f801506e204ea8c0c1c50ff9402e14291809ddf039c037806d20163bbc01c93490fad480e0c99202900320048e5543b8a5a1042a05c36b02e93fd613f81c11fe946fe0618015014d3fd63ff809d083e1c143a882069ee319ac8d191289ed3008c00a866108293d6e00f801502750bfea0d82fe9e5346fc87f4e359fce10ec7f24e2b9fe610ec7fa4e27a13a16147fb493da802514240ac5950b5d191e342893c87db1fbc3b5912885ff0fb417f806f0b7f504479243ed85fe01bc7b485791e490c163f787b309c10bfe17f940b060a500421d80d1018601b40358f0f1ea23ce479381bb078a0cbc7ad830111cd0c1617f843b06090fae2fd8414860b0c147b885851e510c162ba85791e4d0bfe17f850102590bfe0348e35281601a427184eb05fe15e471042ff80d201b47128e29108225dca008e332876121421c830507d60bfc2df86890fee1cac0af42ff902a0bfc4b943eb81a2030c03480eb1c42389c1e981ba860b01ac0348e1d01a2030c0c98e2b285e388217fc0691c5207240368e2500d638746aa805f05fe0c1471c82b70b890726034806d1c4a09fc11e8e26838f07240e38646860b46648cb8429001e0fb41f591ab060a515217fc5bd051646648cb8429001e0fb41f591ab060a0bfca2ac6890c8e1fb2a29c4c31c65502e2b2940a931b10d474d45bb90961a348a8868f0cca211c2f7898c821b164c2d6410b84fe017c386871327f61b748b385bf0b76042c08682050c8e051c3f686891095514606880c3036a3fd2a27c289240551362618f728bd71dac16e45e78bd619442f34f31846e3cc2a25c23d1e89457e01a915ea8935124221843720e95126832843d20d9511e8389445886e41a290cc023002a4862a21c00b085151069a4809a9f633ec40bf8ee0a87b01bc0358f8702b63c92a1bc6670d5d50c622d860aa85f0f140dd540f83824feaa05c12d0a05500e8e6868ea5870344961535b8cb613fa441c8830d1d487e7108e4d9c2e05fc726510b80d2021c04688131c3611ac74247cf901a1e72096c569025a1a643e7806f00d2008c00a910b1d06500ca16510b80d2008c00a843b086650ba4b8d42d1d051f3e09685ff125115be3b690fe825b25c42b480d1018601bc036806b286206ec33b9439287a50dc49389210ad61f443e787b3216e15bc074921f2216503c2ab892310de056c0968f8d1f0e3df42dc935aa43f24d4a0591368adf034406181bb00de01b403580690ade39bc72e8e671c7616e4180921f125950de06880c3037650daa1fc06f00d23a0c21c8e8aa87701bc034943aa87b034406181bb11b650dea1b9434a87738dc21c8e2ea8730ccc9f8d43327e14b3600880032599487e90f8e629c9701bc03580691c9610e4723543780de111421d8ffea86b01bc0348e6f0872399aa18d4310ad150ce339910aa8635084416542fa8063a02a11c0691d013e5e220815b1f2d45d60379175087611047af517580de01a471784331c5925c6a1185ff12e215a42ff84af1251051e0a4814722e950b621d844120c950ae37a8799084150a6968809aa84f19e4198895ea84b19dc34d54238cee4f12a10c4af1081507e8c686f504061e9a92dc2b924b5487e90f85ea8adf03440618069037639b22b4c569282215bca0d941d80d650640348e60a837007c00a813ca8333c7c0ad8f808adf15a406a80c32822130c2b75185a30a08322b7c0690ade39aaa0bc01f002a504a2b7c06b003e00547c4815b0ade3c9aa0ac15b1f35504e176813aa823034406181b4a81f007c00a94110ade503aa08c06b1f15503e0ad8f288adf0ce40a045698ade15a442088510cda159c3e790b70c2e1aba2b7c56f108e17e4422540b926a0dec4865191a3221aca2b7c5690ade4fc4a05940d8cee257aa05c825108215a4428882906f644dc8c8d19110114fc606980d100da01ac18e86790646257c16483ae8adf15a442886930add244e1dc88ed8f26202a2b7c06d00d20ce49e28333104220a441282b906f619bc359880510161dac3c982d727e20ee22b4c56f01a2030c33985690d324f140dd80d500d2130c735456f8ad20ccc3398699278a0ce4036806911da210441488250ade2082476c5690d320ce433993c50666244c476892711b6502c458494b8ed60b62489c06d00d222e44a588e1122615be2b782b90fa21f643b5879305ae0efc9f8c1db0546091a476c5690672034406186730d324f140dd8333281a23b406880c303760354037806d09864fc47fe85b92009503606a80c300460054a03841509863fd4221900491db25cc42388c711da254ca05c2b9025e15bca04c2d927ff44543e9498da80e2112435c85910d524f616483268f9b07e44c682f28ad319cc88580d501a2030c01180150bfa17fc26184151fce06ec9ff80d50186130c037806d00d601a47cd907120563a1c834893d086e248449388db125a248c2b4867105fe16ec26487cd0fa5501e037806d280b164c2f454038bfe105249ec5ff222224f2a00c0d50186130a9ffc06d00d60e5418e53fd8df61e7c21d8421000a) (ReplayFast.packedGroup 6 0x1ac7c79017020a4aea787c0d1018648fa414c06f00d620948b48205065e0cac7c7800d1052208495d90b0888f01cc32380ab00de3a8c73e8ee10d32212c2f784030e2e01b481d9057088e09fc07387a50fea08dc344901b0cd645a2770c71701a2030c770815b247e3b84037806d1e1e40f48519059211e09fc07492029e1f01bc03684452076415c846827f01ce480a770c06f00d63e8c2228fa69d4702ac06880c3036a191c03780ab1cfa514449e4e7d81aa030c8f34e2d9c5a110422190a29c5b425422290969bdf08bc2d6471787a6101606880c3036504e62218dee8157191c039806f1fca04e47ee8405015609b438b8e2d00de36ac06a80c3088a3ff471284bc8e2f01bc38b40ab80de030c00a80ab0e2f1c5c716c23d1ffd101603780371dc203842028e2d1cef1c1404d4e2d80de3b840708123287a38b2202c06f1dc203840358f8700da3f44091943d006e3ec42028fef1027064ca274405803e03440ba833f00de4dec7eb806d00de3f440e2828501c247dc8ed413980e601bc0358f87020a01b47e88fe50246191ca1e80d1003e1e1c13f86f5235e1c6c95d8fef027210147d8937b02ea3f5c19f933e880b01cc323806f1fca048ca1e806d1fa21e1c37b86e9006e030c00a80a9080a3ffc38bc44508863ff42388ff2880b01b40378fd11cee08dc7e4413980de01ac7c38105024650f40368fd10f0e1bd437b86e90e2e1c0c0738037027239f47fe8ea31fe6110c2028fff01363b8411b8fc90db2023440984671ff53a8e0378023002a1044238809b1dc139f6036806f1fa212ac22084451c563ffc90c8fc91cef07040ef4e53a84241c2723c7030135391606880c3003e0054a0580a69c5b00dc9004e258afa3cba323c06f00d201cc7418e6700de01a40358e47020a01b403780691cee01ac72380d10186007c91381b3036a3a8c1e983c50b0a065473e8e911d4209fc0758301090e1f948d58e531022191c0ba4e2381a2007c1a7c34f02e9387e0118015287524f62bf8587079f034406183cf0d51072602291ce80e7035406181c9098624f40398e229aab01bc0348e651cd610cc733489b931a3a7c2198eac85ff021c02f827f01c645820e4c93d00e60bfc03780691c4a3cc46aa8e450392399c78e8e2e839339146aa8069039238b478e8e64839301a421a8e1f0b0a39bc0e4823d1cbd0726034806b1c3e161471d8e21086a39bc0e48583092239146aa853104fe1aa411b8f0f26fe226a70fc4331c8a35540348e1f1e3a39aa798c93d00e601bc0348e831d02398421985851d0d3cbe2c186a89e1f4d248df4e7580de01b434085e89c8b007c00a857d027a387a719c06b00d239142198e48931b10e44c64e23a836387e03491751c653556034801f002a198c0a08d5491370344034805f003e0f9444d836b06e23d6c0ba8e231c22387c0e08047010e4d9c0a393829137517c2d7889a9c4b24f4039806f00da01a400f80151cee39cc7128e75086639e42be8583282601a40368d5d0d5124f649e8f0f28ae5004787cf0f088224f4037941b1ecd3c76a0b923a9e271bd403b4f0f927a01cc03790651ebe37bc7878f131fe6505c9564f1380de50447154f0f81aa030c261806f00e624f42c28ff29e1b17bc2fa8847108a38e62c985aa927b10ec21b8073127a506c7b0493d927a10dc039858528363c8a49ec43b086e01cc49e4e31829a387629c87890e491e6e2c28fe28b7f08dc2d74073804600540398410839301ac03481951c7501cea0d8072821706547fa407385fe16fc0e4810b00e61e6c21e8f730b0a3caa3cdc49100da01a402f8e331c4a38dc23185b91c621f8c1f4853f8f3612ce3d4844c80e70724085806900e638cc2c28e2080e73c4c34c82ff0b7e072408584b3032a1244036823d0a7e3874238846b1e723d147b6808d07d201ca70ecec90b0a3ad229fc4b3032a08f429f8585046e3c74070803500da017c78c8ff51e2d14fe70e8f44896701ac78785851e11042e0e482ff0b7e1244789806d00d612cc21e853f0d3250047878f39032a38e4764846b1eda0fa411e8f45011a01ce13f80e7087a017c000919900e6465c0858429001a08048d54e39a802512c70ec0e1006a01b479c805f1fea3cc229fc0d501865132259c06901aa030ca2941c985fe16fc2488f1300d210ec21c8e371e1a07242b290ea839301a429f85a91c4612cc0e4453f810e0234708846b1c610726034806d1c4a07040e4806b1c3a065402f87150f1214fc3fe86ab01aa034c03485b30c2e18a471c4f0d8b7e10ec789843900d238dc0e4869905fe01ac70e819500da389424884b30c0216cc11b92db1c4610a40e0800b0ff916fe78982ff00de5164a0d8f671e1a15942df4f0d80de01a471784451ed63d0c34c806b1e1a065424380e900da3cdc02f8f6528c246643a487511eb218042d98237040e07047974f598b523cbc01c81c103c2081416a8f2505fa0c0419e83c51eb13d96282806f00d238bc2228f6b1e8601ac7868195090e03a402f8f650e2a1e2429c5467a1860f3e1e781b2a8cb07041024f65818601bc00a8087011a3b147b2946388d602a27a1c06d00de3cdc13f823d1e85518606a806f010e023476293ef1ec9517e037806b28bb195c32884fea8b7185c1bd9378a8b35004a2bd41b00de16147924f4f8f721dc416e4f13a836)))) (q (q (ReplayFast.packedGroup 6 0x1cbc34687ef0fea1fb43d987a5021621443e79407108e107420f85f5089200dc283819503262002283c56500da017c0a6871d0e4a1e2436e88111cfa118c2ba8fd5200e400c0e385070a712046037806d00d640fc80281c70af2131c27f47cf9096008c00a84151ed2140c70f80130ca21a042d688470f3617d471286a90b0e40123cdc09900e60bac435472f8cca19a4a038846821701bc035867d0a9a13fc26384da8027008421d80990f9e042c010809900e6387c1e7843b018601a400a8e17015201a421d8e1708d601b40098e5c8ddf01a40368e5d00be18042d982370e5e396a17fc2ff0ddd042e0398021021602621e7c587064b3da41e742ff838209fc04e8ff50e0a0524192410b81ca00f404b843b09563da4036806900be008c00a841508221e6c3e78817243216944088e5d1cb60bfc2bb823d1cda042c72f42ff88d2430c2c584e309d6150c32e92c305be216417f481181a2030c40848179ed210ec011801508221f3c06880c3286a20462c394668f9f140c34c941128691e6e0118015082212ac06880c321ca140c0da86992869004e242810500d2017c7349435011a0fa490c8e5b0086070400987878f5a1132397c1c125611c5e11e8dee8def146c0bb46ef846e396a1a9c089010e022c0688069003e1bbc70a8e1906a605d2377c089011a030c03480151c8a02a42338e548db30bf499a46bf8cc24f322e0c0691cca10d411e8e6e817310dc21d843d006e0414037806d1c563f4c80285c11dca08dc05c8fca8b83170411b8fca8b8301b47e9803700be070438b846b047a40047ef808d07d24d0c3c340b98382021c070918d0dea1c6c8bd86d9029a107405c8206897b1a3c26486ee87971f2c2b842ff80d2393440b426d877e15c43e58790813301cc0918099283a01a4010806b04da390c21d8e7d282909b6039809902b609b4034807302460264a0e8021284610cc73e8e8684db02640398123283a034406181b304da0ed4034809900e6056c091941d1ac239f47438021090a01b47398e1f0af23a242e081951c360f5417f8e7a84db026403981232822507204cc02100e601ac03480991c8604141368e87090a50fc1e581950d7e39ec25e879b0dee01a404c807300d6390c082826d1d0e00842198e810e5e1c74381943f00da39cc02f92191ce2070436e83e91d0a11ac70d80e501391e6e034809904da3a1c01084331d02008c00a84108def0264034802104da3a1c219910b1d011afe034806b1c8601b4739827f01d61f3a1e5c3cb013201a4010826d1d0e10e40368e7300de01ac7448579095e04b44bb86f711ce0c741ba880112f21b0435f8e8d064616f432c85ed12e51bde096897700d23a240358e4300da39cc03783010dee39fa397c3cb013201a4010826d1d0e10e4039806b1c8604140368e7300de4aec73f814b1d1215e4257812d12ee1bde40089790d821afc74685bd12e6166c2f644bd808608cc73843cb80d20264730426d81aa030c26180690132161473041bd8b0a12f204cc09901ce0384010843b086e06f4827904b088e3bc20dec09901c2008421b80d5018606f425f84c304da11c43cd426d8b0a3b6a0dec06f004210eca23809901c23bec1e58e351bc6034c06183d5056a09b491d81bc8ad31d2c0ef43cb8046005423a8410813301cc01b8077004210f421d80d5018601bc37a87950132512483f85690b0a12f4231907b091602ae1f4844c81331bd438d86f7004210ec039806d00d602ac2b4872f1f3640ac08292bb20be204404c8579029641f204cc073004210ec7b48703006e008c00a841101a2007c234846b1df6026c0bf81bd1f7a0f2c04c481180e6008421d806b1f360414036902b0dea00dc83c808d07d21b6490c90128e5f39f42b4c569004210ec7f34647820a05322b4c06b004210ec39788411f02191c2988569221a16ea397c06b0aea3e04323c0730dea1c6c0828fe9029706540a640ab804210ec21b90690f36008421b843b280241a204cd3d502e90086039806b00de02647cc864702b602ac01b8e7d20e203a478980990c8e01cc035806f1f32056c08280ab1cfa41c407488290af241cc0ca848710220dd42c3857f1bc2030c00a871b0e5e052c17e8021209a0cfc3548e2306d63eec053934d02fe3bda010c06f00da409c034805f00420a8c13f87a70116021c04490411dee3eec121826926652046035806f1f3201b4813805f063a417414483011022460a414c64700e601ac03780991f32056c0558e7d1ca51c5e06180150151111e061801508e202a204ccea31ed201cc32380ab0e2e01bc0358e7d1dc21a6411b844702b601d47d18f951f1e3c3c7cf80990b823b4a04cc06b00de01b40ad8f93006e030c02f80870132049c913937d1f4a1d2424393808133070413f809901360ed438287490ea24df410282d505fa0cf22e0c0d1018600540d981b5014e15fc9e644478c8e01cc055871700de3a8c73e8ee10d3200dc035844701d201dc37a871b105217047ca810525763c3c829482980de39f477082370e2e00dc036902100d601bc0368f9301d2203402f80770dea3c3c81a828103261e9c241882f1dde11ac81c45c181d2212c2f7803704fe1e1c37a86f70e3645ec3748237105219ac34487f50f923c3c78e917b04fe0704103880d0c6617042c786d903c2049440b4f1d80de) (ReplayFast.packedGroup 6 0x2f927e8c12f1f9f0ae416d4fa58cce3e927e5c65f269d3f2626880309f4f47843464fa5825e451a7d1c66f06f61ac27cfc39f1f3d3e8636886c29f3f19fc3654f99a25649727cac3792396446492e4f93a1fe45248e54f8f8be24f427c5d1291f1344b43584f878bee1a227bfc6170be20eb27bec3211ef7068408b81769ef31a3471dc7ef0ed61ecc71d4f6d8c8a13727b4c1db080616ba7b3d1c90d1d3d963b691289ec317ec2d54e49871e39227afc40309bd3d6e269810f09fd39762ff8e5c9c7317e471c4f598d32398272ac2ad1ca93d4e7ab86331ea126a6099812f135117ae2f587ee9e7304cc79c4f4f80620b447a2c4d30cb93d0e099812f13313ce68948f37a6620efa798d1150f7d39263688e48898b15c4262868e9e5f4bb489591c69e3b1fdc3fc87cb0f263c4e2b88639077d3c3e15682789e1b47a43dc4eef8bf616b21f6c3ed21653b8615c813323853b4e20681fb0b5d3b4631586b09d473d247ab86ad1ea539f630b93789cf3066406e4e75a22a44a2736c1db05b939a609781331341397e00088b09cbb07bc2d84e5b83de16b272ac1ef04f1394e00088669c9b3d3c2704e4b80022482724c6070d91391633986c69c8712543ff4e41855e09e271fc381237a38f68eb86b09c77450426e4e3381d24912383c2810e0d38c627793589c57063c8bb4255831e0952713c0e927f9388e03293809c3f065487a4e1983264a622dfc4ab0b7d385e07d92ae9c2b00fc04e498d887a2632709c19127d937be29593c29aab039404d497985264dda128c28704a11fa624587e88fc7019c3f1434f834a0d3a37bc1a50ded2246296889092ef069c9044973853e4d424a9c37b226d24f608b92bc8faf03843eb48298da220a240bc2c3102d24961b889248a33069428c48e780a2495244dc6cd2241074e14b81d290f3014c0fe48598b7a1b6a428c08901164bb2423c4a905360372422c65506b921062fc84e90bc520ce2ff883290730b2418f4833867650ca417c38f0d8920a61ca8736902f0da41ae48118cfa49ea406d2cd0411200632c85e88f9f039c36d47cd8cb60c8a3d2c2c306d20d7a3cdc0f301591b6e96686da8ddf12a40d586c10ac51ba60e293e68dc70ddc79046dd8aae2122359c6cf0d8d17062f985f71a9516fe21d8e2c8b772eb466581331559167e67385f119c9141e0e0828904090126076804889b3012c86e4449834a050a223c59f0061107e33391590d5d0fae1d983b106ce0d8a1e7c5cd27e90d4e023843f080d0d3e250851b0ac50c961b887cc838f168422c860a821700dc9a240b98396086204cc25b04e101ce02a80a680bf013c86f4023836a4f340d940218b7a4fda009c6e903bd0006009941100d601a400080211c765044035843b28023e22009c001013200840398013004610dc02f8e2500d63da46cc405f8aea161402f806b01a2007c7c58191032e3de41a78f8280bf10f421b80370aea1614035806d00be3e147be8f8d1f16111c11e84911da23dfc04380e104fe1c343d387030dd21bd403b82371ef6070404d812703b9008e009858500d601a40008e3a80270004011802100263da470f807301721aa4085837110d5042e000802300d601a472480991c9601cc11e8e4100da38fc11b8e3d0382010c07591bf1c26027406ac7050e92077a05cc06900d6161c71d402380420004009806b013210ec7c48e1f079d004e0358e33086e10ec7d04001804201bc0098023086e10ec00080d51c5615e471381950171035604c8021004610dc21d843d0026000484f869900e6056c2dd87f70f961b72000ce7d01aa030c26180730046056c4068021087a10dc00980990aea000205cc56500e6008c0ad8021087a10dc082849102961c9428088330f12212c25e8538800301b402f8ff71f9e3fe40ca8491047a00047ed4023802601cc0828099004201b40348023021602e40e384ab0b0a160c2ba857d1ab239942e08e5d28be0f9402284351cbe107c13f86a906a616fc37741c780e6008404c8013004602e4037806b1aaa15e40e382ff8c9a192427f41c78042004c0398099004602e449e8d54821701a434c889b095639f420f84351cc902e628180690d3204b444d85310956517c73a85068047004c04c80230a0604b405c853128bd02e634c85ab1089008e01185011095008e0098f0d00e6041401088330d1e1fbc3d9802308661214397856500d220e42a18e9d032a38c2011c0131e1a1a3c3fa87a50fda01cc419880d020a0084036806900be11241f2804509b2211433080b910a2199c0858e791c4a15d4011410ba16e071c37190f302964aec35940b9905e2114330852d00261b3c2a686a90047517c3cd85ae8027042c011801507d6004ca0885871c3e0c9404c40138132042c34c85ef0026100c01080730046005417f884b108e19a434487ef0fea1fdc3d987a50f96112436e8411017220cc23192b910721cbe26484da8dbb15c442042ff80da01a402f815b1cba39ac223823d1c2e397c01e937f05fd042e009802100e6042c0ad8023002a105428385931ce9141e0368069083e141c2dc8e791cfa3972283c953025221e220fc0691d5a39f4737410b8132042c3498013080601bc03588330a022104096853109fe131c26d841d8f661f442b8410b901a004c2018073020a008401180151096105420885031066)) (q (ReplayFast.packedGroup 6 0x523aa6bd2f504b64ac23aac1c10eaa141a72ac36f1ca9389e2428e26a6ef1b449bb409986d6026270ac0e31c2952fe29494d6a83f0da4a5f519580ca507a0a3c063028d0e1e0318386908319d4420420b8b7a4e148ca820aaa47110401d80789e6f3cdc87f552180b2442409e492f86e224ba313c67b0c4e1b12a8fc13321fd54761b886a8aa370b1c17a551981fa46e2a8bc637077d54568a79513a22e43fa9acc6c505364d641b0811d02ed54460d89504aa1f4c04345550d8576542e09393beaa131324094912589ba44948a7550787b24dce14a9372aa0b0e641cb80dca6ef0d9c9bb5331a66252e2a81c533226d540630681d30bd953fe047809508f953f604880950a4953ee20c929508ed53e60aa8322a9ef0c8410e8326a9eb529ca5654f38ca6195409054f18e661c7c401470781c61c1aa77c59903ce084416581d8a9db19643288320a9d708440ec54e986460c8410983ae8bbb177432e54e786f2276aa72c1ab075d538e34185e8a9c316640f485aca9bf01640a054dd859a42f2a5dd4bb1981536e27783f8a8471a14a1154d997821cbc5e554d78a862122a0cd4191cc15356218856309fd3d163408f44a9a702440498362a97b0254a5e54d18ac60d3ca67c1ab06bd2bde1bd837915ed53361bc8344a9970ddc5c053cf899e4f3aa64d2230a45531e14782950c1953161478260a9870dd41d654c180b616aa6aac0411aa952fe16182f4a97b0fc401843fd87fa11823b6c76d05ad14263be87e70a120d121c2c28706820e12a5dcc8506ee3102a5cc379077538d671a8e60a9431a0ca53865ca92f525ca5054b785221792a5ac37917d552ce191811b0cb952c606380c5075d52be21c84451d0552b63428f44a95716b432c82f2a9530b141638030a94f0b2ca5351fd80aa47f2279c4f309ce1972a53c2cd006142ee33390baa94b0a7c10c54a38c7e136aa50cc4f0702301aa4fc68509a60b3432e4e3d86f238f41a3549d986642b463b549b86ee27e2a4ccc4507022ff2a4bc37b06f22fd2a4acc2b18de42b4654549382ae4c8a65bccb10a6632daa48c113022a1972a47c5f90cea17a2a46c2bb05722fc2a45d3b1239509560e28254a9130de473e54878a9e055c27f548596e20e045c154838d7a197293ac38b24e9520611e85e8a8ff1a042f2547d818e03141d8547b849648e41225479987e1a22a3bc6d7263951d614983b0a8e75184179547186f60ee2a37c38f251551b61108322a8d70cdc1ed546991da1ac29acc3a126b20d72a33c4b9096e03721c2c1070709111e340865d0b3a111aa30c1e503e200c2a2fc42f0bd94cde2689336a8b314cc9c99135226d515e2af86c2a8a707c417c544fa752137aa10d4210ed1513615c812f05b14c3619d930ca72b090c9ca824ca8970eec998d33105b13916366889b09523912a24c01b00560502917c06f245d511e0288140a87f0ae49d750bba1761a327afc4c905f216bc0918f5e9083164c420543d85362042a1dc67b0d8950d62689038a847134432e5421a236143aa0ec53109fd505e201872ea65b0d8c996835ea82b17fc9e2541386ea39f2a08c28f06b920f6255883ca81704bc43754078a621b1aa00c67d26a14ff600d802f08214fde02782468eb719842c9875aa72713249c953ed881616ba613c66b0cd2309a182cc3f060a1a229f3c66f0d614f4615c866b060d4f0e000882ca7574dec1ae4c3f8cce19ac3348c3ea70716640f385aea70312bc5d34be5a3962f929bfc35f06c2024c9bd537d8122024c1b0537b859e0b440185377871e0f6a9b3c47d01e6130a9acc29b0d894d46368838f0d8d4d3e33393bea69b198416785990cb94d262fb868ea68b08cc2d753438d06085c2c985fb0bc94cfe15b82d69227244c3584f618b263d82999c5fd0d354c362fe9396a5c70b241cf835ea59b0b241cf835ca40717fca1951838d9a460a724c3671c921b4490152c3a0360b7295ec15909fd4aee0938f64a56319641ae441380b2104a957c59903ce16b294cc6810cb91bae375868aa4f70ec41ae525b86f6496a93bc6a708fd495609784dca4a304bc2f5524580b610528a4c217229148fe0978f78a47719dc32e521982522762904c6490c96178a829c17720a60d82901c38f108948069d584e0a3ef19e4198831ea3c319a45be51d78b6216b4206930ca28b0dd48a251cf8592472634183228a3b147432e5041a08242ca7b6cf6d05b5470e3dc872d02bd46fe199869aa30719cc361517780a602ba8bac2b905ad0ffe1fe83fea2d30d9c928515986ce0b241c4835ea2931a0c41c514182663de2895c0530151448615182709ef34f2c7bc4f6586f63d921dec7430f260dac87e835d02c20dd40c283bd012e0a8c13a510d82664f2c2f5510b8ca216aa87ac09704f142c61cf907b8cfe1b1a82cd1e91015415e0f78270a0a705dc93b4845908a1b1a826c6670cda352a825d0fd06ba068c0bb49278002249a820c2b9239140fe0528274a07b4bfc97c8850a07704cc98350398cfa1972787c36f1e1d40d60b18aac8bd717ac34650218c5a0ee280dd1490d1d405e06c83b0a00f1dfc33392e2a0070cbc18e500186de49427fdc11102753fde25785709feb0ddc9b04fef8d9a39127efc00112612436000890c9fbb0dec9b04fdb82c64bb27ebc2991fab068c1d74fd3805a00740a04be5a7a2) (q (ReplayFast.packedGroup 6 0x2776a7389dca43326a490c8a70ac3f196430283eaa27b132489e850c97e30de41bd8bf0ac3b158ca6480dcac3704740ba561981f24a6aa5ac37b296930ae6158c6f06ee32a298ed31d027d585e21d84331d3d585600d802f0829584e10b824aac2307cc777560f899204a426e560da16644648565399811e024c9cc4f3d9ea23cb479f8f3d01d60a9ab05c0cd01960ecc9cd481f878a207a476c8ed12a5582601280170279532606780cb012a0244a645607811e024c3508276ac0b0d9ca69511fa23e144a44bc941112d4fce04a809327e5580e32a86590bc54cc644389829f530dbc1b3858c9e2f0aec9984e2d8bde10f47164ed99db23ea40bf8f16ac03024c04882c921f957fe06680c105693ec67d88f2492ff221c4bf55fd871e0ab42c655fb819a032c2c683a89003195440055f98182005c86f55f7a4d603340678629012a024c30747398e721eb422855f5812a024c308539b811e024caf9858d06de4e6aaf9c093012257ca975c36f25d5207e0498091065e207caf9c36706c157c68d388209283024c04883691281483e3f1920f1c25564e33d859b2b2525fe935897f0be624aaaf7c419252a11eaaf6c02f005a0b4aaf5c02d09aa4b54aaf851e95432a9473e8aa08a8b0dac132829306c6068c06e445388a6151428f55e98b2a00b412d82d125ea498c87e84a302e61182af3c25b06d6026413b95e581e202a2af1c35b0cb957861b881eb04e1577e2ab9232a8d30de4a3494b8abbb0af409282d8abb70de445c94b8ab9b35b4ae68e08abb3128c92755d7a3be1f5aaeac0f5247156fe21d84412b7d36de21d8db6aba714c498755d19386278c0998994ab9f17b430055bfab7e37faae6c43b1bfd572e2f88bdcab9304140a555c781d2039c6eb55c5a40e1792ae1c105029d468e33591a322e948469089530aacf119c07995668ec737646de8d7d0ec6372aae0c25b25c956fe6fa805b2b4d376e145827f1bb556f60e095bb84fe081aadccd6d2b6f08dc6b055b588d6105aad9c47125a550a607294292a6156c610c8242ab5f064c323552381d2548aad6c64f0d4a0334a6983a8ab5719aca8755a9809e47e2ad3c66123f15696197831eab472b140978a6eab43056401582189a4b17c4692559f8d060c9aacec59b0c193e768178f9d06024182a83c199230d391619b889b871e39147f7889b06ce1b44a839376ab37166c30d860ca2430ddc85683b9049e4482accc6d106de0e549755597871e0f62acad2d50893112428f55938c36178aac8c0e7231926ee51985930bf626ea414c61b105126ee72d89baab1f03d40da48419082460aa7ad4f500614dce2549372ab1b186c8c151bf8cf246faac5c67d0ac21b1aac4c33d0489533e0d294ceab0f19ec30d85e487fb133c1fe55858d8e45562989154ab072cac73e8b268df31be48c65581a30649cc44d557f8a6650daabec52902ed55ee1c082bf0685147628e83628def096c1b0835d0cb2047437b8610aae355c476d557986564a3aabbc09305365462abad05d0b72408a42cc49310b155ce070807a8f1742b41bb878aa76f085c1224faf8da2541436348ed91da4eda76fcfaf02fe3b7a930d2610c5123fe47f8133115955c60bf8faa8e9705fc7da40d5807e035470a47098e961c220a6c109029955bea48813aaadb0754130556b83460d64959535587d24d52ab4c50502ed444e0ea9112aacf125c25f5565806a01e2ab1c0c501b212faab0c2bf0689557e0d28174854f070c153555d805e00b416983f483af075c307555b8b660704103555988c612faaabc5930bf216b2880c04b220105060258140aaab03d40dd55538016554600887fc8c33125430c554f8106090aaa6c5290a8e1482948c33903e6553417986a1252216b2aa6c6590b59470e1b482f88b3b167421685e88f8f470c27045398cfa1b0c2ab84a108c105a629c81690e621f1a9d9c6170be24ecaaa5c4c308aa11f2aa0c36d2a81552615680989ddf1654777554786da07ccaa05545a61a0cec2ff942721560912aa1c32922855506194928eaa7f03ac2439160aa7b016ca5e532988ce4ca2a9dc5bd0b6e41d23e7c27f0f9d54e689784daa313066404880fd231154de0da81b30a5a0f528b9c19d22e547be03091eeaa6b174c865553381260a5c06e553189160fa421041d784c2075c3055407822e1bda9bcc19502a14736079849708ce02a400e84609e33165472d4f098b2a183245cc8b90f19263ea03856a930f0dd4a03495781ce01ea493c59b25e923c615d934e91c344a4468d1170305232e07583be918f112c30548b98efa2082452c45b25a9212e0999128904b0ae4a85482185760d12407c161237914d621b909e840347348a841478cfa1a043428677028e08044c344cb82661382100c8cb11e2263c4ab80d1018601bc036806b003e00544258141025e06d489487691e123c9478c90b70b7a0c049bc41478cfa1a043428665104a229446888c70d1a1fbc3fb87b30e561f2c00f80150282208449388b9101e0344061806d036a21ac26e84e10ad6132c29a857102ba057c78c803b01d2080c1008146904b1a14a9888e1247e2092a98c6650d1a1fbc3b5886b225154be33e806f00d654b6267855709fd54ae0ad8e6eaa5301b403595278cb21944191538da71a1a22a92c2bf06ee0c1a977c36b25dd523e2c9806f00da) (ReplayFast.packedGroup 6 0xac39c96690432187406e85cf1d9a16ccb328ec5017a59dc708843d084e3afc75a87a3043a1bfcb358eb6acef089407c9676acdf4d7475a56698e72594475e82812d2d599639c8d712cca3b1cb34963f1d9d59a601589730c06527ab1fd63f0e71599639c96652d2e0b346b8828d050e3b3c75d860529595996225873904f600ac10c8973258d58fe141965ea3e7384c76345dd887659bc70845d78bae177239cceb905123b0413f8ebd004a1ce400f89791d691ce675c827f1d7a0a24760827b23e61ce48b98eb48e730a2c76784a31d8e129c76283e909523b2c1428ebb05123b0405e8103067e0d64759850b0e72384a8f9c28b0c423b3a8dcc6c30ca2182a385c295237102de8b386e8802759943858e11002647cc764969b2d2a3b14b478eb90316036406284872472437c75b801d009e10c476185b3087e02dca0796688e17004c8f98ec92d2a3b1406c8441088a3b0c76690cb0b9a58fc7674013a3e63b2400984872cc902de8f98ec92d365a3c75c8089016e3acc0d081a31d62083476040139d6a47cc764969b2d325a3c75c818b002606640ce8e111d663b0404482890e155a6e074969aad3316ccb4c96ad1c215abe3038ebaad5b5a5476280d9018a10c4b53c01d21bd5a662d996951d8a062c06c9699086210641f78ec71d860234b535699ad1e5a6475c56ab81160234b4f8ebaad4f00ec8f75695ad4e5a52b54c43324d15a9e75a91f31d921214b478eb9002606640ce8e111d663b0407487e4ad4b479c75a51f3a3e63ad2b4cc2892d315a8e2788eb0ad43166c30385e4ad335a64760569f8c0e3b1ab32d6651d955a3e0c58eb52a3206640cf819d1c223acc7658ec12c7e02247678ebf0456088c10e8ecd1d7a3adc073828100725a3c764969f23de12442468ec51d8e177c20c569f888610f47618ec50bbe4332b47c4452d1d5a76073969b9d6a54647085695ad2a3ac2b46c5df2d1a3b3ab4cc19d1d695a5eb2c8ec0ad1f121c8f75669acd23b32b32c19f1d6958feb49963f1d9a3ad40cd8199033a3ac47598ec12d1a3afc75c823d2cca1f92b1fc18b01b20314b1f8eb9051616dcb4a8eb11d6a06640ce8eb31d82022418087fb01d25a3ab4ac19b1d695a4e24984952cfe3b12b48c4f11d895a3e8f38ec8ad1b3afc111822b1d7a5a2e3188eccaccb039c75e565faca23af2b2ed64b1d9958feb1f965184463afab1fc6311d79203621e85b910190f9e24183e7089955de11286331d795466009820984523afa009c0f51d72597c1048ec52ca2438491c8ebb003a00cc75b81c500250826b328ecb24563b0cb2f8eb92c7e3b344bf80690b7210d41f2849108461e848b3900b1d760a6c1048eb103365464b2e8ec884133ae4b1f8ecd0b7248ac761843507ca5994765849108461e848b3900b1d761e7c879965f04120c0475f8ec1046a08ec0ce8eb72aee3af2104c209001a4de2009d3f50b66402c009874eacbf3b3cb1f8ecd0c62597ab44c23d1d7d5a1e1fc8430ad0b110cb41c43107de3b0ab28c4a701ea01a404993c705363b0406e91b1051206647588eb30602200c391916728ca5942abbc29b012603d403495771d924b1406e56818c663b3ab3fc4e91d9508360c98063060246148cc91ab0ea200341065185800e00248c2567d811607149fd567b84f60a441498eb91d820714180820d0e42200ab3cceb1062e3b02b3bd6631d9148360ac8eb08df309f437c920d23b559d614e8d7100560474b3a865d295a1a0410c567580560a742eb9659043159ce3cc9659218242ac76285b30b9e109c21e8ecca50b4a1475f56719d7e087475b5651aca23adab36c43b0aea3b2299ec08b050e46621fac3f5267959969158ec30af213a476280f521aa3b2491c8eb72cca59b2b37c4392cdb58fc76652c5838209fc07584a909463b2c7638eb5011a1214033965b2a621e848cb9167233208140ca819105fa3ac49628eb2acd703d49ae8e112cb600e4b305669847e3af2b33d2271d9559961f2965b090a108402387a30dfe596cb308e112cbb5974b31c63b1d795986074807aacbf3af4b2ec23b1d7d596e21d84331c2248ac761431386263afab2cc30f1d7d46060459180aca75954b29565780220082b2ac0eb051610ec42c56539c22594611a8ebea80f497c760818f03263acca038eb0ac9f087475f564d9d7a59343178eccac9b0a0c075843b10b23ae4b25c22b1d7d587e15086c12c3d592675a87652c8f045cb22ceb30322590e2768ecaac830084762563f84823afab1ec5bd07ca124c214563ba6322082b1cc57909fd17162e585c4ac6f0bcc8a18057027955c6ab88a3e99fb285c55c8cfd19ea5424631557195ba34a464095091a752fceab88f1e963730ec65e837719012c365868c030702312a586c37b06f22fca277c4ef09ca197257ccaf715f22c341c08b2a95ef2bdc58583771635526e4ee949b140d27a605c824c93bb27744f454bba92e52eab1ad0b3187543f61b590fcac67329c55181331745289e90c8a26ac6313f432e562fac5e58c4528812f148958c6093812915d558be4db8991026626aab16c12f177558ae351869d0cbe162c28156299c1e37fc2de8dcaac4f015433095b587e256d2b12c1a302413806b1285b70b723802b12cdcd0b6a371ab11c5850a05588602a95a6a1fb43f40d1835ca9cf2694561812f14d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1214b3780dc8c3302cc2e881610bde178c14f853d0b6602cc758818d0112174476287391d7e08a48f58e108bc753ccb0185e30cae04822e8c6e10ba25a3475c45d181663ac42e881952cfd17460168025003e00640598eb10c320c0476087390dc216cc3ed87dd05fa004c75f85d11d7a0f0c1d4937b0fbe3b24b4d91811d764cd42edc4d3024117460598eb10c323afc1808ec10ba217561e28eb48ba31b842e885d50bb61ce43ed85b301663ac430c83011d821f7417e802d0032007c012802b002635c43a345d18e725a743ed86e10b66460475d80b31d6218641808ec10fba3b3c3188ecd0dc217442e38ecf0c320bf40168019003e009401580131ae218cc76484d31e9e0ea41d99113232643ec25d8465258d1f7614982991d7a3aecb4e91808fb71b8430c82fd01663ac40168019003e009401580131ae25a4c75f8eb51d9e25cc2ed85d51d720c0476082a1078a1d1e7a783a88e433b049a38eba8e2302cc758801f004a004c38846e1805a1b84218407da1e61bec03e4711a4e603fc760920706023ae2374c73921563aec04591ee8dc3186417e80b31d6200ac06d80c904323ae41808ec11d7e490475a461981663ac439c81030c321204252849f09323b2c7638ec9032a0234b4d91aa8c33186476480131d6a4d743884619acfe5a6c01684310b66134c0598eb10e72040c6b88195090e46ac04491851d663ae408e84228bc354d47664003800601ea29bc9570007000c10243658e421ba2153d6511d7106ee3998751038a046e180820481671ce40818d71022e046408d8eb3011202ccb2385371d9e0a54150829b053e3af47608ebb1d725a741a0806503763b1427c8ecb0fba3b1c709848d22f106ee05985371d9e0a7c75c85e105363aec0e28739018e0a5475e82070b723b341508ec122c63afc17e81171d660d04b4e811906ca004c11b8eb704e60a9c57b83b5251606ec75a45e1816614dc767829f1d72045c75982a11d820a6c75d8341038a1ce495145378166178475e828f05223aec75c86190e9e14dc2d9900a8a6f18643a780b30bc23af41488eb9051e3aec0e296410166036c29b4619822e3acc05985e11d7a0a4c760828f1d760d041488eb9038a1ce494e45e18bc23ae408b8eb301660a7476082971d760d0406380130c320ed40d98eb48c335a7415386312cc91786b4e84ed1d961254b238065022e3acc04487390dc1095630c8020841300ecb4140b3ad2202cc7678025003e004c12a80dd04123ae439c85e11d69186600884288bc3037ca8c935d0637596c42c8e108167178412a86291ae2004c08b8119023602cc760831b1d8e17842d992a90c323b1218dc6030c0e0c6c32e4619804a007c009825501ba037c0598ec104123ae408b8eb30e72040c245964300ca02240c887fb017e0bf48be83b3067e384a2f0c025003e004c12a80dd01be02cc76082091d72019408b8eb30112046c08c87391ae21aac35e86c10cba3b2c0c886031d8e123428584fd817e1d1c2a0431b8d7a0c6c1f5425584aa02cc76080132d363b242288e1101ce3af475a83c7231d1146a8c8eb484ab02cc76082551d7e0c44b2442558902082475c8065022e3acc044873900321c4c8cc871522ce465c3d682551d9e114424f84971d8a3b242de965701921f6c27e4451822e3acc10484511d7113f686f8e1088a33b1c24080890e72019438a87ad08a2142c76584a501563b12228c481089d095624084a70952128c7628ecb26aa3b1a059c2091d72019408b8eb301121ce40c780b30a7a095424084a70952128c38a8ec51d963b1c3d6935484ab02cc08b8eb304123ae408d81191ae209542d984fd08a23aea27ec739038a4a92228c6052531095605984510a7a045c75982091d72046408d861900ca35c427d865d0c0a0952228c0b30a7a045c75980890e72063c1048eb900ca046408d86190e2a1eb42f0917d020635c476591071d8e142c70983411d76181432e845107d213f476251079d660194303825584aa3aea30ccd710c323b2c248848d1d8a3b1c3eec6032c6118666b884f91d8a1f742458ec68bc300b408c811b0166045c759818f01121ce41048eb900ca14f405f84810c323b2c3a98d710bc23b142458ec70fba16cc80596ae8fbb18a430186ad8d7619722f0cd710bc118666b884911d8a178695493f48a7b007c012801301be5a6c06e849d1d9102ce08b8eb3031e082475c8739003e00940098ecf0bc2037cb4d80dd1d92126424d8ec51d9616f435680b30fba1862059d69b1d92126c76584971d8e142c05987470a7a159487b8eb48bc33b3c08b8eb3031e082475c806501121ce42f086e1a332465c2788ec50b7a554421445e18232045c24a84931d96441c7624209862608222e4c4932aee3844b26843b044e1b842da8ecc8413046c08c802b1ae208641048ec5084717642f0865c841335c408d8119005608642eb8ecf0b66045c75987392cd2082470885c909265a6c0738ec91d7a125c24d82271d8e3b2c76683e90a1610f490584228b9308242e48e10acd335c408d8119005608642eb8ecf003e009400980dd2cd23844abb80f91d9159a6012801f0026037406f811b023200ac10c81171d661ce42e456659d9a58fe1108eb68b9335c42eb8ecf092616cc04486810cba1724766843d2c921b8239cc02504f6007c009963f1d9e) (ReplayFast.packedGroup 6 0x3ae42e88ec501663ac40318739003e0094a8c93732cb6384475e870f06361e843d191670dfe14dc0a4807e8637174476283191d72596c012801f02a23b3c0058ecb26e63af4a8c8e110f9e16cc0598eb10e72018c05b82972d561c3ca9894071d8d054605b800b1d96007c0dd8eb302a23af49108ec90ba23b1418c8eb9052e1ce475a9519063505462e88ec506323ae40058ecb016e007c0128eb52a32486c70896551d9102de18c8eb90ba23b140598eb10e720fac05b851b1d9e16f41068ec105260a6475e8ebb0c66402c76487570f464e14b1e8ec7218a3b0a05bc0db06323ae40058ecb0ba23b140598eb1020602c4b4d969d1d923af43888295051e05447678ebb0e4616f405b451b86323ae40598eb10e72040c150829b1d823aec0c9830124250fae18c8eb900163b2c0dd8eb301663ac439c81030a363b1c04683eb0a7a3b3c1508ec1032647fa29ec1bb1d66002c765851b1d8e141418c8eb90ba23b142de938687d7036c0058ecb01663ac408180b12d365a747648ebd0e22054438e87a907d50c6618c8eb487d706ec75985d11d8a141428d87e91d8d0c6618c80c70016599a18cc00b1d9606ec759811f023a02cc7588739020600ac6b8829706323b3c2eb96ab04320bf48d581932cea3b0218cc3192aee38442e88ec52ca259321b2c56509690c660058ecb003e0094764921b1d690a5e00f80250026037cb4d80dd09363b22005c3651d72002cb4e965e801706ec7598531052e002c17e802b06ca3ae414e82191ae2047c08e85d706323aec0458ecf0b6602cc75881950ba23b140318739003e1c542e487a31d921f8c76391891d690c6699a91c50da24f4a005c3651d720a5c14e80b31d6206542e88ec503763acc08f811d0e72040c0158d7126f21c943d183eb2356022c046800b1d763b1c21485b30432182418c865c87d71744762969d0a7a178c75e83eb1d9d0a5e1b28eb90ba23b1400f80250026176c14b80df2d365a747648ebd0e160a4476785e307d716d41138ecc852f3b041f585d11d8a040c0598eb10bb64de439287a30e3e0d9475c819503763acc08e80630e7200ac8d5933d00163aec21482970b664c8410c43eb8bb61744762810301663ac49bc87250f460d9475c81950e72088c1f58ebd08425a7400591aa8bb70d9475c80b31d6206542e88ec50e720bf4b288ebd1d7e5a74114821d07d6384475b803900f61bfc37491ef0f4616cca2143eb845608a4766843d1c210d9675a85db1d7a174476286191d9e16f41b280b31d62004c36083eb0bc60bf418092851d810d960598eb102060a3c1498ebb1d820c041b293788d83186476785db1d7a02cc7588103067e1b041498ec1060247c43c293788d83176c75e80fb0ba23b1430c8ecf0b7a02cc758801307d6178c1808ec11d7e0f0c0d946198bb63af40598eb1032a1ce40818013052a14f4b5591ab06023ad476083c7254d09562de82548bb75a741f5c0b31d6206542e88ec50e7209542de85b91d9e3b34b5580b31d621ce40ca8ebf03763acc08e8103002646ac17e83011d6a1a6476083c5067a0a841d482372385095696d9553085106ee0dd82551d9e007c0128013052a14f41f580dd0a8303ec75a43eb84aa3b3c0598eb1031a02242e88ec500c61ce424084a3093a1c547638ec90f460fa42ee842083773af4b4e80b31d62063439c808900c60fac386919b0bb63ae430c8ebf06023b0417e81bb0a823aec2ed8eb9038a1ce400991db067e17541d4454181663ac46b8801302c253cc12a8ecf1d7a06ec30c82fd0bb63ae41808ec10d823b2cb4e818d0e72022403183eb0e2a1e24386873102061b8435585410a165a7a370c0130766181c19f91f28d83009400f802d003200ac360961f1e9e0eca1f5c0b31d62176c75c861906023b0417e8ebd0376095476781610ba23b140168019003e0094009849109163b2c76386c10c0e0ecc9bd83ea8c333af40dd85d11d8a007c01280130dc23af4b4e86188e27497c76541bbad3a095476785db1d7202cc758818d0ba23b1439c810300260a8414d8ec11d760c041a081bb0c3205ac24884850a0a3b2c76486230aea46da12ac5db1d7202cc758818d0ba23b1439c85bd092609543898ebd2d3a1f6c18087dd1d811c4e12a85d11d8a176c75c85bd01663ac4147967b1d7509562e88ec50bb63ae42de80b31d62040c00f802500261d1c12a80df2d365a742f180dd1d923af4180849b092e3b0475f8ecb1d8e0f0c924920e84ab174476284930bb63ae42de80b31d62063404480630e721c4c38a91670f4609523edc5d11d8a124c0598eb1031a1ce404485db1d7216f43fd47478ba23b1424985db1d7216f40598eb1031a022439c82fd0ff6178e2e88ec501663ac4081801f004a004c06f969b01ba3b2424d84971d96387c76345db8ba23b140598eb10206007c012802b0026178c2ed80df2d365a747648ebd0522481c385921d0432125c7678ecb05fa089c7638ecd0b6a387a2edc1610bc6176c0598eb1031a02242e88ec50e721d1c7678ebf045608a47668e110b6a47aa3a3c08901663ac40c6873902c2178c2ed810300560a7c10c82fd2355176e2e88ec5016600ac2498ecf053e086416685da8bc7178cb2e461981663ac4044818d02061ce48d545e382c2174476280b3003e009400985ef0bc60a7c30c86e18902)) (q (ReplayFast.packedGroup 6 0x1fac766420b800a3ac4760819308a23844030800301be001c3d386f504123b0c75a8ebf26ba08741058eb6800f3b040028eb10006030c005808b011a002475d8ec7000e3adc0e6953d1d86082437a917b0236593c75c42098006114470881652cdd001e00380051d623b041048eb90602141c3a990f327c902ce059825584aa3ae2105c4511c22000c06f80c900f659ac105425580060824129c5411d79082600182092cdd082e76284450bc102ce00180051d6207fc76080df0016004c34287e5064e3acc1648174800b000c2a096911d7a082c75c827f000a1bd43cc917b0166094c20d820700221092129c0050dea1e640598ebd04163ae413f8451000645ec0058ec9020212142108011040a0bf43b240b3800a1bd41058eb908a2384421d8ec9083613b40598eca800b002c00981591d7a082c75c82fd2c8609fc2288e110006124475a935d2cb602dc29b8005253e1d5a105c00b00260c4c0ac40b389221e6400184511c22109c21d966e80ff16cc213400380fe000c762820b052d01fe1298ebb012601fc76480031d8a01bc059801304aa037414d968084ab02cc0018ec500fe3b24253968084a701fc764825500063b1405982531d7209fc2288e112d3a01840459181233216cc8d681651d860fbc9fa968082cb00ec220966080ff000c762849900de114470880b304a63ae4b4e80130a7a0fac9a38ebb00fe16cc8668ec3007605943d591ad0ea201dc0a4916282cb000c762849900fe16cc21883e306363b1c12a844c80ff0c6c76380031d8a1264009806f0a7a0fac9a38ebb04a63ae40e28255016609fc005900b0e9e466c3d491db067e113c282816500fd14f618d8ec7011a000c762849904aa01bc05982531d7209fcb4e80130b92460429e87208b9302cc1298eb904fe5a7418d8ec7011a1144708806104aa1c543d680031d8a12642d9843107c6113229ec2550166094c75c827f2d3a002c009853d0ff50fae76081971d96435c75a431b80063b1420c85b304a6000c76280b306363b0412a8eb904fe5a7410696a28637000c762849904aa01bc05982531d725a7400993471d7610642d9967d054f13c414bc4e91d620654765425589020c6c76584872d4a3b22105d69100070fac005801304160bf4906825504160a9c76084511c2202cc1298eb904fe000c764841b2d3a1b6c00981951d963ad475f966d285d052617e800b00260524906420b80063b242288e1101665a741298eb904fe106c14b8ecf0db610dc761820b1d8e126e24b9558883716f414b8ece87d71244765831ba44e3ad212ac0b304a63ae413f969d06363b3c24982548637000c14b8ec88007106c05982531d7209fc2288e112d3a004cb2a80030876121476786db0b660fac75d8093053603740358eb10b920c6c24d45c98326174476043eb84a63ae42288e11016609fc242969d08761b6c2d996551d9e106c00183eb1d820a842e485d11d624a3404896448ba3065438945c984a63ae4045848508a2384421d80b304fe5a7424dc0610e1d0fae1298eb9038a022c24284511c2210ec059827f2d3a0184387848508a2384421d80b304a63ae413f82a7040a1d5c8bd86f512ae001494f42a783263ac417e964884a7094c14f8ecf0166592cb45425380da004c1538ec923163b1c1f582531d890fae1538ec900da004c24c80dd005225fc76685d32529094e1538ec900da004c1f58ecb093603744bf82971d9e3b3424d80b308a23844261966d04a658fa1f5c2a71d9202cc0058013052e3b3c1f583e909160a0cb4e808d08a2384403087870e290fae1f5819524190a9e05982098546592cb318ecc816702cc75e40b788765982059c0b7054e02cc4bf80130b6e16e47678ec5052a48ba059c4511c220824036806f01663ae4762843d1d7e08bc75b81c1007201ec37a879922f6081c05e842684131724767897f0bde004c10485d11d72179c2ed920501ba3aec05982930116402c760875109d25a4c7118eca8ba308244bf8013240e10bc762821b1d6e02cc2e8420984120a9a2e8c4511c2210f401c8481259508262e48ecf08a23844009828b0bb6481475d80b3201645ec37a82091d8a124c2e8420988a23844b4284511c22082403d45db851625fc2288e110026036c24080b30ba23b143ef862f1d91174621e86da8b9325fc2288e110026018c14a8ec901ba5a6c24084a7094612a47628ec71d9647d404687a1232e459c96780391d6e086c75c862108a238440098e23101a3b0417e83b1078e3ad229ec2fd0602483228dc63b1d990f4e243967e80073b1475c80031d6e4b14b40400384fe019cb4d84812ca63b3c25184a91d8e3b2c04683e90bba000c8cc91970841000e0058013032a3ad475895191c2254c43d087a322ce1bfc1e9800287d706540cb967887a70bf40ac434f8832182a129c03905065a7442c807b1d721bd403691af00260a0c12988591d7654cc75c431b8c0e023476343198b9a432c1e7860107f616ba14bceb5037703f424e91e682a30fbc1e740b7ad123b32059ceb52d3a3af4b4d8ec900263afc1e9918e80ff42f4759406381fe1c2a005cd710ba23b140dd8eb3023a047c00584930922122c2428ecf1d963b1c76486030cba1aec2ba834e8017007c012801300163b2c05b81511d9e12a406e966f1d6a02dc0a88ecf2d56002c76582970632) (q (ReplayFast.packedGroup 6 0x48be2ab867d2792488627692bf10912c6e694914115b92c365868b1aa427058498a520f86f22082906c55f26bd482e9df8b949f170e047c552078f5a14928ffc11d02f547de1c09136816b03f405a411b8512046a8fad5fd273547ce21c961688af115caf546f786d61bda722c9411c891c1e0c78706a3e303fc764472180d21c82389c4852d510c5e18b8712a3df066c8c744538a52114a8f5c0cb2b59476e1979598a387166cac351b781c255928cdc0352ae545ce14991728b3b1a042ce514b892e4ca23f1c52d2295068636787e282fb06840be51958bfe4a428c4c0f32b6546161d09358a3031284a685179859a52ca8afc3972879454e3429486a2971b5c9ef4e1d9c3a191a4f4c9e9049544b607792d2829b06340a647cd80aa56d21e4c3c107921aa2329c6530f9925c64b89070a227056c7f0823b1cc5441ea5c91d1227d0c1e3bb8306a19b0cbc3ee503f8a5643ea3eec6d10fb90d6e1ad903f26f51f1e09487c6a18319d4086821d280942f62969228a0af19fc97182c9073e3df2825c2172005402e33090c29f9314b498140b5893a02d27cfc36f055a415a767c13303053b36207841500aa4392765c08700c203848af4ec9893a130a763c74f0e063852762cca902662a92761c55d1d86148c28f81a30ca61b2a760cec11d871a7c8dc4ec18a46147c95986530cae4d447cf86cb266a184a75fc11905a53af622d959509ae04f402c80511bdd3aee308860b1d730a6c3144eb780b2105275ac32b027d3ace2c992989d6357b41fc4e1f84be076216dc2bb05b5384e2ff94269c23090c14ec29d043135c60b18377229e4be4ab04d3f8bfe4bc23eec7dd0d8d34c61c787dd26a1178e1ba85e29a2f1b441b3959699ff155c5dfc4cf261d2b36104865711492776405896f8f2652e24b5d3b1227d255e0a485e4901b0acc1f047fb824e04bc54c47eb81f654da103c595041220546f7805304d2081a3f2c6d506da51aa3f1c67b0aa2189631286c28fbb1b441ed83d926e61b123edd14b0f9f20143be87bd22a51eb60ba817b034a147a3d4c0591fa610523d3c01b005604f23d0c0c724fd1e26015802f27fa475c20a478780b249923c2c5fd237d1d4ea7387478e8e04a409989d48e8f288c0938bc48e7303bc0564725a9461a32391c6d727a91c8607a93c68e3f19ec3634715a46a1b1a389c1a7053a0ea2388c37707023252387c49708c102de05b8485285506e60ce81b9018e0ea2386c1151f911c2e1b5825b2bd2412a37ec339125d1126224875e8df303bc374c05101511b8633194a90cb91b6ea4b8c408db314cc9c4850e8b83184413b84a327dd167e2e0859e8d8300bc130829b038d1aee2d182088c5f096c1b582768c3345d48968fa28bcf0dc4a5482f88bbb1a7c23f45d18bba19a469885d10cd630b49a18d2e8bc7093c1a145dd8bba17448c945dd8ba2199c69d86670cd630cc33493431a7d17462e885dc8bc3418482283411f7d177633385dd17a619042f08a310d1e1fbc3b582d9025e346a2f0c6670bee336a2eec66b0cce30cc160866312de19a469f896b0cca187c30e859b284652b42ee821728c20c7c191954121de52c494645dd8cd6199c1958c328bb70dc40f595788bab0e5494545d18cd2186c69886cf1a2e2d5c67f852d159a09f45e78a2d024e3de22e4c129025e29a22a0c53d157a049c5df453d825204bc53345378ba6106228dc09509424dc2227cf9b1ea2056c7434427a642113c213450786ce0f6a228c1992b1d113ea768199089e0f6c34e949f02f60b24990444f8d4a0d9ca4f817a884f0b24a6e44258ca6196c190441b9ef64c821f5c59b0b2a18021e9c6d5284e47dc11383d8863706640da4285850a4602189c0ff21a90a9e099914d09c10a5e295827d8cc6547212ac6151e11094e22f860a8417096c308420988b61842103c0a701e64442102c69f08ee459423e41498cb2194418f40c38d4e215c17d811300a204f205ec1ef1ddd02d61509374816704fca0c4013822205da006c9dd29360dec1c089ea80170db4aa140098c52128c308400588aa4b1a001ceb5000a000c07d8ebd05023b0413e8ebb05063b3c13f8eb9017a114470880092ce61bd2004c00301f63af40048ec5000a09fc75c966b2ce1002600282811d8209f475d82831d9e09fc75c965921810016001800500123b1475a83d326b9002600184852cdd001e16191c2800b09540038ebf0baa1144708801301663adc0e0800301be031c00380b50dea45ec10282fd001246bc0058ebd0df23aec10380051d62003499a9195031a3aca004c0b31d6e070405a86f522f6081475f80070006037c2288e1100c2052475a87a7078a002205ac0b31d6e07042288e110072001c0028eb10006037c0648d7100f63afc75a935d01f6059405b84451d7a3b0c7628ecd054e0fbc86584e50b661fcc9fd933b230902ce0018eb526ba03ec75e8ebf046e146a004c08b0112002475d8eb30db20812006c0051d62000c06f84511c22022c04480b51d763acc36c86fc8017150400140078006094c00180df08a2384403080051d623b040c9800723321d4438f800b1d720c0408d800d27c9002e05980051d623b040c984511c22018400180df000e1e9c37a82091d86082c01980391d6e072c00180c7018603042288e11001608642d98031297a0fbc76382211d8a) (ReplayFast.packedGroup 6 0x153436186c7139e27144e482a106ea058c7c68f29074e270cab0911921653e3626484db0f6e1fdc8a88f8c9e53100c4e594670b16496423f4ba197422e544e28b8b0cfa1534363960f06ea3c325d0c56513b219f42a686c706ea2e845e8950913ad27665e9950913b12e865d085d1200d2e8643781630f621edc8d387f726160d124d4ca050a020dc435089a914e229bc5318aa78cfa15345d086c693530dc42808a0506060dac35089a9158e2a2c5628aa70cfa153436186c706ea3ca47ec9007a6021a327ecc6691f1b186c3a94f29a1fe1dc43fc9348935315944d48acf133e2a342e8853d1e5126a64d48f0b152526a67c189a91db93e0e8a6886e93533de44d4812f0cfa1534363899b17430dd49809348940b1404181837106d60dbc5028ba115322a8c530923f13312e863508ba11f06450464f89fb19523114093867d0a9a1b1c15d816321fe0dd48d44ba18a022e6c5d28b991746271c5cb867d0a9a1b0cb0787b70fee454430d8ba09f0714043508cb1194e3b7466090d910de19f42a686c702c61ec41ba95f0940b0dbc1b88f8306d628145cd8b991746271c43dc12910f528167c18f8d1962329c86c950914093e367c186671f1a27f44fd89eb1f4b132409991249f1b049c7948f7918893e0e54d8a99154629847d2899891a3234487f4edd9dba568c0948127178d3b7651289a70266275a71ac37b06f22dba63ed4cb172931460938a26980f4b2404e4c01a06e1f548244a8586ee5582407c37906ee2a12371c6e3158e52e454c46e3824e289ca5c89fa8a6f3caca958f8c860714dc2ac854306d60c0c36d86850d4e0dbc91086e30a060ccca74961b08b61d7a371c80f0dc614dc353836b244215642aa854306061b6c1b88d0b027e0dbc0db8531025a0dac35386a1237e0ccc50b9419009208b418e8c012962437a600d285009a020413982572c39203e29b85430f771a1c28146e38a6e150c28186a706d6133c371802d0b2e115c90385ff25cd1b8e29b85430a6204b4353836b2442156418186db0d0a133ca7e836f0dc6529c19994e88dc707ec69f45378a6e1a9c181836b10924afc34280bd279114de37184cf0d4e147c181836b10924afc991868506e21a84407831d0a6e1a6c98787ba97ef401c907480f86061a9c1b8880e88471a942118326901f133c28f833308b61eee9eb8d0b19ea3de45dd46e386060dac3538849257e1a1435281a32c364f3c2cd93c88db7133c35386a50d42155caef927324690c0e1b5836f0d4e1a8418185571c6a1b72181c37106d60dbc18187bb0dc6203c1bb8379150a30ac0998f790db60a9c2018e5d161923b68108fa2901f0dbc1b5837106061b8c15d87bb099e1a9c1dd878d0f221dac3be87cb05b220840b094bf0a4214c42b5880f02662b5c9488a7c901f348c9488c228dc71eec1b7836b06e20c0c1d586e317020de44768a5d16ea04fc40789c291db29745ba8501027e0cf460389c28dc71eec1b7836b06e20c0c1bb93610f760dbc1b5837106060eac4768bc917ce140409f9219036e1b8a476c7bb06de0dac1b8830306ee0eac09f88ed0a02275c5378c51178d23b61b8813f0f760dbc1b5830306ee0eac0db88ed13a22f042e48f2091db0dc409f87bb06de0dac181837707561a9c91086e317ee3e0c60089cb0f76133cae988ec98030ddc15f815b2972398c3c680830efa3b74a664bf78dc619bc1bb8993297251a47c191130f223f643e586330ae11eee1b7836b06e20c0c1d58c01174a2dc45308b9907021eec5d18501027e271c407c1b717ed1eee1b8836f18022dc45d2836b060619bc1c086a70f761a3429887ef10921df44074c51867a301e0948f4898030dbc1b583710606133c3538c5106de0dac1b88303057631f46038a7517fa14040998c0122ae14c4a04856aa2af0dbc5df8bfa98fb0dbc1b583710606484c8ab85011982525c63e51578d4e484c424816106e20dbc1b58303244206dc8ab867727924b3c6548aa513524b6ea898ecea59f0dbc8de877f222a02f454f90ff25971fec09989faa4270dc41b7836b0606150c0db921322ad4b160998998a42714c41b79213197a4aa62ca92a58bfe396a909c2bb070244dc40487cb100a1dac16c87fb0ad627fa8abc3ab067a3304a4b8fe098fb0dbc1b89633180e0aec353884902c2455cab04c5198a229d48a08bfc98a319ac3468f290fde1fb4762877d216e0e048de9213226d0c0e3539221060631445f4866f188a2e0c5438133057204fc4f5950b225243643b78501188631240db92a31e3e1a64795430387560c0c4ed8b9514be2e245b7837b027e06dc4e28bf782523c824fcca9518de450464249db875604fc0db929f24160cf434c89db17ee31f462f89f917e344a479592a30edd276e94f8bf11eca276a5f8cf211e5652d45f892a30f22545a951c72b0f96057c2228570a41706dc78f43038756140419e830316de2fb45fa8f0ba53e3de2181c303172a3f745c94303827e0ae494f8f0b1e920c0c1bd920b19094a7e94e8a8b025e265a94ec133024e27ba948c9dd12a53f1e08e92069ceb39d439f4e358cfa1b1c0d1871482370704763811a808f3f8c7f28e611f8e3f9c71a83e5008e02da942c2a9055e587293fd0ab04320a7c78452738c06147a924c403054d49061bc87baa46b133c2ab86dd0cfa1b1c81c81a32c35)))) (q (q (ReplayFast.packedGroup 6 0x1d4350824f19c619f436385310a22112c93148a980ea33722e1c5e306d601d42e181251ef231a22e1c36b0bc604941b785c311520fb45f448a986d604942f1836f0b862a1c17e88a9189a19a42f5868d0fde1fdc39e872b0f96200e4f5815f02ba060c0c4857101d200e4603880291530dbc1b585c3017a312a2e1c5e3024a170c1df8fa70f1a19044a545c38c6e170c34747dba96a317a3a3c86f223a44e2371c5310ad5178e45685e300ea0c0c1b8836f024a1a843718b9d179635c40b1914f16f21cfc39d87410d0a1fc488d879107760efca5c837517b61b1c298850f0c7e18dc34546e38bc60c0c1b8836f024a1b645cd910717a60c0c1b8836f173619f4371863504db18dc13646d9a29e1cfc3a187f10fb21a3c31a85708beb108c78845e386e20dac52f836f14c2178c7fa8a5c8bc70c0c1b88a6700ea29a41b58a5f06de29843428a630bea178c3fb87cb12fa1b8c53845f586e217d453580bd14d9178e1b891cb14e20dc48a8868914da190425785710fa21df42f145c9833a562a211c17b023e00b42114125824a0c0c1b885c90e8e0edc53345c986e201d409285c90db21a14454836f1732441c5e486e30be22f1405e8bc28e8f0dc403a81250b921b64342830311520dbc4dd89c713261d1c4ec86e306e217c43ed89d4937704941b880750b921b6434288a906de04a4530874714e21b8c4dd85f114d926ee1b887db817a4f5a2e4cbc10b92274236cc371024a1f6c5bd81250fb60dc452e8b7506062ddc1b7807516e22de4454816309921b645c0867d0dc602f42f88b7c88471a148ff81791ef603640d294930346108c21847558e963ba2092c36f024a1d5445cc7fb13f520fe2258821849e498a3e4c5ef1cb51d561b781251e8508063e8878d04020eea2f1c6a10c361cdc2f1959c8e8f14cc92046e38d1e1fdc3e586a127c608064c3856a826322e41dd4125824a04c41008f1d0d1e13362fb8aac840308040978125026213343348fa70cd21a342e1c7f70f9618e42b844cd817a2b0a100c13111520aec1818371133e266c4d1899d040202f43a942018bea45447b387ef03b61ecca0b881482634f643ed88a9024a04cc0938a0906de0dc43508131017a1d1a098c5f522a208049f187f90a620dd43c989e320f61b8a092c8a905761f6c03a83030d4227cc4f2883f108628a450689a10d0a058c098812517ee28e44dd8a350cd217d48a88f670fde1fd43be87bd0f9220841ba86c70e6e14c430a850f0c8613343aa85c293e701d4483ce69024e2afa456c36b06e201d45c68b85098b12bc2fb84c491530dbc1b583711ed20c0c03a87db0d42287434289f3171a2e2c5c484c91152100c26d87b90f661e4c3e8856b12fa14c45ca92f70d8d22a61b8836b13e62e3c1b8836b13e61f6c50e837106d622b445486a5170e1654a4f85af1da607a4483932a93e70dac94f47db86de0dac1b887db1ed201d417e86a113e62a3c85987f726c23f743e58375200e2a524f9c36f06d60dc43ed8f6905fa01d435089f3171a42cc9b08fdd0fee0dd48248c7c93e70dbc1b583710fb63da417e80750d42049c4f990b326c21fdc1ba800d20931f2c803d58b0cfa15ac29887149ed32a1c5c1812713d51f6e1b7837100ea3fd43ed83030cd61a343f787f70f661f2c7b48133173a3fdc5cb4f6986e20dbc54d8a61153e1cbc82089a98b2a3da23edc07506060dbc7fa837106d61a84335868d0fee1f2c3f7877d05fa328464f8a9902c61f6cab089a919120dd433e95848fb7526429987da9fb3542c4fe4f8d89461182521cb9314862a4a794c1631a3204cc5e84f0d877647448e54a27a432289c563812717913c2e0b183b69d8b093cace4c518cb2195c5d0c15502412dbe09992da954f187c9634a7582c6508487f47db82c61f6a521c13318d928765b78a7302662fb2502c05b23f526a66598ba519523b147c1489f8a1a485a43dd339246d203e0f181ed00611436407850d154921ae88494de8a1b0e0453a43b78a82287409989ce870f2e6c4e3950917310dfe1bf929f13890dfe093812917110df60b1812711a101d6181837106d6140450283b700ea0df41bf8acf1dba2b147c18a9286ff441c7858a8a86fb29bc8838a5e80eb0edc502850106e20c0c1b5807506fa271488389d686fb0df41bf8b9310f62e2a1bfd509220e2f421becbc7220e2e2203ac86b024e3c5c44f92bb06fa0dfc03a8c6d11fa319c333868d269e3e9c3f787ed0fee191415e873d0f7a42dc395818902ba038c1c391ab286e123c286407586fe0df495d81271e2e3de49e5890918ba31d443787b10f7242dc396877102be0574aee8075070e46ac357848f2279227e0938aa7113e0eec63a878d11e31ecc437486b90d63b74099929f17ee058c50e486b90d6289447889ee90d73de451789f710de0aec0b187b1234e53321dbca050a020c0c1b8836b06de1a9c35089a910d62e840998f79148619f42a686c706ea04cc7bc830306d6314463a90ff0ed21dbc3b58d39234e1d043c6925d03120edc127809705464eea628c1331e1a21ba521ca43190a54246a04ba197420dd49458c5118de545468d4ba1954e287451289ef1412058c410877f0fe24d22553c127113e31b4a8a8d18913f0eec3c6878f0ed61fc444f486b90d62f245d48aa7178d21ae5d0886b1dba4864094885d0cfa) (ReplayFast.packedGroup 6 0x494095836b02c617d43d987d11fee31722fac1350a8209b6099886e8407150409a8133024a0c0c095836b1d9e1cfc88a87b510de547c63a4135824a0c0c095854106d63464636837d024a2894095c6d90a8201d4181837106d60dbc3a3826d025619dc35081b7027e04d40938f1f0666080c1be8bed257644a44788c6e84075424a0587b30402276a09ac6a1026a080c09986f313da277c0b185f48de7132426e87b3070f1f447fb420393c646fc2ff8a20826b0ae409a86f313dd04d62648133275904ae136874700ea1a841b58371070e19dc36c854106de06dc09f8785025626744cb89a50ce23e0c09a88030f621ee43b991a70ee25494856820322e9200e39784031cba268a095c2b9275e2b0c545867106ee200c1dd944b0eda1df43c7812b215a1ddca92820384061d723c2c78514f246fc2ff8ac08f0b22a49d782bb0f0922a64ca91bf0bfe268a3c2ca73253e1e12401c78d0402252a136c6d9060601d41b583710a820dbc1368a8d05762af40db813f133e04bca258f1f06ee0ccc53d426d86d60dc436c854100ea0c0c1b7826d18ce06dc09f83b711521e161998f1e84db150409986d906d60dc403a830306de06dc09f826d18aa0aeca258f1f06ee0ccc607426d86e204fc2a081330e8e1b641b78075036e3c7c34c826d1e551d1e181807506d60dc42a0836f0f0a2b246898c710e8e34ba3c2c785151e31a409981b7027e3c7c199948d0ada0b623c2c8ad02c63e944688127143d1b662a0807506060dac1b786a70db231246558a9d02c63284a8f813309921da43b7911b0e821edc96f92ff09be112c04b840308fa326236cc30306de1b6465686d906060dbc1b581251962327c6238a9b0a821d1e9248e5c8db30dbc09286d9194e1b641b792a919451b661b7836b06e2150436c8f431f051b667b4886f0f721ecc39687d113d650fc36c87b90e861dc47a190ff05ba200c54346d9a8164b14437456da75221ba2a0c30306e20dac1b7854117322e6c5308b832a12271a2a0c36b06e20e1c2b6807506060dbc2a086d88de7058c4c945418d421bcc0db86a10d321e142a089cf237e26822a0c1b70f0a1d1c09f89d11e563c2c2a089bb134127462f9826d17ad1e1609f8b9106fe2e142f98f2a8de719dc34d86f30f0a2e345c58b89170a12bc20e960e8f0b1bcc2ff8bcd2a122f0a3a3c78517551bce2ff89d28db30dc436c8f1914d51b661b8856d0bfe29aa2f1c43109fd15b603a830306e204941b585e317b21b643e8856d095e2ec236ccb9314de2f440b187bd22722f1a2f1c37106de01d429886a1024a0c0c5e88bd90a662f9c33e86c706ea2e8c9a0837106d62e4c53781630efa1ef41a283470c8a093c289844b24c62f7a1c3c12500ea0c0c1b886a10d020e1c2f18bd917a21b64298853327ba2f9a36cc371024a0e1c1b585e317261b641818bd102c60dbc5d186f317262e8c34086a106ea0de49ed8be68bc701d40928303070e1b64340837106de1a842f190d919620aec0b19633194e27141a283750e8e14c465b86c7198127163bf87b510dd23c63b582008bc7178c03a812506060e1c36c868106d6271463d8c7518da23c43c687d113a231d44be89f893a31a841dd837527b5271687f876f0ed61d043c6818302c634cca5c8d4121fe1dac3c6876f0f961a8479b89c387760dd436385310c7215b22f1c12506060e1c36c837106d61a840998a431e52576c09889931a5a0dd4614861b0e6d0e1e4e183870db2178c1b789c5259654524e2c5e30db2270c1c395150db20e1c03a8133024e287c1c386d9024e04cc2f189c302c601d4181836b06de282413689931376278a4e1c3870db2178c03a837106d60dbc4e1929d13a217f409f8c69036e21bc3dc89c51e5527462fe813f036e3cac13689ed18a6583c3dc89c58f26545a136c4af04d9270e7b48c4b2aae38e40ed84031c9a31121c3c6d90bc601d41b8836b070e2e345c28ff70fa21ecc4e2960f17111e165d4950913910e1e36c830306e20dbc1c383710db2178c35087849377108c0db8fab0d323ed23c2c7851343058c4c989c32a122dd24c9c3770ef62a122f1c6a10db201d4181837106d60dbc3c285fd017a06dc09f83b70bc6264c5c58bcb17562ddc4e783771e560eec95187909327264c6388c5513e22fc45f74993a1fe1dac3c68c2f131f0ddc1dd48a9857630841bb944a8bc70dbc2f146d9824a0c0c1b8836b06de1a8436c8a8d159e2a6c53382bb0f0a29ec4cf83770a82512a36cc12511521a843c286d892972a2ca5c8ac68db30dbc1b5837100ea1b644a5898f14be29741bb8a6307761e443e58ff6931f0dac05e8993131e29cca1f8a8a932702f44d1498f85764ebc560494b951e29a4456c9a1157e04bc7c148a9817a2b6a36cca8714c20aec5308999275e2a622f1c0bd1959170e33e83ef241a10c2092c5e3024a170c87f87710ff24d242f185c3024a0c0c35088a90db24ed445690ff0ed61e3453b83bb0d0a43fc3b787cb06ea0de44c78ab2915b43fc3b5878d0ede1f2c3a086a1077652e48a78375181e336c342898e8db30c0c1b788a90b86049454b86d9191522a603a836f191a178c2e182bb024a0c0c454894b02c622b24a5c075155522a645485e3024a170c15d8303115b17449df48a98bc604942e190ff0ed2469c15d834506ea483c976911b1152)) (q (ReplayFast.packedGroup 6 0x49c2b749a1a566148a498c67f126124d649a8cff198526762cd9500932b058cb0793132ac124d66658c5919aa2ab4a848a0e926300041ca90cc92532cc419a836d055a07ac494492d86ea4f8a1a2c7ef0efa40d41a24929850e09348d083e0924318848c148db8b36186c30948b1a142426c2858fc2911f096c958820a909321241ac88a49093116c104860f0b36497a416d30f0cae14ac22d82092ad6148a3b3c0010ecd1a4e0f992f08517186c4934255800251ca0a3c00103ca51842d08784825b0e8431186c480df093c12a406b8cfa212449e93c880d3186c9e9401fa27615c2000c0010a0201a2000c069003e01ac19b800106da0bcc09685310d2501ae4ca814700d217fc03493c5003d000600f806906760004034806b232a24a2035c28b03b601a4037806b0a0219dc096853109fe131c000882d1242236c458812f24aa4ea47e7428b934201a209bc28b026d01a6034801f00020ab4447490d83f252aa47cc1f904f1219e23088d080db14b4a3b40699fbe01b4a0d806880db007c000832f066a4f0c46d88b10cd6209472940698a063f7c036806900022484433824311f2076c88688b091f3007c36b806f00d60db417a83e10cb61954b1c41c99c52393c70d8e811d0a0724744469380de01aca2a40d3a16e47da068c50508c1007e0698001121a034400f869306560ce446d893126c23f741ba8377126a23e43d2952f02ed1a4e00086931262397c9e1923f1c95248e2a193c88d27034c72f93c3000201bc03586990d2650e446d8e4b289a04bc3b787b710de248c28084cf133902c60588078880b1b3ca1d43018cc63892069c0d3121a01b403580011fbe10147e68f81125a236c1809360925b01b4035831d2a520dd4000806f00da0eec9f1878f0bde1fc4a71868d0cd224b2069c0d3134326849f840d381a626862ff8995800224a2069c0d301a250cc1d8890d000250cc037806d11b624d4494837b291e2654aba892c933b5074096499580da01ac7ce4993a862195c987494b86ce0e3c9be8d308b7f54143ee45358b7e3ab429a90a291e30884ae748d18c16184414d956c8b7f16fc8f98ea49083186c42048ad8cc24d347a741cb8b32072c2d648a99dca05fc793489f812239e2445c88b1df603ac778488b81c60394827485980ea09e2423c3a91f420eca41ec0cb12820eba409c36b06b9200ea1194f48f0b19743b9c4d709aa00c239ac0fb078e0ad2399c5950e332a9c75d47078bfe46fa364c47525a5143610584a325e913ee2d182590c190f8e855860c862f0dac12d8274850f0dc4445425182b63b2a0e2c71325a24ad20dcc093108d059e0d183572c3504de07088588217031406c84c2817f227c2868a94813b444441e930e80cb42cc85c8fa280a74214a9d902e802b3d44a0f8015013a0dc41b6806505fa4c6c0298efb257e3ef40bf8fe7257e3ef40cd90e90f4206cc743936901be03ec821904f0e0e4d5c82f8705062e1d448b1902a80cb02741b683710d42507c00a8f510216046417b80531df601940d384ed246d019695f8fbd02fe041c82f818f026e45f403290430e0e0d04143904f04361cd48154065a57e3ef4044936b03a64da414d904f205609ec84080e300ca02fc24a84ed20f904de95f8fbd20be063c93c8167208614349b4829b0d9213ec362410b8ee6005204ecf51283e005495f8fbd00d6450c17d82f5271e0b1c04e904f233a4dac10d8efb208640ac01e817f038a019408583e328c1042e08380890dbe1ccc93c810a813b450c17a82c7002a0274085d05f034e056204ec2f5058e0bec8a18f51283e005495f8fbd1116014c77d817f0e0e410c9b480d702b1005604e801510060bea00ac015209e02747f38f9b283e1a841b8836d245a4fa4373901305ee4c6c00c8e87089e195495b8fbd0216417c0ce83ab037215e438a410bab221bd48d780e7102640ac0e990430386094200ac09d011e3f9ca0f919d05f60bdc98d86a106e20db49f486550cb2005402a85af2696417c58686c526e61b1a04ecfe7283e3d4477d809d05f60bdc98d837106da0b1c95b8fbd02fe042c8278a471492292c1bb934b20bd042e7a88efb1fce507c04e82f7058e4adc7de817f05f60db41b8931b1f360b543c28a471492292c38c8377033a417a04ecf511fce3e6ca0f809d209e4dac10d90432056042c09b8e1920bd04de0ce83c7052645cc1d482c10cfe0c8a085c231089d027677d8f511fce507c16a813702fe3ef495b8199023a0bd41b6871902163d4401e80e30e0a02723d8c59b09dd042e8d687b102163a1a3d8c19923651c668d9844e826f038c7a8803d1f36041404d87050e3204dcaea844e80a7014c3d880a69007014c3d881eb014d1ec60778fe68f0b0414071803d026e1c6473b477382b2066c7f3474781fe130a379c25b1e111b6682c8e7c8beb195432c85e480e711ec03984768a83100c095430383b6471a101c2590b4653aa09ac67f0a8e1aca095c1ef102904962d181d880eb04940958135158a0494095813515b601d456a8303159e07bc1018ab1083b100c257841d0e5d080e40a8ada826b01d40928303025615041b5813518f6080c0938a36840754546994135860604ac092820319b20c0c0958125040604d40f78d38826b04d4181812b024a080c2a084af0ae234e43e888150f66100c26542038406) (q (ReplayFast.packedGroup 6 0x16ba7a1d3d71e3d22e67a188b8a1430a04a9f4ee99dd22f6a561c5611585426e8558242a1030a4410c507b84e209e4855954e9c633af471841f786e207da78ec6cf1e39255e1488956989325046244935871e24d2196c6cd06590a2601382888d671954359488f86d6223a39ac2930e693af633e920c88af14ac22b4e5f8d9e397a73cc5971cf117062e0860c87a70cc41e9435b8a563af21a8c35106b50c662538318a0bf0b04b1b4545811e15120c8c0d7230905a60c88168904b17e486040b7887602da3c4c66b10490a2600d8788841b0a241065059888a56fa827c6a12639291e9be8a46a06b0dac81a504980b249ba720c0a31c81410e712847ea06b43f493d5013a11e3a5421b908a8d67196c359954ca00f198c3c3945324c920f6066883c9fbf0b04341832b042e0c8c3318155266e27ca7e7c1f100b20bea4ecc2c30cc649943c381f1000d0e861d183a113b1290e10a82b4901b20442af8a4283431b3c19a867b034220327e1c2bf06913ed602493649f5f30945bd914114fd3e9e1fa8c248353195c32c8651024206a40d386c69f4b15849194c378cd619a461b41f783ee027c13c490d86e224327cec66b23c1050e0b381a302860bd254ec2c515393b2e76582709f3704cc9004aaf8be22aba609c3f50be2304a40bc687102d38b60b183488d67151c0b386b2931b38b44c68e97087e3a827c5d4af1d0e10f48384f7d8cce1ac27b4c66121791f8e945854d0fc6290a51cc529240d20363ee85bf147220327b3c0c905693d3e78492630c42118279bd49102791ae601886b928453ca6126830f048d3c762a6858a9da317bc9414a879da23c42266c1f32af10fd626686850cc225fc2f7859525e24a0c7788e5b255e3c4454383f507e60b244684f1183ea079c0184f0b822a537a77dc40b19310f561ea858a9de319842ca949e9dd32e341bc8b9c9dcb44cc26d4ecf87de3b3a768c3ef0b553b3e2d592670b593b2e89582749cf3102c2d549eb8b62102c4f54e7788324a5423c4e5f8cfe0e9c2a986c69cbb14a43544e53818a03242b14e4b874a0372722c39b073a037270dc07504ed386627888009ae3016c9fb4c71822205ea5bec2c907123df48ac44cd99c613342fb868512fe17bc5d48a0f042e199c2ce8b7d191e0cbc65b8c7118b254345d64b7d8bee2ea43338b7c9a6306c41978ce985660f5a283c3890a0d255e3418293052a255a539c59b14e5338e343859e996f0e24197914898e30b040058c71021e0c8a64cc9f9100531c64f9954098bf470c0e9959a98ab0daca6b4c49866a507c161910303ca07c4331859b0e1a4a62223c4d1088d301e0d8880c972b044409e4817902e2f2c1a28b310b3e24ac1b382ad1986096c04c89270b36184415881ed0c3a116450f8a46902f0d145e5881716622eb40dc8b950fde1dac60882b905ae076caa4481783722ea45ca834516621fb485b825b180e205ca098ce4980f096c49386152986205a5e5cba9179630423e7c3812a0614cc0b187ce97ef1324a2790fe97e306743f081b497973f746474929855a553c787434599ce31641a28ba90cce30445d685bb1f1618ac7c9434599ce2f2c1a28c591752199c5d48c11070224a44028ed097970d1462c8ba923961fbc494c77d182246f4abd8161049e2b34661434599ce2f2c1a285ef18b22ea46088ccb070233545f8945919ba1b5c4944345982231645d491cb07020d125f4c52d04f92f2e5e58ba917d2339a5f8d03519a92fa60dc87110c5642ea5e5cce703722e540dc871118b230441a2ccd5057e0d125d4c1b919d12e5634591cb0cd6305a5c8c61d0c3e03723edc40f082a0fc487247118fb62fe43ed871118851f6e3ed8377296a305a196d0b109da0cb25c3d1230a252e0e33e85570d8d0ef612d83bc96fb18dc7d34b7185520abc06e46cb8cf6186c3654ac5819203640d948c986e22322561c55f01b924d61ca95fb1485189633e855f0c49226e0d384fe852f0924122804f24e106e649a8297071e57cc0dc833b11352a763d382f8837306e42814a69856629a20dcc93528de0a5a056c0f10159000600081b8913f000444f45bf800216fa3c2c0010f091dce0008772929700044a548038002200a456c0011159203e000880e9137000444d40b5800202d23eec0010fb90d6e000835a8bcf00042f3451b8002146a3c4c0010f111c36000870c888f000422346e180021b8254ac00123150fd600083f4950f0004a9e40638002018a2a2c0010a8929ce00094a08d73000435c4a7180025872536c0011e9d29a6000921494c700047d74a5f80025602524c0011c89291e00093aa94870004a824a398002544251bc00126e528d600094bc943f000493a4a1d800252a2506c00128cd27e600094a693e70004a3049f180024dea4f6c00126fd27ae00091d693bf00049e349db800248124ecc00126c525e6000897893ab000496c49d18002486a4e7c00121cd271e000921c81bb000406e4031800200c24d2c39f25150a5e14b8cca865b0b0c339839f06590a5e64782970b76271c66e89a50ce61b3432f89351662330c10093030f6614ac4378cd4852f26943668935155a330c50782c302522cc414b8cd504b621bc1de87b8938f14044d249bb8b4250d236ec52b0db9269649a8ce7191e2ab48a08bad06d20b0c598825b259a0ef48e08c108adf) (ReplayFast.packedGroup 6 0x29264c48158947326240ac85031472036c15a93949473158c06e84ff298e263650a84309313035c06c8261056a183412682430b9e18a24afc1d3048524d633e862128ad225e4de8b1716962d54a848a5690cf19642dc8a1c90af17c46a6484788be28e23a5c6550cb606ac44d4613abea200a2dfc5a122fa43b431445b988b218421fcc4a10c1d0e662d08612871b166c55391d086db07cc59f43358be22d8a061c26100110056061801506da0cd460381a1a472437c02582fa81870cd40614167902e339a061c015018608e4a068502818700541b6866305f6215c02586550cb23cda00ac0c30bb6030caa380c32a821a1419a82c1002a059c0d0832306da1b5c00583e10cc608843c3858522262cc20d0c36d058243720b3c0c3066a1a14160954106da437410d83228187030c0f580c3002a1b5c19a836d126a059c1f081af242a068417a865b0caa0b1c16296390dae0cd4280836d03e627cc216838c834300540b389350186015c1b683350dae0f840d792150a0207cc0f2870d03420e36300898c83431a040d04167926a0e3419a801506da0bd460382ab01860b1c4f98399078e059c0f9823304361674a0f919d0dae0fe403685b887f314041a283f9081e14b478e858b0a9e26221fcc59f0a6a13c4a0c8e6f1ff2268c78184410e963dca1ccc6550cb61b5c1b683db035e037490a842b2c710e36061801503e60e34036840e871b0cd400a893501860fe41e38233055607cc28085bf00da31241c6859f234a0e643f2cff9235639ba2dfc015066a24d406183f906da08cc60381f300da14041a291130b73558c25f849d232626221fcc23305560db400a833503e6015c36b850107b606bc09e802d022210543d2834523ae0e663ef91128187005419a8399055a030a1ccc89710ae195432d836d05f61b5c1f085bf233e0686174963881870cd400a80c306da43bc0a194bf0556301c44b8857058a196432a865b05f6198c0368f37003a16e40d0912510cd030e155833506da0bec8778857058a531400a8c07112e196432a865b0dae0f6c8cf81af2c720374217841908564fd43094015866a0db4281867712be0054aa082c107f1005628186d5002a0db433191270a064654061433788b2498a061c3350a060db406183371f9e41240f2829a818740040f580c31e1d0cde19a85031c2200541b687e5149244ec1cb8399153a0cdc90b911913aa11e420c8846953b225c33b895f0daa0db4159823301ba0bec42b855f1d7a45bc9ad47e5912e19dc4af86d506da198c3f282c3283e43bc86e87a703e208cc3868f37066e0f642d090f7071a53523f2c67712be1b541b687e51f2e44ac5f8862907b208cc54e4f978cee257c1b683370466434454ec857153a1964a62860c9c234c3428145d9a4d6483a2e3c08f012a4e72174c663142a015c17481e5088e171c2ec824a942b09342e982428b7f0db48ab4015866a0db400a954105821a14281942707f34374a3641c98582085c86e91c8802b140c2df8e110daa0cd427484f10cee257c25d836d0cc64654986823303d607c42078419066e0f648bb90f7086200b41fc813d0586059c5f881b9002a072450a8f9726dd384619a84e90cee257c1b690ef05f649bc00e83cf1f421f9498684308b7f16fc19a8503097646540f5840f12e22cc2423c335108d16fe19a850306da0bec937801710ae196432d8a9d21de19dc9868e1105560acc1568261001244ec2df83990abe486e8b784fea433548429a5217a1ee0f841eb86d122491f9689290f70fc907260e48014a42b467ca8d8158a427171c2774ea98a163aa2749d2131d2610dc220908ca4274224747843b210d483e2cd8446a41b1a042cd8f4589de17a2792cfb1243e10dc76f8f24888f3d142238030a40b10649fa9310a3f7475475d4f259e4610dc79251f388ee106429a51e1805a10528ebc5850a693a4e74884331d2547469b48610a36712ec88951a98b9e090a50ac4af142941de8d48e72926b25042c6484797e225c40dc429b881e10541f881c7005a1684308829b04c204f4a0f45b9a36624d431083990aa2211a2dbc10b23e22a5496345b58b6a16dc2dc90768b6b409c2da9030a357110c8d551b3a98a4494927860c9c231b549868e10a35f205451a9262a35710dc7ff51a9a04e10ec81551a5902e3312004c0090c19462e0648ebaa30b0a6c130517d8c1a183c04a8766866f0db419b86d507c1458e02c8f36a2af215c1628e10a2a3038476d514d805a007409e513da4de0bea895c0c722551f86892810b0fc2130a895c0d703693c1e24c87469e0b00dc01a8002931b092c14e83d88a6b263429a4e119c220f62781cf03088211147824f039e0e110c7815113a22644ac222843f1d0144ae745844120d9301e36b8c069f173e2c89e497192e244aca228e86a293070476395baa27b3a2c83f843b20e944ee36a833706da1f947f783d901f6489a89cc5f3147544ce2fc9396a25750b42198e80a24b036c8d250dd85e60bd402b90dca23b016475b802d0279446687b9224a22741fc743844320d10c9619281f92093412417d51118cea0ce49994f599eb239ba886c29f0d89440e8e38beea1d30e0473e50e78c5a51c24c7c98f162124960fc82f9124a19649f6492583f2249417c85e70cb23b4a86cc40d115943361bb95aaa1833c4477750b983d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x498c75d90a9250e074c24e84a9048646842c544eb80b2011c1228595042a0b9c1b883690d4e1a8433183f10822118c4c491a10b1613ac8b149898f4e165493f919f0185091610a804706e20da4300840f048a0bdc8768eb68f0f0854023837106d2005488986010b3e091417b91770da50916023837106d2005432c82c50186031ca63908d07c60912369c3ab161a3534b0c9012842b011c331926b042a07940f882e5241d0856b088015008e0da417386d30b3649ac1b8866317e20bdc32d82b70caa0b1416388d1153a219c22d91ff08b60d142cd83ab161a26243c3821503a618344b985cf14b643140279081212628e4869898d02b2506252dc3ab20b51e1e586859b07561e1c0278243298e434c7f04787868a2c342cd926b0b660eac3c390330dce1e845fd4989868a2c342cd926b0756100c3c386e70102436c4c481d30c1a18542c28fad15b642ec52d49898806436c58683ab0b3649ac3d089890c191e8612782610f423eb454f8adb1522583453f4989a50e2e44122854f063213fc0a291ef1f5a26225f8d611002a011c1b4859b06e21a9c54e86c11d6e166c8eb9047042a074c8678bf0a08f475c8cf880697f71f548234a9dac22455a4afcc1d27c62fea403d0cf23ae090a173c807008e0b9c17281f103e60bc41b88369002a198c4af8a9d24ca3c9620a86510d812a765988af922ee0eac2f1810b22ca46cc6f790a901fa03e40bc8f2520c62b6430b8adc92bf0b940f881e50cc61762403c04705ce07cc89d45e3900e353223fc6a708fe11f408580f915290b9e17382f7058a196402386a70bc624141b88369002a219c8e691ab153a030c30694c712bd4736373804f010246ca5f8d0810c19262656d86f114fd1e1e22d845500ba02848e689891d260374a638a1485cf46ac02382e70bc60dc41b480150cc6140c8ca86770f0e1a9c8eb914d29f61e9c1ad91d117e1475e373961908fd2fc61748bf12435474635389050cae1c340618051018e46ce353954b08fd46ae02386a12222140a867d17f056a03fc23f45e3808e0dc42f190ce8b7f16fc3b350cfa19e0bdc16382c50cb2195432d804706d20dc433191a5167d46a63008fcea34b4bc42fd881524fe1774061804f233f531c1215157808e44ee1b88b3ea19f12ec00a804706d20eac1b8913b22ae45dc8cf8595102a016420893fd07e2433a8cfc3450c02103c6a65177883229241fd842b1d75455e02383711dde2cfa89dc04706e20da400a8af8a24b1dcc290508da50e52941224a9da1524a1c54e829f04851b4e3699110a02f036c80b44d189a248ea708cca71efe32926a6ce111a9a421c21f908c9c23423c7089090a22707cc40a50ed8b421b0636085b8a19f3aec06d80c2a153031c0648628a137087c7c5480784723a4a183c66f0d620c1c4034305a9760c1461550939d2a424421d908e8803196432d8607080218a2844c6010b3e424a840d1a904994126024909a9ff3198c72e4c2b985652641bc837b17d93f3e1269081049116fe04980cd0b7d3f2e30891850c153e5e8548cc48bbb177440a4f678b0e15fc13e4f0390ae353a729c4e1169d2fc617485631ca6036c54e42e981ae031454e404785d20684040913d03d60ba40d08081227a07cc0f280f901062fc40234e118866422a6a6c439086a4222624cb9526592fc659f829b21b526362fb8a3c85d3011c28082e885eb24bc59f42e985d20b0ca0f90ef03e207cc0f2892f12820054331813d02224cb490780d714720bd22dbcbcb192630541bd8cee85d30ba400b8025002a0eac06580c1036604f42db42f58c0227a2174c0470cc60ba49568325002a0eac5868fe085d3011c174866325590ba602382e905f607cc17a8b3f103714b47e542f585d20bd416382fb03ca07c401881f3008e00543318345131a0a6c40d498d85ea195432d82fb07565064006898d23fe219c8bb8fad134526362a192b907ee13fa40dc93d09e2056406280a71c4a2632174c663008e0ba436990c305d2178e8ca8b3e85d30ba40f9904910290ba688e8345167e011c29686631c4a25c423f847722fe0ba420c45dd946a2342023c015036e011c0608941107a0684b0485b7a71e023c0489419001a3eb440d411381b63d9a023c113125e07ac143865b0caa196416185e324de412400e805104ee09e412b82af002a0eac0db8503008e31242db8d4d0bba2fc26a6d0d5252a13fa2eec479083225c22dbd1110b6e1772624c503097631244b88d4d0bfa0f3c1a74d4da36631261d58bf0808f00548b7810b09e206dc02345e38342020c1b6c0f704f1044e08981f106da219c17a90dd03e6079414d80150cc604f408a8111114a00b40db85030cee483c2f183ab149213fc8678e5324723122433c2c3143a1b04433436d86da044a2f1d32d01b2533c2f14a4988624fd420c80db03ad290e2d080c29473035c06282b4931b0eac79280bf1d25044e82482fb24de012c00e801521de0bcc16286590caa196c08981b7131a031c06280c904c2056451c835b148610c425d83ab1891290e25d8015036e005487783ab0a0617f4124860d12e6312251cc5630c1a140c27f862912e617f4124498d836e28e41ad8a49131a12ec1d5850314862a7406d8431189325c45f8c7111fc12a7615a95b094872e442fe947f148609324c6c0d701b2156415a898d09fd) (ReplayFast.packedGroup 6 0x1761ae81a306c500860238339035a167c300801505aa099402e8083047608d4114800707560b940b3804f22ee2be486f908f20323c0482a90372152070476380212111059e1d58af920323d747809055206e422c02281c103ba1d243828e1480bb00540238339035a09940b3859f0c02178c331805d04ea07ac1b8800705f20eac32c828f161a3894849428f8832490c3054275802a011c19c81ad04ca059c02e85e304ea07c414780470bc60bac180428fa3f209d417082eb02ce167c3008663051e1f6c3e693a3014e14b435480c5019215dc9968ebb127a5172147c3ab15f2424a13ac1670b3e180400383ab15f245dc84985851fe101761328047067206b42cf8601002a01740f58371000e0be41d58659161a0b9c13a841909323aea02ec05d04ca011c19c81ad0c02178c00a82df0f36459425b801d03e210c400383ab051d0b7e3008b3f0a5a47ca02ec1ad008e0ce400a82df04ca011c19c81ad0c02178c00a866305da07ac1b8805d05f24e6413c82770bce19641548e2508020d3c29a42ed8cc60bb41b48a9c85db18041d59177051f2c3417342759d2a422c220909084cb011c19c81ad002a0b8c17682650096437c06280c905be44742cf860104ea31243694275a29a10c2132c04705da0b8c19c81ad0c02178c00a8265044642ac13a80512bc20b7c05380af22ca42a429691f30f9a183a13ad0ab0c02198c13a82df223a42ac53f828f243226241ae8af905cd0a3e8a687a70862036c10c4265808e0b8c1778339035a167c30085e3002a091c147917f00a2099415495e5206a002429683450b424474a7d86d2851f011c19c81ad0c020bbc12382ed05c6178c00a828f0c5e3d9c30083ab0b3e2c347f8428f8c02198c16f911d051d0b7e40b85b7192633bc36c8cea851f29fc1478e2524310a3e14780c929b610c2147c419250e0ad406d828f073210c20d6c047035a08a411a823b0482178c19c801501060b7c172c37104f10b7e33182df000e0d2c32d86550bea187cab685b307562c3460082e506890d2e331920c85cb17dc5b242df8106198c02582e305da437c0628c490f0e198c54e41f781fe4a84a0882b4835b06b400a857d0756011c19c86e1161a07dc2f186630b360b7c172840f08de46242318611049e0d2c0f5837104f20be42c082a30cb60b1c3d68fad15262a0c3c58aa28697166c7e5838d05110b960d680150afa0eac02383390dc2339c58681f705ce10b45b281eb24d6179c378805c85bf06b400a804706721b84673857d161a0eac0fb85e30696196c32a82c705be0b845b2926b05ca160c50e884717f5160e00e80551d9a09dc13c82232d410b961738a3d09e23d9c1728536869706b4464834a835b198c00a80470672178c0fb86e10afa0bbc17182ed03590d2e02383390dc22d920d6cce707562c3488e868105ce10bc2cd834b1e6e197402884cf09ea13dc6388b650b0209e413b81ad01fe276a2bec04706721b842be800703d62d922bec04706721b842f186630f422d942c1857d26051e8602382c3223a0ce43708ce703ee198c2cd834a8dc3005402381f717961e841d58b0d0dc2103c2f1852d0cc61ec416f86a90b0e398a3d8c681081e166c331900724ca0dc400d8fcb08c613bc2fb90928f431e8402381f717e11b863d08015008e2f2c0fb85e30cc6353458687b10cb60b1417080150756011c58682e7085a1a042cd8973044651fc14a86e11d1e0ad2370c0c101e20174370497385ce166c12389730c1a074c747cf671cc717dc7f847b187561ec41734d4d808e2fc633182c3000e087490647a18cc6011c0fb80151796166c171911d05da178c712834b89de14d20fbc015008e0ce411b8bf1045608f42f1866303ee0d2c16f8e25002a011c19c85e3046e08ac5f8823d03ee001c1a28b0d07561e84749840f12c62fee51e8d271a7231fca848ada8f43011c00a83390bc608dc1158bf1047a07dc1a582df0b9a10b416382c527e600c43d0805514b51e8602e8b650de30294685434b85f20dc45b241f78d02001c1a28b0d0756198c2cd8bfb0cb60adc16382df03ee42fc1a5840f1d2615d4ab192bc869714b4354857709fe05143788c3a83ef001c5868bfb0bde173427484f1085e10b49f98a1d27e60b1415b868f0fde1df400383ab161a198c3d08b3f2b3a095c7b381f7049e03740d681610696318a3d0c2b70b362c341d58963258e18348ff824f1a9a4fbc13c87a09a9b1a3c3f7877d14fe02941a18b1697f7166c00386810cc6197490984cf217e55c25f8c047046e08f42f1801506720bb41718663223a2fc41d58345161a484c7128e9297e30bb417189410f4e44743318099241e014454ecb3f14ff14b48214a5b84f22d924c4d47d202e12fa2f1c0470672140a173c2e7202513ae9578fce85cf0b9c747843d210d0b9e22184351d210b967f684431cc5091659f88a5112d0856a6382b4808f0b9c28082e5008e0da410a834503e60912172c047042a0dc4172919516610b960238369042a444c1a24215802a011c1b484eb06e208548bb866303e607c4172878705ce14041d58af90c02167c2f14787a4ca3c9420745e38bc6404c07c923889d713ac28082e689d71e1c122c04706e20da433182450b2a13ac17b865b0caa0b1416391a489d709142ca821505ce011c1b883690d4e1a8400a84eb2622)) (q (ReplayFast.packedGroup 6 0x45419c8d0a858f444c195802106720d120d6c01d0036188c3108261035906860bc81a3034a1b1a08ac1150bb600840d0861b0d0e0d2a0d0c663022a176c0108371034242f43dd41dda27a012c8d4414388be050a0d0c1150bb607ac1b881dd058e0abc17982c505f206847e742c783ba04542ed837103d609e482495e083bb04540f582c703ba579c028862e83bb04541b881eb058e0b8c0ee85db0042198c200834f055e1ba413b8cfd099e155c81c86090c0a3b0c76042f98d0e077430042c7822a07ac1b882f9058e001c0ee85db0042005418c8401069e08ec34381b719fa0e64684835a88031a1c300439982b246d4910869f2b150c6632a865b0d0e1b3c8c9928b0a9a21ec49a91b509fe03142e484310632167c00e90df06b714dc50b434f822a176c1b881eb04f23ed4af041dd822a176c9cc802106e207ac331911325e216540ee89250816103450e892f047a23e423a846b069e3cda0a1c4490aba1a7c36381430a4d07760bd81dc869f4c4435a930483bb04540f580150bb64bc48898021050e08f4af0825706e223e4003868702e74b4c06283a92516140a08ac17303e60454195931b0cc6444c2ca868522c506fe0f9832b263605eea909112822b05cc0f986630042221c88992f10b2a0d3c205840d143a05ec87780070456387c0188115207105ee0b9888722260d3c205840d143a07cc2ca80210cc605ec17b867d22c505ee0b9888722260d3c205840d143a07cc978859500421a1c331822b2072134c0ee824f0a06464c30a8607002a05cc889840d110e102c50e86630b2a008481c84d305da06fc0f9867d1e6e0be435386a119fe05ec26392f10bde100c355868705aa140c271868f0aca1c543f787f5018a062c2e487b30dda029c03984ab09b60e641ad8ed8873329e4545960d15310d6e1ad80d50c790d6e001804303c21d143e28ee71dc63b54285853a869f05cc0f99113069e5484003434f82e6444c0108687068b198c1a2834ba326140a1a2d3fd0b2a188c310826124c60ff48ea90390d66140a19ac0590b2a221c9fe91090e1a1772182c67d0cc60bdc17d865b0d421b6c468893523a90c0641e877305d50bbe0f881e50582005433186850c260c8c18f85a102aa20f44f942e185820c8c8f282e085db1d9c360803085d73f54a72852084a745f4049876704a600c2170c2c1063e005498d90ef23ba083a13ac67f074a084c18f420f864613641214173841e0b0413a801502e60b84341821723920c7c86e81a70b3620f41b494b111de2e4430642e1802a083c1fa82c104ea2c941708369283e417c088892d06bd0b8600a8173041e0fd4592868f0fda42dc170417384ea083c0b9889719fe2cfa0b9c36920ae4b8c0b9905e85cf12a475d42e1962e2d9ca448b62841f00541074275802a0cac107c20f164a2c5c7fa8b04841f198c0108369041e42f459f420f841e09d487781f105860da41ba835f172a507a107c2c306d209d41ba835f127a00540db802105c2001c11a8237041e26f419a853685c3048c5ca805900a22cfc6f78b05169622f45aa427584ea2d749f18635003d09d600a8b24841f08dc10e91c280270d8c02e801283bb16540ec91ae804300540ee8021008e07cc978823d0672083ca5d8275190a330462082bf16da5784127877b068509d600a80470672077410780212c22444c0f992f1047a100c17094bb0b2a198c13a837111f24bec988861521524b4c492812322c61994358880510161df43d9879309c231b48908c2884eb09d45b442e1a976165465f8e7d100a1ecc64e8ca70e5e32c416fd2c108b63aea107c2df041e005402380212c2230fc0f992f10bde1a2c3fc87930fde1ecc3be81dd047a221c2ca911305c20dc447c95e125f6015412793111d76525485480d909524b4c36489a1081628747af949c85c32bdc1dd42df841e00540238339004258440f992f103ba08f488982df25e217bc2ca82eb05ce0dc417088f885d74bc42f78887081a102c2f382e795f24f8a16fcc3f25e217bc34587f90f26100c091830520420eb2107c0150042584461f81f325e217bc34587ef0f66083c50382df154a04a465442df802a444c20184e11951083e00a8047004258440f992f103ba444c11e820f187e4bc42f7868b0fda42dc173837105bd0b9e2ca82df11f22494170d2fb23164b4a107c015008e0ce40109611187e07cc97885ef0d161fb485b81dd041e444a16fcaf92b05083e97885ef0246100ca90830506b639f45508e11195e3134501899518090776010911303e6001c00a83690b2a0b0c0ee820f25e217bcb08804706720b7c5b68015008e0ce401096112226083c0f9800706d2165416181dd25e217bc16f82e10246100c5b48b0928b620143d98e5285c3005402383390042584488981f325e217bc107800706d2165416181dd16520b7e02c8887187e1a2c3fc879305be2cac170803108162d12170c2c306d2044497b835e85bf30fc34587ed216e01641618369110e0b7c17083ad1f460dd41af811115fa102c01842e1987e0b7c34587f90f26016416183690c2a4c4451a811106be0dd481042df80b20b0c1b4888705be0eb41ba835f0222453401842df8c2e2c9a13acb0906f61b62132c5310c2a264a107c2c3002a07ac12d8099055240d20eece1f04be083c0b341ad88c218420b3c35d0762) (q (ReplayFast.packedGroup 6 0xa3c435807503924bc4129827704f208f411f87bb075652fc95c92bf256e181ca0c800d20463d24831905d0b7a1d4a129c055015242a41294261a2124ff42088773108d091640a812d040a001c884859500ea06fc16981c925e2198477791fb01924b4c13c823d047e0eac2798ac5016600347f041c9902a04b40e48205abce015431741c98cc216540e4881527fa001c88482d302ed0726096881505f2096c003812d102a0be412c84030b2a0794330910905a619f481c8075252e131c02a868f04f21fbc3fc82a30f661e4c26d83bf192d04b697885fb102a100c2ca81e5025a0724130824483930724096c12d0caa196c00388150806165444381e50cc20814205840d13e2234422d868f0fde1fe43d9879304ea2bfc4c78b2084eb1cbc5898a53054e2bb2102c1e50d1e1fdc3e58815025a100c13a86b3040909d634787ef0f662ce43978b3a841f293457d884b15cd04b640a84030b2a07940968245041e09862958260848b51e43f690b70fde1ecc122872f16462c045ab945b16b50916a3c87ed216e0912130c45b28623aec8548255893a01ca122caff16422d34a2d8b50841f04b40e4c1e5041d04b63dd8007039209147b4837303ca1a3c3f787b3067e165440a840d08163da4367840325e2221c00386610cfa40e4945812d14da131c785837507460d345068e1f044e4f8c79e88b909b62e62122c687067907260f280070d0e1a3c3f7876b25160dd44af8b3915d251344da41ad902a16549fe91090392188c0d68261235d083ea3c87ed216e083a06ac1c101a9083e5a08b45163e516c57e4205967a3fdc59641f38ff21e4c3f7877d186631dc8908cb283e31b5c72e41eb8e5e0e041bd84db188e131c98f41e58bde4bc20eec1951c390726784931104c2036c8ea41bf84b217020d4c6e708fd05ce36286c709c6175a0a9c61b1e11051e443813c828710649fa860e827b188c31080dc822b1b441cb8626808f116c9954021a2be4da2003c007008e0ce488886a10d9a07240104047808e0cac1608007042e0454340831f002a04f4049809511b620f209ec0070582198c00a86810656085c8e4933702aa176c7ef82550d421a9c1708681042e083c8e4815704ea189406e90d301fe3c742814115800e011c160832b0cc64c6c0f281f10bb1011e023850282231b3c30d959d00d2101412b82c6808f001c9f08020800f001c0238111065a198c33b82c312820ce487781e5283e07c4386865d0dfa0da48ca8143037e2e541108363237e182488e82048223198c02380070cee0b0c4a0833921de0794a0f81f10e1a197437e8501232a050c00a802128661b340dc823913b238c40888375164a25c4255801f16b9011e0a3811500420b0402380070cee0ce40df82130bb600540f8813d09a6054a0a3c007232a011c08a80210582176c33b8339037e084c00a9579028e225a023c047022b001c08a85db0286465467f8896822b001c0b99195022a07ac0f8813d172a134c1224115800e0ce40b986cd229a465488e8501037250cc08a837104fa41ec17b823f23e20f3c4b84115800e0ce40b987a70cee1b34171914d232a447400a85010372292408a804b05d2090c38a831312e104560a180070672140400a913d0d4e0454063880682e7001c19c85010286198c14381730582450c98d86a70db6108c0f281f1120a0c04176417382e607c40f2800706720a1c36686770a0246540a180150cc643b467f829b0342171c4f9886709a606a481c4173800e0ce4143919505f61b6c44b4115814e46ca009ca0d21c9001e0b98369000e13342ed82ee800f00840b982c306d2050c08a81eb000e33fc12d801282ef133c81c411185860da467f80130f4a04440bb8b95299e4574ac5805925ba1a7c303847c822b04545b2802102e60da40a18f690a0505ce0b980210656176c0a181150d0a07cc5b241538d0a04f40878321075e06ac8bb9492808f008434282c10656198c98d804703ca07c430986570b7e31440bc81532c4a53da0b9c2eb02e60dc449782c5050e07ac2ed831903b90c06628880282e704545b2817305d619fc0f9814285ef1e9c33e80150d3e1a9c1718fa50d8a44f41d482930096090a0b9c015028604540b941f383e6198c8898595110e102c2068f3705ee196450e82f5881a16ba175c66305d60dc40a190bd0a050bc615190f485df04545b242eb82860cac08a801502e7140c296922f16122c6452c8b4f165226fc5ac83771329050e0a182c302e60bd48774147899e1a9c17592212641011e02391430d4e4e4498d81f103ca1a1416080150cc60bbc0a3821302aa0c0499041bf808e0b04170832305e243720a1c1730286011c2ed8b3f02e6050c0df8046860b030c06d91fa82f7084410980c2828705cc00a83050bb60dc4497828702f6155c32d867d245e1a7c49a86c70e2a050c218874a82f70c1419a817b0a021b34297827c866b05cc18c430582e62cfc33e866303e61654889833506090d2e25186c2868b12bc55b43258c22182c311936886330dc419242f99e9e0fc493142f583e60bd20d4c1a902420bce276871485cb3b7c79142e384320a7488641738672045468581730d250b1e2a983a882f70454685417386720454685823702f608f4af0825705ca02641958021067200540b9911282f70b8c0bd8237000e0ce4163860085c7) (ReplayFast.packedGroup 6 0x10f47324461803247821ffc3ff08c11f8e300859f1fd5124e24a849320e51f7e7a98f3e8f9b09fc3e647dda3e2297a3edc49d0c511f3676394648eb3414480a875920891f1634f938a8f630f54685438585fa41848228f55070a3efa2f6c7df0bd91246813849120591e9e300859f20c24144a3d908320fe3a2c14080e703a6065c2438061208a022c8b047a587ea0eb23a9ca270c2e1d4a359c6d50d651e8631f95388f3717e434d478791523eca3bdc661081610342d28c988ecf538401881fb13d50d161a28aaa8b33166485c474b8a6644c443747218a56400235ac72112f9084610886b48e8b078c3a2421183de24a410887458cc216540958ed31df51c86897886e8d271a1434946fd8cc2165476982448db7127475d46b586de395460392d302551a0e34787ef0ed61ecc59c8ae92c5e3db230fc61f1339172616685c88597165436d881483b314045a1868303ab14b433087230baa1a1436b85951de207540bd90ed0dfa3aec35a8f1105964e0c09281d914d2090c87884630e420b1239bc59500111cce295845b240d15de09992fd0aed1c3620192828e134c9498846fda1da00c4788840d10291a0e2fd85932686085ca7184a7058e1ad453442c7842e164c34186610bf645e4a718a87058d1bc62ca94308ddb44e4507410d8cf217e471c810d0b26197c10b940522f20fbc78846e98b5616b402d88028dc32ea42998cd48db74ff406146d3881610344fc447b946a11ea365d11703111b26695813315bd1b065a7813314b10b0e1b782c28d7b552c25d46b58726055c18e46b392aa15fc80046ad82c62f42349c2cd29f102de1f480b684ab032422a825503ad19960ab819f084a4c8a31ed17900610f4e164838906ce0f4a302c62903ae11840178a4283c70b2c0f144b7855a2d92050cb9128bd020604080a1020107560648455096e01ca092c2cb042207440ea81248bcf0b2497745e3a1524a1a101c2c9073e4bba0f1c1e304051776987845b05cd176e10b91c880af015c0fe45d7859206fa2e4c4d31741171e3b9930e8053005c014841529fd09a6134847c88a714b4a7e845301b916fe1c488388b73013c20a45b7a8fa277a0e6c1fd039a492a173c2e70c15116622c80308b43477c8cd45838bd604bc4d84581a2e20f6a2bed0a91d910d2e28d834a8aef058c9c943a186d6096c2ae84db06b60b44407413d86d6096c31780a501460d6c04789f1148e01741d0813d08aa183a2aec36b04b60264317835b011e02944f88a47202e03c2132cfa304ca254a0b3c25b02cd15468ba8ae68a8b14b444893cd0c9e192c29a453d871e0c1229dc6d7126a1f8a29bc615124d077eabf81df27810cd622d820b111e195c19a453584b64bbc28682b1143d141e633884b1519136e12d89270c3e059a26ccab91776306c3c48a1689a325bc3fc44498d9e1122266c07506e5112672f867f027a1b0c39b85511c9510b697791450131108e282858882230a2c08844058a620dd43654401849e3e521eac007001a0be45dd439995ba30ec33582b92a1628fa17dc2fb001a343217dc399055a001c0068bbb01320bea1d4c00717750e8e7bc8fa68733003459f437185660aac8fa80dc86d32f0c8948c2486c7197c268435f8d4e413a1adc5a10b710d4636b83d4869f001cac44339800e491a19ac84910590cb606d8732865704cc4e2431981220d42078c0f10a890c1612d86f710890c0630d840485f7199c50b8c632a1a2ae217ccab9228233d217bc3750c2a3152177d5ed07fd07ce04880950a450036777800c83bf185446341bf8422387a006c6870a060034778881503be081403a81f303be079434787ef0efa1ecc0df41f3a57252fc267841922a605d20dfc007102a081420185950b8206fc175824f03e50986342852924420982175c4e10e5e14f41db899e85d33dec1af41df800e205420181e50d1e1fbc3d981de85c3036c88742c78bf64eda162c4e30b1509862948922826b1a1c09a8502835b05ec12141358dae20540068135055a0cbc1b78279225a0f8209ac6610b2a2054443800d1dde0cbc88482c504c20e5409a81ac84c34ff4197817b060a030c13082ab009e090a162c6d70e46456428381af2af90b0e1ca867f0fb901be037957a8583001c574429b82664f2c71d8688850f155ca0042758266513c42541f399e231847ed8ab4837f2ed43978bb6801b1a1c2818007037e02f40068f9f055a3c3c330836f03e21b5c2ca881504b60154969912d25f6104406483dd2622557435e91fa83d7406c42541df9672293c2658ae8837f001c574812d949e26d43c48afc807f0e3c1b386d10b2a4ddc38b83dc801b3bbc40a800d025a100c978859503ca06fc61f86890fde1df43d9827d04a60eac03a85c1049e42ac0f5803f08d64c4430a90bb04e900fe13c823d047e403477990231cfe00fc0e081de83d7165440a812d04a61fb485b87ef0f6600342018007185602fc39784cb03e607ac5bb427d88b650c4295820b1d7612a406c89a084eb07cc3979494837f165440a800d1dde0a3c205812d1da6221c33082450cfa01d472085c1037e095c0188ac309a613fc08c903884a70dac12d85c0848b116ca18820904b200c43b992d5261e047435641df83be1c243eb41c9abae49f2006c007025a20549fe8661048a133c2ca820522120b4c32e868124fe)))) (q (q (ReplayFast.packedGroup 6 0x407a18cc2f120ee03d47e642fb9c2a08e480442f181fa3f32176c4ed1f210b2e739902b20ee11048659024858f363c35442c5a5e2116c19642b1800e2f0a14fc1ef001909760ed81e4843739e478889ea8427081c2ca820904b24c7c2068772842319e432f8e390b261b4c267865c83fb07bc97885ff0cc2140c03a90c2828f051c3144169aa3e1da488d91a725be20fc97641319a962da40988c8302d2262c0fe88971a1d06263c98743077e0bc40c441fd9a962da40988c8313160cdc68741d9a98e3b2a0a4c6ef2302183a098c131000e2f8c56f81d925da058c69e8b690292354419f898b1a96343c22b86fc83b3001c5f1877f222a1b2487f413182d232fc0038be3049e076456f81311a1e05840b18acd1a7907661a0800717c62b7c5b78d2a8293052416a8169197e0de45f18adf0ade29020b4c1691a1d07561b792ef04b6315444786f706b619541b082b10946298c868831882d307540b48c8316d2262c6a585951da64bbc12d835b13e1075e1b7825b18aa223c37b8e49094642a48688eca83ab05a46418b6907160e3c6a5825b0e6d05a656f8b691a9619841b78169000e1b445f18d0f0b2a449c69e8d2b02c60b6c19592ed03b6093c0e9c5c1102905a66a88adf16d2352c1b78169187a343c2ca827d1a7a1f3c4168d4882fb049c36593b882d3023c6a54149800e2f8a09bcac1184a1e245e14101a4d62e42061c29f21560022050ccc9175604cc5544065a1ce0192049c6570cb20482047c0271c26140a040c50b02d1009e1978007004e0e4c047850101020acc53480a1027e024c0138393011e02041598a6901420cbc15683c107220e5436b80ad03b2402c39b936b05f50206047802707220e5419780ad010216541638211001207549b482ca8103001c197808f027e14040138393072202041b78c0701ba024c050c685014102060478685004e0e4c1c8808101ba030c050c59b042e0282061c32f000e140409f8093a7ae074a040c007065e023c09f86850a02009c1c98391072a1b5c05680c9180e06c435286a70186162c162854309d204940bc85c9010218143d8859b042e024ca71408181020bb2061c0c90d0a14040038a0d01f2030c12182170fc5030e35282670186492c1fe83388187006400e8175297e1814387838c812708e443c8100811f009c00380ad002e0094443813b011e4ef4056802707220e54049408f811e02441ca832f22e62fcc43b4093819e0254049926d03ad009e698832f0d0a009c09b817d035e030c80184252c72084c24f80dc818705f40d7832f0dae4bac01381370baa1a1405680c307b20aac534849f08aa128c4ce814907aa07f20a4c21b26d6052400441fd800e0cbc09f85010dae4bac0ec8edd03a718040e940c3815a0cbc36b8d3125d61754013813702fa1a941e880c304261a14278947b0c3e17bc19780070dae4bac01385010c0207540ec813503b61a0a061c007027e1a1428091b1093e128c4ce84e7024a55b40618f092c5e0fac0e9c59f1ea905f619786d725d6009c09b85d51a620f6c1eb86a50d4e0aac0be8157152a0374250835082fb0cbc056900329da412c0bd4027800e009c19786d725d6221c00b81fd0a0222441ea8982826f1a1419786d725d602b409b865b0c9e19644684137800e0cbc09f86d725d64ae42ea86850a0234c405683b526420c7c0be8157042e084c0e980dd24c6152c09b83d707be075c12a87db0e721e9c300859f111648e43ac4137842e140400382270b3e3d542f0837f070902b61978427015a1a1495c8b7c815b0d9c16496051262109c1978cb722b20e2405683df026e182ca7684ed0c1104de19783d7033242a40da40ad87a657048ac8389015a04dc5a188c91ef6400c113821b25e22d9209bd5c107a602b41b382c92c0a24c42138cb712ea4c445b240ad8b7e0acc213832f06ce0b24b028931196e4b9412e95c122b20e241fa879b299e25d44e38a69094a106c28b8073015a0bec10d8231046640bc7c58e8b210a41d409b8efc8f370fd419791590712420c119822707aa0c744648f7a8b7f0cbc2df91592a0e1e6a464c427065e0d9c1649605126232dc295860905bd1e6e29882b3084e0cbc1b382c92c0a24c465b92e504ba57041c483d307b61a7c304860b0fb601cc17d8b428c13195c328851f16f9109e164832f07124c84213869d25ca18241649159279e3dea2dfc21b0b7d109e1c48367065e0f6c8ac83d9059258140cc8a6908ba3dec21345bf8d0a16fa35cc67d1f4114d633086b889b73e6487f43378b2a3b4c330836b066a096c97a820b066e291c4f895d9262e14d487e84db216a29ca129c6750f3508162ca825b102a094c1048204918f076c978430586d60c1245ec12f040222a63b587b305b2191492a4897840620e243dc6cd0e0d21ae1ba85e690cf0dac12d9052909307ec0f48030908f3c1403c41cf839e3afa422cf0500ed069e33986cd09da069c7f7483d9d0a3a242858e4e8feb1fd421a84431ccd14f61b586d10a79208698b865904150b6e15d816305b60cac225882106910cb6931832d26d10b6e099816305b63cc496f483986d6198419a85950de6096c769835b148e27c4150931721fa059c85a9482905b1b5c80542f38256102c05e85950dfa09f20d3c1a705e5077e3f787ed0f7a42dc0ef4807833a067c7f747f59fe6) (ReplayFast.packedGroup 6 0x23400880ed0c8e570c0a5814d2b5e062c17e902d1f6e408c04889cf0b6a40bc11c9009008611343d586df038640744ef91c506b2156c0bc404d801e40a41f4848b0a7d01167c89027001e40a41a08f35002239cc01b8045009a54c2022c3411e6a3e44082800f2052409c1f4848b002241dc022902d0296025e259871c809b1e7c3d190f30dfe02c43234049a05a011607692aa802f1294926400f9f9a03b400b8eed001e125c23381bc801f003c815404181ae40ac73980e900c203b402090230326092c0f089db267a4072007c00f204a004402486f52a4601147394049801e40943cc871b0e26409c27480252059011600b80831dd9005e007902506823cd40228017204e0124815803d01ca1c4c242843302fe465c7db87af06ca1142024c497021d005e00b80e5031e40aa00bc0ed09e23e44274902d093e0d0479a804d02fe005c7db902b090e026a022c097010e003c81283411e6a00440768e7301c201140bf8fb70092127c1fb84e909e2227c8168f9104f60094082819521e61e7437d849522da40c41e7902e809339cc007902506823cd40089027273e211c37a87990e3649a405d84910c8e0bb2022ce7301c20d0479a800f204a0114008804d273e0122026c3411e6a003c81280450099003e0d9800f1dd906ce02a80ed28c5029e00c82d1262e029a0c7cfcd093e043e2c2922480ff484403c403da05603941a08f35007a004403f94411ce501fe03f902b204a063c219810e831f40ac81283411e6a00f40c7810f821e409a0c7cd550e0a1e5c1f28406821f03941a08f35007a0136274902d004a391c38e402586823cd400884f12b923e42007c3411e6a0044076800f004a13a4278902d1f22065432390f30df646dc0c7400f801e40ac23181b2801f003c03f8e72801f3f34813810f01ca00441a08f35007a01e424286f50f32108400781b51f22409c24280ed009906d60088e2721e602541a08f3501da56bc0a58fcd204640b428d89cf05260cac818410f895603b402f9076804b13a4076902d021e017c012410f893e03b408785890a0a06d424d902a836b0d0479a801101da121c2788f9103ba12c404d92d31dd9043e24f846308d640ac77680e5090e0bc404dc08706823cd400880ed020a06543ce827b113e3f32012ce7306823cd401b80111f6e06d4231846b2056043c77680e51f2205fc012809a836b10641f880ed0b1252fc92b8411081e40ac02d9557001a3e5a0d9c49701da12fa0ccc50b0ec1063e02f8e72821f13c483b407f81da017a024d1b701c24a22012d2c90299008e2f88a3c80233f3407680112056005e2c2810b036900467e680ed0022005c0118e7300921b9c2969105055a06da011c0171f9a03b4011857f0369008e00b80111f9a06740cd80231f2206dc0ad83df04d63cd200bc0ed1f9a009401180170365008e00880831f9a066c7c880111ce6056c2c38f350df246ec5f4813e802f00942b28017204e121400884ab1f9a03b46e181af00fe39cc83b80e900464fa402a84b5204a0c643d740239b8603b47e68025035e008a03fc0230dcd009600b902700ce00447e680ed036a06dc0c58199033e06741da8fb7205a408c04480252502428480f4025802e409c7e680ed036a066c7c881991f6e02240ce9023031643dc0db912b090a019c00884ab1b8639cc83b80e902b63cd48dd826b21f6407c319828120624664314919700fd005e0088083002212ac7e680ed1b8639cc01280171e6a1be402891bb021e1064236868100ea1aa42c381b70b360054ab7410f80a21be496b8477220a46749374017802e39ca020c979049500960088fcd01da370c02083ef0df246ec23a802301b20bec75b84e5027e1fcc486401181da004481280251f22017c739815b06a103ee07681b4809719f4363402589e23bb47e6819b01f645bc79a803d127a3edc0bf804b02b200940f0801901ca12ac076902700ce043c814942921be41da087cfcd033645bc79a803d127a3edc0bf8159020603b40879023031e38ac146901c821f066c0ac802505260f1c4bc8e17202e19f4367834a81f7012c07d810e809b066c026410f9e6a3f340cd80ed1b86461c0d9850100163b741fa902f04661fac1ea40fb80224094003810f29bd012e00890251f9a48ac00890250496090c2d48e730096001c7768fcd01da1ea479a815b1f22066c2789027090a013601a8e330aca06d2025c4ab01da51ec02f9077140a090a020cf35002f056c178401181da00442198441087e409c739902f21be08fc00e901f079e03ea008c0111ce60b2c77640119dda0dfc00b801d009a012c8048f35070a40bc0208fcd01da51ec0f0838b0e921e5c1a9801108110e2e0728fcd0e0a1ebc6aa84b502fe15942288fb6870b08fc80f8e150e0a465c3199031079e1c4c813437f81da437a0f0c489090e40c451b902c8023004409781e0838b03b402f902509e2409c04181c51dd90d4679a8341800e04fa18cd19724d10a3604386072062026c146874c85f7196432a916285e313c47c840ed818a031c0648fcd13aa3bb407a8e7301da0b2e2d087d681f718cc81840ed85e240ac076902f088a39cc07b863b203d03b618c82f12056032407d81510b9a4094165841901ee03b4814901f1dda0bec380879507cd03ee1a0901f01f63f321a0d03105e218cc815432b8c66)) (q (ReplayFast.packedGroup 6 0x16ec7b2427b9036330a02ec05d000e0baa02ec00700b905264ee948880bb2eb45d48b31198601741468c5880bb0ed449581b905920dac19a85e704b64c5c02e8149073609ec1ad8ce70cbe19e47bd8867216a13fc0158019241e050a175cbad1662330c1758c5903c20dac40d8ce685d72ea4146c379155a15bc50741e18592078413dcba907ea199c34587ed216e0dd41d68e7d0c2a33944938b3083c34bbc59841d78536011209ac1e115de0a345ec8bd503ae07bc09a41d783ae06cc146827b17ae07845ec82eb17aa2de457781fd0da24ecc5ed41d783c22f54577825b1f3d07560ea81d685d707840478bd485870cc416142cb855a3e7c0f79544852b39142f341e183c22f5c13dcaef017a2f520f0c1e117aa17c45ec92a915dd07862d98b9d03c22f6c1468bd917ca1fb43fc90b70f2609ec5bc8fa30c2a0a54a5c81b2852b2bbc3798bd484f716cc14681e117b22f943f690b704f50a3657792a917a909ee5ed8e7d15de0dd42f38ee882cf0dac0b3426b856e19720f0c1e117aa2ee41358bd915de19844618f8f0fde1ecc2ca8ed303be1504a6c426b95de2f545dc82618d9a07f20f0cbd517722bbc461889681230ccc086403d8c3619ec01e809083bf115c12241ddabda26ea0e2c5192bc5070e156836f22b20e2419783d907ae3c3c36b80ef063506f604e8204836b39e43b341b3808a315c0d98c7b0bee001c5c6829b151d06ce63c92a9162901ae34c8f5080d31b3c2a3806900d5063e2f98ad880d701ac2a386cf031d01ae2a3852900d506666b681939bfe10dc6fa418fa162098203cc3f500f2063c098812f0045063e1fa8d26831722e4530417f82c220820b4c00702a7272c0bf89d713a627344e493490fde1ecc4118153102a26ac179816882ff274c95489aa82d3100c175415383de26aa0a6d0c7247216c20a5c5b10b56165c7884137800e2ec208ac8ff10c5043ea6085ac820f165c2d7410582c605a2029c5b500a503ee3308eb281db1aa4327835c81cb2e4449340e18252049c5ba40d7919615c2048c6d10cc2186c08a80690cf6024205dc1ef040902c636881fc813b165410581e903f657a422f8030813713240ef405180a23fea048c153133a13d4ab6407f80fe0ea4003809100fe2f0c5f08667227e1fbc3fb87b30f964f5c8a384dd09c22f34263840312c602745ea409180fe001c5788bbb17860244101828b066a3e7404bcbcd27ae451a048c00700fe2e3c5dd8bc313a629aca848cff179901fe17c809700fe02c405d809080ff0b5403f809b012101fe04b80d71a52199c89f87f90f26288416a93d7026e17ac05682c903b610b403f40d785aa4f5c7bc40bb840604f40ed904113ce48fc61240b185aa026e9eb83ed0746220a04bc9bd247e2d2a048c9f5247e31aa03ec3f500f901fe5cf8ca3247e280203cd5cb17bd01260fd8534808b01145a492a91a39011668e8d2116920a7c690804518462d240038bc10092348c335894d00f22afc34587ef0fda468c3be90b703b608141098c691a26019e0b191bc809334840228c230cd62d240038bc11a3a19840248c6900ce2afc03c91a30d16076c3f7877d219a32841b790fb0a56344c0b192ed049e09dc236926280f32d240f781e480cf3474690829f169101265a481ef040a2d22022c0451a420fd40338ca100f231a403f86150102348c30d8d1f0cd233cc34587ef0f7a1df45a4894d05763474048824f05e62afc0248348812318540408d230cfe2d244a68d1d0cc21654931844b19e60d6c37e8ed3157e344c4fc81630cba131c289408186f21e9203fcd2100ce328403c8c6900fe348c0038bc11a3a19fc679931108963c2412785950cc22d244a686f1038e3b4c55f8d1313f2058c32e92ed098e447a03fc3f500f231a41bc807d8f4a472c3fc8793204101e65a482030bce348c1ba87a50c2a1bcc68e4067811e3472026c19d2b1d01260b18d12808b001c5e040418a5a0f5201ec6d1105d009640686b88023031c14a95c4801f00f473980451f9a03b400790250022110481580178932479a008c017205a0d0479a803d1ce600dc022801100fa009200bc4e90089003e1a08f35007a39cc01b80450022003c81580e909d240b48b58024801f01140768499097e03b402280671dda12640079029002e0544818848f06823cd423780411f2213e427b902d0a3e130c2b280491ef63eda024c10702fe0202020c0ed008a019c7768499001e40a400b81512062123c024803d1ce603841a08f35006e00440ca809b0c8e3edc38e817f1c8d005e01e8e73008a003c81483411e6a03b4020902b093201347c880671dda038400b902d091a0654012809b0e3a3edc398819880cf11c49b6404d89e20112020c04505e2004401e8e73205e11141a08f35006e03a403c86f50e3646b4255897f008a3f340768647029a06547db902d094a010444f403d809a3f3400783411e6a004491580831dda11e4003803d139604cc509404d808a3f342c290c8808b01148138fcd001e40a41a08f350022019c815804d21c639cc83b803701d201fa026c067205601142b281c500ce40ac0079029204e122c73990770099019e7e685851f9a01140cd80fa809b0d0479a8011006e03a48f68078808b003c814902707d2122c04b800f2052409c7c8804d07d2122c214804506823cd408280671f9a) (q (ReplayFast.packedGroup 6 0x1a443981850d9a19cc43688bd10310806108826505ee21fc003885b10a21df40348873030a1b343398200868f01a40038135024e210a17bc2f70112021c1a3800700d204d481e8044868f0844044808712b60d1c3c0874125fe10521a3c21110a2105217bc211030a022404592e90e76469c428834706ea0bda210c00711750bde17b8415800e234a17bd2e90e861f6413ec6e31fdd0996005808910ca001c17b88ae8423061432f800b04220994295833508b619dc267875f0e66047432e859512390996108800b12210846044808b082a4ba439d91a7264e42dc3558185010a106c19a82651206235c2ca821104f9106e47d81bd127d105620a8335037a21d220ac861080e1df43c694b885ef21443c0874105ee20aa209c501030910260ed8f2e880f002c044808b10c24c9c43241f983f2555a0c2c8a1030a02144a182f31301061643e8089010e25940c28089011a1cec88d92df12b1100629b86b6865322f441d430986f602240469309226a540a162c007115d0606044808b234e060448c896d264e24020c0d1a722360224046808b2612144c979890a80170604280800a84c704a40a9400b914206041b78959058a1e0400589090a8a250a005c36f03021b5c044808701160cfc4288347069223341ba82bf0cc623cc0f88329251e002c63883d9233a098c76b42c590fa060436b8089011a021c3a087c125fe4b7c4668ff912c906060c082c5061221340c082c50612259400388cd050e2562184c0070802101c41a84071176023404484090a22144c322863f0c86131c98485310daa197c33b895b26a21ae49d08fef11fa238c1ba85090eea0c240a284ff126a186c0ee8430881302243e1874305ee21b2203d307080e054c094885a880f023404492df0f7e1ed4983940b02662062200c087117e20ec4a3812f080224041e988e502fa21c2200d31910a10b160c0895d002a04d40228843050f04bc9834181850e10040c082c522d214ac4184181858a001c0448087080e45a429588690252060439f91150f6a137432282d9116d101e162800707a6021c45d88e302fa21b2162c007058a222439088fa858b022404382c5080e04d442d8153116604a47fb932f030d101e044808710a21e043a092ff080d0b1649c8721058a2272200c87d0802001c466440191422564044808725fe1cec8d3885112120cd44a142878112021c0038401119a0a1c48488510f021d0443e92ff12b11006003840111021c8445b44018802101e42a872110d110060448087080e061c200873e880f04cc44a8721127110063da9115010a44a416c864509ba238c161889487fb456c1eb43a9875204d20eec00703b90fce3568b9287d700bc2d1825907d50fb611e831e812b025422c43eb8c1a3e34308436d81060db486f43ad875a2aea1f3ccd902d22ec462e837d15610dfe33086d30b4e200a012c37f0cfa298c012862315850f9609f897f10ba3d521edd3d707b50f7e1ef804d0f890f6e6c486a8833f067cac743d1818e478a1e7c24f1c59015620a805504f10386ae880e114f204bc52e43c1899e42d21d6ca19177a34041be8c64875343fc0d943a39a4a349a011c02314750e56403918e8727201caaa438d9d7a5a1a1c5cf851cca056c791438980b60ce20ecc5950c1a1cdc85481d8870b001c5e2437f8192033c3108024858b165416285f905bd0d4e4fa8353255226ba19ec00706790d961fa868a84bb19ac12e435393ee001c0a98997228227ba12ed1150fe245d412e868a82d305a41a98a11133645045044363866e14f444b435d906606e21a9c05d255226ca1a8c38127cd04ee2ca83632409016602c8fd30276104c2d29490869700540a943318fea1f92196c56d225106f644381bc865704a435a431b87e6105218cc19d0cc90c0e2d185d6800b187400241738cf605ca17dc1330992058c53a89872c7506261b5818885ef049c0c142ed85920274385417b84f605ec02e41bf910e16541648661037e00340fa81e7100506fe4438595059219843428ef128463c440df8815081a29b20bdc17b05da3bc444385950592198434294231e2206fc102881514da10340068b3485db05ec16486610bfe1c1c35092af29a61654374417b85da04362ff92af066619e43308595110e4aa49789283021e04340bd832d07e218f2176c2ed126e2cdc3a28cc685db0bb417b82eb03de0be6b03874500190bde0f0808f0fde1dac17b8b0f06063bba17bcb0f166e0fd417b808116390bde30a86171e12100464842f187ea1a3a176cc5d156224cc6678b35198a04141798cd885d707bc0fe800c851b33bc559914119a109ee02e827b1e322bea13dcc1711ba17bc2ff8c1523961fbc3f6876b216e302c53b827b03b62bec102821317d6303c0828c0c84f729dc16e8133181907861fa91ca80bb01746478015175a09ec60881e119ce0f4c62c8ccb051a3e0c59882eb19850a3602e8c8f002a16ea0f0c27b18220a340f08c58851b2ea413d8c1107ea01746478015175a16ec7c9427b85fa205c673805d191e00545d6828d04f6316455685bb2c762cc4661816305d71c8466a428d97520e0462c827b80ba323c1b3828d05fa205c6738b31198609ec39086e119b90a3602e8c8f002a2eb45d4866f155a332c4258769166242dc8fb91370d5e0bdc62c405d80ba30440038bad1752) (ReplayFast.packedGroup 6 0x1dd4a9281ff076a1a1c1a7408780a21fbc005868f000e229c04580891e5e076c0f288ea810b01443f7800b010a472c044808b007a002c3338e3d00a21e3431891d8810b01443f7800b007a235c8e588051f461e34318947080a3001c0288207001602140ed8181010e027410181e112b5027604281db00a2021c00583d5007a0ed4046c13d0ab9021e04281db03021df445d885111f90216103800b010e1dac042808d117645d4471408d80a2081c3b5800b040607841b290af11a5021e04e877d0ed600f404480ae810b01440c0808704020212043c087011a02243de92df00a21dac1088185040645d44724085810a05f204ec26b06c90216043818100a21dac0428203013a0a1a043c1810e7a0b141228089010e09920bec18100a209740be827c848b0144100c20104890b1604680890f7a4b7c103876b001606144b6917503c223920c0c08d01121ef496f8051040e00f41da800b058a060412282ed042225b40f0855c85db0b14028813d048a0842162c2070016079434740af858a2a1442880ae858b22ac8ba88d684d71df43b58089011619041a482d7115506f60de870a840f1df40428051040e24e413588fd06c6253a135c8510841081e3f690b700a21ef439e8089011a021c96f820704d60914003818525fe21c2135c0890e7a021c0038265916e4bfc4344245866a001c12e88c4840f023404487bd25be01443be800b010a19842ca8007040e3b4c1008205042209740ef821311a5081e00388b71276214420d420183d207ec00385950cc202141b1821104fa115c1228773040e1b4c3ad85dc80a3225402880890e7a021c100418187aa002a0bec7bd0efa00f40428089011623140c286610b2a07ec0f482ed0ee622ac99388d3069219fc135403d80160604346800b02fa19ac33386690d6e00f405780071052234a057c007114d00f600586690d6e199c335817d007a02bc47a88d7071e186c40840af807a05f400586690d6e199c0568829121500f6044808b10a21e043e080af1e5e076c132800b0cce18fc01e817d011202344c28961274214c428a4265801619a413240af90a21e043e0800b0cd618fc01e8089011a144c472403d80160604162803d05ee060404284cf0d020c2405e8eef0bf6164c0fa88ad1cf2167410e808d010e117c0578ef886130c2400542c59f1e1ada01ec00b02fa0bdc003803d118a229c45582c511a61b441758880858b0b143c1880b21d20d4435b8615017a1bc4574403d80160bdc0c0803d061342cc475403d85ee002c0be818106121b4417588850cd606040be800b0d1617c401e86b68613002c18486b7187e17c43454309801644fc044808b130a242c2048eee85ef002c0c082f084bb1df439e8089010e214412e428791d645d446242118f7a1df4044808d030a0a1c4288210850f1ef43be88fd10a20612132ceef0d6d084696f8900830b0224046818483031fbc0be818104220994003853d04fb1df4044808b04fa229c7e188aa84cb099414342c58112022c970428790ea1fbc39e8089010e001c46292ff129d099610887ed216e021400382650c2a0a1c45388d306a222ac1b188b6850f08443f7827d0ed602141b18205013a076c99f870a84fb1df4428873d0112021c43092ff11f9076612d836303b109962ca82110fde1df413e87ef0efa214439e8089010e099497f92f511f909f600380890116229c46986f325c222aa132c6f310c1097697f8860842302243f7873d010e001c440889504034bfc42a418780d20b7a0c2c8bb25be22fa0c0c17d0fde023c3be8007118a2144056890282fb22340c0800b030a1fb485b8187123e05f42f383750f4a39f4200417d830a1fbc3be817c830f06143f7877d0302001c101827c830b002c1788181858a223416a88d90016021448e825d0efe09f441c891082fb001c13e400b8302002c028c0071101002e0c38181030a002c04382d5082620740db812702fa22141998089010e3b6c7d580511e3d061e42a8181800e061c044808d010e060445f885b05ee10820c0c413030a06043668673000e061c005808b040206dc09f8211128e20d4093837d1e36096c47e4211a076257419489188403061c438886d050e20620c0c18701120234043818112da080443f41818302061c1088265008a2574044808d010e0bde2648b8684cb0614954818712c20994108427d915e214447b42658112021c8918089011a4b7c03a8185103624e2108c18110e6061c43882650f820842132c089011a4b7c4364211830a1e04203836b103621a20c0c18700160224046818110ca21fc438930906121f0c42f87930f06101c16492f725dd06060c38089011a021c0c0896d04032e1c264895a8303061c044808d00164ba439d911b261206040c3808512760cdc4b041878422061c20a8187030a002c003806910b622bc13e8134830f002c044808704ca08040c3891525fe04cc73a418784ca061c0c282f704fb4ba43a187410fb21e441dd837504f9061e17b820104ca022404384250ede1d041a38186884b0d1c89442f784020994108808702fa214a100c20104220bdc485833512890bde10081850cbe01a43668425036623a41b582f7260510960c286cd0ce60804005842511ee23f445e8826884b0614366865f06d64c0c29588df05ef4b8c28b90b084cb002c432821110fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1260038aec8047001c0108023009201544d283731ed20bc43f7876b0651015603f80490d9e402c0108023000e0dcc04e8055012d0276acd834d0601025e0118069000e1aac06b85f7012e2bb414d8a52812f01a40118b4680ab001c0118055165e132404b8ed10be22abc609840304ea2eba04bc09d0d161fbc3b5820e80ab008401180070d9e012480583730b2a1984448867d0bee027434587ef0f66015440a828b0806102c4f8865d098e1cbc34587ef0ed6001c0118aeb15fe03bc89482b9008629445a688930fce57742c8858f0ad2091202ac0070bee008c0ed80ef0bee001c04e8023099258bc9c640498092008c1604049800e008c1ea81db00920bc43f7876b2c5e0b72024c12d0047008c72f86cf126a4a2c2a68075074a012429688911ed2112450680a30b16436c009897907e20152024c02304061b3c034867d03420fac1ea800705e21fbc3b5817703b6001c16b91c705ba0adc09181150b920124631402383d2001c01086870222077404b83a32b9648fc0114097800e30dc03482ef012e2f0a177c00727ae3dc20eec1e9000e3eba0d2c363037905de1758bba81df2bac8d18afe80b3194432a809904b643f42868b70804b009498680250cf61b4430d86c5071e008400395df07590096012833b00420f1440f86d1170601640ea8b4280b3001c1d6402580b203bc02c86d10ce6252c0dc8177097624d420781a512e203d4afc8024834b001c0d284e908624e84af641778ce6252c0d880270d6615e42c6892114c503be0108d0a80b30bbc2ff808f0b2a198401086d1000e014418480c7018a06c415980f501de03f47cb8d171caa19f40ee8a4900b220544b8832507ce05dc29c40598cc2001c2d48059048656842274309910e0092177c30925e25754184808f255e49fc44382ef04950c26368830906de476c15693a725d60e5c4f480f500490c26010943316c90bbe1598024832321e402b8002804301fc36882eb00410376003962e813b19ac3348c271f3a0a6c5404021804201fc44386870a76140a01fc593013a494c2d54021861201fc006803f004219f433080070b2a0c947a7808f05dd00fe03f803f0da21984184852f27a900fe33e86d1071e0d1c9a895f300fe0d9c1848553032203740d8803e86934d1494143478d8e12a4362432995e22c5cb1790fe80ab491402a41778cfa198400382ef0c06181c30d81770286073ca9643098d0e01a428142118382084217bc82504a507ce0f9912484f709ec5b942ed86f647a2143c57127fe4ee20e9cb2103a6329405e8ca283a72c840e986171952001c5cc861519460bd410184fb188a0a1c65382f10fde1dac8e381db05d90a1e0e98617061232a20e9c28705ea0bdc65381d3021a328a143cb2105ea0b2417b8ca70cf2328c48b8595050d0bde0e98ca905ea1e941ba82f705924bbc59042f783a60bd465487a5188a0e0c5908c4505ea0bc43f690b70fde1df46548ca305ea0fd40038b992916076c0068f931532010c15d89170426327c3ae8e2c83a7328c33082f5122e001c5cc8c971642165476982031532077c6228c9f0576058c17b8ca705e21fbc3b5877d05ae4bb40ed824f00ea074a184cca305ef21ec17acca3164207ec9548ca683f72ff417a8ca50ce232242f989170d161fbc3be8b21000e2e6415c82f7194619842ca81fb2346076c175812b0176325c54c86a1188a077c2e083cf193d0bde59082f5194a2ff448b8ca92766328c6228337192d0bd665180bd16410bb640a93111de200342068a3485b7159400389fb191201145cc87fb1fee04fc0db8f1f0fa21a643b58ca31cda4bc2162c5611136562a145c2f500190a1e1b5866104b6143410583630a3a0ffa13ec52d0d7d07ee0fd8ed3001909ae32586612b9d002e005940e84cb002c9f5425d8016388a122c00b0dc9084600587fc8413567409841a58d9a19cc32f838c8347068c0d28fee83c32d1c8a08a5281af035c0f08aa922823322103d1752205080634587ef0ed6471c54681ffa282319a0f4c6cf05d507561c7828b03a9035e05680d719b107860038baa83134aa44dc41858e1a231c72640d78d9a19cc0038bab1992035c50588bd0a02334a06bc1b90ce6505464540ad99b6001c5e98a3101ae35040c28cb315a2049c0c4868f0fde1dac9dc90ff015a30ca0c4c0d70bee3502056c0ad18ed061606b8d41000e28c45e98ad1024e1e2461983f50d1e220c96187f918ee076c0c48b5a81af28c469d800b0cee001c5e98969282a14046598d351a3604bc0c087270f1a1f440ae83bf0776035c2b8856b032a0a0425684fc830304bc454417d8d3a1a941ee923c827b173430040af862246d491e811909e50276340940481174a5407c96a681130cb461c40878cde38fa042cd4f00d23512028c00702a601441a9808503b6269c5128a3d0b2a198416d8a2f137e133c50c81fb03d222943998cff05be04742ec4085947a205420189a7000e054c028835305763e6c5124051943228f44278363137d00f62cd82088017002c02887ef05e201443f7800b216600f447580bb110900f60058085007a235c02887ef0cd61a2c2f7890b0be2240c35b80bd18bd00f602887ef0eea002c01e80870cd6549434581ff0bde022420a91c30be21ada044c08b001600f404380891e5e076c02887ef0cd61a2c2f7878b0546) (ReplayFast.packedGroup 6 0x5c09ec6610c96192432f88f081f703ec6b08de1027310dc02140fb8022198432f80f70496177c2cf8de681ef198432f813c81d301c405b819280c7018c8fe80d9833202de05b81391ac902de21a843d1ac5018e6be8d79087a354a02ac443087e35a2014c0430d4619847048d6d086637d420784610512013c23d4011802219243278063016e569400883c700c60e4406c8157016e015427680292c55036605b806300220154324864f06460f0cacf406380c602de111805c80c7018c00882ab00aa192c3248043016e033c06c842f02f617a411e80fa816f004432786a501d229a41b880b681d3197c28180110cc2198c0d7813f037102061c584431ab1018e11d805d8d461984352869d0cc604fc1ed401182ee0154330864f0d4a1a7404095ff1472004411e822700c603fc0fb817b2542189c02e406380aa0044021823f044e08f404081770b661a8c32f8de30a06358400780e9087606746f08ddd0b9a13c46f48d9709120832008c08100aa57fc51c8011056a03dc0318177008648f46f38de3088a3582008c64b0c92036c0084063947257fc325864901fe018ca5b82b4833b28e4149873525420ec407f8f1c810305dc02a869d0cbe02048f581d1033a0cf46d341d185522dc431283b0810302040bb923c81030aa415780550d3a074438f8ac312fe02041198de683a305dc0e841dd8cbe140a0e8cddd0cc2193c9778b0c82ef05dc0ab80d901960154330864f0cc6085c2ed959f12f23ad40dcd3d71b0105de02a864b0c92193c0bb80cd01b60a4c14883ed002105de95380550cbe085c01485030d461a740bb858a80531a8c33080ff02f6033c01484be82f7192c32480630bd905de02a82170c96192432784ed09d252042ed405580aa05a632f86610c0102dea69960a80ab198432f817b096e192c02a81a11bce05a411d8d6d0072531c0bb90d10fb6129c2518e091bfe02dc70241778c9605ec0d08de70446372c32f81311c1e05dc30541a18cbe19842cf417388323aea02ac1730cc2197c0d0928b2326167c6f3805504760e9c03181368343197c0bd86610c921a74331811517be351465d88bd00a105ee330807e82ef16f420c8dfe82e7192cafa41699b7a08bc6f341379c1235b402195cd248611046fa40fb9ac202866f1843b1bc1020635293a52bfd01765868ddc80870174280804280bb017407d8081000e028409b8cdf175e333466b8169281604bc3d98f830fa2316c599820312fa33b209bc043010204dc00382fd008602440bd88b4826f164c2fc86790cbe1b34a1981371e8a0c3c0b941378bf250cc33c830b061a3fbc274940481f7020407d81b910f6010a07dc08100860ccc021805d010203ec129869f2992024207dc081000e0bf4050817b175d020602181a1261a017409b8c8d152e2fe40408c950342010c33a865f2aae05dc62187cf1916133c07d81d1000e0b4c08e88a5190d05de09b890f163a20e46434137800e04dc0408bb30342305c15c8937076a010c59b805d198e555c1b181db0e221db209bc1a1010204dc021805d04f607e457d41378342010c09b8b312aae076c0bb81d58c3218b492d41a180ba028402192a9166502060508043000e19cc366808103422ebc6488cdf02d222f466641a1808621040dc40a1814204de02192a900b90286598813701422cdc30b8b370086001c2ff8ae702f6231c30c4137963a010c02e86772829028602181b90d9a1c1c0508afb0142010c0dc85ff02d205dc09b8b2e82ef001c5734137857204bc38692008143010c95481b881030d74021406fa70204d2021c05d00860bf4037817b004604da037c1370086001c57381a100462ecc037808f172d01be5c2813705e21fb485b8081291218549a18bae808704dc003817703aa19ac01181dd03ca1a2c3fc804305da2cda021c137000e05dc0ea802303ba0794335868b0fde1df43f690b700de468c7b880430f662054201800d076a221c10287110dd60a943ae82f3215a02843978c5283bb076c0f78ae7166e468c30c863124b50756011827a82ef04dc00381770cd61a3409b800702ee1fbc3b581d503b607bc2a841d58fda42dc3f7877d0ed604dc0038177004601bc0ea820f165d075609b800d102a1fbc3b581d5152e212c0e941d5880604dc2ca80210fda42dc3f787b30efa221c1b78205051a084c2e0824f2af62a242658c5280df2b9c5d981a1170a01bc1a841a1910e0d8c5d3417784f600845fc4137826e2ac40bb81d519de0684649896f10165224098805d017a2cd20eac1b90b2a19840bb833f12662cd40ea8cc51da6077a0eac1b902ee33640828cce82ef31740bb8b3483432cd40d08ce100ba09f466241a1998a24cc0d08cef03aa31740dc86610da200545d88ab1207e336433e82fb199d0686558801517621aac667817718ba15dc66c81a1099e15649878cc48343133c66288a52c3601742ca80fb05bd05de499805d06c6331208ac177022a309451081b915820114003812d178505de01185011a4d04560118d270d9a0ccc08a8c6b073e0b2485884ed2641045602281b91696001c5108bc3095e008c6938951022a14c47f78375003e074c1618c25158204b69dc8123a7fe3fda08ac0071786159c3e8876b27ae43fa088d1a3183503be00393d6813b07d41454097a7c61014a01402380461eea02ac33d1bcd)) (q (ReplayFast.packedGroup 6 0x5c021800b0d461a9434e8079048217dc163402f805e077202ac0451cd204d2017c0170016004435186a50d3a198c2c580f9253608d4114808304f258bc6c38d831b0a03540014017801619840ab8de30086005c21f84391bbe56a46f040178022374400586610cbe379c11c86011b6608b42d9800f2292020c6bb400b8086016c01780170022198432f80551ad235740058d6300f6091c6ad8601038216ccadd91490eae354c3d196212c4e35946b3848507d210a203dc66100aa002c6b180171ad249141f78d65087256e2005c01700aa35a421f8d6d2b6e005c02a8d690866359421f8d6d0cc2197c30085cd1ade12242d9805b01d600bc6ae80110486356c278800b1aae06546b58d590af243aa02ac05b005e005c00886610cbe198cae3807b1b9202046f8843700aa37ec70486010b66378c11b84f11b723674ade917b0dea46340ad813f1b19020600b807b010237ec21e8e09014208dc6f140a18cc2197c00b8e090c0216cc0408dfb005e372402d8db92b7a45243ab8d7b0f46589c70183e9091610a2040c661081e005c0178dc900b61a8c1f79621248a57bc6bd8db90b66452203dc05b005e110421d844500f6372c6e28dc702a218cc6e6407b8876110403d9059046e377c5028de080f7016c13f8441005e005c00886610cbe091c121860100f603646da83ef2c42054427484f11d6e35d46df8dbb1b26360c244819504a101ee2d9827f0876110400895c72b7a1d3c3a8917b22ce1c0c37a918d00f651442e684f11bee13a46cc848904ca37ca03dc6610cc611843d48e1500f6362c6bc815b2c4e366c6fc84ed236a120c6fe825d1bd501ee33186610f52588400184f102b635ca02dc02f002e0044330865f1bae357c6e095c700b61bd48bd8043088210ec2228dd31baa376450281510c0236c46ed955a80f3198c09f405b8022198c02d807b006e01e202dc01102ca374c330843b1baa0fbcb108eb71b0e2114278815b1b2900be00b805b0cc2197c01780810b3e3822040c22b1bc501e609f8d86805f0284115805b0cc2197c331802f2156020403c863b00223ad46c340818022005c05b402f814208ac0408011002e016c3528271005e02de6ec8137016d00be330865f005e2d92050c0810022016c330865f0c020932040c011043a374410e82210c76379a02dc08100b6005c05085d30bbe382405bc6331c1d028600b80c300b602dc11580a081b336dc6dc40a18142010a061c05b01b102deae680428103016c00b80111bb2375c6af85d31baa018621d804280b7004402d80170c6a375a02dc01700b618c431d8e0b0bbe005c0bb8dfa80b7005c31d8d68805f192c01183f501860f8a00bc02f0bde005c00886610cbe198c021859f00c60934123821700b60184040898c80c3198401780630bde005c008865f049a091c2cf821700b6198420784630cbe167c32580b50bbe182a02dc0430022198427880b702fa11848da402f81be010c02d80170022198432f80610c023ca4123829d005e0a2494a80e880c3018407180df00c6005c2d98daf1b4e018c00880ed045613c46d28da101ce12542468dcd1c0e4524ab38d7e81cf039c6d18d91032a002a030c0fd00b6018c00b8011093a493c8408daf093a493c150926b0b660044330866301ee173c08080b524624a3407993d71b0e01846c14101862202d207ec0e30a62192434e86c300c6198432f8daf0c361802076c6490cbe08ac13540e380c636b432f85750a05037e0318d5880b7197cb11805b1ab103666b6822b1ac1018e32f962280b7018c02d80170022197c1268247042e588c008817c80c7016c00b801100c6036407e90d70b0a130c24c82fe81b3192432780b50ba62854193817c816b197c281857505fd018e32f84f10a0616140218063086e36aa031c65f09e2140c2c2805b002219243268063045605f413591531b52198420784b90201018e02d8017002242046ef86610c96103c231860a80c336148a4800280b7016c0b4819280b712ec34e864900b61b1c00b80110d4a018413c914b02f5018634e864900b61b1c35186a500c602d40768eb900b6005c00886610cbe130c30080df01e635b46ec8dbd1bda38346be8e0f00c200e414081971c8502d6031869d0c92016c36386610c96197c75d90ed08c6010c3008a490331018e02d80110cc2197c2408499008618040318d6d1bb237b4706803501c6018414081970ffd016e330865f0c02435c6d740178cc2192c324869d0cbe198c00b80d900b6569c09e8237043a17a40ce813103721274afa81cd0c223aec12b81a1016a1b1c4e88dae816b005c06c8237043a1924325805b2b4e17a40ce865f026206e4afa81a1016a36ba0dcce012c51067600b80d9043a192411b864b00b6569c2f4813d004605ee32586db0c15036600b8043046e036400b817b046e197c28181938b0a36ba0bdc4f10086198432f8663131a140c2c28081827e020209ec66107e2118c20b4017802e35846ef805b027a08846f395a71bc205de21e8042827b005c6ef80110496281409e81578376369a00bcd61002e379c07dc4430085005e07d80170cc2197c110800f027a126430085b31ac200446e880e71bd21924327869d09d213c43618de50bb6365c24a8195041a0a146ee8da70b6e373a00bc0fb00221a9434e83e101fa37446f486311bce) (q (ReplayFast.packedGroup 6 0x1c00b8b9b1536311c05a80ad01ae008c65882db0246547a05ac017009200b4623800717360aec54d80b51962199c7ec40b58092005c65692a91645005e0408007002e00b45c580b5015a035c26284af17a21b345e6801f06ee1c1c5bb40b5802e001c0168b8b179a0de436c807b979e02f45764017810200b400b807b016a29ec4cf80971ec902d60168081002e02d4567807b0d56043456540b5805a020400b8a8d220e01ee0168081002e02b403d8023159d01ee056802d0102005c33986cd133e22f455e4017802e02b406b84af098a02d42b887d10ed61b3403d85ff0e0e231c103407b98e601ec87f40b598ea02d425790ff07961dba00bc0b7002e07fc63a401785760de42688f170eda076c00b81e51e1a02d200bc049000e34e41788017239502de05b82bb06f205242b7876d03b628acaab8a2c816f2c4c9548c72810334bc0038135009200b40d98cab159202040568a29009232ac0038135159206cc05b8c2d024e0ea43b88b530ff20bc467d82611a6502061bc8080816f0ddc040c56f145100b60248007010202dc01680d9195604d406f86cd14524ee43b5878d16a60eec1ba830481bf03640168007026a02040248cab015a4aec51440d981b2037a050c7cb0141037e0038bcd01762bb206cc081005a02dc02480df01ae04b44fe80d90ed645d40ed8d3f1455037e01680b70092037c2ff80e301762c8a071c2b906f6231c3b640df805a02040248cad257628aa06cc78d0fa20eec1ba837b015a035c8aa8fee805b00b406c40b7810200b40248007016e2e6c658914105e902de05b80d91fba2d6405d8d3881b32c0405d8c2e816f035c05b8c2d098a30c205bc049016e004469c40b7815a008c05d8b58810300b40248a7b01022b3c00880bb14a5020656592a914a500b602482c9005a246c59181a5195900b605b80df015a0b24016808116b2226406c83750db202445ab40d98cf20b2406c83330d420ba4190402d96aa002cb00836b015a0b2402485e7262e096c1ba839b073a414c36c90b5003200b45398d3681bf02dc1cf80df0bce2d6206fc6cd040603663838b54816f02dc5aa82f1016e2b2c3fc82c900920ef465640b78592018c040d6010349018e00381e115d9016e0058fc88093020402d8063009202dc8a0808f159502de0478d1481030124003808f1799016e02486d50e0e28ac02480810daa010c383805b016e3452061c1810fa102de0c083868103001c02486790101025e093812f1579018e69c808f0093018c0248d390092018c04b8b58816319f44a5409780c601246808063009230c4567800717a202d4058866f012d02c605880ac816b04cc68c409780c6001c0248bd118620ae44b3836318ea0e0404b824f1e1218547c482d8812f0e0426d8bd08093022c0248021015a001c04b88c116ee0a7c1b1913f17161fbc15f838127661df485d8343179e185476240978092022c14f804906de022c01080ad012e199c4438363016a076c10040b5a3961fbc3be876b0b2a20541b185c1049e02d4abd8506816b29ec14d8c2081433fdc0214049808617dc0248b0114a607ac5a3408b985e022c04bc5f70085022e0038bcd15963dc403dc1271455018e280806280f314b439140638cee018c33b800700f601e4040d415179901e603c80431fee04b43e88181184101ee33b9415145501e6a0a8aca80c75054697405b8a0234ba008c00700222a7c5cf87891401004601180111fba016c1ea81db0b660bf43438f030222017202dcfdd002216cc33586871e061a2c3f780071fba0bf45f0805b002216cc335876b22ea076c2ae8b0d10ae543a02dcfdd16cd00467ee802316ce018c17e8fdd0046016c671897f000e0e8400840639fba008c686405d800e2f8202dc05b00460bf48d181db07aa3f748668c810aba2d9a02dcfdd000e2f845ee93e1012e04d2014c00716f5005e33385f10c6e18ac4898f7d173e300c625880505721df418387d5068500465868be1197a30ec64085f10c6e1e2c1dc87d50f1e1ddc9e8400b8016198432f80110c02090411682390b6601e2008c011002e002c03886a30cc21a9434e865f0cc6140c041919309e248242cf8e0f1bfe379c11a80292c321d4c16340118022002c02e805b00c601ea017c02f02bd01ee00b92090016198432f80430b3e38246ff84331bea48ac6d7406381f24aaa02dc05b00bb13a4008c0170016192c008805d00c602d4114947f0115018e00880631b4d0176330865f0c0216cc0058239048208b403c40118016198432f805d0c02090411682390b66005c0088db31bd2365c6f28de31ba2003c1418495032a03ac1084079801600440418db31ba2003c8a48d7680bb005c005864b0c9201e42f2822900b901e600b80110cc2197c2cf8e0f1bb218cc704405b802e002c324865f045a09aa017c1810e4d005e01780170016004433086a50cbe08d40418a5a805f005c00580110d461a9434e8663004600bc11a807900f64684041824104f2016c163407b8046002c03886610cc60fd46948a3f17c230ec097815f0e5a470203cc615002e42ec1ba800b005e08d407a804321be020c00c8241045201e43b285f7002235f46ec8dbd1b96046c6cf407980160044324864f05fa0fd43b1832680b727045a8812f15e900be02185f700b600bc29880230c2a107c3318a2680b7) (ReplayFast.packedGroup 6 0x21612c86ba8103006422d87730102004c051845280f3147c00b40098012022405080a700f2353c00b805115b600246a2832b1a4d01e604280a700f22d92042c009000e0212004c00700122f7a042c0a117bd00262b28a3d15b6049c00480850a52029c63f90ff0ed61e34a5c8cbb01d62d92053cb65066a342a004ca3d002e029c63f8b651a160dac2a2852d025a32ec0048d4e814f349c56d81271f05028663f82bb147a351456d812705b202843b740478dba005a004c3b50a0a058c63f836b0a5a1aac4c1825b005a0d6c0cc80f1054609c418b81db03da028c4078619148e029c08f811702da30e41cd8e45141a0394023800908aa194423b91f909fd06661ba837b0bce30e2078c25b13060ee4489878d0c8219bc826876b05ae30e40cc800503b60b242f380f11c35058e00b8adb19760de46938163011204ccb1d4089800e2f7a03ccadb000e2f7c6938133002e01e41018088833300142f38317014639120cbc52d01d5065683590670a163ee20c9c23525e105966b88247063605920c7ce510a163a620c6c18f008501a603480168017002c7a2418980160e220c3c00b1d61061600581c48307002c87c417d8016077a092c00b024905ee005861282d7002c27941698016111a0b2c00b0671057e00590bc82b7002c401415780160c520a8c00b079104f60058722826f002c277412d801648a2091c00b14d9046e005955c8223002cab6410d8016527a084c00b2845040600593ce81fb002ca4840f7801640e2076c00b260503ae00593cc81d3002c86140e7801609ba06cc00b21f5035e00586a8815b002c32e407995b62f7ca8a8c7e808f58042f3825b052a273c1fc4015859206f2008c0430bee005401481db000e0044021804700f21a3c3f7876b238e07bc05680d906ce20b406b40d9a0822fb206bc68f0fee1f2c7fb8044815b1a3c3f7876b004602d492891a3135901e601181db0d1e1fbc3b580790cce02b49289041183102b60ed904113c101e660f8cf91fa2286a023c029002207bc1608011000e00a40f78aeb0016004401481e703ea010c003801503de1a3c0ed88870b2a01e433380ad013620b43918047002e58bc8a3409b8cce04d404d8779002e14c42e340ad8a5a14ac056809b002d01e6008802903de001c0118af4802b00a400881ef008617dc011802903b6001c03c81d3002a160c572407980461a3c3f7876b000e01e45a889c115ea513458540798cce00a40ed800700f20decad5407995fe2b8492889ac807b07bc014c01101ae002c00688870b2a4bc41458023102a102c4f8803d002e0cdc0f284030d1e1fbc3fb87f90f661f2c3c9872f15fe2d440148065008a01e40e9403d80160b7c01e943104be1dcc2e240d78022079401188150806036434787ef0efa1ecc06b80170e5e2bfc06fc0df16a1035e2ca802325e2035c00640df94a2019c58840d980220034443859525e20a2c40a840b0046036400b8043000e0794201868f0fde1df43d9872f05d61a842e0824f01be474c022827d03f630ac03e40df97922b1c7ed8c6e81b3002c16f803d286209642e580310ee61e1408e88a481af17ec16f40b78a56005a05ac6410cce19ac16b8b80815b1a3c3f7876b15de45d40eb8a7c8053008c4be8b508043199c34487ed216e1654443931f09ae13548608186802b199c3358c08802300540108029002a0042010c023004202d40568c251fba074a05ac0b50ff2279c1768a00815b008c05a81810fdd00860118398802b02b400a89bd004202d43f78181169502d689f96348083036c12a4015802a136402080ad002a010c01093d7163602dc89f87ef0ed61ecc1b4886f016a005a05bcc3515a63b8402240b58cce133cae98778808302b4021800b0bee1b5c1b786a90082076c2968110815b002c00a804316f619ac7c387ef0f6602b41b780b503e2054c5358bc32c1e005a05acb7b0cd600845f081350ef214c42998017099e4c3c5dd40ad802a2bc204bc1cb24fd022e1338008810315240b781f2807f010c01f84bb24a6426a03dc12f0309018e4b88042809317cc021402d8c2a185c1044017802e00b402881891455005e00b804905e2008c05684d100c62d5403e886b18e5018e00b806300920bc401180ad14a601f41ba83790bce2a32031c04905e2008c05684d100c6252463382c9034a2d1a031d14100f501261fa807b00922a6c14d81d2802f01ec024808b0b2a005c54d81fb17fe04cc7b885ef1cb62c8a00bc0630116165401180ad002e15942e8808106f60de405d8bee810301f43e4868a80fb1fb43fc90b70f2640847be407b804602b4003804917362f3403e8b7706f63dfc03d407d800e2f340248b9b1182008c056807d15da0de45db8363171500b6040802d000e005c2b28049076e025c5cd8bd10ba2008c34680ad0fde1fdc8838fdd0e7a1cac0c1815d031a042405a40978102001c1db80170aca012404b8403016e174401180ad227e54343f787b30996074c6338023015a44fc3fc879307760dd43c48c210fde1cf40c1816127f22d1a05bc0970806020400383b7005a34649008181054e132c15c82bd0e4e1ee40ae87430306063405ad4f102d5025e01680971a7204ac5ac40978102001c1db80170aca17442f581db102a48fc68a4081805a2b3c0038a67012e3de455e402d8a02005e040802d0092)))) (q (q (ReplayFast.packedGroup 6 0x5fc04280a70306045c196805c814f05fc07880a7000a075c0ef8595011207cc05b817d036a488c93182e70d020612053c11703be029c08380df0e95065e04481f30a621c220c1c1e9280105fe0f0808482a33f14853850b214904f6753850b1d5504c68348e87027241c2088c105038103a640a827704e20abc96940df8402041a069c17b03c607e2039c15f002e05f40da8a7080a3087483c40279ede3dd42858f14800b001c280802901a6009c039801b0a02001402880e900ba08dc29686d701ae0d9c09e876f0f6e1da48d381112c1e037a088c1f3046503a601380d30a5a1b5c06b8fa90a75034e00d813080e714040cc801b8a021b5c1b7801b01d2068200dc0070a0200a411b86d7003643fc89482dd03b601cc02d81c3037d01ce0cb809a803708dc36b876f0e82060c0cb816303ba453c05d809a800b140400380290a0201cc00d8005065e14c411b86d7037e068489487692236060c0e0816309924a4c53a850f089605fc04d40738a02077c00dc501000a0cbc00d819700b9006e29686d7030615340038501000a0cbc2988237014e00a409e876901e2034c0474005800a140436b801b0a5a044497583d7036215ec0538073010a07cc11b81992a2a023a09ec1eb05b104462a6801b032e06ac00d8501004e029c1d982a105323c240eb4085800e00a200dc50103be1b5c4aa85730305001628082ad03be021428086d70a5a00140d7854f0b16006c1e680d68037035c34082ab05660ab4003805106ce166c09e801b0c22126c7b0800880374614088801b09ce437c059413d8b361a04306899d09ca0442002c501039a02140028a68810b021415681318a02077a042c0850a5a05449454085855a1404120808503be17bc29682ad055604f495794c50e6d0216120850102620aac0038237004e16540428737027e1c5c8558f55001e08fc1478e291e9a01842de8f510fb63d5a120c501055a075a11ece2902723d3211bc0072c5e001c0e882cb27ad08ce0af8078845b3abc7548e58845708ac7fe900502ee39aa115c22b00c20834737422b9cce081c7ff42219ee63d1c3198f76843b41f42858fbc8427487c0bb8fb0842351f480b84c283cb018483f402b83e602dc7e581f900f200acaaf40118d0a00420dec62103ca06f48dc420f82be07a400b40438866010a106c439008508262208042840f11140214205887e010a101c43500850806257804283ff14142b141798a0a05e200bc521002d07ee291801683f3149400b41f78a4e005a0f9c45b002d079622e801682e305c400b41e388be005a0b7c16f002d072e2a48016837b156c00b41b58aaa005a0bec559002d05ee26a801682db135c00b41638a52005a0afc4cf002d056e33e82c481cb14041c94087a4d60392042c5950691020608a8d2880cf036c38c402d910e0d8a014c1cb03c606f4004859506c63b4c0168067010a00a40408134805b06f40f181cb00120d8c2ca8ed302fa005c0ad807502be04d400481e3025610740214029802e05b428281cb03c606f400480850b2a04d4014827d03ca05ec0ad802d25be112c98886110c2a093c0438e3d02c619b408681310bf606d2016c3790f861f043c18809264e53341278641005a1ac2040c52d08b60b7c22b8aa7010102160f181cb00120d8c2ca8ed30d5607dc00b852b08b6021416f87730ebe3f1c0f941f782b600a4195805083e7133c34080ac810302140408030829b03e40a641f18d323f920f6c33100850596922828905c605920c3c187086107ae15d82b900fd07a62ab8016801b02f40984009801a0022016c00d00590146006805083cb00341f94131801a04c20f1c00d15e5078600686c083bf00345a141dd801a342a0ebc00d16c907460068edc839b003499841cb801a233a0e2c00d189d07060068cf6837f003460e41bd801a2ef20dcc00d193906960068d048343003455d419d801a2b520ccc00d14b105ee0068ba282db00345c94163801a2dfa0adc00d178d045e0068b4e820f00345af4101801a2ca2078c00d16d903ae00688a2816b003468840a1801a321204ec00d1a59026e0068c64811f003458c407f801a2fd203ec00d18d9019e0068be680bb0034584403d801a2a4a014c00d14dd008e205810680430d647eb4011859202b2006c00d007a01fa006c00d05fa00a2006c00d07ea2bfc02e800d1da2100c008876f0ee21edc3fc87248023017400681e503b63b44201802307ea008400380b505ae1914772400d80220bc43f7876b00ba00842ca8887013a026c02e88870b2a019c006881508061b4c25e80a080cf008c5a8805d16721654443808f013a2c8403e81db102a019c07840298052076c82080208137076c0f382d7056e056a03ec07d227e1fbc3b5802112d60b5c15b805d0b2a02744438b1100ca056a03ec0210052076c8208afe80cf01741fa802129de0c0c1278f95162101765a5805d004204bc4de405d9ef2008603f8021007b07bc17582f900790086010808f05e201740038ae500fa0de40df8ae280cb097ca7740218582165404e888700ba001c02180290bee079c8e587ef0ff21df43c98aeb15c2291404d80650a5a00845728017027a019c571405d804601742ca809d000e23540758af503de04ac0f1800d01e31b4c0bd40eb800e017401e8af4814f14b409e40a18202005a044cbbf002d) (q (ReplayFast.packedGroup 6 0x14a1285ff000e4f5c09f8f511eae006c88c91f106ce0f8200ec01d018615c2012c0010daa0014a1285ff0056009400e8a3f1a8e2b7461d8201050d014600280450402000400280450daa50942ff802b003a28846128287158100ae00083d30036001c09f80511ea208040154029841200a2015c00100a2384c002801d00560112028c0011c2603ba00dc06d003501361728fb1040601063aa8f2a8037001400080250daa12ec085801b08de01342c087e106de0f5c0208746809b000425d801b08de118c238810b004a509c8008051009a44cc2d28eba809b11840ba804c80a3000425d801b08de4004020404d800e1184a6f8bf314ad006e000810b0976009436a801b01f2130c06d804d07c2160411f9426809b0dbc0d4401b80024c3400d84991e0e1064026401b800201fc012801b00a219e435e80ff07f90146028801b821612ec23280b70f8a05e4189801a80a312ec028807f021611f435e8497018e03fc67481f3000200941d986d507c225540ff80850116000436a8955000e049402b80dd014d022e012824312ee13fa042c657011606b203fc10b097611cc8a580f300ba435424c92b300fb006c0fd406ba022403c09c8e70804b000400e807f00fa19cc36a9415040201ac0428955004a15c406c87d10f6609b408a406b800201f4a19820100fe140400e8007024e04fc78f911900d502160008673282a26f203fc0010162021403e9433000e080409f811515224f5c03f4085a406000203fc0010a0200747c1806b017612ea03ec0010ce6505428080b103662b4c0008501008a19cc00e86d505f60a9c2018d0300ca07cc05b81bd00b901e6034920080e717fc0004067a61a0002028c001282a17fc885401d8002001c280813504020072025ce2900c23d3200ec001000e140433b86d5003a4f1419d813f0096042c0cd806b12aa0372025c001000e14041a5801d0676012c09f813500a20ab48c380dd1e3d01460008677282a0cec02884ed09e2139c0a280670ae21f4c394815d000e01b4098907d081e0024513406d8002140488c406780020ceca0a80070daa25541f083d706be0d9c4bb824303124f5c05340518002140427684f109ce19dc36a93a102b61ae49c781590232118405681310c06248403381bb009b1f1402e404b8002001c33b93c50472020ca0a8f0f15e10076000834b06760004003813f0a0219dc36a869b003a5064041823f07be3f9c86380f90d7900760008007027e140400e9119089d0076000850121ee44ac36a86770d36020c11f804d08a248ac0cf90e12b1e03d41ef83d900960074085807308fe03440284069920e04d2033c7dd000101769b384ba808703ec1018ea0805f00bc1038205041a3a5a017c02f1d3e010c752405ba14604e4756403d807a016c02e806701f604f472b4067a132142c7e0405d840e08140c7405b80b6081c1028e9c80b73aac07d909c807b08b4458820902a100be1048061212d006e00d8194804702a474180a9004641d2015c00107a606cc7c18d0316ba02dc8004029825e00ba011c20720e1006e41e813901bd00562fe8000801b159c3d09190800300042b28502801314c42998088800300240e68001001a0dbc0038029002a00b4416802300890056000800d00360692006c0010012077c083811700da003401440018002077c0428117001200360cc859500ba023c082815f005500060428009039a016c00a800d00d20004011c19d002706cc04e8105016d00360048015016a026c00681b8800307340048015000201a429682d5002600f40f78815080607445fb4013801216547698015039a027405081c500260d6c3088023006221242cc92fb1c35008e0048023135201e2009c1cd0012027426485951da6096400980950046076c40a840300cd008e004859503aa008a009c259039a002404e85951da6004c018854100f31324004859500cf09d4011c10d00fd004e20582690045000629685951da607cc03393110c22096403e80010f5a05ec01840018a5a05b40b780790026028c000409d8b2a3b4ca8f81050ed207cc8d38611049e0964976816100fb034c0fc816d006101a60048015013a074c03e800d8292003202dc503000a140c367806901d2016c02e40e98a0601a42968007099a04b205dc1e9011101a605d80690a0502ee0ee80070052068405d8111013502ee0ef80bb03b9036605b80d881bf41cc7dd850b20dd02a60548177041a3a1a054c1e51d15029e11e8f4a814b058c0e58016813f196432a85e5094e2002043c25b10260b3c1688c55111e128c1b583612bee027c0438171014e029404a40a781520074068408784b6204c1688c55111e128c1b58361010e55a486881f31d95027e12d881305a20dac1b0888f018a027cab481e313e1005604282d5005a0054053802d0169029e0e6802906d6096c01681d92b3a03a40dc861503b618640df4065816e07cc23b405d810a0784075805d0592075c0ef85950212004426380a705ba076c40a92f100ca1dea053cef1022e03ac3b787b709be100c788881480bb021405380df0332045c02e80f10202212c1bd87690ed642dc3c688ec81bf017406f80850332045c0f088e102c20cb410740df810a029c02e81010d3e037c33e8199022e078408391291e721dbc3b587cb0f1a270a06fc05d00d2045c0f0832c814f) (ReplayFast.packedGroup 6 0x3c14775890528920dfc3d4402d80e2001c08f80a700d6010405880732892239c0738190800300040308177010a00fc016404f80e2001ca0c80811fd500fe0248071000e01e47f584bb08c611bc04094191e3e13b40348fe9046614cc513402d800a00040308085009212ec02d80770dea1c6c0278f8102aa13b43ca810b005a072401f402d8002018404280490976016c03b86f50e36013c7c084ed039212ec23184710f2a0f443ed8ef9005a02aa02dc07122a211c403c404f80e2001417e80072b86053c03c8f1f0206537a000c0011fca01260028319024d00060388085004601fc00040419dea04e477b403f80e204e477a956708e6419c03e95690fd100b62408493098603cc77f4021800e01bc07f81a700562fcc09980211d45006625d816d0109005e1098040800b0094003813f000a0026003807f1e8500160028009025606240f78075009e017c2cb8e410821002600281ef1dde01cc2754005804a00142788009000e005c87191012c5e3c7a00bc063223201e2004c00509e2002400b846102b20314085819b00be0004042401780e6002600280070012044427389b5007e26f2004c005127a13b427384f102c61a7c00b8019001200b201fc887250616549788e79081a05ac45681ce805b001427384ed127a058c34f8017022200b40038135008a01a47c1832d110e4a0c2ca81b315fa102c86c4009824a3fa4299800901fd00b600284ed16ba2cfc2788009003305448718022801304947f48009035900160d580051dde031a002c1ab00e600940f78019000a02141e8814d01e227a2002c019035601cc0028125004a041c0248201016900660d581f500e6001408880c30d3e069401280070b263d84201800d120a016c0b480fd01ba0adc00c8085007e0804016403f8402037a00cc00708e2053488c80b317e603a2006c03f1ec100160028019035601cc0c185930b56100c77781e703b6043c34f80bd021a00940928007007e39e4482805b024605a407e80dd09a60adc04b8201010a11c4231911917e607e405f8533029a02cc00689b6812f04d401681d513c9001601281ab00e604940098201003204340d585930306009434f8073024a03fc482805b01ba39e405e8eef03ce16ac08786a1010a001423189ed1f9500660d58019018e076c0f78097004a2c1c003837b03aa04d408e801e812f06ac039812516d50066024801880a71f447894019835601cc0928025000e04440d280c301fe1a7c3508e79120a016c00c8097018e05d402990ab053a02e452380db22560f440c380a91fc9014e092824b02fe026c218805282eb049404190df043e57bc8548052818f06ac03981a50b620a5c7e78219018e017a04bc1ab00e607bc1b68fce809306ac03981250c2e012484290a902ba165404b817528f506b6003813f144e01b207fc0130976080404240f181fe03c20d5c025000e4f5c0d4c00700fe04fc78f416d84022cf2070ca2701c20dec0b6818b04c6041208fd06d20ca05dc74041078402041a08ec2010269037608f811d015902460488c7d01b9069e10083448347080402a40018bde068c0308000834b01cc957405b80e6086a021c1a50086016a0d2ce9b213e05dc84a4005800a08420c5c005031500060f8800083473d6400041a1800a0e820cfc2f7000106760d18000833300141704021800a0082057c005015d065600283950001039600280e5000104ee09d8000831f0014a3a4189a54a00020c2c001000a069a0c1c253000105fe00285e282cf00140b3408d800a02320bec005099905ee0028c9a82f300145924175800a08520b7c005202d05b600288b882c75094000415da552000205fc005017d056e002871482a300148f74149ab1a00020a2c005296104f6002947c8263460c000412d9fde0002093c005231d0496a1980008233001494341178d9a0002089c6790001044633b8000821b19d400041098ce60002083c0051969041600281d28203001452540f7800a0eba07ac005075503c600282b481d7001450040e9800a266206fc00513fd03760028ba481b317e400040d3800a300a068c6990001030e34d80008177001465e40b5800a32e2058c6950001028e34b8000814338c427280f6813b00040028501036e3c9a04dc005022502560158a788123001471a9484811f00ac532408b800a000495489b0810b001400093531fcd0206a6f87a900021a442d280fc80ff00140db4079800207b42f7869903e23d6409c8fe2805b011403c81348027001c09a8ad70056351c4bd8b611a0e00b4009406d80020014280920a80570004015800700da309415883330a02001409f93d9241501b60028001005614040db806d00fe0ccc9548afe80ff001400085ff0a0206dc003813f1fd60f9478f8049024e0384048838480db00042ff89e3106e0ccc0488feb0092288a015c02b00cf288400092a9136d00ae00281d30056020495d82b08057001400081d300560dec2808057808a0146100801e805700940028001008a074c003802b0d9a080400f857106ea0ddc3e8876b27722bac1828b88805700049548b50804b1404000401d86660002002c0010676001200dd283167d001600080510daa0014a1285ff00ce009400d8a3b003a350a012c0010daa0014a1285ff000e4f5c09f82010c722d741568f3e8037000401286170daa))) (q (ReplayFast.packedGroup 6 0x3c0048005000604bc082802500a201a2004c00300020382002c0050002000c00780e0800b00940018135011e04a4100801e8007000c0038001001e001407a8091004a04fc03f8f20800b001400095f7000e003c0018009055200b401582af02ce0234317803900b2196c32c82d10a1a082ca238b7124c2108c0b880a5098201bc04e4009800a00040078009062e096c1b595f7001e021c09e816f1d9606849274009862e096c1b58c550c1e04f4765846d003a03b2002c005000e000c5784005800e000c0128135040215c43e887b315d61c342704003800a0414001800f00f6034a002c025000a000c0078c3502ba2c0a002c003001e00143c681810129001600780950302014a001c00300020ae400281052402100c94180ba800b000c08280050ed25132002c025216e19bc001810505720cb49008403000a04ac0bd80b703e6022403281b500b9001600d819702f1000e00191290ed61e343b787cb004a3c4c0224003a2521dbc3b5878d0f961da485b82b92402000401280030026439c7d14003805215c2000c025000a002400084bb00fe08ac00180050012103c08b8e311d9d00060018005001200042074005800606741e0800b03d20014ab4400b801e24f4084803f001a13fa004c003022e002400885c280130064012807f000e000c2018009001601c40178083004600cc08a859d10b2005437687c70319005609f962f1e55002e00580190029002e01280030032002c03f8007027e045c863847108de005c0768a568013006400580250006003c08b81090b720054004846f0e8e03b400881648033002c01280470006003c08b8109034a10340fe8e790032067c1718027218e0f4423780f1120a091c2d38122804f011c00581a50006103473c80190b2a045c0cf8007034a04fc08480350246030406580cd019e25fc42e814704410066003813f022e04242748e310082048c4bf885d004d002e003813f0006003c08b818502fa006401881a503fa002c06b809308d23f2a018c007001e0424001811b08c258542dc82d3001a005200cc11708de035a00ac007027e4f5c00a400d822e0282005c007001e042408d81a5081a221c0184005821211842ca80dc800700940018009098603e40ca8007027e001494193d71c4203ec7954005800600940048747000e04fc00293d7025658ba002cf630c6e3d02001c007004a00140968375001a020c072800b003200dc0078033004600bc01d813500aa0274001803d040a3cec79980d51e8d00f61729201057229f201dc007000a04b41ba800d010603940058019040202743c3801f803e062a01bc0570209006600381170212050401e8e311eb5001601284e9001600340118083005e0394003813f009a00dc08a800524ee09e400c4005827e069c002809c806f138c005803709da001c09f8121001a57e401189eb0256006a005c037001a008c00781170212058449e800b0cae38c427f85b103d214c400381150992143c3df87b527ae1372005c109015a0374005815e806f00340118083005e042432d86590076216401e803703d2006406e800a8033020c0728025000e045c084804d003229144c88101117a295201bc109025a00dc27f403d800e042407e8140807700340118083005e00ec139804108f2006a006c117001a13942748e31026e00fc01e80418022106201ec03d03ed00fe096800f022e04241ab819d02b500ee08b8e31026e13a40968ebd001e001c08483550022061a01cc09918aa4bd412d818f0cb243f2000c193000100de0578000806b1c5c000403384520002017c23b000100b61118000805708bc0004023846a0002010c0d1000100760518000803300ac5284015813a005410682071c5d005671b80611ed50046ac984e90291003e00e8000801b0004068802f00850006000812500e606aa005c19d2ad100262af849d02610016b168a16800300940048001000a085c00a96130492255c005831d0bb6473c16685f51002027c0a280f726d6046493680cb07ee203a005c0050002085c0058015001a166c0ab400d800a044c18e8e19063d002e00284e70ca5002600080090016586488c80071e85002e0428007027e080402a806c80130014089859301b23bbc08785ab043e002c00695f90da5000600280070012000491c8231043e03e48548693010a050410080550fbd0006000800706820064714400980020044004800f00460124730400f800e04fc007401980aa1d4c1008e8d0afa0212007c001001238a403980ee801357e4002800700321a4c0a0800f052e052c004400f800e001400c86930282003c041823f00e603bc00282fd1e7e000c3e68f2c80330894041800710b258bc0d44011802213a41fd8431252a4fd406490f7010a0064041929b00be39dc010814280330fec94a8085000a13c49fa95270cb20004746813b00323a04230800729be1d4c7144019840a18cc74582271cf500462728005002205cc2788005019210ac87b8199063a00b4041822510b2017c73b8018805b3984000c001005a4a5425d83d10fb6071a016c085041200b40428007027e068c7a5402d810a081c00084f12486432c87b804f068200b40398201146500b600390850ea63d52000c071000e000401b802d010a008c0318081009500b60028035007600e401b8033000e12ec016847108de) (q (ReplayFast.packedGroup 1 0x14001800702a6002c00780e31359002e0ae800480130014001808a800b000c00380050002003c0338153026628fc0758f6513cd00164d18003800e) (ReplayFast.packedGroup 0 0x4200140008003000e05744e040078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36060 : (runProg 6 (evenMask 217) (s36060,get4 s36060 0) p36060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h106 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36060 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7474 u16 16),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4832 u50 50) u76 76),Z932,Z932⟩,⟨Z1706,Z5436,Z1706,Z1706⟩,⟨(R (R Z2713 u100 100) u120 120),Z6650,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4191 u22 22),(R Z7762 u28 28),(R u84 Z179 84)⟩,⟨(R u7 Z1137 7),(R Z4961 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5576 u50 50),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z386,Z4391,Z386,Z386⟩,⟨Z1358,(R Z5214 u22 22),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5730 u38 38),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4687 u50 50),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1566,Z5326,Z1566,Z1566⟩,⟨Z2495,(R Z6110 u16 16),Z2495,Z2495⟩,⟨Z3595,(R (R Z7192 u16 16) u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3986 u76 76),Z7581,(R u65 Z26 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1787 u43 43),(R Z5465 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2865 117),(R Z6733 u16 16),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z286,(R Z4247 u22 22),Z7815,Z286⟩,⟨(R u71 Z1175 71),(R Z4986 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z5610 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z6864,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R (R Z4474 u100 100) u106 106),Z436,Z436⟩,⟨Z1390,(R (R Z5237 u22 22) u106 106),Z1390,Z1390⟩,⟨(R Z2344 u125 125),(R Z5772 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7073 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4744 u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,Z5347,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6294 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3649,Z7267,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u76 76),(R Z7645 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1016 84),(R Z4896 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4284,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5015 u50 50) u78 78) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u120 120),Z5652,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4535 u38 38),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1461,(R (R Z5263 u22 22) u38 38),Z1461,Z1461⟩,⟨(R Z2427 u43 43),Z5837,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u22 22) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,(R Z5375 u106 106),Z1634,Z1634⟩,⟨Z2634,Z6406,Z2634,Z2634⟩,⟨Z3739,Z7372,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4067 u78 78),(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z4939 u78 78),Z1070,Z1070⟩,⟨Z1919,(R (R Z5532 u38 38) u106 106),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6783 u16 16) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4330 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1316,(R Z5193 u22 22),Z1316,Z1316⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5691 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3322,(R Z6939 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4627 u50 50),Z599,Z599⟩,⟨(R Z1497 u125 125),(R Z5297 u22 22),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2446 107),(R Z5990 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,Z7147,Z3524,Z3524⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z4802 u38 38) u76 76),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1658,(R Z5407 u50 50),Z1658,Z1658⟩,⟨Z2659,(R Z6542 u28 28),Z2659,Z2659⟩,⟨Z3829,(R (R Z7444 u16 16) u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4839 u76 76) u100 100) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5442,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u117 Z2764 117),Z6682,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4199 u22 22),Z7771,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4967 u78 78) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R (R Z5588 u100 100) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6845 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5220 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R (R Z5738 u38 38) u50 50),Z2308,Z2308⟩,⟨Z3378,(R Z7038 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4703,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1580,(R Z5330 u106 106),Z1580,Z1580⟩,⟨Z2500,(R Z6130 u28 28),Z2500,Z2500⟩,⟨Z3613,(R Z7197 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3998 u76 76),(R Z7591 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),(R Z4876 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1791 u43 43),(R Z5471 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2876 u120 120),(R Z6738 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4258,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1209 84),(R (R Z4994 u78 78) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R Z5616 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6872,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z453,(R (R Z4490 u50 50) u100 100),Z453,Z453⟩,⟨Z1421,(R Z5245 u22 22),Z1421,Z1421⟩,⟨(R u126 Z2377 126),(R (R Z5778 u50 50) u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3434,(R Z7079 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4750 u76 76) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,(R (R Z5353 u100 100) u106 106),Z1600,Z1600⟩,⟨Z2602,(R Z6318 u16 16),Z2602,Z2602⟩,⟨Z3663,(R Z7293 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u76 76),Z7658,(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),(R (R Z4923 u22 22) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1844 u44 44),Z5514,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2949 121),Z6759,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5029 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R (R Z5664 u100 100) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3261 u125 125),Z6896,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z499,(R Z4560 u106 106),Z499,Z499⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5270 u22 22) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,Z5845,Z2431,Z2431⟩,⟨Z3491,(R Z7128 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4787 u76 76) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1641,(R Z5381 u106 106),Z1641,Z1641⟩,⟨Z2643,Z6430,Z2643,Z2643⟩,⟨Z3754,(R Z7404 u16 16),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4079 u38 38) u78 78),(R Z7743 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z4945 u78 78),Z1108,Z1108⟩,⟨Z1955,(R Z5544 u106 106),Z1955,Z1955⟩,⟨(R u57 Z3020 57),(R Z6787 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,(R (R Z5197 u22 22) u38 38),Z1322,Z1322⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5697 u50 50) u100 100),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3327,(R Z6944 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z621,Z4645,Z621,Z621⟩,⟨(R u126 Z1533 126),(R Z5305 u22 22),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z6010,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3563,Z7155,Z3563,Z3563⟩⟩,⟨⟨Z897,(R Z4812 u76 76),Z897,Z897⟩,⟨(R u1 Z1672 1),Z5418,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z6566 u28 28),Z2663,Z2663⟩,⟨Z3837,(R (R Z7450 u16 16) u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R Z7524 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R (R Z4847 u76 76) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5448 u50 50) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6713,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4212 u22 22) u38 38),Z7789,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4973 u50 50) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5593 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3105 108),Z6849,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4427 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R (R Z5225 u22 22) u106 106),Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5752 u38 38),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z7053 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4734 u22 22) u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,Z5335,Z1584,Z1584⟩,⟨(R u57 Z2522 57),(R Z6174 u16 16),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7217 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4007 u38 38) u76 76),(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R Z4882 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1814 u100 100),Z5486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2885 56),Z6742,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4266 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R Z5000 u78 78) u100 100),Z1222,Z1222⟩,⟨Z2048,Z5630,Z2048,Z2048⟩,⟨(R (R Z3233 u61 61) u64 64),Z6884,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z457,(R Z4506 u100 100),Z457,Z457⟩,⟨Z1427,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1427,Z1427⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3443,Z7090,Z3443,Z3443⟩⟩,⟨⟨Z804,(R (R Z4771 u22 22) u76 76),Z804,Z804⟩,⟨Z1604,(R Z5361 u100 100),Z1604,Z1604⟩,⟨(R Z2612 u118 118),Z6358,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3707,(R Z7300 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4046 u76 76),(R Z7695 u28 28),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4927 u22 22) u78 78) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1897 u53 53),Z5520,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2955 121),Z6771,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4310,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5035 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5671 u100 100) u106 106),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3294 126),(R Z6902 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4568 u50 50) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1479,(R (R Z5276 u22 22) u106 106),Z1479,Z1479⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3501,(R Z7132 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4792 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,Z5395,Z1646,Z1646⟩,⟨Z2647,(R Z6494 u28 28),Z2647,Z2647⟩,⟨Z3759,(R Z7416 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4091 u78 78),(R Z7749 u28 28),Z141⟩,⟨(R Z1124 u118 118),(R Z4951 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1963,Z5559,Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z6796 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1331,(R (R Z5202 u22 22) u50 50),Z1331,Z1331⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5709 u38 38) u106 106),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3339,(R Z6982 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z641,(R Z4650 u50 50),Z641,Z641⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6030,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7164,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z904 84),(R Z4818 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z5424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z6610,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3860,(R Z7459 u16 16),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3975 u76 76) u78 78),Z7537,(R u65 Z21 65)⟩,⟨Z969,(R (R Z4857 u38 38) u76 76),Z969,Z969⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5454 u38 38) u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R Z2851 u53 53),Z6719,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4224 u22 22),Z7803,(R Z268 u22 22)⟩,⟨(R u71 Z1169 71),(R (R Z4981 u78 78) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R Z5601 u38 38),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3117 108),Z6857,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R Z5233 u22 22),Z1385,Z1385⟩,⟨Z2334,(R Z5766 u106 106),Z2334,Z2334⟩,⟨Z3415,(R Z7069 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4738 u76 76) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R Z5342 u106 106),Z1589,Z1589⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7250 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u76 76),Z7612,(R u1 Z38 1)⟩,⟨(R u84 Z1012 84),(R Z4888 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1824,(R Z5497 u50 50),Z1824,Z1824⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6747,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4274 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5637,Z2071,Z2071⟩,⟨Z3245,Z6888,Z3245,Z3245⟩⟩,⟨⟨Z462,(R (R Z4515 u38 38) u106 106),Z462,Z462⟩,⟨(R u84 Z1435 84),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2423 u43 43),(R Z5826 u50 50),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z7102,Z3449,Z3449⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4776 u22 22) u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3715,(R Z7354 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u78 78),Z7716,(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R (R Z4935 u22 22) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R (R Z5526 u50 50) u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2962 121),Z6777,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5042 u50 50) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R Z5685 u100 100),Z2145,Z2145⟩,⟨Z3317,(R Z6932 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R Z4583 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,(R Z5290 u22 22),Z1487,Z1487⟩,⟨(R u107 Z2440 107),(R Z5970 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,Z7138,Z3517,Z3517⟩⟩,⟨⟨Z859,(R Z4798 u76 76),Z859,Z859⟩,⟨Z1654,Z5401,Z1654,Z1654⟩,⟨Z2655,Z6526,Z2655,Z2655⟩,⟨Z3764,(R Z7435 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z163,(R Z4102 u78 78),(R Z7754 u28 28),Z163⟩,⟨(R Z1128 u118 118),(R (R Z4956 u78 78) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1973 u118 118),(R Z5566 u50 50),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3048 121),Z6813,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4374 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1339,(R Z5209 u22 22),Z1339,Z1339⟩,⟨(R u107 Z2233 107),(R (R Z5716 u38 38) u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z649 u78 78),Z4670,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1557,Z5320,Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z6074,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,(R Z7173 u16 16),Z3579,Z3579⟩⟩,⟨⟨Z908,(R Z4825 u76 76),Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z5431 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z6630,Z2694,Z2694⟩,⟨Z3864,(R Z7466 u16 16),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7477 u16 16),(R u1 Z6 1)⟩,⟨Z935,(R Z4833 u76 76),Z935,Z935⟩,⟨Z1712,(R Z5437 u50 50),Z1712,Z1712⟩,⟨(R u117 Z2757 117),Z6654,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4192 u22 22),(R Z7766 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R Z4964 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5579,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4399 u50 50),Z387,Z387⟩,⟨Z1360,(R Z5215 u22 22),Z1360,Z1360⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R (R Z5732 u38 38) u50 50),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4688 u50 50),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1568,Z5327,Z1568,Z1568⟩,⟨(R u108 Z2497 108),Z6114,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3596,(R Z7193 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3988 u76 76),(R Z7588 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),(R (R Z4863 u76 76) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,(R Z5466 u106 106),Z1788,Z1788⟩,⟨(R u117 Z2866 117),Z6734,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z289,(R Z4248 u22 22),Z7825,Z289⟩,⟨Z1182,(R Z4989 u78 78),Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R (R Z5611 u50 50) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),Z6866,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4482 u100 100),Z440,Z440⟩,⟨Z1391,(R Z5239 u22 22),Z1391,Z1391⟩,⟨(R Z2345 u125 125),(R Z5773 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R Z7074 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4745 u50 50) u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z5350,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6298 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4023 u76 76),(R Z7647 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z4903 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,(R Z5509 u100 100),Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4288,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R (R Z5016 u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5657 u38 38) u50 50) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),Z6893,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z4547 u38 38),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5266 u22 22) u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z5838 u50 50),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,Z7121,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R Z4784 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,(R (R Z5376 u50 50) u106 106),Z1637,Z1637⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩,⟨Z3741,Z7375,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u78 78),(R Z7740 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z4940 u78 78) u100 100),Z1103,Z1103⟩,⟨Z1951,(R (R Z5536 u38 38) u50 50),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6784 u16 16),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4331 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1317,(R Z5194 u22 22),Z1317,Z1317⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5692 u100 100),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3323,(R Z6940 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨(R Z1498 u125 125),(R (R Z5298 u22 22) u50 50),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2451,Z5998,Z2451,Z2451⟩,⟨Z3545,Z7150,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4803 u76 76) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨Z2660,(R Z6550 u28 28),Z2660,Z2660⟩,⟨Z3830,(R (R Z7445 u16 16) u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,Z7494,(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R (R Z4841 u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,(R (R Z5443 u38 38) u100 100),Z1744,Z1744⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6686,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4200 u22 22),Z7774,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4969 u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6846 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4419,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1368,(R Z5221 u22 22),Z1368,Z1368⟩,⟨Z2310,(R (R Z5741 u38 38) u50 50),Z2310,Z2310⟩,⟨Z3382,(R Z7043 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨Z1581,Z5332,Z1581,Z1581⟩,⟨Z2504,Z6142,Z2504,Z2504⟩,⟨Z3614,(R Z7199 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3999 u76 76),(R Z7592 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z1005 84),(R (R Z4877 u50 50) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u107 Z1802 107),(R Z5472 u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6739,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z296,Z4259,Z296,Z296⟩,⟨(R u84 Z1213 84),(R (R Z4995 u78 78) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨Z3211,Z6875,Z3211,Z3211⟩⟩,⟨⟨Z454,(R (R Z4492 u50 50) u100 100),Z454,Z454⟩,⟨(R u84 Z1422 84),(R Z5246 u22 22),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2382 126),(R Z5781 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,(R Z7080 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4768 u22 22) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1601,(R Z5355 u100 100),Z1601,Z1601⟩,⟨(R Z2607 u118 118),(R Z6322 u16 16),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3665,(R (R Z7297 u16 16) u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R Z7689 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1021 84),(R (R Z4924 u22 22) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1871,(R Z5515 u50 50),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6762,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4306,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5030 u50 50) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),(R (R (R Z5666 u50 50) u100 100) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3263 u125 125),Z6898,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z514,(R Z4562 u106 106),Z514,Z514⟩,⟨(R Z1473 u61 61),(R (R (R Z5271 u22 22) u50 50) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2432 107),(R Z5855 u50 50),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3495,(R Z7129 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4788 u38 38) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1642,Z5390,Z1642,Z1642⟩,⟨Z2644,Z6442,Z2644,Z2644⟩,⟨Z3756,(R Z7406 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4082 u78 78) u106 106),(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z4946 u50 50) u78 78),Z1114,Z1114⟩,⟨Z1957,(R (R Z5545 u50 50) u106 106),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6788 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4347 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1325,(R (R Z5198 u22 22) u106 106),Z1325,Z1325⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5700 u100 100),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3333,(R Z6949 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z625,Z4646,Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z5306 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6018,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3564,Z7156,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z901 84),(R Z4813 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1674 1),(R Z5419 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2664,Z6574,Z2664,Z2664⟩,⟨Z3854,(R (R Z7451 u16 16) u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3931 u38 38),(R Z7526 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4849 u38 38) u76 76) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1761 u100 100),(R Z5449 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6714,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4213 u22 22) u106 106),Z7796,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4977 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5596 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),Z6851,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4430 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z5227 u22 22),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5761 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7058 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4735 u76 76) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,Z5338,Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z6178,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7220,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4010 u76 76) u106 106),Z7597,Z35⟩,⟨(R u84 Z1009 84),(R (R Z4883 u50 50) u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1819,Z5487,Z1819,Z1819⟩,⟨(R u56 Z2888 56),Z6743,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4267 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1225 84),(R (R Z5001 u78 78) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u56 Z2049 56),Z5631,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6885,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R Z4508 u100 100),Z459,Z459⟩,⟨(R u84 Z1429 84),(R (R Z5253 u22 22) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2404,Z5821,Z2404,Z2404⟩,⟨Z3445,Z7093,Z3445,Z3445⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4772 u22 22) u76 76) u100 100),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1605,(R Z5362 u100 100),Z1605,Z1605⟩,⟨Z2613,(R Z6362 u28 28),Z2613,Z2613⟩,⟨Z3708,(R Z7302 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4047 u76 76),Z7698,(R u65 Z67 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4929 u22 22) u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1899,(R (R Z5522 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6772,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4311,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1282,(R (R Z5036 u50 50) u78 78),Z1282,Z1282⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5680 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),Z6910,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z531,(R Z4570 u106 106),Z531,Z531⟩,⟨Z1481,(R Z5285 u22 22),Z1481,Z1481⟩,⟨Z2437,Z5954,Z2437,Z2437⟩,⟨Z3503,(R Z7134 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4793 u50 50) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,Z5396,Z1649,Z1649⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3760,(R Z7418 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,(R Z4095 u78 78),(R Z7751 u28 28),Z156⟩,⟨(R Z1125 u118 118),(R Z4952 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1965,(R Z5560 u50 50),Z1965,Z1965⟩,⟨(R u121 Z3045 121),(R Z6808 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4363,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1336,(R Z5206 u22 22),Z1336,Z1336⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5710 u38 38) u106 106),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3341,(R Z6992 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z644,Z4654,Z644,Z644⟩,⟨(R Z1547 u78 78),(R Z5315 u100 100),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2484,Z6034,Z2484,Z2484⟩,⟨Z3572,Z7165,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z905 84),(R Z4819 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1694 65),(R Z5425 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),Z6618,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3861,(R Z7461 u16 16),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3976 u76 76) u78 78),Z7547,(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R (R Z4858 u38 38) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R (R Z5458 u38 38) u50 50),Z1765,Z1765⟩,⟨(R u117 Z2862 117),(R Z6721 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4230 u22 22) u50 50),Z7806,(R Z269 u38 38)⟩,⟨(R u71 Z1171 71),(R Z4983 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),(R (R Z5602 u38 38) u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3119,Z6858,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5234 u22 22),Z1386,Z1386⟩,⟨Z2336,(R Z5767 u106 106),Z2336,Z2336⟩,⟨Z3422,(R Z7070 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,Z5344,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R Z7252 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4019 u76 76),Z7613,(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R (R Z4889 u50 50) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,(R Z5498 u50 50),Z1825,Z1825⟩,⟨(R u56 Z2897 56),(R Z6749 u16 16),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z5010 u38 38) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5641 u50 50),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4523 u38 38),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1438 84),(R (R Z5260 u22 22) u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2424 u43 43),(R Z5827 u50 50),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3451,Z7105,Z3451,Z3451⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4777 u22 22) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5367 u38 38) u50 50),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6390,Z2629,Z2629⟩,⟨Z3733,(R Z7355 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u78 78),(R Z7733 u28 28),(R u65 Z71 65)⟩,⟨(R u117 Z1058 117),(R (R Z4936 u22 22) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R Z5527 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2963 121),(R Z6779 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4322 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5045 u50 50) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5686 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R (R Z6936 u16 16) u28 28),Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4587 u106 106),Z548,Z548⟩,⟨Z1490,(R Z5291 u22 22),Z1490,Z1490⟩,⟨Z2441,Z5974,Z2441,Z2441⟩,⟨Z3519,Z7140,Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z4799 u76 76),Z864,Z864⟩,⟨Z1655,Z5402,Z1655,Z1655⟩,⟨Z2656,Z6530,Z2656,Z2656⟩,⟨Z3789,(R Z7436 u16 16),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4103 u78 78),(R Z7757 u28 28),(R Z164 u20 20)⟩,⟨Z1129,(R Z4958 u78 78),Z1129,Z1129⟩,⟨(R Z1974 u118 118),Z5570,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3055 121),(R Z6829 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4379 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1340,(R (R Z5210 u22 22) u100 100),Z1340,Z1340⟩,⟨(R u107 Z2234 107),(R Z5725 u38 38),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3355,(R Z6996 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u78 78),Z4672,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1560,(R Z5321 u50 50),Z1560,Z1560⟩,⟨Z2489,Z6082,Z2489,Z2489⟩,⟨Z3589,(R Z7188 u16 16),Z3589,Z3589⟩⟩,⟨⟨Z909,(R (R Z4828 u76 76) u106 106),Z909,Z909⟩,⟨(R u65 Z1701 65),(R Z5432 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2696 84),Z6634,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3866,(R Z7468 u16 16),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7481 u16 16),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R Z4836 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1714,Z5438,Z1714,Z1714⟩,⟨(R u117 Z2758 117),Z6666,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z194,(R Z4195 u22 22),(R Z7768 u28 28),Z194⟩,⟨(R u7 Z1141 7),(R Z4965 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6842 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4400 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R (R Z5216 u22 22) u50 50),Z1361,Z1361⟩,⟨Z2295,(R Z5736 u38 38),Z2295,Z2295⟩,⟨Z3375,Z7014,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4691 u50 50),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1574,(R Z5328 u100 100),Z1574,Z1574⟩,⟨(R u108 Z2498 108),Z6118,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3609,(R Z7194 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u76 76),(R Z7589 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),(R (R Z4866 u76 76) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1789 u43 43),(R (R Z5467 u50 50) u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2868,Z6735,Z2868,Z2868⟩⟩,⟨⟨Z292,Z4254,Z7835,Z292⟩,⟨(R u56 Z1191 56),(R Z4990 u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2021 71),(R Z5612 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z6867,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z446,(R Z4484 u100 100),Z446,Z446⟩,⟨Z1392,(R (R Z5241 u22 22) u50 50),Z1392,Z1392⟩,⟨(R Z2346 u125 125),(R (R Z5774 u50 50) u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R Z7075 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4746 u76 76) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,Z5351,Z1597,Z1597⟩,⟨Z2589,(R Z6306 u16 16),Z2589,Z2589⟩,⟨Z3656,Z7275,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4026 u50 50) u76 76),(R Z7650 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),(R (R Z4921 u22 22) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,(R Z5511 u106 106),Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4291 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z5019 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5661 u38 38) u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3259 u125 125),Z6894,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z493,(R Z4551 u38 38),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5267 u22 22) u38 38),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R Z5841 u50 50),Z2429,Z2429⟩,⟨Z3488,Z7123,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),(R Z4785 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,(R Z5377 u106 106),Z1638,Z1638⟩,⟨Z2640,Z6418,Z2640,Z2640⟩,⟨Z3750,Z7390,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u78 78),(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z4942 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1952,(R Z5540 u38 38),Z1952,Z1952⟩,⟨Z3018,(R Z6785 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4339,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1319,(R Z5195 u22 22),Z1319,Z1319⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5693 u50 50) u100 100),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3325,(R Z6941 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z615,Z4643,Z615,Z615⟩,⟨(R Z1499 u125 125),(R (R Z5301 u22 22) u50 50),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3546,Z7152,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z892 84),(R Z4806 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6558 u28 28),Z2661,Z2661⟩,⟨Z3833,(R (R Z7446 u16 16) u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3895 u76 76),(R Z7522 u28 28),(R u1 Z15 1)⟩,⟨Z943,(R (R Z4842 u76 76) u100 100),Z943,Z943⟩,⟨Z1757,(R (R Z5444 u100 100) u106 106),Z1757,Z1757⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6702,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4203 u22 22),Z7777,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4971 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5591 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6847 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4422 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,(R Z5222 u22 22),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5742 u38 38) u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z7046,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4707,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,Z5333,Z1582,Z1582⟩,⟨Z2507,Z6150,Z2507,Z2507⟩,⟨Z3615,(R Z7200 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4002 u76 76) u100 100),(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1006 84),(R Z4878 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u107 Z1805 107),Z5481,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6740,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4260,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1219 84),(R (R (R Z4996 u50 50) u78 78) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,(R Z5626 u50 50),Z2035,Z2035⟩,⟨Z3231,Z6876,Z3231,Z3231⟩⟩,⟨⟨Z455,(R Z4494 u100 100),Z455,Z455⟩,⟨Z1424,(R (R (R Z5247 u22 22) u38 38) u100 100),Z1424,Z1424⟩,⟨(R u126 Z2388 126),(R Z5788 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,(R Z7085 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z754,(R (R Z4769 u22 22) u76 76),Z754,Z754⟩,⟨Z1602,(R (R Z5357 u50 50) u100 100),Z1602,Z1602⟩,⟨(R Z2608 u118 118),(R Z6338 u16 16),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3670,(R Z7298 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4043 u76 76),(R Z7690 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z4925 u22 22) u78 78) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5516,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2952 121),(R Z6764 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4307,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5031 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R (R Z5667 u100 100) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3291 126),Z6899,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4564 u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1475,(R (R Z5272 u22 22) u106 106),Z1475,Z1475⟩,⟨(R u107 Z2433 107),(R Z5856 u50 50),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3498,(R Z7130 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4789 u76 76) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,(R Z5391 u50 50),Z1643,Z1643⟩,⟨Z2645,Z6446,Z2645,Z2645⟩,⟨Z3757,(R (R Z7413 u16 16) u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4083 u78 78) u106 106),(R Z7746 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R Z4947 u78 78),Z1116,Z1116⟩,⟨Z1959,(R Z5549 u106 106),Z1959,Z1959⟩,⟨(R u57 Z3029 57),(R Z6790 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1326,(R Z5200 u22 22),Z1326,Z1326⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5701 u100 100),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z637,Z4647,Z637,Z637⟩,⟨(R u126 Z1539 126),(R Z5312 u22 22),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6022,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4814 u76 76) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1675 1),(R Z5421 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,Z6594,Z2665,Z2665⟩,⟨Z3858,(R Z7453 u16 16),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R Z7529 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R Z4852 u38 38) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5452 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4215 u22 22) u106 106),Z7798,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4978 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5597 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3114 108),Z6854,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4431 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5228 u22 22),Z1379,Z1379⟩,⟨(R Z2321 u61 61),(R (R Z5762 u50 50) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,Z7066,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4736 u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,Z5339,Z1586,Z1586⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z7241,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4011 u76 76) u106 106),Z7598,(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z4884 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,(R Z5488 u50 50),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6745,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4268 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5002 u38 38) u78 78) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2052 u38 38),Z5633,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3242,(R Z6886 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z460,(R Z4510 u100 100),Z460,Z460⟩,⟨(R u84 Z1431 84),(R (R Z5256 u22 22) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2409,Z5822,Z2409,Z2409⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4773 u22 22) u38 38) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1606,(R (R Z5363 u38 38) u106 106),Z1606,Z1606⟩,⟨Z2619,Z6370,Z2619,Z2619⟩,⟨Z3710,(R Z7305 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4055 u22 22) u78 78),Z7703,(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R (R Z4930 u22 22) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5524 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2957 121),Z6773,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4312,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,(R Z5040 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z5681 u50 50) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z6917 u16 16),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4571 u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1484,(R (R Z5286 u22 22) u50 50),Z1484,Z1484⟩,⟨(R u107 Z2438 107),Z5958,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3505,(R Z7135 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z4794 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,(R Z5397 u50 50),Z1652,Z1652⟩,⟨Z2651,Z6506,Z2651,Z2651⟩,⟨Z3762,(R Z7421 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4099 u50 50) u78 78),(R Z7752 u28 28),Z159⟩,⟨(R Z1126 u118 118),(R Z4953 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1968,Z5564,Z1968,Z1968⟩,⟨(R u121 Z3046 121),Z6810,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4367,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1337,(R Z5207 u22 22),Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u78 78),Z4655,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1553,(R Z5317 u106 106),Z1553,Z1553⟩,⟨(R u108 Z2485 108),Z6046,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,Z7170,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4820 u50 50) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6622,Z2674,Z2674⟩,⟨Z3862,(R Z7463 u16 16),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3983 u22 22) u76 76),(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R (R Z4860 u76 76) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,(R Z5462 u38 38),Z1768,Z1768⟩,⟨(R u117 Z2863 117),Z6731,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4231 u22 22) u50 50),Z7809,(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1172 71),(R Z4984 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5606 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),Z6860,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4447 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R (R Z5235 u22 22) u100 100),Z1388,Z1388⟩,⟨Z2339,(R (R Z5768 u50 50) u106 106),Z2339,Z2339⟩,⟨Z3424,(R Z7071 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4741 u76 76) u78 78) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5345,Z1591,Z1591⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7255 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4020 u76 76),Z7616,(R u1 Z40 1)⟩,⟨(R u84 Z1014 84),(R (R Z4892 u50 50) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1828,Z5501,Z1828,Z1828⟩,⟨(R (R u56 Z2903 56) u64 64),Z6750,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R (R Z5013 u78 78) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2078 u100 100),(R Z5642 u50 50),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3255,Z6890,Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z4530 u38 38) u50 50),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R Z1443 u76 76),(R (R Z5261 u22 22) u38 38),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2425,Z5830,Z2425,Z2425⟩,⟨Z3452,(R Z7108 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4778 u22 22) u50 50) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5371 u38 38),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2632,Z6394,Z2632,Z2632⟩,⟨Z3735,(R Z7357 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4060 u78 78),(R Z7734 u28 28),Z87⟩,⟨(R u117 Z1064 117),(R Z4937 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),(R Z5530 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6780 u16 16),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4324 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5046 u50 50) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5687 u50 50) u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,(R Z6937 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4623,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1495 u125 125),(R (R Z5292 u22 22) u50 50),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2443,Z5978,Z2443,Z2443⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4800 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1656,(R Z5403 u50 50),Z1656,Z1656⟩,⟨Z2657,(R Z6534 u28 28),Z2657,Z2657⟩,⟨Z3822,(R Z7437 u16 16),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4115 u78 78),(R Z7760 u28 28),(R Z165 u20 20)⟩,⟨(R u7 Z1132 7),(R Z4959 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u118 118),Z5571,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6832,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4383 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R (R Z5211 u22 22) u38 38),Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R (R Z5726 u38 38) u50 50),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3357,(R Z6999 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z651,(R Z4675 u50 50),Z651,Z651⟩,⟨Z1562,Z5322,Z1562,Z1562⟩,⟨(R u108 Z2491 108),Z6094,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3591,(R Z7189 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z915,(R Z4830 u76 76),Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5433 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2701 84),Z6642,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3868,(R Z7469 u16 16),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R Z7486 u16 16),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z4837 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5441,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u117 Z2761 117),Z6670,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4196 u22 22),Z7769,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4966 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5587 u38 38) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4403,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5217 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2306,(R Z5737 u38 38),Z2306,Z2306⟩,⟨Z3376,Z7029,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,(R Z5329 u38 38),Z1579,Z1579⟩,⟨(R u108 Z2499 108),Z6126,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3611,(R Z7195 u16 16),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3995 u76 76),(R Z7590 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z1003 84),(R (R Z4867 u76 76) u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1790 u43 43),(R Z5468 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2869,Z6737,Z2869,Z2869⟩⟩,⟨⟨(R Z294 u78 78),Z4255,Z7846,(R Z294 u78 78)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z4992 u78 78) u100 100) u106 106),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u71 Z2022 71),(R Z5615 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3209 126),Z6869,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z452,(R Z4486 u100 100),Z452,Z452⟩,⟨Z1393,(R Z5242 u22 22),Z1393,Z1393⟩,⟨(R Z2347 u125 125),(R (R Z5777 u50 50) u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,(R Z7077 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4749 u76 76) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,(R (R Z5352 u38 38) u100 100),Z1598,Z1598⟩,⟨Z2596,(R (R Z6310 u16 16) u28 28),Z2596,Z2596⟩,⟨Z3661,Z7276,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u76 76),Z7652,(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R (R Z4922 u22 22) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1839 u44 44),Z5513,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4294,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R (R Z5020 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R (R Z5662 u38 38) u100 100),Z2083,Z2083⟩,⟨(R Z3260 u125 125),Z6895,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z496,(R Z4559 u106 106),Z496,Z496⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5269 u22 22) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2430,(R Z5842 u50 50),Z2430,Z2430⟩,⟨Z3489,Z7126,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z825 1),(R Z4786 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,(R Z5380 u106 106),Z1640,Z1640⟩,⟨Z2642,Z6422,Z2642,Z2642⟩,⟨Z3752,(R (R Z7401 u16 16) u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4074 u78 78) u100 100),(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R Z4944 u78 78),Z1107,Z1107⟩,⟨Z1954,(R Z5543 u106 106),Z1954,Z1954⟩,⟨(R u57 Z3019 57),(R Z6786 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1320,(R (R Z5196 u22 22) u100 100),Z1320,Z1320⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5696 u50 50) u100 100),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3326,(R Z6943 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R u126 Z1530 126),(R (R Z5302 u22 22) u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6006,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7153,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4807 u50 50) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),Z5417,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,(R Z6562 u28 28),Z2662,Z2662⟩,⟨Z3835,(R (R Z7448 u16 16) u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3911,(R Z7523 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z944 84),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5446 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6710,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4206 u22 22) u100 100),Z7780,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4972 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R (R Z5592 u50 50) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6848,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4424 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5223 u22 22) u100 100),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5745 u38 38),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,Z7048,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4730,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,(R Z5334 u50 50),Z1583,Z1583⟩,⟨(R u57 Z2521 57),Z6162,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,Z7208,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u38 38) u76 76),(R Z7595 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),(R Z4881 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1808 107),(R Z5482 u50 50),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2884 56),Z6741,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4263,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1220 84),(R (R Z4997 u78 78) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u56 Z2047 56),Z5627,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6881,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R Z4495 u100 100),Z456,Z456⟩,⟨(R u84 Z1425 84),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5817 u50 50),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3441,Z7088,Z3441,Z3441⟩⟩,⟨⟨Z794,(R (R Z4770 u22 22) u76 76),Z794,Z794⟩,⟨Z1603,(R Z5358 u100 100),Z1603,Z1603⟩,⟨(R Z2611 u118 118),(R Z6342 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,(R Z7299 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4044 u76 76),(R Z7692 u28 28),(R u65 Z65 65)⟩,⟨Z1023,(R (R (R Z4926 u22 22) u38 38) u78 78),Z1023,Z1023⟩,⟨(R (R Z1895 u38 38) u53 53),Z5519,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),(R Z6769 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5034 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5670 u100 100) u106 106),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3293 126),Z6900,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4567 u50 50) u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1476,(R (R Z5275 u22 22) u106 106),Z1476,Z1476⟩,⟨(R u107 Z2434 107),(R Z5862 u50 50),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,(R Z7131 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4791 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1644,Z5392,Z1644,Z1644⟩,⟨Z2646,(R Z6454 u28 28),Z2646,Z2646⟩,⟨Z3758,(R Z7415 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4084 u78 78) u106 106),(R Z7748 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z4950 u78 78),Z1119,Z1119⟩,⟨Z1961,(R Z5550 u106 106),Z1961,Z1961⟩,⟨(R u57 Z3031 57),(R Z6791 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4351,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1328,(R Z5201 u22 22),Z1328,Z1328⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5707 u100 100),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨Z638,Z4648,Z638,Z638⟩,⟨(R u126 Z1541 126),Z5313,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6026,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3569,Z7161,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4816 u76 76) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),Z5423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6602,Z2666,Z2666⟩,⟨Z3859,(R Z7454 u16 16),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u76 76) u78 78),Z7532,(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1763 u106 106),(R Z5453 u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2830 56),(R Z6716 u16 16),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z247,(R (R Z4216 u22 22) u106 106),Z7801,Z247⟩,⟨(R u71 Z1167 71),(R (R Z4979 u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R (R Z5598 u38 38) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3116 108),Z6856,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4432 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5229 u22 22) u50 50),Z1384,Z1384⟩,⟨Z2325,(R Z5763 u106 106),Z2325,Z2325⟩,⟨Z3413,(R Z7068 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4737 u76 76) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,(R Z5340 u100 100),Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z6194 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7249 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4012 u76 76) u106 106),Z7603,(R u1 Z37 1)⟩,⟨(R u84 Z1011 84),(R Z4887 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1822,(R Z5494 u50 50),Z1822,Z1822⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6746,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4271 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z5005 u38 38) u78 78),Z1235,Z1235⟩,⟨Z2058,Z5636,Z2058,Z2058⟩,⟨Z3243,Z6887,Z3243,Z3243⟩⟩,⟨⟨Z461,(R Z4512 u100 100),Z461,Z461⟩,⟨Z1433,(R (R Z5257 u22 22) u100 100),Z1433,Z1433⟩,⟨Z2415,(R Z5823 u50 50),Z2415,Z2415⟩,⟨Z3447,Z7100,Z3447,Z3447⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4774 u22 22) u76 76) u106 106),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5365 u38 38),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2620,Z6374,Z2620,Z2620⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4056 u22 22) u78 78),Z7713,(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1902,(R Z5525 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6774,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4315,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5041 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5682 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6920,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4582 u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1485,(R Z5287 u22 22),Z1485,Z1485⟩,⟨(R u107 Z2439 107),Z5962,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3506,(R Z7136 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R Z4797 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,Z5398,Z1653,Z1653⟩,⟨Z2652,Z6514,Z2652,Z2652⟩,⟨Z3763,(R Z7427 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4100 u50 50) u78 78),(R Z7753 u28 28),(R Z162 u20 20)⟩,⟨(R Z1127 u118 118),(R (R Z4954 u78 78) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1971 u118 118),Z5565,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6811,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4371,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1338,(R Z5208 u22 22),Z1338,Z1338⟩,⟨(R u107 Z2230 107),(R (R Z5715 u38 38) u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,(R Z6994 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u78 78),Z4666,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1554,Z5319,Z1554,Z1554⟩,⟨(R u108 Z2486 108),(R Z6062 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩,⟨⟨Z907,(R Z4824 u76 76),Z907,Z907⟩,⟨(R u65 Z1698 65),Z5430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2683 56),Z6626,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3863,(R Z7465 u16 16),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u22 22) u76 76),(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R (R Z4861 u76 76) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1771,(R Z5463 u38 38),Z1771,Z1771⟩,⟨(R u117 Z2864 117),Z6732,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z285,(R Z4235 u22 22),Z7810,Z285⟩,⟨(R u71 Z1174 71),(R (R Z4985 u50 50) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z5609 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z6861,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4467,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z5236 u22 22) u38 38),Z1389,Z1389⟩,⟨(R Z2342 u125 125),(R Z5769 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R (R Z7072 u16 16) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4743 u76 76) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,(R Z5346 u50 50),Z1592,Z1592⟩,⟨(R u121 Z2548 121),Z6226,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7258,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4021 u76 76),Z7625,(R u1 Z41 1)⟩,⟨(R u84 Z1015 84),(R (R Z4893 u50 50) u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1830,Z5502,Z1830,Z1830⟩,⟨(R u57 Z2940 57),Z6751,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4283,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5014 u78 78) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5645,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3256,(R Z6891 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R (R Z4531 u38 38) u50 50),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1447,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1447,Z1447⟩,⟨(R Z2426 u43 43),Z5831,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3454,(R Z7118 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z811,(R (R Z4782 u22 22) u76 76),Z811,Z811⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5374 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6398,Z2633,Z2633⟩,⟨Z3737,(R Z7360 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R Z4063 u78 78),(R Z7736 u28 28),Z88⟩,⟨(R u117 Z1067 117),(R Z4938 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5531 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6782 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4327 u38 38),Z334,Z334⟩,⟨Z1315,(R Z5049 u78 78),Z1315,Z1315⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5688 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z6938 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4624,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1496 u125 125),(R Z5296 u22 22),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2444 107),Z5986,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4801 u76 76) u100 100),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1657,(R Z5406 u50 50),Z1657,Z1657⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩,⟨Z3823,(R Z7439 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4119 u78 78),(R Z7761 u28 28),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z4960 u50 50) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u118 118),(R Z5575 u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3057 121),(R Z6839 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4384 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5212 u22 22) u106 106),Z1355,Z1355⟩,⟨(R u107 Z2241 107),(R Z5727 u38 38),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,(R Z7000 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4676 u50 50),Z657,Z657⟩,⟨Z1563,Z5325,Z1563,Z1563⟩,⟨(R u108 Z2493 108),Z6098,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3593,(R Z7191 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z917,(R Z4831 u76 76),Z917,Z917⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2707 84),Z6646,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3875,(R Z7472 u16 16),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36060 ok36060)
