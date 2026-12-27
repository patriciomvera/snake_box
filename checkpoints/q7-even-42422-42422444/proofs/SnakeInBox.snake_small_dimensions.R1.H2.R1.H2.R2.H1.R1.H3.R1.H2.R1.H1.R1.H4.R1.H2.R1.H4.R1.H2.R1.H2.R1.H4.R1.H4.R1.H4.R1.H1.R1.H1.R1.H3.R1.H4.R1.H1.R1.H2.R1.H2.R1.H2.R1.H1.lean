import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 128654404042796) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 16443179088) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584129097) (lf 909828289865531414) (lf 7584129097) (lf 7584129097))) (node (node (lf 1400971) (lf 1116978478555529244) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 15033172026) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973286983) (lf 792723697592205320) (lf 5973286983) (lf 5973286983)) (node (lf 141303419363505) (lf 7969903254934091546656) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 15033524320) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 125358687682646) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134419) (lf 8781316788803793485836) (lf 14430134419) (lf 14430134419)) (node (lf 2105585) (lf 909828291610361904) (lf 2105585) (lf 2105585))) (node (node (lf 18143888236565) (lf 1035937872303685656) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719541) (lf 134704670638088) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 6051252713483388846100) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 8486367063997741006900) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 855760899175186440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690250) (lf 828750302701420570) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647185) (lf 981883684142137396) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1117019159478976570) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490503876) (lf 101166478606344) (lf 13490503876) (lf 13490503876)) (node (lf 2023651) (lf 909828290805055524) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 1035945571099918422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 7453205258689818394636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 108863999836230) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 1035953265466703896) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414162721943142426) (lf 1103492969312894996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 828755799856988180) (lf 15504023779) (lf 15504023779)) (lf 3424565))) (node (node (node (lf 2483134469) (lf 94567060045848) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 9150666023434607001652) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 909808493555515400) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929895) (lf 7453277323980437848090) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 1035927979182309430) (lf 1695879) (lf 1695879)) (node (lf 6936768500368374268044) (lf 136352327729216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15839346884) (lf 118759604551688) (lf 15839346884) (lf 15839346884)) (node (lf 2040055) (lf 855785095410728998) (lf 2040055) (lf 2040055))) (node (node (lf 963870385950048390) (lf 1117018061242564708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447573) (lf 9150666042126304673878) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 7010555458514021908492) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 972885277557784644) (lf 3293453) (lf 3293453))) (node (node (lf 1319071) (lf 109961632350236) (lf 1319071) (lf 1319071)) (node (lf 11732417495893935505438) (lf 1103473178908606496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820260036) (lf 891794095449096212) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309887))) (node (node (node (lf 1237127) (lf 128652189450264) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8412724203990356328502) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 747682203089190920) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194287) (lf 747685504442744864) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1035933476740448320) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1071967769371164680) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 7305703380186586021930) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 11543085080) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957911) (lf 8855491124144743727206) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 6493929535256949604372) (lf 120410617757850) (lf 120410617757850)) (lf 3195163)) (node (node (lf 87046201075363972919787536) (lf 9150620974244193681436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421857) (lf 1103492970520854566) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941351) (lf 7969714098252183502870) (lf 135805726941351) (lf 135805726941351)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 134703328395332) (lf 1597507) (lf 1597507)) (node (lf 1621361844068073544) (lf 7305793441184017317910) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 9887580933094851559428) (lf 11543863340) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884532267570048622602) (lf 16107044922) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416069) (lf 90165322481672) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011731837104) (lf 828753601907441700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29138736029715) (lf 15301959780) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 123159932829786) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 5903651734897633214476) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 7453376415266868084784) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378261) (lf 14630469656) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184567) (lf 1103475376589717516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 7010483405318030360596) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260715))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 119858847760436) (lf 12148056227) (lf 12148056227)) (node (lf 1459221259480481796) (lf 1071933684510195720) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1071985919098699946) (lf 6272631660065350516762) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 1080962875944468532) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 8412616123096857378880) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175256455500754599946) (lf 909820588183601160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 882795692287361060) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 1117010364661170262) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 7453223273088327909388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 972888582535184458) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 1117019159478976536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 1103469879702585366) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 7010555462912068419604) (lf 15772475619) (lf 15772475619)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990211) (lf 720658405899026440) (lf 47834057990211) (lf 47834057990211)) (node (lf 13503521126143666995246) (lf 7453367395972985421850) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7600842271574581133446) (lf 1116992772206690358) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709974640019669132) (lf 8855446067257749012544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15839297676) (lf 104458973855752) (lf 15839297676) (lf 15839297676)) (node (lf 2023655) (lf 101166210482214) (lf 2023655) (lf 2023655))) (node (node (lf 13745439023113) (lf 1117019160485757030) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 9150666044325327929434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 7453340366678639755276) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260687) (lf 972888576092667978) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 1103486373048336416) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820014244) (lf 8781559987581718446100) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 136348770959384) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8855464076158700388406) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 891797393312530440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 909828290536620064) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 963880280480464968) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 8486466154184659615816) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 5903624713299868942348) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105533) (lf 909828291207708714) (lf 2105533) (lf 2105533))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 134700240912392) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101288663) (lf 7453160227091591118868) (lf 15101288663) (lf 15101288663)) (lf 3178785)) (node (node (lf 106113677893777) (lf 8486313016404165951532) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1103490771766001706) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 7305649325995941199894) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 8486322028001467220020) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 134703731048522) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 891795194960723990) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537279629) (lf 1116987274916986924) (lf 10537279629) (lf 10537279629)) (node (lf 129204361715875) (lf 1080983764853276730) (lf 129204361715875) (lf 129204361715875)) (node (lf 4899512329) (lf 855775192826560520) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 7010528450110397169700) (lf 974899) (lf 974899))) (node (node (lf 10182728842672787832836) (lf 16107044871) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686381) (lf 131956025983066) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419557713788950) (lf 828747003226963980) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248821441) (lf 8781560002974881234992) (lf 17248821441) (lf 17248821441))) (node (node (lf 1946329101) (lf 15704342552) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 1103464382010146836) (lf 16711622837) (lf 16711622837)) (node (lf 141302345441441) (lf 7969714097152671875092) (lf 141302345441441) (lf 141302345441441)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 128654940913716) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 738671705165299720) (lf 15369543875) (lf 15369543875)) (node (lf 15906726061) (lf 828753601236353050) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302673) (lf 864791193073483830) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 9150485886046581620800) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 891809487940616200) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 8781559996377811468324) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 1053965467436007520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 7010510422517748121612) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 7453367415764194721854) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 98966515908636) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1103478675795738646) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 891813891221798932) (lf 15772442787) (lf 15772442787)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 1105944) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 126456051843126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 101165136265224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 7969903251635556663322) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 1138746) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150611986836148224064) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 972885277557686280) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7453340380972290916390) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 1117024658312331376) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 8855473106447699329120) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 909804095912099852) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326229)) (node (node (lf 35736342732825) (lf 136349911810076) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 1103475378200330276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 7453178242589612261398) (lf 7449927719) (lf 7449927719)) (lf 3342661))) (node (node (node (lf 9740205143287027277830) (lf 10470088732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12349391012) (lf 9150666024534118629430) (lf 12349391012) (lf 12349391012)) (node (lf 1646665) (lf 101165807435784) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 7305793446681575456800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 1080973871060746312) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 8855464086054305038408) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540187664) (lf 6493920523659648335884) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140753864851644) (lf 7453367404769078444074) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 120407194837147) (lf 125351036928024) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617327796375) (lf 134701583253512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843407) (lf 6051225691885624573972) (lf 1843407) (lf 1843407)) (lf 3293473)) (node (node (lf 864779649745649808) (lf 8412580083304722071596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171361) (lf 1103489672657010736) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1053941275965210676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 738667307118723080) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 8781559988681230073878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11611119757) (lf 12080701492) (lf 11611119757) (lf 11611119757)) (node (lf 1053936882281627786) (lf 1035953265466703930) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973286921) (lf 91264834125832) (lf 5973286921) (lf 5973286921)) (node (lf 2023669) (lf 8781415881189735350308) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 16644104312) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460881) (lf 128657893703776) (lf 12953460881) (lf 12953460881)) (node (lf 14564384919) (lf 6272613637970259607564) (lf 14564384919) (lf 14564384919)) (node (lf 3227907) (lf 909834889216999492) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 1026940568519524376) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 1103475377126588436) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 828753600833699860) (lf 7181475939) (lf 7181475939)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 8486511179185817124916) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 101165002031112) (lf 15369543813) (lf 15369543813)) (node (lf 1941733) (lf 828755800259641370) (lf 1941733) (lf 1941733))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 125357211287616) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906463941) (lf 107764488110088) (lf 15906463941) (lf 15906463941)) (node (lf 8121147479) (lf 7453250308979743342630) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 1035953267949748324) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856916) (lf 8855464093750886432854) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769417) (lf 7305676342096147333132) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7969903271426765963326) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 10469457948) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 1103492969447112726) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778560549) (lf 7453340371076686266388) (lf 6778560549) (lf 6778560549)) (lf 3162431))) (node (node (node (lf 73735) (lf 123154362794008) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 8486466144289054965814) (lf 12282355879) (lf 12282355879)) (node (lf 113812943986883) (lf 82468740972552) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090799) (lf 828753601639006240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 900825487919087680) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 972886377069330440) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 909818389563260966) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233353) (lf 10469212184) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512780695877238806) (lf 8855473108646722584676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 5903633724897170210836) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 53330676293657) (lf 8486529180390187106332) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 134701180911652) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 7010483406417541988374) (lf 131407143526599) (lf 131407143526599)) (lf 3260743))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 13422362682) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 87966299193352) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 7453376406470775062560) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 14362435670) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 9150620998433449492552) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (node (lf 2023663) (lf 909820588586516522) (lf 2023663) (lf 2023663))) (node (node (lf 981871590655615114) (lf 1053947873035026456) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9076653869361651925142) (lf 134703328296968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794207) (lf 7010456383720266088468) (lf 1794207) (lf 1794207)) (lf 3211559)) (node (node (lf 1008911880453079184) (lf 119858310889516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197695649) (lf 1103500667773452336) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121098343) (lf 7453250300183650320406) (lf 8121098343) (lf 8121098343)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 131952938975276) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595480224) (lf 134706147819630) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121000009) (lf 972878684648833046) (lf 8121000009) (lf 8121000009))) (node (node (lf 1663115) (lf 819749699509993516) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 15301640250) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166964745) (lf 855774093314916360) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753663541484) (lf 8781559994178788212768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 126458199326806) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 5682272791614206427148) (lf 14698569923) (lf 14698569923)) (node (lf 2105569) (lf 7305766433879904206896) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236557) (lf 1080973869248479256) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 134706147213320) (lf 12416639157) (lf 12416639157)) (node (lf 6510288977) (lf 6125039689778361270292) (lf 6510288977) (lf 6510288977)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 109963242962996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 891789696731021320) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690218) (lf 7305631313796454940698) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253963) (lf 1008905281906409524) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1117024657037197370) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497161414) (lf 855777391849848840) (lf 14497161414) (lf 14497161414)) (node (lf 2023635) (lf 7453340379872779288612) (lf 2023635) (lf 2023635))) (node (node (lf 98966516703364) (lf 1035945571368353878) (lf 98966516703364) (lf 98966516703364)) (node (lf 3691421747) (lf 131956697071716) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 7969714092754625363980) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1080989262411497496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559221) (lf 134700107169812) (lf 12953559221) (lf 12953559221)) (node (lf 15772459235) (lf 7010528441314304147476) (lf 15772459235) (lf 15772459235)) (lf 3473717))) (node (node (node (lf 4630618117) (lf 94567328481304) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 864791188308705334) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 81369229328392) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 909828290133966874) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433759) (lf 1053942377691824182) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 8855401031261475225664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13557596300) (lf 130854232637448) (lf 13557596300) (lf 13557596300)) (node (lf 16712130791) (lf 882806693175001126) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386419851398) (lf 1053968765970890854) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101716973625493) (lf 9150612001129799385178) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 7453277316283856453644) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 909835981749305414) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 117658213859356) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893667069982) (lf 1103475377931894816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1099008066820260004) (lf 7969885233938512265236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3350935))) (node (node (node (lf 1368199) (lf 131950455947288) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8486511180285328752694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 765696601867108360) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040943847) (lf 828755800662294560) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456909) (lf 1116998270033264704) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 118753162035208) (lf 1958095) (lf 1958095)) (node (lf 1153058410180837560) (lf 7453277332776530870314) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 50031738724379) (lf 1026915279751708696) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 9150666050922397696102) (lf 105015777091751) (lf 105015777091751)) (node (lf 794715) (lf 828744804740546580) (lf 794715) (lf 794715)) (lf 3244315)) (node (node (lf 106113677910173) (lf 9150666010240467468316) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389105) (lf 134701315129382) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 8781370837496880168982) (lf 131407143297191) (lf 131407143297191)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 8855473077860397006892) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 134703462613062) (lf 4765294659) (lf 4765294659)) (node (lf 1621361844068057160) (lf 7453367393773962166294) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 9887652990688889487364) (lf 963864887586111532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 16643981370) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1071946878649925640) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541424) (lf 7010510435711887654948) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 125358956118106) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 6051225687487578062860) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 891809488611885104) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378253) (lf 15033171992) (lf 1946378253) (lf 1946378253)) (node (lf 16711622839) (lf 1103478675124649996) (lf 16711622839) (lf 16711622839)) (node (lf 17248821465) (lf 7305631310497920057364) (lf 17248821465) (lf 17248821465)) (lf 3309867))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 1459221259681832964) (lf 675621309442588680) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16175177963) (lf 6493992588950267789338) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 1116991672695062580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8486403099391829803072) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175328513094792527882) (lf 93463857414152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1728691) (lf 7453376408669798318116) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 1026940571136852058) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 1071967774337515594) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413179532) (lf 1080992560946429976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 1103472078725873686) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 7305703368091958116372) (lf 15504007363) (lf 15504007363)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 100064886702104) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 119858981978166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151012419) (lf 747680004065902600) (lf 56630151012419) (lf 56630151012419)) (node (lf 110620845065368920025317422) (lf 7453376403172240179226) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 8486529200181396406336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 891820483057057800) (lf 1695823) (lf 1695823)) (node (lf 2023639) (lf 972878685722574886) (lf 2023639) (lf 2023639))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857884217955877012) (lf 8486529217773582450784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 7453367388276404027404) (lf 123159866687688) (lf 123159866687688)) (lf 3293455)) (node (node (lf 1302679) (lf 126454307012636) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 1103492970118201376) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 972858889278717972) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 810733704162213916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 9150611981338590085174) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 909811792090447880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 972878685319921696) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 8855419050058031251528) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007277) (lf 972878685991010346) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 12214255640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 134700912082952) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843419) (lf 675621313334919188) (lf 1843419) (lf 1843419)) (lf 3211553)) (node (node (lf 123705863938193) (lf 100067101294636) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 1103492970789290026) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 7453223278585886048278) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 12080070708) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 134704670638160) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 7969885235038023893014) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611021453) (lf 819754097556504628) (lf 11611021453) (lf 11611021453)) (node (lf 783720904639398026) (lf 1026943867054456890) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5973352521) (lf 882796790993436680) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 7305676355290286866468) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 16107233392) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751766673) (lf 136354072559706) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384979) (lf 7305604284502109274124) (lf 14564384979) (lf 14564384979)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 16107044888) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1103469879568367636) (lf 16711688377) (lf 16711688377)) (node (lf 140752589619360) (lf 6272631656766815633428) (lf 140752589619360) (lf 140752589619360)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 131953475846196) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 747678904554258440) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 7010510430214329516058) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 900819990360948790) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246211) (lf 909823886718533640) (lf 15772246211) (lf 15772246211)) (node (lf 2007221) (lf 6494019617145101828134) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 1080987064931844192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 819754100241744018) (lf 8412697199984778100822) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882121) (lf 7453232280287582666764) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 7453376422963449479230) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 8486313007608072929308) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 134702523662358) (lf 35738356244535) (lf 35738356244535)) (node (lf 8634112179769926238370) (lf 909828289731313684) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440955))) (node (node (node (lf 13221798021) (lf 1138712) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 855766396733407240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192090855) (lf 6125057710773940551712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 117656804573242) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8855473088855513284672) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1071964470836232200) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 7453367402570055188518) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 819740897712504856) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 9150621011627589025888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 7969903243938975268876) (lf 136354476007624) (lf 136354476007624)) (lf 3162391)) (node (node (lf 53328528777241) (lf 8412679153700431380508) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 1103478676735262756) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 6125039690877872898070) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 1138699) (lf 10470121500) (lf 1138699) (lf 1138699)) (node (lf 12349472934) (lf 12885426234) (lf 12349472934) (lf 12349472934)) (node (lf 44535120453701) (lf 855771894291628040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 7453367399271520305184) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 828743704692031500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105583) (lf 7453376411968333201450) (lf 2105583) (lf 2105583))) (node (node (lf 120407060603027) (lf 128649974464536) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 134701985955848) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843359) (lf 6272586620770541846548) (lf 1843359) (lf 1843359)) (lf 3195173)) (node (node (lf 1008894837821505680) (lf 109962706092076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557105825) (lf 1103490772168654896) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584145509) (lf 7453232285785140805654) (lf 7584145509) (lf 7584145509)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7379562419573154644020) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 747674506507681800) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 6051252716781923729434) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053937981793255562) (lf 1080989262411497530) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119310502125765) (lf 972868784883023880) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 16644137080) (lf 85771907383428) (lf 85771907383428)) (node (lf 16174817457) (lf 131956428636256) (lf 16174817457) (lf 16174817457)) (node (lf 119311441649815) (lf 828750301761896460) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 107764488208452) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1026943867054456856) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 1103478675661520916) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 7453232284685629177876) (lf 7181492323) (lf 7181492323)) (lf 3326257))) (node (node (node (lf 2483101701) (lf 1105931) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 855765297221763080) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 7010528444612839030810) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 13624713357) (lf 108863999754248) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 8781415882289246978086) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1080989263955099748) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 9150611998930776129622) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287234073) (lf 7453250294686092181516) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 891820483728162884) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148527) (lf 1103500666028621846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 7969849205141493235732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211583))) (node (node (node (lf 188423) (lf 125353386082328) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8412697182392592056374) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 972859988789870600) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175194343) (lf 7231871362397781671968) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 1071965570347876360) (lf 1695947) (lf 1695947)) (node (lf 141303956054201) (lf 7969903258232626429990) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421454868) (lf 1026906483658555416) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512784544503480342) (lf 9150621013826612281444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569931) (lf 6051207677487115059220) (lf 14698569931) (lf 14698569931)) (lf 3408153)) (node (node (lf 87045020344130017658339344) (lf 8855464061865049227292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926222913568) (lf 1103512761596231716) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526567) (lf 7305631311597431685142) (lf 131407143526567) (lf 131407143526567)) (lf 3293511))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 963880277192015930) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852103) (lf 972865486348091400) (lf 48933703852103) (lf 48933703852103)) (node (lf 7583965233) (lf 891800692518862880) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 9150666034429723279432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 7453151215494289850380) (lf 5839151171) (lf 5839151171)) (node (lf 1958079) (lf 7969903260431649685546) (lf 1958079) (lf 1958079))) (node (node (lf 981870491076804746) (lf 1080969471201902616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076626847213796245654) (lf 134703462531080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761487) (lf 7305604288900155785236) (lf 1761487) (lf 1761487)) (lf 3227943)) (node (node (lf 1008911880453062800) (lf 123156845821996) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197630113) (lf 1103512762401538096) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584145481) (lf 7969759134248457289750) (lf 7584145481) (lf 7584145481)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 136350985551916) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933327044768) (lf 1103492972131467326) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121098313) (lf 7305766419586253045782) (lf 8121098313) (lf 8121098313))) (node (node (lf 1155085) (lf 94567328596012) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 15435874362) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528713) (lf 891802890870751240) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011731837104) (lf 972865486348484640) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 6272568601973985820684) (lf 14698569875) (lf 14698569875)) (node (lf 2105537) (lf 7453340386469849055280) (lf 2105537) (lf 2105537))) (node (node (lf 2214830107) (lf 1117002666804314136) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297269) (lf 1103463281961631756) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510223393) (lf 6272613642368306118676) (lf 6510223393) (lf 6510223393)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 8486403092794760036404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459205866317692932) (lf 909804095508938760) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071986469458493610) (lf 7453205266386399789082) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385055) (lf 1026919680415924276) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 109964048269376) (lf 26941055082509) (lf 26941055082509)) (node (lf 14497161412) (lf 882798990016725000) (lf 14497161412) (lf 14497161412)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1080981567642140758) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 6272631652368769122316) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 1071965575314260038) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228692) (lf 1117018059967332376) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 1103500665894404116) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3522869))) (node (node (node (lf 2483200005) (lf 98965106622488) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 12214288438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 972858889278226440) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897103) (lf 972878684917268506) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 8855419045659984740416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15839346828) (lf 891817184522125320) (lf 15839346828) (lf 15839346828)) (node (lf 16712130775) (lf 891813892429758502) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551422750854) (lf 1080990363466727526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 8855473103149164445786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 7969786150348663422988) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 7969903275824812474438) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 1103478676466827296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099004218327990436) (lf 909808493958610964) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375425))) (node (node (node (lf 1630343) (lf 131950724382744) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8855446061760190873654) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 792718200033984520) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411994831) (lf 7453250305681208459296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 5534689831825006821388) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 7969786166841337839658) (lf 2105589) (lf 2105589))) (node (node (lf 32437673615379) (lf 1053936877918584856) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091735) (lf 134699569741832) (lf 105015777091735) (lf 105015777091735)) (node (lf 745501) (lf 7010438369321756573716) (lf 745501) (lf 745501)) (lf 3277083)) (node (node (lf 123705863954589) (lf 98967589650476) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389089) (lf 1103512761730449446) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 6125057705276382412822) (lf 135805189808295) (lf 135805189808295)) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1103500669249847366) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 882787995705966614) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605194) (lf 1035922481624170540) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129204361732267) (lf 1026938369496236090) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973286981) (lf 765703198936973320) (lf 5973286981) (lf 5973286981)) (node (lf 140753663525040) (lf 7453232293481722200100) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 29138736029701) (lf 15435874315) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460909) (lf 126458467762266) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 6272586616372495335436) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952545) (lf 909823887121399856) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 15301640216) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1103490769752735756) (lf 12953526453) (lf 12953526453)) (node (lf 15101272225) (lf 7453205263087864905748) (lf 15101272225) (lf 15101272225)) (lf 3375405))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495683) (lf 693635708220506120) (lf 13490495683) (lf 13490495683)) (node (lf 15906726117) (lf 7453223280784909303834) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 1116991672963498036) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8633977051981774651456) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 1071950177184858120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108019663920054450) (lf 891802891542118436) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447000599) (lf 1053962168901124186) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 6272640659568023879692) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 118759604551760) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1117024657037197336) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1103473178237517846) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 7453277320681902964756) (lf 15504007331) (lf 15504007331)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 9328607256) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 765694402843820040) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143666798638) (lf 891797393983979546) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1140957193) (lf 109960491499578) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8634103152771341254720) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 909834881834975240) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 1071957877524906022) (lf 2023607) (lf 2023607))) (node (node (lf 18143619768329) (lf 1117021359777448042) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424645268) (lf 8855464099248444571744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007638) (lf 7453376395475658784780) (lf 136354476007638) (lf 136354476007638)) (lf 3326223)) (node (node (lf 1564831) (lf 128653330300956) (lf 1564831) (lf 1564831)) (node (lf 12819292335) (lf 134700912476192) (lf 12819292335) (lf 12819292335)) (node (lf 6913024071) (lf 6051225692985136201750) (lf 6913024071) (lf 6913024071)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8855473083357955145782) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466157489772093574) (lf 747685501624123400) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911055) (lf 7305766425083811184672) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1026930675532202056) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 8855446071655795523656) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 6124985642184786214924) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007229) (lf 7305766430581369323562) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897477251082) (lf 475160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 134701180551176) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255887) (lf 7969669061156398088212) (lf 15101255887) (lf 15101255887)) (lf 3244321)) (node (node (lf 123708011454621) (lf 11543199788) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 1103500667370799146) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108012517094375590) (lf 828753600967917590) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293521)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1026919677798334516) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 134706147213392) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 909809593470238742) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537246853) (lf 864790093830291508) (lf 10537246853) (lf 10537246853)) (node (lf 8633859947400709554314) (lf 1035951066443415610) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 891803990382395400) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 7453250307880231714852) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 16107044875) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 125359358771296) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 7453178237092054122508) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 16643981336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1116998273120780468) (lf 1103472078591655956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1859683) (lf 7453223277486374420500) (lf 1859683) (lf 1859683)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 136351522422836) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 765693303332175880) (lf 13490495621) (lf 13490495621)) (node (lf 1974509) (lf 7453232287984164061210) (lf 1974509) (lf 1974509))) (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 119859653066816) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772377291) (lf 96762392346632) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 1117015862219309152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8486529212276024311894) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 6494019602851450667020) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 891817185193279550) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 1103486372377247766) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 101165002522644) (lf 1876069) (lf 1876069)) (lf 3473723))) (node (node (node (lf 882795696851353733) (lf 117656804573208) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12282290339) (lf 131953610063926) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 891795194289242120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194347) (lf 7453223284083444187168) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 126453166161978) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 909835981346619400) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7453376409769309945894) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 85765799510040) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578662) (lf 9150666047623862812768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 53330676293661) (lf 8412724189696705167388) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 134702523777060) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912794663) (lf 6272613643467817746454) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 106507) (lf 963856091224653852) (lf 106507) (lf 106507)) (node (lf 12349472932) (lf 1026926274868150330) (lf 12349472932) (lf 12349472932)) (node (lf 48933166964805) (lf 891800691847462920) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211025) (lf 882793493264105504) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 1117002668079775816) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 8634112164368642523208) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078722576) (lf 7010429357724455305228) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248936127) (lf 891806190077001770) (lf 17248936127) (lf 17248936127))) (node (node (lf 711654513434574986) (lf 12885426200) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7010591510958326464662) (lf 16443179016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794263) (lf 6493947549655459119124) (lf 1794263) (lf 1794263)) (lf 3227941)) (node (node (lf 1008911880453079196) (lf 8486403088396713525292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 1103492971191943216) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016421) (lf 747680006884605974) (lf 8121016421) (lf 8121016421)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 105565196386356) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 765688905285599240) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 6272613645666841002010) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 963869285364187188) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1117018059967332410) (lf 1417261) (lf 1417261)) (node (lf 118760746303684) (lf 1071947978161569800) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007251) (lf 7453277329477995986980) (lf 2007251) (lf 2007251))) (node (node (lf 98966516703378) (lf 1008923973335646294) (lf 98966516703378) (lf 98966516703378)) (node (lf 16174686353) (lf 136354475212896) (lf 16174686353) (lf 16174686353)) (node (lf 14430134471) (lf 7010483400919983849484) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 1035951066443415576) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629418) (lf 134702523645972) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 7969741118750436147220) (lf 6913024067) (lf 6913024067)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 882786895388639240) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 7453250302382673575962) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 128655746220096) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906463885) (lf 111063023042568) (lf 15906463885) (lf 15906463885)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1080989264223535204) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 8855473100950141190230) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 7969759128750899150860) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 8412580074508629049372) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148511) (lf 1103492969715548186) (lf 34638576148511) (lf 34638576148511)) (node (lf 125909316706469) (lf 882786896194338836) (lf 125909316706469) (lf 125909316706469)) (lf 3244351))) (node (node (node (lf 319495) (lf 125353654517784) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 8486484158687564480566) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 1071939182068416520) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058031) (lf 7305658338692754096160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436088337) (lf 12886040640) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 111056043720712) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284696) (lf 8781559997477323096102) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573015638421438472) (lf 1035913683047514136) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 9150639028225121796196) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569883) (lf 6124994653782087483412) (lf 14698569883) (lf 14698569883)) (lf 3490073)) (node (node (lf 87046200935750735069642768) (lf 9150611967044938924060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421881) (lf 134702523793446) (lf 106115691421881) (lf 106115691421881)) (node (lf 127008828350631) (lf 7453205264187376533526) (lf 127008828350631) (lf 127008828350631)) (lf 3342663))) (node (node (node (lf 1155211) (lf 1026906486276390940) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 1080973869248479290) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416071) (lf 747687700647411720) (lf 5436416071) (lf 5436416071)) (node (lf 1657386792661942320) (lf 7969885240535582031904) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 119861129461846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151123) (lf 666609716033650700) (lf 5839151123) (lf 5839151123)) (node (lf 140753999085758) (lf 8781559999676346351658) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 981871590588432522) (lf 13422362648) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651826838) (lf 134703730999304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761439) (lf 7453178241490100633620) (lf 1761439) (lf 1761439)) (lf 3260711)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 134703463465030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121016393) (lf 7010555464011580047382) (lf 8121016393) (lf 8121016393)) (lf 3539301))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 8412679162496524402732) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 1103490773510832196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1621357445350457416) (lf 7453340372176197894166) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 15704342586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 909817289648668680) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990128) (lf 6272640672762163413028) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 15944596496403) (lf 15301640203) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 7453160222693544607756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018097) (lf 7453367408067613327408) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 14362001432) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 1103472078054785036) (lf 12953526455) (lf 12953526455)) (node (lf 53332287299617) (lf 828750302298767380) (lf 53332287299617) (lf 53332287299617)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 8855337974269622157364) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 76971182751752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062978719843958954) (lf 7969714100451206758426) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647199) (lf 1053941278180196404) (lf 647199) (lf 647199)) (node (lf 11068262641749675245580) (lf 7896107289032050409536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 891806189405683720) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7453367401470543560740) (lf 1859795) (lf 1859795))) (node (node (lf 47830433718291) (lf 1117010364392734806) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 128658296356966) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 7010501415318493364236) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 111063023091786) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228684) (lf 1080990361923141656) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 1103466581167652886) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 7969759133148945661972) (lf 15369789603) (lf 15369789603)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 98965375057944) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 693636807732150280) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 7453340374375221149722) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 1080963975456096310) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 8412724209487914467392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129755929673868) (lf 909831583300042760) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130743) (lf 909828290939273254) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 1080990363735162982) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 9150621008329054142554) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 909828289194442764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 972886377069412422) (lf 3244303) (lf 3244303))) (node (node (lf 1302683) (lf 123155772080156) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 134702523744288) (lf 12953575607) (lf 12953575607)) (node (lf 9003074083391570215076) (lf 7969903248337021779988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 136348502523928) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508069) (lf 8486529194683838267446) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 855768595756695560) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411994799) (lf 7453277327278972731424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 96767761850508) (lf 13422911560) (lf 96767761850508) (lf 96767761850508)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 5682263784414951669772) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105581) (lf 8781442906086034505770) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 12080021528) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505339063) (lf 134700106678280) (lf 135802505339063) (lf 135802505339063)) (node (lf 794653) (lf 7305586274501646270484) (lf 794653) (lf 794653)) (lf 3293467)) (node (node (lf 123708011454623) (lf 8412526040109193527340) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744825) (lf 1103478677137915946) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846534) (lf 6272631657866327261206) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1103512763877933126) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 7453376400973216923670) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 1116987274648551468) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 1026940568519524410) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166948361) (lf 101166210138120) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 6494019616045590200356) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 15704612970) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 128657491050586) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788998) (lf 6493947545257412608012) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248952513) (lf 7969903263730184568880) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830101) (lf 15435874328) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 134699570298892) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821409) (lf 720657309608706068) (lf 17248821409) (lf 17248821409)) (lf 3440941))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 720657306387382280) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941739) (lf 6272640667264605274138) (lf 1941739) (lf 1941739))) (node (node (lf 1187975) (lf 100064886734902) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8855337980866691924032) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 855780690384781320) (lf 15772278987) (lf 15772278987)) (node (lf 2040053) (lf 909817290051633188) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 1117012563684425818) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 136355146301546) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 828753600296828940) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 864795044384964764) (lf 1103475377260806166) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772442819) (lf 882806691967041556) (lf 15772442819) (lf 15772442819)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 109960223064088) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 125356540198966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 792716001010696200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503521126143398363182) (lf 909811792493494298) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731789) (lf 1105978) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8855464081656258527296) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 107757508788232) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 7305766428382346068006) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233367) (lf 1117024658043895920) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 9150612004428334268512) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 891789697402585100) (lf 136354006221000) (lf 136354006221000)) (lf 3195157)) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 1103473179177041956) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 6272586621870053474326) (lf 7449927751) (lf 7449927751)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 85771235573788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11812520100) (lf 9150620988537844842550) (lf 11812520100) (lf 11812520100)) (node (lf 8486466157489704943750) (lf 765699900402040840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 7453340377673756033056) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1035937874786959432) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 8486529204579442917448) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 6272559594774731063308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941693) (lf 7453340383171314171946) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 123151745237016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 134701314785288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843415) (lf 5903651739295679725588) (lf 1843415) (lf 1843415)) (lf 3277089)) (node (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 134702523875376) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720617126) (lf 7010510428015306260502) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1035926877187293236) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 666609712007053320) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245323) (lf 7969903249436533407766) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11610988677) (lf 900818890849321012) (lf 11610988677) (lf 11610988677)) (node (lf 1053937981860438154) (lf 1080987063388209210) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416009) (lf 909818389160312840) (lf 5436416009) (lf 5436416009)) (node (lf 1666396739890462770) (lf 7969759141945038684196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626117) (lf 16107266160) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 126458870415456) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384967) (lf 7969687071156861091852) (lf 14564384967) (lf 14564384967)) (node (lf 3195139) (lf 891820490707484740) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1026938369496236056) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576115739) (lf 1103473178103300116) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 6272640663966070390804) (lf 6913040483) (lf 6913040483)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 8412697181293080428596) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 792714901499052040) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177901) (lf 6494019610548032061466) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 12214951990) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 123158187999296) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1071953475719790600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 7010528451209908797478) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 1035953267681312868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 8634103164865969160278) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882073) (lf 7010528436916257636364) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 909831583702794302) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 8412535038512355262492) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1103490770423824406) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806309) (lf 972878684514615316) (lf 6778806309) (lf 6778806309)) (lf 3522875))) (node (node (node (lf 1105927) (lf 119856096296984) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 136351656640566) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 909809593067159560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090831) (lf 7969732118148251156512) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 136348770959418) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150666030031676768320) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 108857020432392) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 891803991053746214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 864776894657298456) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 8634112179761805312100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107521051) (lf 5682272796012252938260) (lf 6107521051) (lf 6107521051)) (lf 3277079)) (node (node (lf 35736342700049) (lf 8486511165991677591580) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 1103490771363348516) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 828750302432985110) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 221195) (lf 963856091493089308) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1080969471201902650) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 909815090625380360) (lf 4899528773) (lf 4899528773)) (node (lf 7584210993) (lf 7969876233336327274528) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8855473093253559795784) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (node (lf 2105535) (lf 8781541985277836836906) (lf 2105535) (lf 2105535))) (node (node (lf 8043492070650799079562) (lf 1026926274868150296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 134702925594632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794255) (lf 828747003763834900) (lf 1794255) (lf 1794255)) (lf 3162407)) (node (node (lf 8265006124671624773776) (lf 8855337969871575646252) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695665) (lf 134701986218032) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040457) (lf 6494019608349008805910) (lf 6913040457) (lf 6913040457)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 8412580087702768582708) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 792710503452475400) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 6493974574551758274586) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 963869285632622644) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1080990361923141690) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 792726996127137800) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219))) (node (node (lf 98966046916740) (lf 1026938372113596502) (lf 98966046916740) (lf 98966046916740)) (node (lf 8855301943827497320592) (lf 126459138850916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 7305631306099873546252) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 909835988728627270) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 1080987063388209176) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629402) (lf 1103486372243030036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459523) (lf 6494019607249497178132) (lf 7181459523) (lf 7181459523)) (lf 3391797))) (node (node (node (lf 1409392645) (lf 85771235328024) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435608825923) (lf 891794094777597960) (lf 43435608825923) (lf 43435608825923)) (node (lf 1957999) (lf 7010555466210603302938) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 131954281152576) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 12348686344) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 7453277330577507614758) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 1117018060974129252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447589) (lf 9150621006130030886998) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 8781415867995595816972) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 909834882237677636) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 8486367050803601473564) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 1103472079396962336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497435301) (lf 7453376399873705295892) (lf 130307497435301) (lf 130307497435301)) (lf 3277119))) (node (node (node (lf 581639) (lf 126453166161944) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 8855419040162426601526) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 720660604922314760) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 7453232291282698944544) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 963875882433953856) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 972888576092618760) (lf 1695943) (lf 1695943)) (node (lf 1153058410315284664) (lf 7010555475006696325162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1080949679992307736) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 9150666049822886068324) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698504347) (lf 6272568606372032331796) (lf 14698504347) (lf 14698504347)) (lf 3162395)) (node (node (lf 87046201075363972919820304) (lf 8855473069064303984668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 1103490771497566246) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726941383) (lf 720658409120333846) (lf 135805726941383) (lf 135805726941383)) (lf 3162443))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 1269899) (lf 1269899)) (node (lf 32438747488291) (lf 14630469690) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535120453641) (lf 765702099425329160) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107185) (lf 909815091028377632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 123159664394326) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134467) (lf 7969660049559096819724) (lf 14430134467) (lf 14430134467)) (node (lf 2105593) (lf 8781623050071129653290) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 963880277192015896) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 16442327048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008926177661403294) (lf 7969687075554907602964) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3309863)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 134703731900490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098341) (lf 7453277321781414592534) (lf 8121098341) (lf 8121098341)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p33294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c0de83690279438e0de80c8a1c3104421d5043a0860a2a7aec0811eb9297652e8a5f0be6296a86fc05d04991d263a480aaa1bb19ec27850db82fe05a283fc05d20fd436618480c8a1af0c2c0645099815642643a150d5829201a2869c7d30e5943460bf81f0a19f0a7417d50cd8e5a01c2865c07d0106131284ec40f2139432600280689fff3ffc05550c785ae3f4a3f0c8350fc1431604082e30191430e07180c8a1830164055874310661cb40368005106d0c5e18b80c8a16b160427750018156400409847d781561d0c3a38833104a1cb43eb90b5089d12de04184b6a17f018c17280c8a17b122c27750bb80e242e681c81e0a16306dc03b90b0a16f19e427850b5800e01b2859c3511fc542c60778351206542be145800f02d142b601b808aa15740dc3c350a981ae134c84a50a5899a016420790a4a14f0164852c47f08a11d363a680aaa14702ac3a188330e5a01b2850c059029a04c284fc1690aca05ba84ec60f0959426e1d981daa13320cc3f384f0a12f40dc3f55095890a1c6e02c871aa0c705348314fd78e8602aa41bcfd70499207e41b881f0d2d422602c9088a1270e641df5091a06e1e5a847c41108cd423606a908b80b201c2844c03b00d1421e0a680d505a23f8a842c0591fe9420e02c803d092201aa840c3d505fd3f8e02c900b0fea1dfc125800f000a3f8a805c0590e6a1d648054fff9ffe09423dfc8130f7d41fe07781b500f20e641a8816920ce400c3b14fe9802a02ac7f48716a0fb1fd43c5507b80c2072c28c813ea0ef06dc03b9076a0f303c482247dd8f861f7283bc3bf02d241d63e090738fea1d9a390c721015541c63a280aa9fd70e640558feb02d13dae05584ef1ed61d0a837c2e90d0541b682b83daa0d740e40ed5069a06e1cf2833c0ef025d0a161cc8284a0cb01e414247b1906e1ec2831c05901aa06c40ed812f20061db2830c8130f11417e143905d810e416e3c587f50e81416603e80e3056e409282bc82b0f9141564c8810b1399414e8018786905720b4415474b8e9602aa828c1470671408619283389f231e0c7c882fa9f77080c8108fd28f5f0f5c7dd87aea09f09941bb504d8fe20cda825c1ed080541261928336a08f038440c504580c207241b2813ca05f0c94817504381563fa43c2504190661e0a81fc14d00d140f61e982fea07720943bd50398eda40de4128730a04f01748135035829a076a819c05b0156400409b50318f260bfa817c33704260e7a816c8390f5d40ae20984c8a05301d4152808aa00b1e1480282fca04f00e4034473b906a1cea7e7cfcf05f9059e3a187830156059c14550258096026a811c07900ba080c8079021850e407e3bc901d906a1e127ffcfff0ef5406e0f68406a03301748074ffb81560224390c74310661ce238ac7770efe1c54390872d0fb63fea80bc74701551c6e05587430e8e1c5438d872d0fae3fee7fd806ca02b20943eb50138eee403a808c77f0fea1f6a807c203049940360cd81f0a01701a4001812ea013021c17d90078e76401641a87949ffb3ff40555003904a1d52800c7551fff20943a34ffd8e923e1c09747998e421e627fdc00708a1206603e819b10313fe641987529fef016c01d80d5029a3fd60348fcd81563f343964ff390261d927efcfdf0eed3fc60da812e9fdf20cc3bb4fed906a1d823e9c8330fa53fae3b08fe9906a1d127f3c76903b905e603f81789fcb03c409e47578eae204c3be4fe3825e01a47f0c7531fbf20cc3964fdd8ed63f6e41a874e9fab02047ea4f8181063e027ecc7210efd3f5e3bf80ab0e421d2a7eac2ed052d05f603f817c9fa7080c125417d81f205f27e8c2fb1f9f02ac3c98fcd90661d0a40cc04901351c9639288189f9708ec7cb4fb980fe05f23d6c7010cb61bf2394c7290f59084e7dc87ae8423084410986ac9f9302442644fb39f661eba7e3c3251f8b1b5c19c87f190521e7e41b879e8e571fc439588270dad3f0e1d586f09f831abc38386de9f7f1abc38386dc9f7b08340194fbb8e561f123d3c7c50f4320e43d347238f420f6439187c89f7320e43ce4fb786460ce27dac12d06ad208641086968ebb1b0437e47278e4e1d727d9c839104d3ec635786dc9f5f20e43f84fad905a1e827d5c02d005e16ca7d4c6bf0a6204b42884fa78d363d7a7d2c2ed05253e8e17582949f4318bc25a84c09f3f1bfc36f42b184120ac41494f9b89be3e6a7cec5250a3a040a7cdc5171eed3e6604184d9083212da7cbc6b3071a0e8c1a24e859f2e39f423e8e849f2f124c2408e7a9f2b3e54671847d19b11b8e38486e29f2b124c2408cd69f270bf43bb8f9190661e4a7c7c4df039614942bf4f8d90661ee27c5c7051f130e943784f8790261d5a7c2c0bb018200ca106c20b041a1ab27c1c06509b2119a7c0c4db096d3dfe1a181189efb06f40f84f7b8d061a341748f7989c603227bbc1c10afd3dd638586e29ee70d0c09141fb81e2046a0fac1fb016207d27b8c5470dc53dbe35786c10dc13db606181f69ed720cc3f34f698d6608ec2e44f67838207c40f98f658e221bc2118c243046200ca7b1c6bb0a7a1b5a7b0c3ad0de11a7634e8f5f874e1bc27aec2ef052d3d6e10782929eb3178c7a54f578d7214dc36b4f55820205da7a9cb1b0a5e2c127a8c6bb0dad3d3e36b8691066d3d3619383b307393d2e10782eb04c5) (ReplayFast.packedGroup 6 0x1b40ab8edb0a363b5423f8ed8a19f00e4074801b073206dc06b805917c2038403c82d3219e08047468f6502fe05a43b18761104a20d439887450f2a01b405582ff21a3139c76c4f6581c201f404d81f303e218f415e8f64a19f03a400d839900f20b4c03e828b0ed61e140bf883501361e5486750cd80c206f409e50af80ee03a40788169030e36b284fc0f11f351b762a286c50db9423e02e878721d21e12833c2870f0a20d43ca8f7ea0bb03a4078876b207f40fc0c1818119f540fe69081871b19407e03c839905161e2c3fa87410ed6000c0434f7f85a63dfa809c0611f37072c09e4f7f81b60f5417d48198cf639fa3dcc2870f0a1e2c41a87f50f2a1d0417d808707a643423b5c079036e0e643dc81688ecb01e43b7876b102620d43c48761215d1d5682e82888e8f07040f844058c7a13020b3c1b700ba0d448334071880a1d947688f051c8e3bbc6638e071e2601c40a68151029239bc79c8db901c23e6a038c75501de06d406b820300ee0b4402e81671b7201c440c87471cdd206660280e1103218f4521c1c10ebf3d9c1d281f080e3059c6dc805d02fe066c73780710ea706d406b8731104a1db4126c56303b901c606b80711e6e11fc24a8f331e72019426f8517203d059e07781b501ae080c03b82d100ba00e4813872d10661c4c3a9877702ce0054098824d0996102422585091e660194237475581de06d406b820300ee0b4402e875f1cde05347bf817f030236e43a3c747050e1e1c3c28825106a1cc43a2879500e202ac52182fc8e8f053406b820305a2017403e829d053e3a8c025809b015e02d41a18f370eaa20943a380ab099e3ccc090846f0a12145c0988f390ea6125441990cc88df017480f846f0e5a172c4199012824300bc090501f80d201c401e8471211e3cc23aac14d00ba1cc43aa877b00e24284126847108fe14242e5846d1e653dfe0a680ef036a01dc02e816b0ec61d8441288350e621d143b58071015607742728f368ebf03843af815102923ce47cd8db88ebf03bc0da80d7040601dc168805d0ebe408c14385cb0f0e1e143c58825106a1fd439887550e8a1d9c813908900d201c409880ab02d636e4751803508e2110c265817f1efe3ccc010802f08d11d7e07080d700ee01f414e829f208e3a8c6dc804b204e026c396817f10661d7c0b54765880a407c75f8eb9192e38d46f98079073206dc0778765213d409603c807d05160a24100829d204a3a323b2c0d700b20e6403c82d30ec61d9441288130e621e241458289000a0a7486a903f1cbd435602c904721aa366a864c0ef036e0e6403c82d321f205a40bf90c9029a397c0709104a19306dc06b805907320b4c833875310661cb402c807920161fd43c590c9051544160a887bd1db5440e3e083c4a1f3016403c87630eca209440987550f12419c144814d02920a7472f90471b35407e20282dd203e0d446e88dff1bf201dc0db839904060a2c3c2878b106a1fd43dd876721f23774880c3d5078143e60db80e1038243e41e981f121ff01dc0bf819b02d203b46b450f985ba0f0280fc2dd00ba407c6358e411c7a374406b8079040606e48438fd31fc638943bd8149104a35f43c39047053a0a1a80fc2dd00ba01dc80f81b705ba3b8c6fc8ca9210e035c7328fe301c23eee0a881491df636947cdc19b0f7b07042c681f2880b3eec20287bd1d7e3ae464b8e351a660b4c03c839901ae0a84144878b0fea1d0485647bd86a243e46e844059f761ef47dd840500ee06dc7cd8ebf1d7234cc169839905420a2487ec785106a1eec1e250fb8b1a07d27cdc1b700ee017416e8f9b19663b8c6ff8d430732080c07780cd006e0a2c3c38785104a20d438c87550ef61d1400a813704a602ac87bc409089614242e584cb21e73c24849c06508dd3e6e16e805d00ee3e6c80fc39904060a2c3c388250ef63f4a7cdc2dd036e01dc2aa8df91952421c06b8e651fc6054477d81c10b1a424c7cd857f1de6142477c84cf21613eee7688f051c8e3bbc6638d4905a201dc10180d7006e0a8487b82869487139c79b4405a1fa10143dece351c82345471e805d05ba01d41508fba880b43f403b81b721f606dc03b82dd080a3b8c6ff8399040603bc0b787b9a0c20a2a202c2dd00ba06dc52183d3203e035c2028d3b006e0f0c3de87b9104a20cc398877b0f2601b412885fb05fd424e02e84cb09be138c7ff8ef30bae3bf280fc1b700ee32a462b8399212603bc83a816e94870b740db807721e6290c06b8405203e03bc8438fe31cca054477d858d03ea05fc0b58761106a1eec1e14a4399520e6452150f385ba06dc03b83d5203e03bc8798ca91a76399406b8fe3006e054477d858d03ea05fc0b5875f10661ce404450f385ba01740db8077073243ca80fc2dd00ba01dc6fc8d0707323f4c150901f051143f687e8e3506a2374287ec077036e43e487dcebf1d7237cc69982d3073203bc150816f051241868308764a1f301dc16e83511bfe315c6fc8d0701ae0e64101803705420a2c87bc78b0fea1d0404550f5a0161f063fa87c0880b0b7402e81b7212610147e950f39fa605bc839d0730efd43c616e81b707323f4c1e284058ef620943de43fd880a1ba41fe50ef9d8e43b61a88e008fcb1f0c3f250eb90661d7a874c825106a1dd43bd8795044609342f982fca1cf03ac0a3812ea1cb)) (q (ReplayFast.packedGroup 6 0x5a2125c05d0495022e03a808a850f01e4143416b80ee05aa0b7c07702dd114e02f845288a3017c228408780ea021a255c07b0955113e02f844e88af017c22b445580be11520b6c07702d9093e02e824e84a70174129425180ba094209bc05b026d04c602d81308267016c099413580b604d2097c05b025d12a603d84a8811301d4044408d80ea0232145c079051512b603d84ac851301e414446dd8d5e1b72409c82d10411eae41687aa900320944004775904a1dd2407c8331fad1c4e41987128fbf20cc40747cd90661f7a3e5c7cd0f951ede3e687b68f4b1f343d2480b9036202a3fdc81b0ff51c7e41c871e900f20e440347c38f86205a402c7c310091fbe3e187ee8fa31f0c3e847f58fea2052401c7f510051dbe409876e8e2f20d438b47cf906a1f3a3b9c8350ee51a5e41186968e3f207434b40158e3e005238ec71d00291c5e38b80148e271c4c00a475581aa01643aa5027873206dc16c83bea01f01640d780d702a600e40c087549fe301748634fd381de016c7f84fa58686013c08c4fa3835e44027cfc0811f453e6e0408fa49f231abc7cf46e38d5e1b8a158c08105613dd63578f748b871ac42e143498d660d221a5c6b306953d660318f5884c7018c131429b81020a6a149c08105250a560408294852f020414b4f5b81023d6a14cc081053111a60328468827b018409e414380c2050a0a2c0610289026e03e809a828301840a0413f80c204fa2e0c6b10b81172635885c88b8b1ac42e245c78d62171a1a3c6b3068d0d36359834c868b1acc1a246df8d5e1b7a370c6af0dc13d5603f8f5482ef01fc0bb417580fe05d20bdc07f02f511ae032846a88db0194236446780ca119a7c1c4191f053d2e0318f4a9dab066c82a47458e061bc2055cedd09a23b62038c07101563b4478287451cde391c663877f213e36e23c5cf91050d1dfe06d80ed02a6060401c877e8e8b3bbc1018e4700ee3c1416891051b721d146a480d1054200fc0c3905e8e8b44146dc8e47198e3c140de8c0500c204f40a1801b20aa05fc08381570a323ce2220c6390de102ae0388441015639046598ebf1dc6350c03b81b705ba0e6410180cd05161e2c3fa8767215e3c048668e670306440480f8dad05461e1474e43b982b20772055c2d301560ee471a8d151c7a389403a82a10406419a1dcc2d300ee06dc1dc8745195234ec73280d7006e0f540c18ed5201236941528e951dd21e161a1804f0ef703c408f4755a0d601a23a2c2d300c2080c82e8f9a8e63146c6a643b980ee0b4c75c8c971cbe34cc1cc80d7030600dc1508754815702ac71e8d3b195244146d281bd00c2050c1dc871982ae409a1dcc1871d7232a4083c0d7007203b43bf40aba20a06f4169806100f202ac6be8e3518d6345401c805d0406035c15082870f0e1e143c58825106a1fd4398877b0f2a1d043c18fd305f6021c08383b9027a00bc86740aba20a06f41698061036e0e64883813d05a601e41cc820305161e1441a87450f0e20943bd87310e3201740db802f01d21dac88480d70156403c26585cb2216061c01c801500da112c23884691a99442e2e584cb19f600dc00a806d089611c42348dbea21331040c38c24a20f01e46998d9b054203b40c3828920c205a2882c1bd1fcb01847f2444180e211047208ebf1dc601dc0db839905ba080c145878b0fea1d9c3c88e672202427c6d6510180ee03b40c081688f2301840de813d003603a40788a18888301c42208e3d1d7232a40db87911cca0f5476a90e9a13e369285dc587092a42ea86dc5af0065427e0789012a04f146477d4ed581ae054c0c0906b204d1e460de8beb1d72018409e801b20aa06f4030813d01e236940bf80e90286146477d81570072035c3bfd0270e9f1cbc41a874f02211d863d1874390361e42220c0710efe01843b0844118d638943a1909f1af9392e1a1811e8e870f540d980d700ba01e41698153204e1cb43988833104a1d0c3b687970156078484084e91c9d11060308441213e392a220c2d300f2080c1cc828b0f0a20d43a28787104a1dec3988719036e0174076876b030231dc06b80390156403c00a806d0996172c204844108e211a473c4e4b85a601e4101839905161e1441a87bb036e44046c6476180f20b4c0308c971c6a397c06b81b707320f545568d9b01e204f40588e4b106a1d843c2828b204a003c86d4e4b8f760f02556c15303021d940ed477f80e21dfc76a478381ae409a3bfc203037a0b4c030813d028600b400d802f01d203c450c8c6b1afa035c01c87770efe390a3bbc20300ba01e429285191c963944241806d0e5a20cc3bb87831fa60ef4145477f837a2ef482a819f18d600e406b820300ba038403c82d300c2433c1458287053a0a7c71690d503f22ab41d98fd30efe1fd429285190e6a392c728848300d92ab663590e91c9e125c33d8aaf155a18ac87cc70d0d1943a62a08525094543561fc86f10c720e3412250cf8406017403c87870f0a209441a87190e621dec3a2801500da403c055844108e2172c26584691c954156070807d013607c47b2863d074a0b0a50cc0e100fa0e643b5817f013607cc0f8863d0e220e9437886b30d362e84313905514313b560388c971c6a0e640db81bd01c2018409e814301d203c46cd90cf0072035c02c81bd00f20f4c0f8817f02d21d8c412873100d2) (ReplayFast.packedGroup 6 0x402e1e983d08317062c72f80db00e2325c8058d330542060c01b80870e7a3b1c81b90a700d2366c0a690791be5402e8058ec689d3078427482fea17b40dc84550bb835e060401c8754a017429c6cd90791be6053406d900b053e3a341a190b102fe1d4c84584971db11d4e077814d035e1cb4875875302d542c60248122a017053402c80db035e0b3c03c8185216200141438787203a40dc3ca90712016422a858c1af01b6053407790af80d21cb439990eb0ede09340b550ad87ce1bfc1ca50ab840200ec854c287215601a2853c0db0302054c07680390e9f1d3c03450a180820804111c08720b60a1a0c5c0710446062a84fc34f06ca37cc0a48fd2831734cc06882a1037e062c6cd8187007e021c39e9037192e01a40a481571d8e37cc76d909d86ca205e28c814283173b1c699818b1d1a034415082cf00f241e46f98c9700b606d401b8ed9102e05fc043873d0e721d0481b880f0f3201b427382fca017434417e418b81a20a84167804104020a1c83e87410315088e111807120163b1a840c417082a1ab24b2c2bf201e18bc4b282f912f1403e31a862f1355402e1a781bf17c20d9476a8df31b36325c06b8149007240260348fe11fa5088e1118ec69c9719e426884f08eeb1bfc7b74223992e035c03881bf17c2088c3ba8ed51b351dd61f280e1037e0ec40f881f902fe1dd46f987938ade050a3bac03901da06d40a480690e5a1cbc7fc8fdb025e04c408783230d7e0cdc1aa87a10f39088e06b82cf00760a7c10082870f0e407481b87750f2a01b4111860105f90df631c812188661302038c07102420df47208ee31e0a080c16c83990f0b0d3c82f443f830e41aa1bec43f024201c43c9837d1dde3ba469d8e6507aa38f40c18e4b1d2a0d3c6548823201e1e146fc4e4b85a2034402082a520111e4e038812106fa38f421f8d3b1c963bbc65487931dd13f367e68782955b402c09f4793806e03443c987790e76420474a8aad0111420601b80d10ef21cec152818b8316021a3c9c1b705a20d3c125825103fe3a5455687930f0b1e146d2506786863fee027811e8f2700dc068807705a201747fd803701a21e4c7ddc72f1f4b1cec044479380da01a43c981571df52ab60bf8187155a3692725ceef06ea37e41a781b701de32a401b80d105a23f8c0a88efb1c9609443be8fd90b1a3e1c39a813700da1424238854a9c970d3c06882d1036e01dc0778ca91fc605246d28037088607fc74a85cb102e05fc2e885d51dfa3bcc2708e4b0e7a0222725d037200601b409b84710a1211b2221c05d04961df47ec8f870e6a1d2c09b84cb0a1201b400a8471088610242338ef2955b03c47d2437d8242080c168843f00e20d3c1be8d1505420a1c3c3903b1fe10df610182d106fa0a2c14383990542352221fc12100e20d3c21f90668eef05347e9443f824201c43bb8e3d1dde32a40db843f1cca0f548078da5069e208c6fc80491dde0b447748aad049607fc7258e94955b0f54556443f85a2035c7dd81bd1dde06dc03b8beb069e3b546d280ed087e07fc74a804b1eca05fc08381571dd23bec07081bd0b1a0e1c0fc47938996172c23884451de6146c236443f97d606f476a8da50072035c168805d04961de47ec87350e96132c840815700da1c5c77d8471081210fc3c98ef29dab012476a508181ae2fac3c180691b4a00d476a4fbb81c23bbc0db834f1bf23eec7f1477782420b44038834f04061ddc8408cc71c8e39bc411877f1fe2381c6dc8779203a0a1c14f8ea300923c4c725c0f11c951eee145901d0f75420610182d1069e3fc43bc877d203a1efc14583991c4a0f540d983c2a0171b4c1bb477784060b441a780e10eee331c6028ff10ef23f6480e8735050e0a7414f90471d4636e40258783013605240ab819f1c0e3c4c79c81bd0b1a427483d47938a36119a3bbc34f201606f4070820300f20b4402e8ff10ef23f647f7903b203a1cd43c9828b050e0e6414e829f18d62ef48238e2d01ae35f402580390f06026c0368157033e390c7289081202e1ddc09f858d213b00b486a81f8a103038484082ff07a6421e2c681f8a103139c727500b84060b447f887791fb24074145828707320a746358dd1208e035c0dc900b029235f2835c0ed0ed5419e7828e411dc60b641cc820320bf0a2c1bec7872076092a1bac3750d4a0df282ac25120221142556c77d0f7e0f0a090ce351da23ae475f839905b2048469982a101a20a2483e8741103a325a090ce351da206dc75c82d907323afc038834f00fa325c06b90c91be6018482a8e5f07aa0efc55687bb1b36407402480f1051607f40078201006641dc746817f02420d0c76350559c6a43246f981bd036e0e6482f90550336366a82ace35073206dc8648df3037a415482fc0e105b207c481283d30f121efc1df50559c6a03b40db82d9073205fc0b491030ecd2ab60d78aaca047016485d478b859e1e2a80fc2d9203d048600f8120a01301d4804483780ba20da7ffc05d1ffd3fde03d90a88e2b017c38a4fd783623fda3b5c2d90ed53dce02e90f0850b01e41424f7181b242f241cc2d3210120d603d909c90670b74858482d8362439a412c1b12141208e0d890869043133c853481d80ea42b240dc2d72045205e0278f72902b1abc7b8406d80b201b2034c05900d101be02c806e80d70164035416980ee))) (q (q (ReplayFast.packedGroup 6 0x35541624bbda246080c1678071076200545de8c6b1c4a06fc1f281f903e23b540bf8d7d221a00e46e8814901d644543c1872d0e5e41047ed828b205e043a7c9c2d10ba219dc7c990dea247062c71a4f11839a3c427bcc2f51ef13c4626584d101920bd478851198ba21754788910b1e113f9e4078fe6a1e3073426584d101920bd477e46978f6e1a5a853c02d048926ae08a8229006525e64bc82f913551b6e00a818b00e21b6c05980b119ba036c0d7820300ba0b3c03c90f10e963f643cc824b069e0f441e990a705fd1bde37b86f08db701c40c580150db6036c0d78cdd16fa012403e820300ba0b3c03c90cf0e96203c7ec907d0fce092c143834f053a0a7c04d8c8703420d0c85686f1097e333433d848909e1433e26584cf09a2335467090c7839a019486350a989a219e43a587f50c991dc62658dc509a237240e690c68db71b6c0588c4119ba06043b8814702aa315c84e8cde8ee302c405980db035e40f41e883d303b61dc4853c679214d40f61a783651fa6315a3b8c0b101660b3c3b887691cab1e6481e908e8db71b6c620814702aa315c8918cde8db7080c16786db050e0a7c14e81cf190e012c04d8d55834a1bbc37483a7075635544bc82f9219d355631385a30b620912398c5d119c11b6e167805d01b601e40d7901d20e243c466e41078822424a00ac18b04060b3c00a80d7020e1b6c6aa8d208db7041c00a818b00e21b6c05980d704060b3c72a87311a8e3556150828720fa1d0440e47318e6206fc06b82cf07ca41e484787392152354e0df805d00f2354468381b507a20d3c7f88fd90e9613446aa473184060b3c3988d470542446482082868e6306fc06b82cf07ca423c396911919f6354401c814902ae01b46838d5308fe0d943988142a2331ce406b90a98542207272ac0d704060b3c8548e54a20701a401b8d46a15306fc06b82cf07ca423c3968069211600dc5e5508f84063fbc740c24b0f170d3c1e846db820e00540c580710f161b6a72acd47054200dc854478b837e080c3c58e551a8e39ce0df83e520f207e468381510b1a354a72ac203037e1e2c06b82cf1796422c3968fef203217446aac6fb1aa92f2e24b8d509033035c10182cf10360a1c80287870bf642f23dcc52521251b6e03881bf020e00540c582030f1633ec36d834f1fe23f6439a87831a8e05241b28d068db7062c101801500e206fc3c581070db6351a3c5c0d7059e01e415080370f711b6e0df83e503f207c40d486e907560e54360858d1f61041e00a80d703160174167807900e2041c40c91251b1a39a483c86db1bba02cc05881b51cfe1e2c1a78ff11fb244643a5478ba0f237740da805d059e01e41e883d322321d2c3cc867b05fd1b6e08380710316005440c91251b1a41e46ee81511d02073483c8ddd036a035c02e82cf00f21b6c1a78ff11fb244843a546dba0f2377407781b5179601f406b908f02fe06843c5829f1caa0d0c1f386f1097e39cc73f803d091601b439687370cf643ac3f784f50ac605aa1f3c3e70db60e523c5c1b504060174167807910360a1c3c59005203a0f4c8389103017e0f42847c04901ae080c167809b224e0a7472a82870076423a892c14902ae37747348e8122470d940e488169033041c00a818b00e2448c73490791bba3f4c1a78818a0c314242e590929033445472a83431796449c0d088192249403e0b490610515206640c900ea24f0d0c8585125a15a1bc2891c107002a035c0c5820300ba0b3c03c80711b1a03b43c180390e5a1cbc8208fdb051604440b0880f224339fc88cc4d10df63a0a083c015031601c4083911904e5447e1068244a23b01b47ef8ff0a23303840df83e503f207c40cd910d223205240ab858d1c2d446e81b806ca23335a488bc1510b1a371a889c4e11ecb10442344e4b81ae12547254107837e444c88b804b17fe3b547b28db302fe041a88bd1131d42445606b82cf053e42aa889c0e1037e080c16783e503f207c40bf819b033e0b144b291130e5a3fbc125834f0e061bc435986af0729444e070896503e2067c0cd81f901ae1e0c8458ba10de237142c884951b8d0b16162829f020e3652162c0d704060b3c85582871b2a1e1c81b8782802b062c00a82c50406309415090050cf63372888c2030cf6401200ac01518ed443e2678e78802b01c40df801516fa3b546208cbd01c206fc1f281f90f2a315c886c3650f251e560a5858d19bd11362058450858b034406f8d50802b005406f8cdc802b062c3ca8c77040601741678079184a0a8440d82870b961e1c83e900320761d04125834f058a441462b81b501de04c43a58509089a132c66a90930812104400a804319990b166129109058a3102885c2f5220f138406442c5807e021a160c2c50dde0b023cac18b00e21e5463b820300f206fc070904703360a743c583d303e11e563ca8c76a00b0b3c8028286a207132c32280c905ea3a0a3cac18b00e21e5465e51018096038415e90d1833e026a3cacc4101c20f943ca829d053e321c025809b033e4342878c4d1214d439e31786f0a1a32df407081bf03f225943a2479587ca1e52853c6fb19c11e5610182cf050e40743ca82fd16fa03840df81f1033e429c64389650de21bd466e867919c1429e10182cf214d433e34689aaa193175422a4fd39fe21d5c7e950c785ea0322853c045211d) (ReplayFast.packedGroup 6 0x5640a68f291b66380415fc0f120f5088e0d782bf0446036c1688e01039203c438c80b31e4e1dc42748f29211611fc09f851b1e3d1c66101805d1e4e03c402480db1aaa0a7404d817f0e3241ec7944719892a161c84586dba0720772111c2231e863c9a274c0db00f20b4402e84e884470afc02482231e52049406d8f2712ca0a7404d817f0ea601a4845803d08e211fc78c8f1f0822145c322c4df08cd088e15f8049035e036c111829d013605fc3a9908b092a3c9a15fc77f1b65088e101807905a2017414390051036407483886450df63caa087c071057e043c75f8e411dc6350c03b82231cce06bc0678cb3177a00dc36d8dad20f239546ff46db977a1b6a1b3c2a32141088e77182031c820b5c6a18bf5037e0f9465980cd006e1c646d690791bfe06d475881511e1e43ec0bf819d04460a741518e9d009e0d9c78382d7092201b43968fef211e406405c80bf0166446238cc1bf0db6055c0a48f0f213a37fa111c037019a088a36dc18701da00dc066874e821f0afc038818b05a2043c06d87191c7a345410182a1050e1e1c81b86db1afa41e46e88c6b006e053403446db81b6063401f86da8e331e0c38c8d3b1e12054c0a68da520f237e2784c0370306036c779cfbb00d13bc6192839c8e330b441018ef1006e1c62778c77f19f641e4683814d222a34a41a180db1a0e1dfc67d814d222a34a4778817f0ea62f2c8454ef1809e048a3c1c783195125e6824821307391e0e10180db05a230941508183050e41f43a0808c8e33036c0c186db8542088a087c18b05a20afc0878e3d1a2a080c15080d1050e41f43a0881d18d5043e0c582d100ba0afc03880151a76399406881bf1952043c3058df906ca41e40a187191b49182e03b81b50292369469d80371df21b6c407872d00da11c4245847f1de23bcc0288411058b10ec31c84c4821f32a401b83e5037e03445f582d100d21cbc39a873b1fb6200c1628df906ca41e486681431b4a00b400d80e901fa03ec0c3810f010e0cd414e82a5072a3a5436a86c5048a1ab42da85bd0b463bc44bc84910ce6182a162c03700d21cb403b805d036a203c36d8ef8831738d40c58eb8857f01c415f8ebf1c823b8c65987831cce2ef41628f0c9dab0cdc3cf87c707ad3ac603b8e5581de0b5c101805d00d21cb47fc8fef101e1c4c09890f720312ef60a9814d1b5a41e46ff42c581aa06bc03e8bbd1bfe072483c82c51b5936fe2c381dc858b00e406a81af00ee0b5c85d806907a61cb416280b3211d2ef607780771b7e00f47838bbd05ae01747fc8fef101e04c480c84cb099e14242e581071e1136fe16b820300ba01a43968ff91fde203c38981312032132c26784090a1239523c1ce411dc62fd41f387831bfe36b40a4803900ee06d46df4e558b9643ca6dfc3e501c206fc03e8f0d058b036416b805d00d21cb4847880f017e3c4215fc071058a3ae45f58ca900ba0b4406b82bf1b4a1e0c7328ef920f237e471e81b500ee1b6c0a6880f177b1cb424b908a8f0706fc76a42bf9df2035c71e807705a2017415f8e65035e054c3c1872d101e1b6e26886fb1df90afe06b8e3d00ee0b4402e807d01c20afc1f38df9036a05247e643e787ca03840df910d03f10afe87884cf00ca3bca15ec2bf057a1bc2162c2c501c2448c0388bbd07ce31ac72786db1afa41e46e8814d1e851b6e06580b10166080c16783b102a61e0c39687331fde4104847876f0496406414583d30d7a0c9c1cf87b30f560d5c2c2818f0362077a1f3c2c501c22ef4891807107ce1b6a274c72d0e661cd4407908f0ede1e641e984e88ee3408c24a83d3211616fe847872c87cf06bc065820300ba1dc402490791b7e05640a68bb91c2a385c79f8deb22220a7489381a106ce382c01e80cb016202cc16784970cf6395403643678686047c01680f701ea09142de85bf0d5a1bc41b383e69b7f1dc488a8dbf012206bc065805d059e01e489386fb21523ac26dfd1151d5e0d0c04890b08ee306bc06580b100ba0b3c03c87711e86054c0ac814d1b8e35a41b281430a3614246df84cf08fe1f5a7a1c0cb016202cc16784970cf6422c72ac72d1caa1cd25dec0151c4925960d780db040601741678079050e206c6aa8787203a172c70a9037200641c4077908b104a132c22284710a1211b47a147718efe3712162d12300e20ec45de82c518d61dc46be90791ba205340d891151c5a449c0bf81a112c91dc610182cf02a600e43c191150e5a1cbc7168fef20823f6c025824b20320a1c14586bd053a40bc193809b073e05fc3d9810f0f5603ac1ab42c5977a448c03886db0ee2006c024804b208a0b140a9814d1ad13cfe1678079053e00ec14390050f0e407481b907109ce01b26aac2cf00f20a1c8028787203a40dc83884e721152066003844e858b445416281811b291dc63b89079035e036c02e82cf00f201f440c814d1c2a125c33d90990996133c2688e0f218e386240cd079035e036c88a8819053a026c0bf81a112ca3abc6f584970ea6422a4b2d07901b60d0c4b2908b2106125c24c8c111e7e38547a484bf10461bc41a783e692cb036c10182cf0e5a1ccc7f7876f0496076c1a783d3072a42b44b286af0de11dc60d780db039e080c167807900fa35540a98159029a371c6b4806106ca07240a187710a3620dc2ea8dbe9aab206414e809b02fe)) (q (ReplayFast.packedGroup 6 0x391c3c984450ce60ef439646738ce63452222c16d02c2005405587931a2a0b5c1018445050e0a8c716826b1c851e4e7238793036638941de872d211201a4716803920b2066c6be43bd85ae080c7f790411fe20ef414547939c8e1e4c7128e4305ae080c6ca8e490e5a1ccc7f790410ede3fc484d828a9c9342241358e2c9b2b038c16b817f20b238b48559089053a1cbc04d87cf009a365472443ef87de1bc26cac03b0b72124421547939c860fd40718e4705ae42cc6e881bd073607e40cd8d7d007201a43968fef1fe20d3c3c9416182da02ac00a816101c603946ca8d491cde060c16b83671d4609ac7894ea7806e122c720cfbb00d5365671a82d704060e64222828a9a9b3c1c6a3439b837a0e6a6a5cd29087e3652224cd07087e35a21cdc3f503e105860b680ab05ae080c00a839b036e11246a4803700d21cb439790410e760a2c0b08088889306dc71a82d704063b4c8238db901da00e4034872d0e5e41047ed828b02c204421cdc015015605b422482d704060e6c222828b0732352401b80690e5a1cbc7f7873b1fe20d3c7868db9220a39bc340c1830111111616b807900ba1e1c80e9037207641c4034908b2032132c01e803708e211142e58d4b1eca35321cdc015015605b42248e4107363c4a225c2e9063e18d434086f08737390416b8ed3089639bc09282f708de36e4024809b02fe3a9c1cd8f089e2318bc313439b85ae080c844872d1fde41047f8901905161af41cd83571e1f1e9c1eb4ea78eaa09ac01d8ea288df03b401c8181215d112e03082d7040601e402e90471b7203b401c80690e5a3fbc40787132032132c204844b1e6614942374e4185ae080c03c805d07323904145817f0f0e407482c9037207641c4844806921164064265803d08e211142e58ea71eca3aaa786c18701113c1e21f8db288930b5c10184491c0e0e64720828b02fe1e1c81b908900d237ac01b8f0688930b5c4b98fe306a23c4c07784491e1309ac751444985ae3f8c1a8820300f2017401d90890e5a3fe47f7880f0e2604c480c84cb0812142422485cb21263cca783d0591a0d3b4e14e82b721563a8a0b6c0ab002a05b47698c6a9e030f8c1e84ef398ae3a0465e4ed39da632f276ec18306ce09ac6434ed387c60b9c81e8e669d7f443c73f4e8d8b461702740c1c905ce0f8c1b283d09bff18ac670c6550c4925be0d781b51bb91d9616b820300f2017480b903b1d011c660df83e905ce0f441a78fd282db02ac16b8203002a05b407180e518d6331c63b8c251c6a0e640c18765201d05b60b68c6a85130fd4721416d8156080c00a816d05121c64663876b0ecb37fc00187398e72022238cc18318ed0a2616b82030512331c1cc843f20fe0a2c6208c570f0e1c648824289810a0b5c101817f198e44241cc828b0f0e1e2480187bf02ce35547be8c5682db02ac16b820300f2017400a828912de38d46638c2518ee0e6483f807d0eca0a2c62b81dd0f12407403085811fe641c40b684cb0aaa072c7c780c919aa0ba426b8ce092df0a2405582d7040600546638c2507321dac83f828b01da315c3c48c41037a1efc0cd8d5503e11c6681d871892cb1dac0768db28513005405582d704060a2471a8b7d198e309463b839912ca0a2c15c82bb0f121efc3788703078207544b74289851202ac16b820300f201746638c25073206dc03e828b0f0e4074801907102ce132c62b8e5580c2438a4b9c1b7036a381a144c17f002a0ba41448cc7184a0e644b282bb0c4a25ca71ac1b7035e39ba4b2c17f013631dc024818118810a2600a82890eef030c0f8428987ea32f2055c0151c6a325c3bb8d3301560a2406680371de519ce01b8068851305fc0c18e5f01ca2592055cc970eee34cc0668eb91c6a3b447208e351d72325c3bb8d33019a00dc00a80690306397c07281871b3605fc76881b707320b64066805900ee1cb439b90411f1a203c3f78289053a02ac6aa831f0ce63b6424b84f50b0207040fb4d5587a60fd4813834f220a43ba055c2e901551e0e38286fc8eef0054071807d192e016471a80771d722f843c18e5f035e03546aa8e411da20b9c3bb803b007a00e47468ed31b36416415b84bf03421bc41f58ed9063e125c340908b1dba1cb416d84d1101d1dde06a81af00b201dc3aa806907a61cb481b8ff91caa37cc3bb8eb1869e399e0e683d09cab01840e480c90996405c16d8f791db939066ff872d00d2000c002876a9bff0e6416c90eb2082350c007828a9aab0354071817f030241646cd8e8d0092026c14e82b9057642ac16c82db1da23b745f086f50de11e0e3c18ec6977b0fa417380e322020adc18f86350f731c043784783977a325c00a87b90336366c01c8d550e5a1e0a6d6c26b1d19355671a80ed07ea3ae47fc90eb1a863b4417381bf213e0f426a1c399036e05a25dec17f0f7300540718e351d721ee4768896587d2206e0df81f08f73325c82c8e8d0076038c16c8399204a1e1c81b878380d21dfe06c8ed88ee318d43784753839a3de23a7c11b024603d41a246578816113a087c6570191005608780151e011c661a78ff0802b043c00a8ee889d3420421d422389be1ee20c5c2d10ba219dc32540718b46189a00ac10f1c86062c10182d100e20a84143907d0e82034400a8183011901c60878e43021e351c00a818b021e01c465e822302a6) (q (ReplayFast.packedGroup 6 0x3b400d8a188e6305246d9444981ca0b5c1fa844905ce06fc0f881f902fe1dfc740826b1aa61cc4699477f81ca0fd422481bf03f20b9c16b83e70e6238546b48039211e1cb46ca47318292445a224c2d704061cc42248db91a92061c225c26b177911261fa80e5089611241cd817f04d61dfa225c149089605fc88b81f48e630fd40728731003600d402687951e6e36e479881490916381c03681bd027a1cb41a78fef1fe11e5616b8203073206dc5f0828b01861e1c3c481f120763fcc3ca878521fd1cc61fa80e505ae080c02e873117c236e4602814902ae381c79c81bd073607e40cf85910de21d1e15d874697c30b5c101805d073206dc0b0828b09961e1c3c4903b1fe61e540e0807d03e2032403090fe8f2b0d447f8473181ca030c17481f90e6236e40ab858d1e711cc60db8161143203b46e284d11b91112e07781490ed636e2111c41d0406027c00a879518d631dc1118c6b197a33746aa8cc705ae112c071873088970b5c5f081af08961cc676e8c2488970f8c5be82d70406017403c807d219e41c43a5901d1fb20a1c14e809b0342112c39890de97c301240278c2517c2321a6aac1af040601740b084cf19aa355462b80f10396366e292813e9aab080c16b839905161e243df80ef06a21dac0e89026844731dc6208223028e3bcc2224d4b9e263c9c78f84cf02c134ce1b38dea97c3060c1b34795802a039420e82d704061e5463581c117c207c40bf819b184a0d9c643826b19792f861f48cc70f770e643dd8d548f2b005420e809f197a31ac1fa80e5040631040e081f103f205fc2228e810f2a315a5decd4906ce3a8a3bfc76b1a9603b41b38cfa8e8f18d418f441d813e325c3a38e5f02a605640a68d9b1db60afc6f9441b883a106c3564747992e1dfc7638ed9192e005404f8bbd1b362f8469983f501ca1d1c0df81f102fe36b401b82a3010e1cf481b8d95892e01b23a3cbe11a660fd40728ed11b5a0b641b3817f0e8d2f860728be11797411c0cd82bb05723d9a5dec0e50292055c7638df31db61e461fa81bd210d1c6603c82d91fd51a5e08d824d87560d120b0c07905b20e64821409f82c2027c654816781b23be20b2cfdf21bd02ae34b839c813f05840b280d91c9e05840b280cd01aa027c06580ab002a0934690879102ce35246a390790e32341a0b3c20307320a2c3c390032076059c3408d068f2333ec07687911a9206fc1f482e70072423c3968bcb00dd1e4610183990ed60a2c0bf87872006059c224839b1a9909360b0816501b203540658015049a1e4473f83e917411e46126816102ca036406a80ab013e39fc1019047053a0a1c3c3900320763fc41a791051e6e059c70a424d82c205940558015049a036406a8e7f01b23c9c1f387191c2909360b0816501b2035473f816102ca036404f80cb0156093400a43f387f60fcc378478584060e643c28790849b080c79b8dc5073203b4145876b0f0e05fc80181671c2a0e6c793416598d605840558015049a05925d0c1bf201909361268c25019e31dc38c8ef2849b093440dcc770e27037466e424d997a0f9c38c8c5682cb05940558161013e080c663839905161e1c81d824d01e23fc41a790128d033fc41a7910482cb02ac101801502c2032c0b28445998e41ac620424d8406331c62b839902ce414c1454165997a0594111cc41030231da0b2c17f0736331c62b83511fa5058600a816102ca088c7748e3d049a11122dfc3e302fe060c73280e5103511166d290791bf20f8c173826b1d2a00ec7589008849b0f8c1738e3d088a34ec0c3824c888b38f41f182e7088a09361268e811bf1093601c80690e661dbc39690eb01da06d4804816b069e0f440df824d1cc9111607183e302fe060440d8e648447058477481610156059400a8e3d1dde088c2228d3a88df05fc0c18e6501ca0e6a222c03700d21cbc39d81b705ba42cc6fc826b1d2a11141a78f0d21d1088e77782231c7911160ff9089077b3f7c125422381c601f416e81b7216637e4030807700ba09ac74a81ff21121cb47f7880f21be132c2e88efd05d2072c064416d86520d120b2cca902c302ac00a816d02c2059472183e304d638b417382d70b7e42220b2c3bd035e0b5c101807900ba11bc222896f1a4200dc034872d1fde410480c828b0b96059438986fb08123a0c2eb82231cf119ce26f9092888b11bc22283bd035a0b9c16b83e90ce511be22283bd035a0b9c16b846f0d020fa4847872d2116125c7578c1117791a06071807d035e029c0d682e705ae25bc03087931ef2137c7418e7f1cf2175c23f8715203111be0d781ad05ce0b5c844872d211e0fa47344445877a06b417382d707c6423c3969089088a422a1dec3bd174211bc881872f0e76351c73480370d012e861de846f05ce0b5c1f481bf0ce7423c396910288df0b9c1f1826b05ae11bc2dfc72d039a423a237d08900d200dc69443bd877a0b5c2df872d04064104143829d0e661dbc7f78ff1069e19cc7348ba108de36ca5d0c2e701c6012404d817f03b60f4c733479380c2072406446738b7e1cb47f78ff1069e0b9c1f18e668b7f42248458445092e3c9a222c26b092e3aba1dec2e705ae0fa40df85bf211201a41de80391d422ef482c819b17410ef684481bf07d2038c03e82e70eca422c26580c900ca09ac2428eaa82c305b4055801502c2) (ReplayFast.packedGroup 6 0x113a22accff02a23392222c0e119f90d6e267847f088a11521a9c3530d220d6a721c3e5069e390a724c2a1010e416c8324e478bc6098a721c1bf07a215bc05981f89b73150c6dc4da58082369271ed09709e138d601b80889c5b41a40434e258c72170270cc0470221385e307864c9c2b020417680c89c1f18bc3114e0b81fe381e2ba8fb89c030b9c1e84df981fe3ee26f9c3e507a137ae38b872e9bbb02cc1e84dd198ba183c62b4dc98e5e1cec40e4dc780b640026e2c053006536e63848fb09b671b443564287859e080414f82869b5b135c2e784509b4b0a94045900705f936360e180f9028935a628b84df08d9345626c8d149aab0ca41d583469aa7071417683d09aa33eb43e44d4d813206aa6a5c3931ee9352611983449a8f1c2c378412381e605d208ec12300360472699c6af0e0e1dc2690c2ef0561345620c84689a0f1c1c3784cdf8c661a3266ec7a5066d321e35485c698ef0e8c11d834c988303940e08f7a980b1c343784beb87461bc25f0c32906912f2e1d18346977b12d42b04ba18b46188250cc1ed080125ce2d3803292df10cc26449658f9e1fa240dc8290dad1eee35884408f2b1c3c37843178b4e16940194307860e0c5a330c66101911e4e36b8791a0ae0f623c4c1eb03ca03223c3c7430f691e1619283a08eff082414a476b861a0ffa30ac5990c291d9602e87db202a3f6480b800b21bd1d0603d84d5101d1ce603e80e101911cc637784c08e27104424d84668cff0e641e2460ba05612da2dfc73b0fa911be207848508971144222d0d300d90ae626f81bb0a3a0ae42ae81eb0afd110e01e80d7092201b220ec5a90c410efe16983d50e961f041df43e7a1a601aa1cdc1c301f205d215fc63d098d0ae62ae8f54856f03fc0ba42899eea1b8c0fb422387aa06cc3aa419d83720d44097416781e606ec0c98174813f1044292864480e318b40384015802a027c1118eb91952059c732815302b205346d28efb057e37e20b3cee91952059c1448ca91c7a0adc69d8037033a37e483c910508de3bbc1a782dd04d63a540ff824b1f4a1de20cecca91c7a0a2415b8d3b006e0fd4072807700ba2fac0da80ef02a23bec1cd82b91dde0b9c0df860b0b7e07c40fc82df033a164477e86f10cfe0c7c14e80870e7a40dc03684971df10ae616e82b8873707fc1358e94856f0fd40728077208e066c5d082b707363bbc74a8df912e60b740ff803b01de0ae61a88442851332a46d2814902ae37e477d80e50f21088e04f8015083a088c14480d501b2033415c8e7e86cf06f41f481f8857335447938c1107ea0d9c70a814902a237147a4904703360aec15c81f50b221bc21b3ce4f05ae0f9c3c28f3685130a2440d8222851332f420e82d7040631ac1b38289220a41e41a78739198d0a2600a8223083a0d9c0de8e8105110d9e111871306ce31dc111841d002a32f404e8c57088a06fc16b8203198e0e641a8844a888b0fd4065908686cf088c04f801506ce31dc0658b7d19ba034c5e58c2486cf310462b814b19bd0a26065820307ea07c40bf84448447027c111828906ce38940a98d7d029a37440ac82bf1ca10d9e1448223083a027c1b380148d0302640d34449807601b221fc5b121b50d9e21f81cd087e0d9c22480f120f241ec73481591e51112621f82e712de1124398814d0d023802398c2e71cd21a061f18764889344840a686fb0efd10fe1b3843f03960d9c21f80c51c6a0b5c101805d08920e640b0828b0f0e40dc81d873102b2053470b8e15099e383c28b90190d02172c01e90930822382a340c2d7203201b42e5847108d9177e2ec85df0d5910fe101805d087e03c4340813e8e730e6482f46819c6a41ec292868102c239bc0ac8f388d033afc0ac8f49099e3d1221fc20305ae11241cc828b20fa1d0471a805d02c2132c21f83d30e6205640a681d11c2e38543bf876b099e0ba40018e0f0a2e1be434080e30112341a340c065019200ac03e90931a0e1eb4340473184060b5c1cc828b0f121efc6ee835107891126737814d1c0d10fe16b820307320a2c3c487bf07810d9e02e820305ae1cc41b38e8106ce38d422481610396132c1b380610e72054c21f8e7f1a42134403e80e31d060ba4064473989960d9c0308d8d1b8a05642688dc71b9241ec174802721864172398cdb302a639a2224cdb902a639ba1b3c3671bba054c6b44367829205346c642898446107404f801508921cc46be828905ae070472180e503e205fc0cd826b1a2a0d9c716473181ca05240ab8e431ba21e447284681a03e0a7418f444ba1fa0a2a224c015013e1074111844901ca112c1f481bf03f21a043988e0101e215bc09f473181ca0fa40df81f902a216347944681889206fc1f482e705ae03940f8817f03361ce4739444b81ca1cc422581c103e205fc789820300ba06dc3b580e901de352c6cd8e008897070407282d703e205fc0cd844b05ae080c1cc876b051603bc3c3903b0d02341c1b3826b1bd51dfe70a84d11c311cc616b820307ea1eec789444981ca0b5c224877f05ce0fa40df81f103f205fc3988d470e7300dc84787388e631cc4173807d0ae21e4a398c7311c011dfe22482031e2635342248f1301ca1dfc3ca80c317c11e562248f130efe080c07281f102fe25923bfc20305ae0e6414587890f7e06dc1e983bf069e43b46d981bd027a))))) (q (q (q (ReplayFast.packedGroup 6 0x194031865b0bdd337666e88509b3f214447f81d911b5321e64383449b2f018c030832906f5364e03280631b0316842f64d778d823e426bac06300c20f1c1ba4d738e661f6423f844f000e01aa6b8c2d1106d355e38a90de8f4f1e9c1ec4d3f881611d42274d3b85be437a69cc4ef1a6b446c3f54d2d9f0a11a2693c4e108d134962d486288ecf1b3437e455d8aba3ee239fc39905421cfc0b48003001e349239fc7671fe641f439f8285000a021a692c2cf1c9134860da80ef026d343e16b82528d170b94157820f05291a1e34386e70d15343607e85210289342e0dc81369a0b15bc6824d09834e06ac0798fb89a0b1ae45824d03900e1e72670ca2d1392042c4c64cdd90e2042c44c4b9980c204fc01380c892631bbc373904a925b0e4c43d492b8b4601c46908620921f12d426349018b42170221bc6410b361842163c3ad0c7a0264163442f885e10dc01948fd8d8621ea3feccdd0ff923e67d68336918708cc1a6416582ca01b2444cfaf0a210b16041807d0056006416284c290db21b4444891a8f5b1b243d648b787621bf2453c3a30689228636086de91130054360887b8e161b7a439c5431d7d21b6436887b10e624042b2856b11f921fe041807d0c5e131243ec62b19c121ee1dd890090ef18cc37844418e0a1102436c8b7010601fc2b1885311fa3d8c2ba8561104e23e427b8faf1f5121ae18d868c90c308ec2e148579b0e35dc0c18cf2802b005477e88888fe318d48654741846e0b021f8c07d00fe06a200ac01511a10eee1d3807d00fe3c3200ac39312363c1c03e808100fe0e3400a83a71da60fd41f281ed07e222dc435838d074e3b4c1fa83e503da0fc405c808300fa01cc04080290fe21d041dd8857054a34141a88d2c90af37dc1a88eb287770eec131474180fa020476f82a51a6d0eee2e581b707761d0469d8d051a6a307402d8ff701ae34e42f18d3f0cee215a3a0c5cb054a01046fb8c9f1dc6016c066846f1dc2178c773874110ae1cb4302806c90af1354425c64f0fea1d2a3f8c38d074e3b4c1fa83e503da0fc41e980b9010601f404080290fe23a447438de71a4a3a5474781b70776098c02d80d10b9631fc7fb8e930bc63a6433b874120611fc614e80190052091435883a721aa3b4a1f8c29d010601f400c8081005209f43f883991de60fc469347f184fa0a740418019010200a46878e2b07e3091403888c3114e218449890490fe23d8a00ac38d0726246c78380270032046400a83f507ca215c1f8884b113635d2425c0270032046403e8399113633d41508da887e30fc41f283f5004e006408c829d00fa0204014886d1126212c0858b9919de367c15290d51b2521b60138019023201f4040807f10d63c4c44d8cef054a355c6d18d9306a2099c6cb486b9a1a373c71b8e3b06a20a9471782671c51215e03e808100fe21b4435832710ae21dc1d08d0d1c6e1ecc15288799f5a412243bc29d01060064040802904fa343c43f8e2b00e2091242bc83f016e02b40f98083010215bc43b8537025a21e413e839910fe01c442b4879815a02043de8dfa90af21ac14e807d00320204014824510fa087c6938e90802b009c00c838d02320e4c48d8f070106020403f885710da21ac41f86bb064e2284487827d073221fc038887d043e41243ce87a50f4220c41ab83551ec604b4123887b10ee00542b4855710f1243e41f802700320464040889b1b0a357c0a68c349143020c040807f114201c443f827d1b9e35cc0a38e1c914321ac14e8019005201fc122887d043e35c470d81471b99215e0138019071a046414e8f07010601f4040802900fe346413e88571aea387c6818d09028e21844238071048a217410f8d0a90af0e3401380190232346413e807d0732058c68e83e307ba243c42b88a0921f3a6c487485782c6009c00c81191a3209f414e808300fa0204014892d10ae01c408582451256087c6c0818319d5387e15082a3031a387c1358e1a9aeb01f403f8ce705420a8c6ba826b1ae13c4e03e80811a6a061c6cf4ef385460a7c6a04e9b8106020403f85610d4e18a438286fb0805343e03e807f05460a7c6874d279a4e0a8474d4d1981023bcc68c8183030e361268ccef300fa020467781811a3124b6496887e9e1b07b40d34e879d22379c1a88e869aaf3c346ab83e51ac9226e43988530216226a6abcd5719ca060c6ac4f0d9abe0e646ab4f098d7e3ed2715c07d010201fc6858e29054238aa783c0b7004e04f2758c3a91d613bf631e8ee9874a01f40408ee89df709f41d086131df3202c3da4ef380fa020403f8d0d1c3a06346b9446f89a611ba496c16312593386041808119c13ba618682c69d6308cc16447298d761ca268eceb11b12061c68e4edd8f621ea276dc07d00fe3884688818d1aed1ca61ab86d70e5220c25f5c6b317d5372601b8dc900d53b663598fc29da701f403f81a69d7f1b143704eb98caa1a22758c181030633d2691c1871a453abe7f0812e9d57085410b86ac9d4701e4167874a9d43054409a41c5838a05d2741c0e5037e032225cc4b90de13a060728e7f8382032273cc4e108d939ce17182ad1cdf08241494e69837e0b9c1f483d09ccb0f6472fc7c70f921e7c4158f4e95ef180c2ff8af695e317e42fe85f515e139460df8e4f8ade07e22ddc5990b751e463c88f509b731b146dc43e787ce) (ReplayFast.packedGroup 6 0xfe6032806118aa154465d83dd0f2a31d40d880eb028e04c4801876d19ae03741fc81dd02fe063461180dd00ca018462a81b101d6051c09887590f323e1c0318c95015e015c00b809b09ca329c6d482af09d6139c658883d05a21d22272c0dd00ca018462a81b101d6051c09890030eda018c64a80bd004201e416b8dc709ca38240ee4da9815e005c04d829d00c6019464a82af19620b4406d82fc905b0634416493380f2080c38b482d819e02223cac0650a5a33640308c5501d639d466b8e8700ca018462a83e5198a06e40318c9507ea32c41688351105a037c3ca9033106601d4634819518451e566d4806516f6139427389330c6a1e52789c6350b8539d6032852d0b1a3362416c0af0f7914b6032849319ad0f760328cd707ba124c66c43dd80ca14b42a8806118aa0f740a3858d18e90f76296858d00ca335c29685810a1232ec2a88c7501ba06740328b7b08e2153c3848e751e190676032806118aa06c40758063192a02fc05e80571e2607743b69003105a06741a783dd19893c4e05e8065004205fc704c1811c1114b6238850900ca14b42a58cd89e1b019477ece231996122466b4ef380ca018c36785ec9c4711f47114c058042005c359811f16cd208e1a888228db7053436d80688f2b30143ca4ee7892e3cea1fbc34f1ffd0fbe1fb83ee9dc709f47a647f99dc61fe42428cbe8ff33b8c23f87f89dc7019465d8ee1892e3c8276ac6b90dad3afe06b82d1101e371c396800300d13ace24884991e793aa675984851cf9383631e831e8aa3383424285509d4b080c41b4e759cea1bc22a8c5511cfa383274dc2d720310f761ee83d09cfb01946e04e71837242ca706c5511d6538260ba8c689a3f3afc66c4d1387a233123fbc025002e1ac421d45518aa23a6c3fb8d1f1a25378e01080170d66047a68fc47108fa11dc6678e750b1639f2689c5511d361fdc2388065004a005c66b858b09123b8466545519d361fdc2a88d1f08f2122c211806500c2008400b8d131c22163408f811b1cf60d0c0bf80d5029a06c476a8eac9a3f3a6c3fb858b08e2019401280171bc63b8468f4de38fee3a6c2a8858d0b1639c46f180d508e201940308021002e379c08f811b0d660d0c0bf86f11cea383423f8e091dc63a92706c0d500c238347548ee383623b5273ac025002e18e421d4e7188e2019401280171dc239c423f8e749dc310ec31c8e7c9dab1b6c8444de388e2009401080171bc610ec08f811b0d6218e42c58fc29bc701940308ed508fe38242c68de29dab38342c6814d1ce93afe23b8cd09d6701947ca4e9b8aa223fa74cc8290f3e3eda6e0c49709323d1a3fbc7f700ca30fc24b8dc08fef12143fb8c429d271f6480a8f87202e002409845518b021542711c477199d154671185509d2316842e14e7d8042005c08f8ed9023515461fc83851cfa15446714e8f85ba42ca711c3f908e2019424284991c463d1a3cace871b521e522f7c79f067517ae2f786a10bd53a1e05e80af03f139f62388e23870a154a68fc4851e2d344e79084791e350fe6032847d07f2125c65d48eb91d6388c0c38d1e91d706340c08d1289db157c25d81a287f313b4245849508fa11c41c2885107f2154c4754de3829a39c21fcc385017a02bc6d481f907f21eec6f14e3b8292362a6f1c065004a005c2a9843b1e79376625a862089db0e1427685518a722462276c06508fa33640318c9500c2315427284ed08e20e1405e80af0aa214242c28c7503e607e41f28cc503720d4416e883318d206540c98c23187e01d407590329b4718f404c84c89b3f1b246d148df881e12a2447c88f1156087c49f4589817a02bc0fc8df6870b38a470e858910a20e142a288e5017a02bc0fc8021002e125c71d8e49028e1fdc08f83910ff3019423e8cba8fef019423e8c3e8e2b0e2c6bb43858e2a214447b812d017a38a405781f90042005c1c288b48e2b1fdc3fc80bd1c5202bc0fc85891b3e0364032806300c2376c6e984cf0baa1c5422588df21bd112e00980050895237e16f82dd1bc61bec6ec47f7817a38a405781f900c21fdc6cf8c488fef02f471480af10a207e403280631cfa04b446f8c6d18ea1b042ea83510fee242a73ec6c11f220e2c45a4385870a047c1c58df68ff302f471480af10a207e42c486c11f22125c71d88df1c9204b41c587f89c930194030847d18a938ee032847d18e938de31985c09c5f00f403584270f9e1cba6fbc0611bed38ae39687d3089d16fe2df80889c531c2c1c988a09c271b1c1c4887a923b18ec37848eb80ca018423f8e13029a39f2124d0890e5a092440748e980ca128a1c2c6c7070a365a42cc3231da9213e84882fc8a5b14b4427891d0a7623a2427c5310a6a23aa296c859109e14b442a4e1d8d82387270fc62f0ce1162636085891c3b1bfc7d84e1b9982053c6284df79b9e37dc61c80611bf7051c6284df780c2373c6384de78042005c08d83ab023d373e6e7814d02a6358a6e7cd870292375a3abc2530eae04da6e6cc59028e310a6d4c0bd015e07e41d381f29a9b0e4408f48bb802e008c31c863d048922c61d68d4c8ff322ec0ec88b08fef17bc37d8c728b1314ac6bb83910d8224b41c58da900c6226447f88b511b6162419187f70ff21e7c3e5833707b6086c17b826e9b531b044968d9e9ad705340a98d6a91bf24740ec88de9b47)) (q (ReplayFast.packedGroup 6 0x441a878c3911aed43be20d9092a1db06940d390e98092047a29dc53b15cd438e271857ea1b71b2437e50d7847617127b7c6df1ede1b142a550d58cbe1a0a861c6cf2185434e22f84a2a1a3095c2f65079841241e2867c45f1f21431e36890c388be17b285dc1d907b51c767f9871c9b671ac42d08db2a16308f42e450af8a722c5a856c4330b813cae31c80951e5542ae2b18adaa1530c8c35d8354a143018c1394a2b8bae35c2514ca2b0ac628a284ec563162125fe84e897f132a427e2a88b06a13b2bfc58e853315b9426e23385eaa11f158c47d50838b361904309507f880209ac2014a258c0a28924bfc53d0a5e14e44bf4ed3815a02dc0fc8ed2a0fb02d42bf507b834a06a407081f8a0f30b8c14a506f8dce1bf2088c1111fba07723dcc6b10c661ee2836c2670dbd41ae2f685e91e8713842334b198c723d0a4e6cb190ace2732587cb190ac62c3a3f9c79f0fe5417e17c821f10b1417631f8684a0b71b442d686aca0af0124071809aa0a71a9c351825f0be141362d3822b0b852c2612b85ad043121ae387886a938f292c2b18a4c938b27142b18565138d271658485671389400617b90009ecb3d9455a504b9626158c58e50459616158c58a50438fea1f6a81ec0530875206e191881f103540c6070809aa0571a6434d85e6a0530c8c35e871ea04b0c7434650238ace2c724b9c5c90b8610e44b9501f86360ffa80cc5671455403e837868ca01b1b441bd4f958b421b447ca5009843e3e367c68f50a00f0c8c82686d6a00b1c1c7f45001839e0f6a7f5c31d21ad3fa6363838b0dbd3f4e7e18a049f9b151c7df4fc3843e3ed619183369f4b1c1c3414f9f8dbe09a43424315862a1a327cac25d0bd93e3e1888f8e9f231b3c2f34f8f846e0b0a7c6c3232099266e0ea81d113353cd61d28f348bdf17bc36b41d383a626f27bfc38706e93df61d28d469ef70ecc3c848f3804a23ca3c2c7b102be1e127bcc02f003e047a7b3c15f034d3d962b18ab69ec709741bb4f5b8d5e1c243784f5589fe00ca7a7d06d0dad3d2636485f09e8b085c10485c29e8710cc4804f21861a3c822f7c5ef10513cfe28086ac9aa335441ed4d078d5e341a6a3c6af1a8d3ce606181f89e6f1e1410990489e6b0c341654e999d323d42799c43309413cc60dd80c89e5710e42644b4b8bfa2d2a794c2370b913c9e11b85c29e4308dc16541d383a625da78fc02511c93c6610782eb05353c5e297898683ef06ec0fb4f0d861e0b2a69cc0d91a711cfe169873e935708e44d54719836e1c620b0c1b702c13c2e06c90228227011c0894e0981b238226b9c0d91ae50ee606a83b886b703641ad4ef5839a382a33fc2d90cfd0d9e07283669de70104814493380ba24ca711c4851c453ace2428eb292571bbc4954af78bea2bda773c0d301113a0e1738e829dc318d43464ea781a63a9a142c2d9050920e606d8838906b134c41a4d3f899a34fa76bc1c70fed20b601f882c9d5b06f409f4e4785e6391a63bc38d18ed2076066881c902b1c2440a4e498e0a39225d0c62d174115760e3855c85630bb415848738e1221ca3aec6ff0eb93aa61758f5a9d0f012c1224e7d8bae112a73ac07700f21e12738c4e305de0322728c4df0a2e1c4a726c3b1126139261e387668f071b2c3c14e27803600bc21d4e1f81c24342708c6a90bd938362d1862d0b8537060a68e8e9aaf035c2254d2387ca3942687c29f1efd112e2258d5696b7080c6874af98bfe17e454c44eb89d6348c7134989931215944ac49858c0217ec3028b5a930326142fc898095e73e542428dc095e317cc30085ff15f12bbe5798af115dd1576080855c9c1312542c384f29b5307fc16e824a8247071c0914d4f8b5a00ca69fc40d095134ee1078f9e9a2f03e482249658c5e16bc25986209083081c1314531809a026a212c4870086133c20585311a7e1f543e784248a63121c02180d30a6210944b284ee8ff301dc07781b51fd11546298853716390f762eb8d3a833b030405f86351c3d0096030802507ba392462c4025833a1214786884108e23aa43fc819d0aa221440a48025002e10ec68b85a11b263bcc36c854e9a2f018c48585d51931210623e819c907b1de486f47f78abe05da3cac34f1aa51d1e28386ac89d706340c08d1689cf1c0c2c943dd890a06760ce80651dc20f7473e819c87bb15440ce84e707ba13ac0a4874707ca1634743474789d6019403184971dae3c2c79a82d101ae39c2275c06500c213aa36dc2f907b50f763a383dd0db51d1e1fa87468eab12447734747817e02bc31a8e0c8e5709ac2e146db80ca370436d83f500ca02fc05e80af00c2008c74381f10b221bc41d6829304d6125c7088ead1a9e3bd40a482a310811b6e1fa80650e560f7436d8dc08e5702fc05787468db702f40578e8703e216440cfc19f0de10f7623880650fee0f72273c19d09ce019424b8e7a89d7125c70844e789ce13aa296c1b10ea913ae275819d0aa201840328e11036203ac0a980d5007211c475480690db61cb42c08ff9104a14242a544eb8aa202f4032802102fe060427381751c99139e24b819c89cb3ee42af84c487f31ae4395850e87bb1244603419d80ca154465d83dd0a5a33643ca8c7507f2335c2c0806500c231540d880eb028e04c4801876d16f602bc00b80dd03ba06740bf818d1846026c31e858b0de1) (q (ReplayFast.packedGroup 6 0x1ac4905cb23241317d459452078da20dfa902c32504fa0e82901c6310b52188a7d2c62b0caa3e92900c5a90cc6188a8f9d1090dfe3fa436485a90cc647cc37e825b1ccd47fe28b8f82883f107c2ad84b6a3fb09748fdc6630b521b242f44f6386523d8a091c1230ac122de31f88b69f23117c3318f90a3f3198c2f351f78c6a443a8fac2370c76170a8bbc4e322ed47ce36486630bd1479e25f819e9c431bbc0d349d9a1224222088c5ff13b103ae07581b1022134468f38e211a2147c626891a8a3df1de439d8ef2a3db18e42e451eb870605b28f4c6ed0349479e0c68d10a3cb0b7412844218962108282ac5d505ba4152808d0111d3539f626b8e7ca3c7033403651e189c619c28efc2ef053547767a683b30f5d346e68d8cf89b1733fc6bf81831b21346e6c581831af5344668d81811a2138860c38e209c37386c0ac814d1c05476e0778130a3b30e9c0d351d79d560a4a8eac1b1029a076a848d09105f5474e2ea844aa3a3103c2698450a39f00dc035439f864e0e7a8e6c1c702e935860e581428b4f35842d38c3693af00c40178333210126fe03c82cf053e3f424aec9d712ba07644df4dbf81ba36fa83dd07b037a06928b1c0f922c5472e26c8419212547263b28451238f00348e2c013106d470e2e784572086192a8cfc62d233d24ce02d805d06b120f6499883ca3831bbc34651bf81e205028dec1c90285213e06b884f00d946ee26684f086170c2c1e851b98b56118c2f651b78c5e351a8dac5a90bd146be1d191aea3670e8c11d91aea363140429451af870205b28d6c05318b534a613b82a31a51355e1688d56a3570fcc0f844a9837605d2046c40f09a6017c03d81b50e9a41c43f2901d0e7612a48328163011946a606f90b6a1470164851479b8fde1e6a89ac03901da060406a816b226a01aa8d3c08105d603228d0c4d3081e113a1f6c0ed035e05aa10bc2970526085c31043e187da0f843784d6182a605346b0519f8b46188a803d19f0f8d239635d91a1200d0e1601288e500ca128c1c2854ca34b035c03651a38d723f1a8d0c21b04dd467e3d88616a073159c4384617864a0e7a060c0c1017e185c33841db81aa076c81c806aa33b1b346cb519b8d521a841bd5199864a1c7a8cbc03b1a714656284854ca327133c69c4deb9bd601b28c8c7010ecd463e19383b306a946360328f329e430e947904d73899e35ca15fc099057d462e3838ee09de70344779490f8c5e243a117c63b045d46260788eac849301741244ffd80b63ff21dfc1b3077d3a4e02d8e92a30f122c01e806a9aa31df43998069000a437a1f3c14d1ae611fc7c388250022000c1f343139aa24082182c313060a03226a4c3a91a914616364866f0df9460e319910ea3031704826842ea2ff0ea4378517d83de45d28bdc32522f3042c7e246618cbe19828bbc2e91d0145d61e583c9019121862d08860a2e736dc66081491c0545c60268051034545be03e8083098d3ace03f80830ac1347e7598d1e827704ec1bd465d86f2099c1bf430b86161974343516d8d461a94081516b8c6610e485845a782a6051c62742558d521a841bc42198b4e08ac12a8218a26b3fb439745e18bc21ab27a2c3a703da06aa79fc6d10bd908be2d3822f0b853ce67a2829a9d3f02cc79c4e9d8356069c0798ffa8487014408f411584860452154c27d055137ee6e78c711bf630e274bc29f07ad3a563678f3e9a8b1ba40d54d299a523a741508e9498b7020c62d4d3d8dd21a12695cd2b1dca35141518e9e9a5734ac14f82a51a7934ae69582a11d2d426e89a909aa2d30b8c1748622a2cf0b8c149516584fa0e728b1c1c3027d3b9e0218ee69bc3082414c4d6d838603e409e4c5b882600ca622cc5b1b2231140a68d6c98f703ac0984c5b98f6316c0a98de098f7051c0a48c7aa2c30bb414d515f86f60ddc83bc1c9027d1c8e3918336a0eb0b6483a41158756045283ac39920ed19fe0768d4320ea19fa8aec4b109812ab65568374a237349c3434231a2362c4a08ac231229604528adc6d122921ab208ac115068d201e4038612a2b310448a5515786f6455607e86aca2a71b4c79f51518b861aa41a2514f8b861aa42d285a70696453608a8032a2970cac1968032a2930cbc1988032a28f25f429e8adc9d7f017475f453b932a14ec58e51458da6140419886aca2870264262514182e2158289fc0f501ee1ab289ec0b5018a07e289dc33106ed3c9e2d186311e4d05861018160a27308dc164453595662a9429a8974a26f14dc4c9460b8c1613124c3c53f130d0fc601383f095fb2bf42998adaa26b1b3c2f45133960e265429a8ae6a26310d4261512fa02614a2896c5f50bfe28fa895c5930ae21e22894c41108d5449e2cc861096c717dc5b14a41825a380a1f8c019023e0fc2506ca0d043e2902305c4db0c15449636191238e12151c7d851218a8e387288dc4f9160d446629e898ca0ef03b483b51178d9e1ab46a7c5ab1a9d43462d690d090d718d4435501f8e1e407a3fec7fd0b754456114823900654446368825d0b56116c2f6510f8e02196c341510d8bfe264a40dc6bb10351fce19c87f30a21429e02790a6a2130e4c47e5107894e130a7dfc6c50a8a3efa85dc2f92175440e3e386da93f3158c4fc5101806200b428350ff8b32184a3adc79f0eb543f62b18b0aa1ef136c2bf50f380ca) (ReplayFast.packedGroup 6 0x2faa0b4d243129501060b48041050a00ac01483c10ba617542e785cd0e2a250446b85f312a21c0443e85b3129a14341b883970102328c37d8cac86e30dc436e450d810201fc631839784fa489444843718d9a020c0408399072e2dc465490ff1012204c27b85590d5a24bc1b88575189a143449446dd810201fc646839918c10f0638a894a82d3010414280b90052098c041808102d20f046468c9710863274269840f0b9e0b6c3288939128620446ff9015128e180422843c1816e020c01380810baa24e44a588c10dfe0f0428481450dba217c0968c4d18ae317416b84d3081e183c32890431b591b7604180810c02251c43e885f128604b46e88c4c8783175449c80830056006404089230dba23bc21d84770c0232946668cd305ae134c207860f238505a6015801902d217544a586ff0782248c36e889311dd0f062ea88c1016e020c01380810a1205141e0885f025a313462b84d3081e404422843c188fa217c0968c5882d302e4014826302d23c1c6254169817200a41318083192e134c03e8c1b00fe31840408c8d00be02ec05b807301de06d437d8c9105b20e640b485090a16326c1e0857f0aaa05bc7f9874901a632621e0c58d193231b406981830e3105a60408c8d00fe3184648839905b206d40778083192e134c03e8c1b00be02dc0568073108e11c48d087d50fb240547f687bf202e05a41e080cf02fe0f4c0f88c6c908f00ac00c88e708ee10ec6494843991a183c64e483d8306077239fc081194101062e582850d921bd442187ad108e1cfc4a0894d12a2180441e884d10da01023b5c3a50ed501064a0804111c5213612e85ed0d520dda41ec6f5129a250436485cb017602e405b80ad010201fc00a88e300820d3c12e85ed10d21aa41bf8b990ade24d40fc81d918de317c6398f7318d9010646b805f010601f4039808100fe232c1918f07076630846638c6718a6328c269840f01de0a0c22887d50e2e010c02087fc802b0e1c00a473f9aee24946bb87ad016e009c1c5813d066a172c0418073010201fc39f826904d6234441e8c631952328c4768c8d18fe06dc26981ff05ba20da41ec08300fa01fc4268c21198e319c6298c911906103c07782d70406010441e484d810601fc1cc8c6118d6311c269840f06a222f4463860120a91cfe05b8027027a172c02f808300e601fc48f885d0e7e32bc6598c65189e0b640db839909a6103c80b884d115e405409684568e7f172c48f885d016e009c09e80ad00fa006403f8895112e44940fc811f0346226c6158c2d185e305c61d81b50e7d225e47888cd1166236433d83b319912256015801908e2224e21d8e228e7f060c39f485d80be020c039808100fe318c6548ca3193e134c20781b705a6405c80a845108fa32aa423c7ad0d92217437f8d7707220e4c05b80ad004e229445488950c02225c89286dd071607e44518145113e211c44981d9025a312242ec941129a22b442e838d1ec621b242ec9510c02172c471893d0706217249ec07f11ae017c041807d00e602044658f07076630846638c6718a6328c269840f01de09f4141845111221f5411987170082320a42ec329017202b412e8d49063e09ca421c6f5108635dc4a680830102328465e86fb0c1e330a421c84310ba24961c48014923f01f448f8c1f01be309a48fc0d101a632d2476c07d010230740698caa90bb02e405b838b07a1210e37a894d0df601f404085eb04ce09a4160889110862174307888b983a31fc1528c9e90bb30a465b82a51915210e041807d010230946948ca88deb1b242d491f8850b1bd414286c910861bec42e48658732331242ec07f18d202046538cc50732235a421c081194e020c66a8cdb0bce183c2d4894c850b35dc0408ca700fa44241c8838b050a09a4133885d19620b04642829f10850a162e5807f18d2020465380b9016e00640148c9504063a6c3bc901d10ca3214122829d050921960408ca7040601fc634807d184602e405b82a3050b0a14689485d816e009c1c5813d18aa0e440408ca7015a01f4134826719620b04642829f110604b44458db910ba07e463a46f5a482490c3f886f490bb009c00c8147023e30fa37acd77017202dc0138029127a2194476838b10ba04f413188bd18aa32541a8812d0ba2331437a891e90cb35dc05c80b7004e00a42f988f1071604f44328263118e315464a8351025a174466289250deb336c37a86dc927b17dc2fd893ca48725042f987f112a149064a58e1d127202e405b8027005249044778601128e401413188c1192a32ec1c9813d18aa0d446895241816e009c2a2885f027e248c62a812d11820e2c65d49738c7225ca799c5a10b4a1b748498f32a47f3454262523d806200bc19949b99372159c54051cd805e140c8e68560a4772adc2b389baa473159c4e4523794fe15944dc52358102020c0385233875208cc1615231894e449a917c6af166148b67c084c0a25b1b94375868c947b3f840994a3ba25a28ec2fc8a3ca457157c7bb522981b2035c5fb420583fe081419b424f83fe093a913c4db09c61882912c3111dc1488e0ff922185a2437a90fcef3171d16fe06985bf234148760dc8c7aa43703648c35219841246b290bc6b121c1485635886af2421268e2fc89a2a4272c5c29e898ea4232c9459885f316554836358920d241f17e42ff8b1ea41b)))) (q (q (ReplayFast.packedGroup 6 0x141e67285e319da019400c917719e20b4467e80df0df633d40dc8cf50bc633b472881c1170a141c4638c168a0f027c2ec80650826020c21a845f1196456c07e855b0a0d232e0a28d0d01f6177a463cce508aa42ca460c5cf08fa133c4608451202a231a460c47d099e2304463c7eb2351230600380df08fa40dc0368c16916733c416a80df08fe39f467688b3117b099c67948b399e211fc26780df19d600ec0368737115f1fbc8d448ad8392050c240c519090233fa454c1ad115233a486680f90286339c0db8cf507ca377469148a9835e06cc6738d1719e9229637d8d0091470f7467c48a18a4a119a44fc67519f9226e1d6808f035514fe29f8cd108fe3d0229fc47308f2338a29dc53b228e14fc29c898a912f14f458a48578c6e0c4491945239a22215a28ec51d0a46084244ac84104e9224e7358c7102a2375a448c15102ae05646ac488d81aa40d2445ce3d00d9221e06c8d35237522160668dc89107425c035486f90de17442ea8c0e90df2f942e78bde90d3072c0e3810290cb013490b486188fa125c5bd485f85b6385a42ec6c30ca646d2008cdc71d260044227484797d60e9c08e4843a1562b723bdc0510ef520fe18d827490270974139480785f247723fcc63910c11e367a88fb31e9913ae03e80811d6101062758d8a80331fc448b80190bfe1814484804111cd09e631c874482d31c040154041810601f421984c2805718d434140199236010400c802b0052009c0b48d2d0176424c2a28e1c82d305a4361910904f21e3436f8169015a09e400c80b7221207e403e807f0346009c6a6478d8dd23b4a13cc279017600ac020846702d21cfe2ba89c48bcf125c2488dbc84f3010422f80bb010601f470e8713098505a602080bb0056246c6dc8467224a424a039c63d1ec101060398041050605a4039804104f2252c47191b3128217cc435895082d301cc13c804107a60a0c1c18169047609d43f8884282d309e40b44283870635da020c073008243c446b404180e621b402090f111c5010613c80b90052098c0398f07008202dc05683d307a2179c87888cb076621a439f82830baa3814096814d1252393c736473f80e608ec92145e7817201cc1e982790052098c056894b072209c41398233063e1c1c450427980e643c42e58073008201f404088d70f1a232c13c85eb04f6179c43688910a1a238c1d987f9129a09f439f8d368ff3020c0408d248e7f00dc066808301023bbc2378eec8bcf01f404082331a9209a4160427b8d4a1aa42f34279808201cc3c6807d010209e41d482330e7d09e678388cb11ae016405c80ad010601f4040807f10da224428688e30766196c4a8831f05f238fc76f8f031a823c146fe827b04f2134c20780cd006e1fe23c6c8d707060ca412e8d490bd63cfc1398271112218fc2ca85a905ee086c4a68741855209f4403878c80e70104039891a8e7f18f4164455984fa4772039c0b7004e1c5409e873f1c5202e4056801907a21d0408c81f11136020c03e807300fe15646738d7d1af235ec6b780cd006e0b640d9848509a6428a3a0c02700fa006403f87408e7f01f4013801900fe1cfc3a0c741023e068a3a0ce29016e02b43a081f88fab13e48144755890a1d523a0c58d1c391cfe71480b7015a07c444d8019004e0464041807d00fe1cfc409903f10a61d0446e80b900fa00a40e88ce91b0e033401b838b08de172c2ea82631b051cfe00c8027023220fc3a0873f10dd1d0605b80271c260e4c09e8dce8e7f02e405b80270e2a04f41e8855907321cfa2acc0811a3236142ac8d5e8e7f01f468e8d891aca15660a6883e85070164041807d00e6020403f8eb71c6634c47688def1d9e3a2c10080cd006e03bc242840f1bd5023631c90ca808302340208fe90dce432a020c0410faa156491a894d11220a0c46b827d0e8218cc380868c850701043ea8559112248d44a688d704fa0a0c133873e8e831d044a58041246a253405d80b9010219c44a88641108e3bda3eac741011a010491a80bb017202043ea8e1306360c344a6894b11ae19c44a8889104fa190465648478baa3aea3eac041011a1f5448d48438faa252c05c80ad063e254431d82370bf6172421988f48fab02e4056807d01023fa480286e70dd244e418f4741811a3e54020408d808202343a0886d0b4202e405b83d123ea02e405687ad063d1d060468041246a02e403e80810052098c421886d0a1a211c135885d0e82217c43282a3110622143ea888690cb32142ea8c7c90bf329c2ea8c8c90bb143404088d5118223844a1888d04fa0ecc6514847817200a41318d771296323c2ea8cba9087010431d808d246a02ec05c80b700fa020479091f5046e0c4435082c90ce21ba41e886fc8b8b1aa42e2481391d6346a3a0cc230baa306a046c50d0119174e31c85c2850701f4040888b0506306414f8c1e85070a841518c80811b010491a808300fa020403f886d0ba6232c4a688e31e0e235c3a083b318ce328c6108cc7195e314c140827d0506034404647d58e820ecc2ea8c908ba7174c0204741810201fc653886518d11b762d086c30bda41b474845d38dfe1d746bb86c1246a02ec05c85d304ce360466f86708ba702e4014826f04c6173631c8e908ab301f404087408a1b02e405b886d07a10f063528e10872f04b46ad437199d616e467b42858e1e) (ReplayFast.packedGroup 6 0x30a467680e9005e00b4638816119f631cc14d8f8119de15543ab4161805e0fdc62380f919ce06dc6148ced01f603f463887491fe603a40168161053633bc1cc855702dd058602e8b850c1a1be4356861b02c131ce02e860d0c3a05860b08cee98e331ac637c8cd19f131ae2928c268e930fdc62380f919ce06dc6148ced00ba01dc07e80fb05ae2e143a48cfd099e133467c8cfb0a4a177c8e546198c32319637c86ac87ef311c68080f919ce06dc6148ced00ba01dc16b8c6518d2405c80a83f70a12149467c85d7238a115a1fbcc69005e19cc67c8d61185233b42eb80f919ce01dc16b81b707ed31a607d80f909ae135467c8cfb1f3a472a632c6c90b96340407c8ce7036e30a467680fd01f60b5c0168b850d5a16a414d8cef128e2372614c8ed18511c6e26b8c1708fe173c38d4c2981fa03ec0168b8504c630a467c85e58bba17943564c29970a03f407d802d04c6176c680843d1852305c62384db19f633f448f88b2988f314c67e4c29982e009c01081ad0192032c5c280fd01f600b413185db1a02135c2e580f919ce01dc16b9095004e00840d680c9035e33a42228e8111650b5e16682d718ca34040168c29188e198c1314c47985230ec67882d3188d247e67c826304ca172c675891f182d319e017802d1c8e178c30c833118cd31966328c2898cf454c61342d798520b5c6808c6585aa276216bc4e318520b340108027005a06b4064829b19de0b3c67885e105ae250a2f0c31d0ce1176e2ed85e0985333b43e1c2dd19ea0b7c45245ad8ba20b7c86f87810f8630a2232c5ad0c7e00c401681ad170a319467281451a1a1194367845f0422426a632c5cb18ca095c6764c6598ca314c0fe8029004606b416f8c6700f201ec6778cfb05c6082426c8ceb0192305c0728ce921be05347f7872d2111319e16f84d118a607f441b4c658052008c0d881b919d233d426f8e8298c70cbc829905a98c3172c2f1882119f1317e26882e1202d317606a815900d53166749844e98af1bec67a41ad982e33f40d68c5381b2305a32bc4730cad30b67f0908a907339cc67741ad907233b40d681cb039a07046728c2d19e9313e67d861d053530b66e08ce8907330b460b8839029a072c67240d781ae305a60dc2d51835311e4708cf49073072c0e681c119ca20e46744c2d838233a24eccc3b19e120e661d88391a02305c67a81ad018633c416989d9069e30b24eccc1719ea0f5416980d5117a33ac01d89d9053a0a7c677820f1eb23d2c14a8cf90b9618742378cfa9073305c06a8cf5187633c433b88390f2e22f481b908919d530ee1348cf2985b03541ea90f50785306e33b82fe8c93019400c80c91c2a0bc41738cef19da33c403c82031836035c6b88649092e33f2614c2df0996193a613c4e1212530960e481449847039472a4c21899a10342554c1f8cf646ea60ec471092211a42088cf6983700642ea85d119f2442c680484b85d633bc03c82e519e20bcc680805b059a037c2688679109522863e1864e8eaf0e640b743719a0219e426880df0b960b34063850908be0dc4672805b03721d5c67682eb19de3a8c3fa864e8eaf06e402d83510eae405c819903b001e094a3abc00900161d5a1b8c46311410b5e60b85e319f2032c01d848500da1cb439a82d70f3233c4167829f05fa19ec67e42d799fa0b5c26784d119f2178c68042d781ca33a467e80cb0076172c03c82d719f20d6c284837105b20b6c4528cf4983303ec8aa437180b23f5c4078ce5035e06cc6738cf506e6363216bc0e519d233f405a803b00f2178c68082db092e3f5c48b8ce50a4a172c10d872d0e6a1cdc7f788030fde0b5c67685e31a02125c33a86071c120dc43898cfe85af080416b90de981f3f7c0364be5970a13342678cfb19f214748e54bdf829a254609e8ce4929b0b3c14f900b13b1252e0ac908a928f134467e494399e6099c67549418c1a0a6a0bac17f02e924f60d982d3101d24e603c82d9202d141e05080a7099e13342688cf919f6340404191cb22ee141c67849359fbe0942497d0811b8924a60e5813e924b111460b88f1124700ec48b491f807611ba48bc0d900d9242606f867b09e523d62ea90de91e311fc60b48ef853e0bf2476c36919e523ae8778cf891c7136c20f48e186c633ca46ec0791d4923666778d5319cd235e2eb84d7202a40ec22888d580260f72468c0df05be11fc73e48cd899e33f2457c55f1f31192604e85d11d361e043e186490c1e062c67d482383fa080c8b08cee8c9319dc2e882d10c91192e33b85d105a21fb403c800b19de3e4c86f82ed053a1e0414b87c30c1a192a3f6c2d100ba20dc7e781fd04060a747cd8cee8317029c67e88c119f2208c20c84d90cee12dc30684f103161fd43f6482399fa230467c85d1014e06b4168855f19ce06d4672852502860d3c12888af0f01176667e85cb05a2059400c82f7170a430426784d119f23404032850719d2039c3a98cf5104633940e585250bb23e0a0b2c00100160592283c5cb0bc633b41688cfd182e125c4658cfb0a0e2332465c07b099a4302283ccfd182e125c2f18ced0b9607045c286fb19ea1764672850706a233dc8f28fdf0885176622d845f003217642e5806511960d3c8f28fef0e5a01b401a813f01fa456a466cc170bc633b416891ff1f06149467288c708aa3f8c67a8e4319e5)) (q (ReplayFast.packedGroup 6 0xf94674814d1aa23e1c098850908ce11c40b290c08eb304cc16b841f0b96017467280a106a233d42c1834f035a0f42324c0d7083e017467280a106a233d43258d008b070b9c1768cf119de035c46e441f8996028402e8ce519fa13342688cfb1a02107c67683f786a2315a099c13319f904de3a98648826700bc26f8469212601746728021004e145c60b84550266029c0d881b919d233d4741813719e1094e62984f0826f305c67f8c5308e2422c33d87370fde160c2794133805e137c849851700ba305c22a8c5308d211c42848ce501d230b409840a189be33f401780a108d2172c233805d05ae314c28b8cff182e04dc0998455092a33c43ac8f8707ee3f643998ced00d600141294137805e0284233851719fe01740998f8708aa125439985e08143017423881371f0e1ccc60b80a119da0fdc67885e108aa126c2218cf68bc3035c845441f80ba00b45c284d11a02391c6338331115e107c08143f7804e06b45c283f705ca42fc4a385e119f9028660b81371f0e1ccc3ac8fd908e20b5c40b87ed19e202841fb47ed88e20b5c3f6806c902f46943f6c005049504de02e8ce5005e06b45c2881719ea04dc05381b1036a33a467380ff0202305c3f68ced0266424c44f85df088a19263248d008267017467280e90a12145c22a8132913f0fdc67882d7005e2e1484985cb0bbe094468087810cf222823f6c09d05e21fb209bc81719ea11c402e8ce505ae03a40178021004e04dc09785092126305c2e58455029a1c4c6748cf319ee33f4741803d18a6141c67888110cf633b485185e306c61a1c462481788e2017467282d701d200bc01081b91a1604bc28490930b96305c22a814d0e2633a467b8cfd0a0e00f462983f7102233c4676867b0bc6428c343825d118920460b28ffe87ef0174672805b05ae03a4017881105ca0b9c1718ced19ea33bc0dc807907ee311c80b481180ba339416b80e90042009c0d680c90196039467e8c1719d205340d8812f1ffa3e1c0008733092e01aa3f6c027004206b4064805d19ca03a40178b85036206d46748ce7057203fc60b85e5212611a4284851708e2115451e908a8c3730ec67645e1899a340467d85e318ce17821fbd003207604dc8308b5a8517098c849834f0a1234820c5c7632076080c0b0c3510495017601783f71a02186c02e8c6b19f101760b083f71a020bcc67682ef19de080c16b88f502c20fdc68082f319da017407c8ce705ea33d41778cef0732080c1748cf101ae062c063807705ae03a40178779207640747f69017051605bc269860d0fd9186e0b083f71a020bcc67682ef19de080c1748cf101ae0bd467a80c701f2339c07e80fb05ae2e142e585df19f2186c83990de87ef05841fb8cf105c60b946778ced10221de440b85cb1d35205e408877902c20fdc67882e519da0b8c67782031146058407c80fb018e00bc7ce9092902303e4673816107ee33c41738cf505c633bc1cc82e519da080c0c580c705ae03a4017901d1fda0a2c0b7860d0c1e1fb62aa84b719f50fde40b8cf907ee33b460b805901f2339c0b082f119ea0bac67780d70316031c059807705ae03a401781ad04b631a484984690e96405c38c851b08e21e6481b817f19fe422c3f6815907a6204240bc3f719da305c02c80f919ce05841788cf505d633bc06b818b016601dc16b80e9035a135c3a587190f3205fc3f683d307aa20460f88ce88fdb035c60d4651893233fa1fbc94701ae305c0c5805d01f2339c03b82d7202e0584063802f035a0fdc67c85d711ae3ffc241834f102e33fa1fbc5252126119c2e584712181062e0b080c7016603e467382d70042009c04e80a7036e33d43a982f11a02305c676818b19f2121473e418b835a19220b0c02f0042009c0d68c2919da0fdc06480cb115234044088cfb113e33e43288ce9184633c40b0852508ce11c40c54161804e00840d683f7019219446748445115234046118cf10cf21344065816119ea30a467680f919ce01dc45687ec8ca322a4680894701f2339c0d788ad115234040138021035a0fdc06480cb185233b402e807705ae00b432848ad9152340461485d119d9227e4548d01004e00840d683f70192032c0b08cf5185233b407c8ce705ae175c26b889f19d206bc4564811915234040138021035a0fdc06480cb185233b402e80f919ce01dc16b802d09aa204467c85d7113e33a40d786518e9623743fa8cef1282194244fc0cb088a208e4788e7d182d20464548d0109aa0fdc0b08cf5185233b407e80fb05ae00bc5c288d52126172c36486ad0b52227c32788112076208c86f48d581f203ec7ce48ad80ee3ffc8e4834f115922a60b08c5687ef0fdc2abc4df19f10fde67e8c2919da311c1fb8cef0aae1d5e2718d008aaf080c1ee85d70f021f742ab840f0e93136c67d43f782c233d41fb8cf306ca22a21fbc4cb185233b402e80f919ce01dc16b874b202e3f6480a84e31a020fdc26c8cf919fa175c46a85579042305a1fbc0f919ce30a4676802d053633ec265807705ae01743a687e50c1a137c67c840f095505861fb84e30e923fcc1fb8c4701f2339c6148ced01fa03ec0168b8502c2172c2ef8cf90c36155c677461b836e0b5c074802f04060e6446e8e9b02de134c3bc855519f6407425b860d0515155e14d861b18c905863a48ff307ee311c07c8ce7036e) (q (ReplayFast.packedGroup 6 0x62e33d8886826b107c295805d035a33c4679813508aa0da409e413584ce33ac39a879900ba115c67a813519ca0da4872818b036633a209ac72d08ae33d41338ceb0e6a1e647fc80b5170a06e40c5834f06d60d7c09a85090a1623aa0c5c0cb0166062c1318f4b17ca33bc2228d0f19d1115e059826719d6032c0d683631e962534677441f92860f7601d80cb00d90f0e7f787d307ba004c6d6410185a2035c02e81ad206e40ec8458817020211521dfc2d101ae172c46585d919f50e6667281b9118d0bd62d185c685af01ec67d4251838a339a0fbc05d035a366a0c5c0591e9621046778ceb00f20b6401d8ff4826306b403191a719de1cb43ef8019019242fc1798cf11a0219dc26a885e82030d3c09e40a19d1e33b202ecb85005e028467c813119ce03fc080805d0996135c2698d0119f6157c30c84b680bb33f4623818b073233b40508cf900ba339416b81f719d206c409941f7814233e41cc8ced11e2009c01081f71a0245dc6788c170baa355a0fbccfd014233e41cc8ced188e0b5c411418b988e028467c805d19ca142c67f8509073233b40988ce70042009c0c581b1037233a467a858d0df6305c68081f719fa23446788e8107d244f20fbc58d0166031c7bb83c902e607da0c5c39919da028467c83c319ea062c17382ed05ea33c46778d0100f2080c515418b84a2062c1df8d0084a30e646768251069e0f0c67a80a119f217541cc8ced0262339c02e8ce500b60b5c01688dd106e33bc0ff8f9b1aa633ac739829d07a63f446784251814233e41cc825119d90f0e0508cf900ba33941cc8ced06a2094612883c31a02062c2ea82d707323ffc67643c3873233b40508cf905ae175c7ff83bf814233e41cc8ced0bae18fc0988ce7005e01e403d890d19de33ec26d855f096e187c7a44251873233b40988ce7014233e401780c704a201e403d8cef19f60bbc2af84b71a02187c2eb8f49121909461cc8ced00ba339402d82d7202e40ec1288d0105de3fc46774251814233e416b85d704a10e661cc82eb19de0bcc680807905ae0b9467880d700ba339402d82f119ea06e43a687e5083e203c3b4874b0f82405c80180c701d206b41df8ce907aa0f0c4128c16878706e4284857f0b02078409683c2883f04c467380a119f215542af883519f50efe1cc82eb19de01e416b82e519e2035c02e8ce500b60bc467a81b90e9a1f941798d01018e04c467380a119f20efc284850b19fe16341fb8f7719f6155441a43bf982e0e641728cf101ae017467282f119ea06e41758cef00f20bcc06380b30262339c16b80e9035a371c22a87bd0b1a05cc0fc87830afd0e660988ce7020203fc02e8ce505ae03a40168b85188e0e641df8d010bb6062c131834f206606e462b43bf99fa305c0508cf9187622ca1ccccfd188e04c467380a119f2017467282d70a12142c67f839902560efc6808c17029a33a42c683f719f601ec38d43bf80ba33941cc812b188e04c4673810101fe028467c805b05ae0084013802d035a2e142ed818b09c6098c40780c90e5a1bec366865d06f233ac134892501cd0e6660b80a119f20174672850b19fe142467e8c470262339c16b80e9005a0efc1cc81b1037233a467a858d07ee33ec37d8d01014233e467e8c47005a2384460891f19e10fde26d922a877f028467c847f0262339c0d6807b000233ec03584db0abe1cdc2bf87ef21690e6602d8ffd0e9a42141a787dd000e098c2e58820831700b403c807b189e33ba0b7c61d23bd04ce2ea8765238e115a098c133083e34040988ced00ba33940da8077014233e416b80e90042009c0d682e9188e05bc06480e5182e33a467e814d099e0fdc7fe416f883e1d5a099c05d19ca04c4676813306a205ba099ccf1026605be67a841f114904ce0b780d7083e34040988ced00ba33940da8077014233e402d82d7005a06b41df90710e9620cc09987e10f8214242858cef19fe138c14d860d0c3a33ec20784ad0aaa15fc2c683c307aa33a20b7c0d7083e34040988ced00ba33940da80a119f20b5c074802f018e0bd41778cf519de0d441cc818b026605bc269855519f619ac25b441f988e028467c84d7026233b42eb805d19ca06d403b805b05ae1d2c3a68fd90fba107c1ee8c170026001422b812d1fe9107e0508cf909ae017467281b505ae01dc0988ced0bae3ffa098cc47077e017467281b500ee028467c82d70262340460b85cf212904c603b805d19ca06d416b805b02be04c41df874b0f8245b40508cf901d200b40d682f304c60d3c198903302061424285850519fe138c2bf86fb0b1a33d41bc8ce9078609a41ea8cf0877f02846374133814233e402e8ce500ee06d407482d72066142c67f805b0e961f048388fed1a860e64813817f077e0f4c87d8ce88263028467c88cd188e172c02e8ce5036a01dc0508cf905ae425460b40a180ba339402d82d7170a04cc2e5841f014233b42f18d010262339c03b81b5188e1d2c3fa8c3b19e219dc327413181fe04042f240a1982e04cc2e580a1069e0174672802f06a204c467a8cf3013a06c40da812919d2339c26f83e51aa633bc74d8fef0e5a422c23884670a2e1942098c05d19ca02841a88cf505ae04cc2e5841f0b060d3c0d68cf302623c04678413180ba33940508cf306a233d460b841f0266172c16b80e9005e035c32484e10eb2) (ReplayFast.packedGroup 6 0x305c02e834f026233b40fb807900f600246778cfb041e080467b91ad19d60bac2228ce9029a0a1a175c05d00f233bc107807b19f6035c05791ad19d601dc673800900020d3c0808ce50372032c60b8c3b01ce0a1c22a828b0e5a3fe4685850905af16341fb428b982e035c0658d94850f04bc7f09088840307dc0048001069e040467281b901ae032c60b820119e2039467e8ce909160534757806a840307dc03b8ce700120d3c0808ce501ae305c02e81ad0402111467483d502ea418a100c0d70196305c245820104071cdc3f790dc84030d8460b41f7820233940dc80d70196305c02c880f0e5a33f40fb836119ed07de0808ce50372305c06b80cb015e02b402e8b8519e60d7c1b581f719d600ec24b90a283ef081c49741318202339467a81b901ae032c60b8e8f069e04046728cf50372035c06580b5182e11540a68ce9088a0394678813103ee33dc3898cf908fe0804000800b077a46920fbc03d06c2122c851872d00163fbc1254131982e035c0808ce5029a33a422a8cf50372032c02e81ad0a1220cc6738fb90a2e305c06b8445020233940658cf908fe08042af82d68203040430d8203026207dc3e98cfd0406142460b847f099e43220fbc72d01ae04040728ce919fa080c0658c1703ee04de24a894a8203080c0988cf1020233b416882030a1204dc39687d31fde0a1c2ea90df0026114a143c481040507de28c8cfe826f01740d6813d182e080c06b80cb015e02b402e8b850da6147c28c8cff09060f740368ceb007a0bac106892f19ed04ce06b80cb0265040602e81ad11da04f206bc28719f2137c1438cf9182e035c0808ce5037233d40fb81ad036a339c03f8065026d0406080820380ba06b409f41658822119a080c10119ea035c0fb828719f2019460b81ad02ca33940da8ce700fe04da0b2c2870263149467c410181ae0a1c67c81b908ad035e67e81f7050e33e40328203026233b41688c1701ae01740d683b519de040467b803d09160d84851872d00f6002c7f78cfb049613641a78e15051633d2080c3b519de020467e81f7050e33e40328203026233b41688c1701ae01640d684110202405c03d8cfb09b238540648cf505de34041df85cb06e205942388f82877f04c467685d1121904061da8cef010233f41438cf900ca080c0d68101077e11a470a80c908ce33d41778370877f0a1c2ab43b599fa07dc1438cf9040604c467682d1182e035c02c807911ba3a8c80b85cb0fea40dc1b08cf70822040468a8d2719f6340430786790c99040660b8203026233b467e903706c233dc1438cf908e2126c0804361807a122c48b42fb836233a2175c05d035a04f41b08cf283ef33f4101813119da0b4406b8c1703ee0bac1cc8cf5050e33e403284d1099a340467d80830ea50bae1438cf91ca2145c67b8cfd182e029c1438cf9040604c467684cd091633ec1df91ca83ef0a1c0fb8cf882530d3c02e81ad025225420a2c05d035a14240958144850f33f4101813119da0b4460b80d708fe133c8e9420180b2203c80b90a30fae1cb481d8005211604b41254145827e3392098c20305ee305c26a82f31a0233f409888b319f104c60a284d505e634041018cfd05e233d41758cef059a035c60b84970402096c6758d150261051626a82f31a02080c67e82f119ea305c02e81ad118233e409a85cb08be09840a28ce50372212a100c07900b200ec14f820100da1cb439a90410f320a1c83284ad05f60ed4321880e8263081c1018c1709aa0bac67782f31a02031c05c806300ba33ec3078131088633dc02980330822105c67c8629090a173c12d8af489ab33f40318203035a006406484df19f223043ab44ad859e23ba225c03d0916221a101c20319e10f0e23f891684bf2f7c67442038c36080c00c81ad0ba217546808cf9049f0ba48794203982e080c030806300ca33946238ced19f2121412f824f117e0d4467a8cf304d633ac01d806d0e5a0f0c452424f8406305c0328cf9090a018c6768c47069e093c675826b19e5097e60b820300ca33e4242806319da018462383c104be0d3c368837b04d633ac127c24f05bf00ec607425f99e6080c12f80bf035a3c0212fcc1700c633b40328cf9188e33d416e88cd0895080e2568d010032305c0d684d504be33b42f582df0406032462382e719ea135c0fb8ce503720d444a3881089af305c248849908cb33dc230ce5119fd097e26a84ad1a0200640d690bf04be33e41328ceb188e135a12fc4cb00ba118467e851d006a3e1412f84648a3b305c67e84970cea314c44544d589aa186a26bcc17007611bc3a444d5895a340460b81ad05be080c8628cef188e3a6c7f7872d09aa33e426b844a89ab305c60e8c17211601b401e81f719ee1154208849b08d1080e67e86750b5a080c6778e7303fe33aa225c485089512b600c8c17035a0ba467e80c918a6138426e8cf919f642943ed8fd908de00ec675826519da3a6c41c44578a4a3392226c411083233dc67d84892375107e16a901685170d444a8418b899e11cc22641359876107c67f849509be018c02c81ad170a33c40c590930a4a147467284550bc21cb481b8ff908ae0a2c673807f026a032222bcc5305e20bac1798cf519de34040dc807918bd062e2088cf7007a106467d841f19fe12540c5441f9ca2125c28b8cf7239600f467d8c3b19e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83a20fc06522b1106e1d58f5a8807106c23343f7803a00b408d43e585e2399a1f0c0b30eed0f76016803112e610ea1dfc05109d10ef64e5898f021628ba1dacc35186e0a7c618415582aa36fc7ee8e1887330f0c2678e2a86e309f4841436d81ee3d521b5c6131df20e720ddc0f3037605da1afc10b02b61d6c7db42fb883611aa002c005130a0bec30185fd16b10bee4c282fb16bd0c563178dd885f716d44c28b6285d700c4149829905de259215cc4b51bfd0ace72b85b91ced0ac632a86fc854f1c04807428ba302413418b842f21610a1e38786370629043e32c810e84bf0ea48a5834a84a717147e541899c7206246d0425184ba17aa0b6c5c30dde05b2125c63d020d09261d4823323d5088e1d18329235e0e0482783fe841f104c25b4207939e042c51942018aa2427c29e8afe83fb020c26d8e7e83ef1b9c37783fe82eb05d44ca41e1838e43da0e2c1c71f7106b68b981ad1ac6055c62841ad82a2052c61c41759e2e262a0a2c711074e286209bc53f0916336209ace1b112504ce191917882630a9c094c761066d041e359917e820312d478840d7a0462742051c6e70981028631e914280cf1aa4350837680bb19042cd8740806b18ec11b8e90801f036c20f400b874e100a004c63d099100165778af715e22bea001c04d18b500060008ced1876000c00440018f860002001c00101ae039467882d319ea0b5445240018202035c06580af182e00044668cf9000a111428384d10006340467685170732315a002c0050013039c06b40058002029c0808ce501ae032c60b80e5128e33f46748d010006053467686fb1d1e33d2001c8cd19f2305c2688d010bc604d2000c00519da003c0808ce501ae02cc60b81ad000205346798ce906c637ca000c10119ca000c17d8003001e0014676800100ce00241b6800b19f2035c2228c1711662292005c0d7088a040467281b519ce305c5c2813505721792004c0d70006040467281b519ce003c0028ced0002019c67880cb0166305c02e81ad001233bc4a68942801307140f48d528007003c0028ced0002019c678810119ca035c0658c1700b23fd401a8003007a00ec7fe8cf719d60d3c10340018202339406b80cb0166305c02e81ad170a01e403b80a3000200246778ce700d2083c0e2872d1f363c647fc8631025e226c1f0878a800b003c0808ce5182e01740028ceb02621ccc3b78cf300160f4c1f28ce9036222347eb817f00ee0942005cc17035a001467581ff01ae032c059800f02621cb47f7824b069e002c0508cf1129a33bc86f810119ca041c6a98249036a339a005c10119ca001467581ff02621cb47f7824b19e6003c06b80cb182e01640a6812919d2203c1f2800a826300146758c170076040467280d7019601a4036814d19d2125c22240058202339406b80af182e0174098814d19d2111409b872d06c233dc002878120761f74099807900f633bc90c8cfa8267305c06b810119ca0534674844506c233dc22a80cb00b2405c0a28e5119f211fc40c83c2800b035c0808ce5182e04c40a68ce9088a04dc396836119ee014c00287e701ca33c400784550196437c12585cb025204b40998cf90c9619ec226849b1a4e3402002cc1706c233dc06b80af015a01740fe800500660f0c2088cf8826f003c60b810119ca04c4679814d19d20f9406b80cb00b22e147f7800b101e04a41258ff103fa33bc7cd82b105661bda005c07900ee002c6778ce70f2a092a098c00f0202339406b80cb182e05d41e981310e6607dc3b78ce9036222342b381e08263035c0658c1700d204dc000813083ef0f946794175814233c4007810119ca035c60b8107026206c46748445026e1cdc3f7817519f22344452417581ae040467281b119d211140ba867b04a505d606b810119ca06c46748445182e122c24a8464826f035c0808ce5036233a422280cb182e461c8458cf711e212542308cf882630284678810119ca035c06580b5182e016440790171fea3afc396903b000a142484590df08e2111c2e5846d19f1041e0808ce501ae032c60b807900ee028c6778ce70f2a3f8a050c00f0202339406b80cb182e039467481b11fc633cc1a783e300ce01e403b88d880cf040467280d701ca33a40d88cfd019602d460b8059101e3fd43968003007a422c09b8dc719ee11fc67f85090e2633e2007c10119ca035c0658c1719ea06e40078cf101ca33a40a680a113b2003e06b80cb182e01640808ce519ea06e40ba90172076400c407872d026202d40fb8cf7040233b41a88e8f1ffe205c0b08cfd0b96019c00783c31a1633e42848106840304c40808ce519ea06e460b805901ae032c0ba880f0e5a07dc67b8201006a00ec6758207840e035c05980af015a305c02e82630b9600cc62d841119f63fdc67c4201826204046728cf50372305c02c80d7019605d4407872d00ba06b47fa8bdf19d20a2c22241f7982e00f40fb4175826233d40808ce501ae02bc02e807900f600040058cef19f605d46758209235a33dc0fb872d1fde058445e8cec83ef035c0658c1700ba06b41b08069088a097a0bac2f7043609bc06b8cf5026205d46748445182e01e4677800d0002032c7a585cb0cf6125c036872d0fa61f7c630864f1a0105d660b807719ce00040808ce500ba06b40a68175044504c60808ce519ea06e406b80cb015e) (ReplayFast.packedGroup 6 0x1dce46f8f1f0182150447b4225a042234a0ebc6d71daa1adc49040c18026056c46d83850b1202f4057802111fe07e40ec80c120ce15141c288df0a56236c031890b0d6e190a060c0c10baa242a060c0651c7631d2012c4cf089d004e0ad85450daa237c01288db017a02bc0328063018223fc0fc81d91cba31b40a48d831cc2004c72d803d081646541cc4013817a02bc0fc806318da019472e85450daa237c2c480250042090c2a69067066a1424729803b0eee0d6c1cc872f0bea004c3b982248183018c0ad88ed029a162401088df028e30cc00b811f1bce326460288db03ae232c2c088ef00c60e1446f858b0de2325c0608c9d00ca32542c0802509de1fac80a88f1031612e464948f180c601942e78c9491df018c0328c95004a13bc3f59015234204b41c188b491db237c0ad88cb0b0216240128063004223b40a4858d1cc2360c83391971ca523b6031858d18d9232e03280631196133c64a814d0b1a3972465c063193205342c68e6082b701940318061119637c40ad84cf1be9056e03180611196312c2c4802511b6056c0eb802103b2054c6ae90671bca00ec03687370fde15144768df50bf213ca0adc54511be14ac47686b70dae20bc393806300c2232c62580651be2009405e80af1ba6056c0fc80390b02464c6fa48cb919623b61c2890a9197019403088cb0baa3152465c8db1196075c2c4806500c200840a988ed007617546b390671bd123b6012806d0e5e1dcc2a2858900ca018401080170bea17546b3811f066a419c6f481ff0449232e46f80bd015e019403085d5210e376a2a2cf1f11be232c48c43859e3e23b446f838511fe151c48c43858a8a16041c2454591da237c2a2891891db1b246c98d9f11d9190e321826e91db24142ff891291d7218c42dc5ff10b5238611d8e0c829701844488c49029630ba46fc8e91e3d23761d98e971e9923662fc893691af17fc2f9894891ab0eb404c863d0595233604e806a8f271c0c86d458990a2018401080170f26047c0d68dfb0b1a16223c9cf1f1aee1e4c46688d5233a22d246ac061026a14ac7a888271f5e1aec46a854d11ee15ac09688fb09f2144246ac5410aea423c47f4889825a2222466cd7712311e4e6bb8919119a04140e788db0f26235446886bb0dae20bc393815b025a3dec46948d5817a02bc7274793817a02bc0fc856f039e236c0318061116a0dd46cb83b10d6a1e4c468c53711ed233605e80af03f201842c681ac919715142a383848c6f018c13841078c6e041a463c6b90d7622e2462d1750885230e310862705de475a460c4331c4922fe10d8444917b00bc010884b135647aa459c1ab0dde1322008c07f1e610036008800d18b1080631b90f882eb08040ba48ad89f22ad244fc89f0afd22a60bf8ed6914b1c0c8c248a38d5a2286282850300651f7e35387de913f1c0c37e489b9ea62cc244acaa71562468c50d45b18c6216c4147862291270ea4461488d8a0a040a445c0df0912307a15bc0811ce105ee15b817b017a1e448a54887885a4572167c079059e405a1c0c3c70702110a43bc70d0d1a1314071883c90bf1c0475c484b8706355241ec4c50a6213022f8c4030be120e60af8822906b0c4441a48378aca28da41ac6e919bd20ce0e3817884273edc10987d6883b198c20e4823a00e0f6240cc56f0aea0eb44e248178622337a408c14f18551fd603e82c08fdb1ba48e047e78cce107211ac5651569089e113823500651f962b28b128fc326544e8810b14691f7e0818d4e8fb72a242fc8a848faf0ecc1cf47c3a03226c23e0ca390ace26ca16cc2dd05b23ad23ccc99f12f607544af479581f630920bdc0ff02f5033e0d780ce84a708ec1294455835e11520b0c2dd02c11e4625891cc8f1718e44b7478189a6237a3bbc49712450bee34d82fa8ca318f43284657899e195a158c70105611da690692148ecb03348e74761806e478a3adc6cf2371030631a80c087db06041f641bb832606ea3acc62d1d1905f60e1817c8eaf0eac8a7474d8662455a068c0d11b4919fe0db867e8e97056478545ad8b5a44ca3a4c70121a91d0631d8f8e8a7f3e0c262448f912a09ca0f0c55f03c1120e0278fbc819f033c41e447b836a476a1f5c2091f350f7e1ef83eb0de111d6177861d0efd04de09b853f090611ec23a8cce826f04dc3a0848f090e335a3a0cf3b092a332a09bc1371e790bee35086a905f51c6e1d986788e270e1c2214407863207a420346f78d6221da379c6c31d22099c6c04679864e3c22328c4331e51193e12e8f7e8c9b1ac448e464b87660e7c0c087908c9314dc520464385ee3d3a30fc3cd0ecd04de09b8f468c372ab409e4619896a1b9c37986248bd715dc06445e18aee15e406445d98d9a457a2ebc0fb0665171e2198e36824712d4091850502360144024890e8b8b1c445f545ad8b5a14cc4c345ad92fa14dc56c458398821a322abc0510875154607281f88a5314a4078912e86bf04b41af452d9cb237b40a68c8e8a3b0bc41314223878e088a283c567135d0bd631682f489d30c9c40f44d7899e13c226ac1010d4e2ef2256c0670bd112062978ed488d314648b144658632101a1f3c4cf07cd11860d881dc88af0534296445582a644d2229c5191ac111368848fe907ca17aa223c0e52355111621991ec88871c1420083ff085f45dc37e420f89b6)) (q (ReplayFast.packedGroup 6 0x3a02183c0131c290bb60098e828573004c39c42b180261e22141c0131355032600987528183004c0644033802600ca057c0130e0644aa055c0ab0aea02ac060856b015d030656f80c115ce18d41f9419d802618d4380865510fa067410b8579060e1a2210bc6350caa12d415c8315042e1a8417682b0833b004c06380b5018a17aa060ca790156067456f82830ad62b7420d83c113e62b941ef8ae304fa0fec5118325043e23e4404908301810fee1c78d7685072b7c0ce8a7901560fec56e828308350e5e20d8adc85072b9455286ff0d5e01cc4f982f90b3a2b8c141839714450a0e37f86af00e627cc13e8aa515ca0be4141459d896a18bc20e85f315c1162613e836a8a8b0d948de44578c7a3e2a21fc3d704ee0bdc16342238d9a088a20dc56713810fee2b580ab87f61b0449680aa84270e9c69940ab87f602ac56d8a7915be2a9420d89c121e2288c21f81630426042c4be441b8c6a1abc3808ed900e6288c4f9841b087f4014524441b9f861e748168f4d04fa3e9457143fb815618d456f8ae707e717d48878ae087031c04039869906222354163820907020fbe14d91df05da1bf21c0c701062218d475c41078e02041a05ec0130fe218d438086550d1215cc2b88fea815706741c08a7915be02ac5118adb078227cc42180bd0aca270205ec21f064a0e9c7ad83df15c609f447c878f0f660aa477882f71c9902ae00988e715b61b041c783a3017a110c52483b1078227cc421832710e646dc56c8ae309f202aa1efc3a7236d02ae35f859904fa02aa1e0c63d1ef90e060ce86ff0d5e2b6c53c8ae515be2a941c08a230aca270403989f305f20e5e10f835f1fd229221c0caa50dfe29e456d824b13e60be44f985630aca2b744e0841b0c5e2b8c13e8283a3ba0a0c524435f8766216219dc62f083908963d1880b21fd088e00983c70e2508163668222833b2b9456f85ff15cd049e31e8099059104661d180bc8183442457040bd80261b341c040af8a963872032c013087d018e315885e80c31bbc42340578c621bc2011c013022e4532010c0f1027d005e60c813e8027004c00b83931aee005e02b8017002602bc1d3806100ae02bc06080130042008c6f18205017a0f7c25f8e2100c615ac7dc406380ca3c7c10280c1002602bc0118de307be128c25f80571c42008405e8e070a990186382907e80af0814057822500263c7c18d81ed11d223fc2a6857521fa42742ff904a802f005c00980210046047c1c686368047018401180570182004c05783a7040a06ac25f83ee80c3008c0098205063637dc4338863044a216a011cf1f002602bc102806500c60fd41f483fb03da008c5e583c11db223a40ce87830a99008e0608f1f0866004c10283f5061a018c00b80230a89015e1028013061a018c00b80230d661ac4122805707ea09c202bc0170d660814009830d00461ac4122806300ae0f8c1384057840a004c06080af074e06ac25d86b10636018c0308f7f00ae0464093814b11d6219a093cbc906a222d208cc0170d660814009830d00461ac412280af02fe0f4c0318bc116de2f3c01d845680af0194031806100ae2ee45d48b91176e2da45da807b09a6035401c815303663fd416e8bac818301942508f1e815f004c010801701820e3408c80af10cd046600980c10232081418d8863024e08ec42d4127802603041c683a30042005c08d834c8233008400b80c100260e34057c11b015e01840d687bd1bed030642882050026005c0108119024e018466e833b035a16241fa80c0867740e447f85411e3d049e1cb8063002e008419d8119024e0fcc1384127872e0d7c19d80131aea215435c8126872f0d7c19d8013070e231c1cb81279092049c422832319ba3f121cbc35f00260e1c463820507ea005c010833b023222d4030839710ea2274099810b01810e5e4388537026622621afc01700420cec08c820500260c3403088671102249c455810b07e60d7c1c388f3088a2324447839686bf219c102801300c601840d68df70a56073c1f4837506be23221f9c20500260c3400b802304d6091445d8df70d620fca19dc20500260c6c0328063071a167463b8bcb07820cec4a788d7127d0cee1028013071a0e8c2ce834d00c601945e583c1067516760108017023516260098061035a0fd46224545848a09c2120c2410c76454219dc23b00260c6c2a2833b11b215162fa85ff12890cee009831b047624ea102c20506750f1631785c4870b1c3c66f433b91320cec00990a1070e22d219dcf1f1232018c474852b11c908968c68f1e840b004c031838d04e5075e3178bea82bb1c441d3901a82b718d4142414b829a051c5b3412b825a0c8c3f9412791a22142060c8911022052a05fc21b1c19004e4288f1f11be03042a083850256248400985890a5615140eb88290f3e049c0ad814702ba0e0c45c8351029a02fc05e806507a21754662415d844a2272095c15b024e051c46f85450a561624096812b2346233a095c8b507062262093c58911be14ac1c285451e3e03042a081d7105e1c9c414879f02b61dcc09688b507062264093810d02ba00ec19d41278026236c2c488df0a560e142a28f1f018215040eb88310f96056c3b9812d116a0e0c44c83d910521e7c10281610efa1efc3bc83db05a220ec485812702561ae402b871709f6167440f83250789) (ReplayFast.packedGroup 6 0x1a0a3adc75b011e10cc46c48dba42617e429e48d9811e213431c8e250b4a15d4916436384ea0d8c13748d78d9a0dfc12c88708eb715bc3ad48d386ca0dcc13848d18f06337a3adc75b0afa15d441d48118c722042467c639011d232e19a83bd119317f4463c5f915c922862fc860515551d6e04786b10b42451412e875b0c722282462c8c50bf22892462ca270bfa28fa461c15f240922ee3888f5e917312848e584c0916b08ec8f5453d963614f44c9484d8da61ac400c85a30c5a38343ac884d23ea41344528773082a230a41dc83b0bf21814570483b907622ae2fe8b28914b08f4115803291430064748904d047a00ca44dc43306fa1d647cc849c911b1aa4350831701e20dfa43aced514f5213635885a32289212e613868283ab25740e881d5133920de4be85fd131d204e00c8033062e10c471b481180321724218841a87b7345488d831d062220f2047c019011e0f6c386810b8ae215cc08547a78e1a4892240c48116011e9629582b68e1f2b2c2fe8aa887b71c3c58a83db0e1e17d458b47878c062d2a387c08f00321c3c38090fd0aee3b842bc87828e1f023c1ed85f50e0200640b48ee10cbe1e0c34ac5790d23158c586468f8c7e4642346c7010c5621d22bec6350e0200642be857b0f061a32321c5671395185e58585651391176638781f70d090986368837706f2098409c8b988b6f07342cac3cd018114de3778d3c8a47024406042b780321c3415b43dba3ee023a015c70d00550dee3868ee08507014c137410b8f063b82047c10b0ade023a113c5ff03132c6c2b389ce811f023c2ff810b163615d484e410b811e17fc904810b044e0974368808f0bfe28cc3598329070609241bb837b22c6072409f8017005a03c42d48f9b15120624501827d1659042e04785ff160a089c04785ff050634141ed810b0a6e17fc7e38a8887b744340474227811e089c2ff8b04844f023c1ed8523011e089c2ff8a328a470a0c04785ff226e1ae42ff8ed51052209c3cf856b15122c4427c90490b6e4662141c08f0506143a271c4e31c910ce61e38e4907fa0ce4288c4e305d20302287c5ff241112b62b18b4485070a0c04785ff0ace2c6a141c08f05060f6e2ff89ce8507006442286d5011e17fc44d822713262c6c5828a33157e3d5c4148a890f3e412410d83da811f0a0c2b7808e85072c8c141812488bf07bc19cc38706320ff2141c08f050615ac19c845f13a50ce604782830ad61b4412e8571139200642568339106e0ca41c1837706f617648b180f1102609c482c82ed0a450ce635c833922f6159454744ad8a6e0ce2240c5371319117e2b28b32867315944cc431f8da20b9c17484ac85072c8c092808f0032097411387a70ad602bc295898d145a2c045858a830d723d5c27c8325104e1c7c7d785951e7e10f4287408f811e2c52128c1731119089e36883ab0652006442588bd070647ac12e828306ee0dec3ad9076811f023c59142238cde19b4060408f8efa023c1d585f90c0a006442591eb05062c7c88880aa811f023c3be83a70032088a047c08f024b17e458f408fa232089c55c877d0c0a4464055825104ba006409283b1079e0f340608a2d011e086c13782f701c603941eb87c70f921e7c3d8882b0dae1a4419c81050346057c30b8a82811f399418f81cf03b20be44b88963205e0eb40478f66824b1df488c8a2d0c0a02ac8fe825d024a228422f86a9240e14642514125824a2c044c683db8d7209740ec8642824b097410d826b024a265c5468b3703b241243d187a50f3e202c41887c70dae0f6c36d868f0cee281c4088612824b1ae42408829104e1e7c7d783370d2a0c8490381250a21089e30280ab04a247f412e8019044e204c13883b1079e0f3417682f71ce6086c060830f109a1e1c53a484d863e285451889e712d209f4452431f9cbe0f5a113c25d06ea1b4489d884d0032444422f813f018602c44098271044e0c7a3c3ca1f13e22b3413e82a90f0e3bc2452c1d91cc5094622e866d04a1228e3a6915e91430974863477da4722c5227fc4ff0ef922760f78464913303cc08d40eb828e03aa448c31b1dc1223e31a8ed88ccf1c440f6800a8ccb199433380c091033aac14c45898766162243ac6550d0521ce13e90fe90e3478437e4867802e0dd2431c303061e030242fc2f304dd216e0598f6c90ab03642374851816a03140f848498e0a0fa4217450d878e14343a94847877602442b8857301821d4c1848930908b0e9c11148439f72476241dc83b15d91e9e1e688a482571afc0954679876607643d386789077158c575433b896a0cea417c8b120022352408c277058d049e1d681268eaf35b483d4403a47a100a2f8c6a70d5617c21fbc3f70695160e18c8756856f18d42c185928027004c15b4011802600423f9c01311891f7e00988a28f7f004c450478980261f7a241c013090510be009842e844f004c11345e180261782221c0130885160e00985828f07004c7f5425f8026097a0fec01303f90f7600983dc86db004c1b6477d8026445a087c013021d000e00980028ee7004c8d6431780260c5a3abc01321b10c1600983048ea7004c8ba4739802645f2330c0130cc11c9e00991768517004c145471380261d5a31bc01318b5045600981148bd7004c8a545c5802645222cec0132229106e009897287e7004c86243c18026))) (q (q (ReplayFast.packedGroup 6 0x28c446289e9142e284438681ad1122288208cc5fd0c0a0d94128836306e61aec1e7811914162d840d68ad303da0e9c1a443cf86e621ac478837882171c3400c810a86f317f4301825114122d5c54c81ad0e1d0dce2fe825100ce29421b2c6d50a760d94511836506f20da41288373077b231c57043739f1a086c055870106e627cc53c8ae3035a2a921bcc365072d0da60338a4886cb09442fe90af0bfa09441b4835d145e17f430282511652019c12887010bfa29447c6821b06ca0dce78986331f4d0da62fe82510f820d8e12885fd00ce0d8c528436584a22c9c55d88f7035a2a121b1c3bd1d310d762fe8603163d0d267e386d7020a20a40d287b111850b0e3aa8efc84a3094401a82510ff20b0c1b18ae513e62b8c0338a4914460d2410d8fb50f461d0c1ae8aa505f20aa453c435d86c6288c0338a490692086c7c6825106ca0d748a3436593820e5c2b2836486c709443fc82c30c0a019c52a825114660d8c1a4821b1f1a14cc2b78b0486c72c6c29c836284f31ac413c43658ade15ac57e43639f1a086c2e6435d8d6218e445d43498b9a094219cca4d0ace26d216dc2f70c7e14da161d18304a10a2e3198431096e21da128c0ab0c0a180c8fb8b22847b110c3f9873908c906b613e878c82db180c055413181e224a208cca9f0bfa29f2047c5a511d1019e3ad808f00ce47f43468e0d0eb2086c11d8433058606b2033c08f00ce08ec36a875b023215ac2228383065208ec1a488b50dde3da402886e90492153c2c98e1f0c150466033808f04761114047806704760e0c194824d003204640fa875b0daa153445a86ef0dd21b341a48f6900a2046c0788379079e04c40b688e705f604d4579867e82630064812866111b1019e0478067026215ac00c863906fa0a2c0178f808263019c3ad88e7011e23c44798131043606b646286d50b5a1b5c414879f20921f6a098c08f088a04c209cc3ad0c9904c6047806711e2239c3ad86d50b5a153c46281310272232c16d4139879a006405741318e06234203cc2e910bd019e473875b011e019c31c84331171019e09881ad06ca019c1d888e7011e01e409c86d504361d6c0ba854d0d9a231411e8251188a073c89e8e6508da22845798aae835b023c47386d50eb615340d680190c7210cc145849d005e19ca0d6c131011e019c11b8fd511ce04e43ad86d502ea153477583cf0d9a1ac42da834f118a09440d68373027e005c76580f10b7a0bec7f88db71e3a3c8c3bc810d08161f3c21441ad847a06b2128c6d5131e17f433f423d84361ac40828ffb1ef244fc2f7846b0b7a1ae435b8d1f15d104c63ad86d50a9a023c1b486cd00ce023c11e835d0cba18e400c825104ce0ce4473807902721b5411b821b0eb6153435888c506c6030c063801708da2bcc2de84c9010a1f6c4f98ae5154a2b8c19282f904fa04c233fc98113050d8e3ad9163011e239c03c82370daa05d42a686cd069e1dfc43886e920f6232c6dd8da71b3a3dcc6bf435d80321aa41ae4251811e019c11e875b0daa1534366836322c609441b4c4330949094604786b10d9a019c128813911ce08dc3ad86d502ea15341a786e702fe3c546db8e451bc219fc775436380320de412a835d91d2171209cc08f0272019a19cc6b11ff6223489f42519ff644fc0788254827318cc46c865f0e0208ac11e86cd11fe204c1e783310272197203cc6cd00321c141e3807910e20c6c66f4079908a0e1c05980c303e60ce2033c8e7011e11143ad91ed225221a4462881100ce01e41b2835d0daa05d42a6883b06c609444658dc31b9611f41cb436391ce21a436a80670eb605d42a6810505b7023c222875b23da44a446283c707620d8c57982f705b60f5c3e387c90f3e20ac810887485b71b54450889514ed01e6467808f0b861aa403386d510d21d6c0ba854d11ce111440888d300f223ec3734079811e019c1e68f390eb61b540ba854d11ce21a42228eeb00f217248948f2300be234c7018811003203cc722883b036a15dc37d85b71e5e032c79682db09a211f433a909880cf023c31c806685871ae435b8b0280cf235c3748067070e023c2e482c310d21d6c36a81750a9a239c22288c5225220dc1b4916320f607d44658dc31b2236742ea81d511422b4a41bc08f102211144348067070e170c35482c311ce1d6c41b88fb84a220ea41bc6d502ea15340fa8c45106d235e43488e711a31b3443886fd04b20ba41374067811e170c16188690eb61b540ba854d11ce1b3412a806722c6096443886e90e0a41ec22286e7918a232c6db42c3811e18e404788e710d21b9c00c85c30b921a9c354824300a203cc078888d1e32235c13486e9058621a43ad86d502ea1534473808f088a44a441d856109762bcc69589f70bf227d2373c6cd11a21b9c43886fd04b20ba413648d18b8617243bd825490d3023c00c86330e02236432f8869079e2342434c701011e18cc46c865f1e261aa4353904d22d6204c47d886911ff006446848fb811e45ac319904d10263c4c38086cd0d52006444680f106f209a466f48f793e617f44ff48f593f227ea479c75b1a0a1ae435b860515d123c63818573003215c446848ef8ae20302476c673094123ae174827291d310c471248e7811e1b3412e875b11ce2c6446f48e7811e168471248e5a27e046a46fc5a11b02104483548d98e02) (ReplayFast.packedGroup 6 0x41e239cc039006e000238fc2730a3a0ffa38bc56b1f011a5634a8497091232e2387c71111391c360ff91ef244111e638684790a5616b41c786e288f30fec573838d0e1a0fec38883a308f208f4102886c88f3153c1d18005047631dc3a7801f00a211ac23c8f1c8e1b0e3406b854b1ee91b9e13e8a048d731f944e846b78106130a23cccc108f23c8a34accbf09223c6a2bec57d06990e4636183910dbd08d611a89ba8cff0bcc37e43178b420c5a337c0d900d519b62b38afe80ab025c21a80548cbf22fc7da46498aa644ba321cda30c6e028216ec2dd14a90e662058398840f081c4c9463394e609f44f745bd8e02223a2d2c0dd01d5074e2d2899b03a62b1a18fc7070b790b96172831e8bfb0eac45e43dd80520f721f3c0d507cd106e047841a8bdf1c1410245d986de1e522e3c0591bd516f679985c6873311fc1cc43dd803a0f7206dc0db127901863748060822b045412645aba37e1d5a2d2c9bd12b607644ea459f871a168411d90d718ee15f6028874e8a8318f40498f0c85930b2c2a082c88ad3049c46a854186060a6a299c66d0fe511b604a805488cb153c2c9445b94be158c5324429847201441a64369949615944da4359936e159452d42dd949a25ac52390bb13d5048647a8b0f04fa046653f8563150104364568ab2821307b47a280f323b1011654f85f5153500ae08685f90056019c528846d005604841b2402b823204342ff802b05e2046408685ff085200ae1ac802b02321aec08685f90bfe1b5c4138907145a2c544c6890316420c8c7c68e9921fa011408482dd0aea2c021acc02b02321aec08685f90bfe1b5c4138907145a26344818b2106463e3474c804502120b742b78b0085bb1e840968f0906b207fc16e90df0ef21c5c2cf84fb0e3d00ae08c810d0bfe14cc178853308ca046408685ff005600641b48b15131a43f4210828b071a2ae40ec8f7b150510862d5845b085a140c21045338a66046408685ff085114ce232810d023214cc35d85ff003200ac2a086d7104e1e8455c898d0ade2c0438d8a828a830e34145845b0a7310b42504533823204342ff84b7939215942b58b0a88cb0464907810c862f1b243ef411980562c6425b802b024204342fc811911b6111410d8f8d145d09e63648464823300ac219837d1c4a169408c85691f01046625b81190056019c13c413384ae09ba086c13302420c5c086853d06ca2c8c58d909d0a6628cc74c8f8d2012041410d8a0311aa0eb404c812711620c34171830f0a6f06a489e80108a6715d429e86d513263d4441387a10a9a2c1429b838d0a6514de0338019051619240178140821b15bc0908317164617d4596859913260d9448889151a0a0f6c582812d0a6e28cc1918f571d32206c7c68729104e043408484fb043a1e8438b83590ef20b7486f453782422c1418b8b230bea2ca44c98365026600647ab88270f420eac11e8533957e1c6c544423d871a1c4411e431782420c5c29e802b00ce295425b8a33117e3e3218bc02b062e15042b4889a862f019c099802b04f300642198e2504f23cac3c586a70d520c5c0cc81a11ac2040a25bc02b047611121fbcacf0bea2b4a1bccb390bea2cf211ec6c90ae208f2099c1210312273c2b2856b1621046608c8379026617e4517437980562c6408c81330bfe28b2099c119024228ca088c3790bf2044208cc02b00ce0fdc09985f90bfe2c7c5288433088a086c08c8f8c82670da4090802b00ce34144e78b290bea2c8c219811902650fde1fb846d963200aa232c66f0bd10fde09083f70bfe33842328e9906c911961fb85ff06d210a62b7848087ef0da409080671a0a273c2b28133162215a41ed413394aa04cc4c943dba26e2c121e7cb4d0bea2d421bcc9df0bea276a1b4c12100560de40c48b1906d10e160338a690bea29b21bcc18906e717e40d643698bfe1df21b2c06714aa17fc527412182421c049124241875209021b1c8030c0d0d7632f86868617166c77d4121861600ac8fb86330866048425084a50a2e472a185c10b23ee21ac1ae857d00ce47dc1368701003218d4770874905ee1e0c36b88290f620d94033826d0dae20c43e585f515760f5c34a830b07660d8a1b2ca83149e2c844fe8ee315710d8e54985f5152909b635b826c8617019c185435da42617d4178430b94c617d453042f1912e263215bc31b04ea09cc42082f305e21762145c24d047208a4142424d875609341a681170bd50a161d580230bd60d1a128c32b07ed07563d681cd0615046629584a4805700ac08c82510779046601582510c0a22aa015c11903aa00ac1d5836280570a14319825102320d7415b802b0cbe3da42b5828a856f07541cb42858156075608c825106ba07541d585fd0c06019c31a87b914ce0a141bc852b0a720adc3c3435d80ce215c11983111e9609ba136c6b90d7629620eac5fd0c06046412886d50c6a042c142923b163e3da421883db0aa607d40ea8e848233094413683bd04da04641ae83ad06c71ee4055435d82321e9c1cb826d84a218142fe826d16510d2611b88d484db046412880670daa0d7441a8311046e1d047a5826d070a0e520d6c643162d04661b28119035a09443d283bc835b046412883bd02320d94386836913e629e457181ad11222a9208cc36504a218142fe81190a560adc5944119823217f41b2825100ce)) (q (ReplayFast.packedGroup 6 0x61411dc23b07473834015438d80760f0a020cc450082254c4aa8f4d12ad0da6840874686bb00ac315910e85bb15cc3304185830a08fe346802a845b1b341e6825906ed07461d586b3079608fa0c2c06703a200ac359818507560f2a0c2c1d105ba028c01581d1046a08b40c242358d92198c2d4835d0bd1061605181d10ad6185c91b8369046a0ecc7a88f7b105220c43d887cb0fae0f5c0c289af05f217d44ef41d183a200ac1ed823f8756028c769823e86bb16a433186c91d52188c1f2906e86b329a42fc8a6686831f5c1c68f4c867f0fdc2ff85f91595011657c804483b31b24331835c83a3076401581d10b7a085c4e242f19ef60d620ecc02b017a07461c180a303a2076216ec703005618bc76c84b6845b1b542b785ff068d07463598703005618bc76c83cb067e0d040e8856f069907462b5923706d208d44c4878d1ef60ecc7a8832704ee07443948831028e05343e583d705ee0ed44d741d981460e0c015862f07b63b640ec82f1208a186413b822c83b307642ff853c83b3028c1c1802b0c5e0f6c76c85ff14aa264c35d8f51105220c43e58a8905ba3dec0ec8b1a85bb1ec43178ab705ba158c1938ab5096a186420e827715760e842cb815f0746207a1edc2270ef90f2e3178744878b1a4458b43bfa13a2c6a1d1c4f717790e3e4d28a6b153a19e459d438d84ee057c26a436d91b61b5a1aec5a91c1e3aa42f4434d890217fc1ed434787b62cc2175c63124650a2e73c8682850b18dc262427b965e1b9c5454271846615a2126c031005e105c3218204847f0a2c11ec5af05d609c211cc03b10a908b65418ab90f1a293a114d20b166108163178f1108f218820ebc62f099105762f989ac822b1c2437040a38e0a08141d1838d10da028c3878115028a15c43a9411581460e341d1886d047a1c3c1a68115047615ac878815d091e08b42f9823e82bb00ac1e280a2822b0e341d1886d01461c3c7cb86a50ae21fca051c86d07460e340ae82290472045436480a3050a0fac184831903ae15dc4e240a387460e3408a86cb0d921c1443680a321e20d1c2a6824d07920f2c13d434d8636407c1ae8752868f00bc1c6811507461a941a3815d0472046a0ebc7050ea603040e08400822b0e340ae81d7045208e411d886d014643c41d186b3088604541a68033050a17ac2a6834711ca03dc7d584a308ba17943a9831904e50d3608a80a321e2153421684a4822b0e341d1886d0e0a04542ba84071389075e38281d6849b101c20083ff0612093219ec6a904e217aa13dc42d093a472c22c8523098509c62598f10849b078c06084590a7108fe4f08565168d08b64f18565169105761c6827506320c241c688a70d4a46bc43680a3074609c43f9853308ba09ea09bc02b01ad048e09189c4822b15ec3f940a38bde028c08a838d028a0734051838d022a05740a282e7026e0eec1d1870f0ada03020adc24d045a08fc142411590da028c1c6815b022a0e8c11d874082b7028c1d1838d067a0d1c08b813702b6154c055859f09fd0cf6436832d0d4a0e3409b83a310f61a9435580ab0a76154c324841f071d028e09b856f071a04dc051815b8d8a21ea051c5ef02b60db419e8d15071a0e8c214823b045208e487080a30e3d0cf6436815b071a04dc1d18463067a0d341a3832d0b390cf609b815b06da0e343598275009e0cf411483fb0bba09ca1b6c15b071a0e8c436836d069a0d1c82c832d083e130c20c859c86db056c436836d1a2a0c3482b8529047608e487084c286db04dc36786b30ff202ac1b683bf0af90db63fc80ab02b60e341d1841f0af9056e0ad886d06da18a47e580048c5304dc19686a50d561922294c38d08520c24138436d826e1b3c1c683a30d0e08a411c836d0c520d1a1b6c6cf06da154c2944687826e1b3c1c688a70c531aac1968648865718f48654271914e09c4195826288530e3413a441f8852107a2cfc757087515f62a984ff871e12642468493199d123e4ee856516850fee74a84ff0065094e68a8d27174104de1fd854f0eb604dc129838d091e10c40468114891f0e8c129838d085210ec3ab80aa84a7094c2d680ab071f0e3c244849119c50fae139871f091e147438883ea87fb1a1c64743eb8e920ff217dcf8305850ade5de89c4826f15f41c68275056e08ec11c822904660bec09b80aa82a33b2c0a88dec85f710ec209862f12ca16bc23c8626826f0adc1c6857d0b3e08cc17d874f026d0bee7c18e7905f6188431483eb03ed1d3e114857d071a0e8c3bc854e8b3f15f41c68275056e0e8c2cf8239045208cc3a7878701551d3e2d4843b08261d3a3c3c233045244242a782b7026e3e0c2d4874f8c5e3c443f382928afb0e3415b83a3061a0c243c391af04a215f4453834d05ea1aa48b3874f003e1e543d0826304e11e86884854f026e02aa3cacf831e8618a23c3c31b04761e1c00282b70f0e08ec055854f15e63e0c2d48e731e211e1e1c682b70e160f147b745cf8b9e17442ea8f248b9f3b142e78ecc8ef31c2c70991090e3d1a1e762847f1d9111e61778292856f0adc23c838d107d0e3e7a0849719a10ade1c682b708f20c6c11d82730d0e0e3c57980aa871f178c73c42b788f2153c1c788fd1c260ada3adc38f1ee911e601584788eaf10445794755805e007c08d47498166030c0f947418c7210c464342ad855a) (q (ReplayFast.packedGroup 6 0x1a639c8068841b1ab410680ff0ee507960f2824287df019c05043eb9096128217ac209052639cc6f086590c561a1215fc4b5057e0bd21edc40308cd0f3e10f83250ff90f2e05980b107a10f0e2618731080a069404d43b5899a3dc21d5c47309ad0ea601e806b243603547304391a20208321c7c75d0ae6074a1c1c3e50eb90df6173875c82231bfc360857302210d666c78c790292377a08ac6c702290d260dc90a2861b1b341e3826c83a30c341a44061870e0744709838704c60d640ba854d00c236dc03387e0845b1a8c116413b8da604ea1bbc6af0dfe01ca1bac37d0866023c3ac871686db1c247f442f58c72168c17a84b502f50d9630983b10d1d0d661d38262869b168c18a434b9eca0be447a434584360172198c43108721712087c62b021e1a0a175c09301cd0b7628389fa8563159c4ac413b866204ea146c62f096a0254262422d8d4e1aac45141eb896a13120f2c3290d2e2f820e8c2630dda1c442b78e49078e138c2b9845f05ba08b4060416d809e0912040c0810fe90286015868d014216d40b640a183a200ac43f80a1017a16d414681e503d60d3428785a90cca433a146c1d1014214ac27340a1817a00ac0e882eb10fe0284011833e8143079405084af0562218c14682c6867f02641d688b1034e03cc1218da283a317fc29e80bd067e00ac0e884b50141074601583450b5216d430180ab1f221b5405e825f004617fc19f8395075a15342d58e0303a2264a1a2c5f50bfe16d425683ce867f17fc29e82eb8056008c2da81d905d50cf6834876084bf008c0adc15b0056006405e833d013218bc79a83a704be3a7219ec86b0bfe14f42ff8a330b6a0d942ff900914050c0631e809911624764079830081bf0b1c06f88d4865b03cc1214301838e139212fc1e903c60c34163828d018212bc050423f896a18bc04884c4844f03c4876415b817a15ac2b885730566199c28680910211037e10483ee817b037c35d86030b6a02ac2ff80bd005618bc11f850f240210742d4823523f61bd47c88277096a056c123843d044e097c7a68edd231d089e5618ac5159213e429783f881bf16d42ff80bd00561a341c286630b5208d418a815b08b502f601185ff0c0600ac05e8287044e0e9414e862f07a6160438886f1023a081c5d1830d1736037c180879b09e902f605e85ff00561a340c440bd805617d42ff856b017a07645a2856513bd0bc638182f0864320641d742f18ae6074c3b385710b290bae2fa85ff14760e148048a0a84b3019c1ac422d878e1b3415b8e49070e19ac12c822d10cd0ade1c3825d0c9e44ec49442b386320c2443680c084c30cc413042978046447a147c6630f2509c638286cd10e1031e3688fd51a760a6414b8f5d110208540638c63240e14842f8426da27624a41ba410983da0424421422d870e1a8435483c7045a21c2131c3c70d9a110a12fca910ac62a5a128c655233d09361d88ef08423440410842498dfa144c2ed40f781ee0a6211dc663233d08ce91a81d283eb02c483e41d58c4a074e335866901810746582812d14a9072638283c92309056e091802a81471aa43c44055896a24aa020c7590055008e01180a300aa008c02080a38dfe0e42020c1d301460ca4011825d201a1b241bb81c90082074409f80270bfa035a051c0410146056c0e8c56b00460744368832903a60974020915f004e17f435c41d180461c0c12581d90146075402081d08247198c9018793051a048a0e9c0a30082074c1c1815a83a7074c1c185bd0756010405186b30e8a0f2c31e81d0820f06b432089cc804743c401180558ade01042ba904a8047074c1d5804101461acc2de802303ea092411982710c7a13ac00e8745020e1c4c02a41f583a616f41d5804103ea22d490841f58082008c0e985bd014607465458a5715822814598827b100d008e0e983ab0d660f2c01181d1070607d2011c0a307563b4c1198541004507d605181d307561acc1e585bd0082041c470805482b72b040ad899483a7010406b856b0d71061600e809a82f7189c310866b1cdd056e52b8b07151619e458e41419ad6373209ac2630a3a19fa02ac0550be62a8456a8b53167e29bc33c89a8824715cc1e841179eba3f5437e411187a221c202ac05515a1041e55189ad15ae29c45a0867916a903de1498f9b0186031c335889e80ab0e3c5a7404181461acc36a8185049208cc1d4802b0c6213ac0208e910cc616a48878055068a224c3a28965062a056c2f5805103ea03dc867854d02ea46fc09a81d30bfe1e6415940f78daa15f40554055830a00ac02086630b6216a4364863109d60ea411986b312ca47ec13482cb012e097c89f8032808303dc02a804081ef041c0c240558d660614051802b0c620ea43a282330a8213ac011c09911aa049c181828f00aa045c01184b3049a0afa02ac537035501063598185005618c41d487450e7e028c3598185049200ac31883a90e8a07d436a823b09d608cc13682510a9a05d41b688290f62044409180410eaa129421a8033113203dc15b404187520d2c196814100aa0cf40bd8277055e0102091c6d500090446359818501460924015863107521d14136836d10521ec4119823b09d60bac13b8123075200ac31882cb012e0d2c12f83210f220444022833f0742058c7a68a5c83a7074c4b882f112ed048e091802a830b) (ReplayFast.packedGroup 6 0x40843ce902d064a0eb409388d504ee0bdc1d0831302be073c34040a3808a295c0048ac11516028c05cc0231469028e1d98418808b00240158631008a3d9404c81ea808b019c00480450592028482240458056002416480670702008c19d80451476028420c83b3149d025e03f808f91ea281404789fd0c720e8c01584b50b4605ea04ac7b90aee3c4c3538eb307c1023e1f78a0480ff028c06b89ef00fe27fc38a89eb011e1af401189e513da0ecc19283410f661ec47d687ab0f8e3edc1ab83d9028e2582047c0d70046279404b80a300fe1c544f589ff14060024500808f13fa023420d81730a0a15842538437101201547d6865e811f035c03f89ff012e17cc501407f8e2a172c06b8009014627b401189e5064a025c50189ef0aaa27ac1d9813713fa0624047821d00fe02e425384b51402166404a863f224e0dac404880d05023eb43d587cb0f6e3edc1ec87d707da06bc3b190032076437c8c783530d7e414463d40958eba0e0c2bc8e0104dd01fe05180d713de025c50189eb0012008c4f289ed064a0ecc09b818902be0e7c3d98fad1f6e041404a813308da01fa099c055014501fe03f8009014605cc06b89ef13da27ac1d9802313ca057c1cf87b10f8e0f5c17b809714060c9409b8189084204ca04ac0d713de002405189ed13d60ecc01189e502be0e7c3d887c707ae0bdc0b9807f012e280c192813703121b0c35789d7012a04ce0998032812b035c4f78009014627b44f583b3004627940af839f0f621f1c1eb82f70f663eb47db81051046073c0b881730d861abc00e8095050610d41998d4504b63ec41e882490a9502e605180d713de025c5018009004627944f68325076604dc0c486c30aea158435585030a0a063c37f81d91c3a045c2a580b9161202b404891310065063e2b085050a06002401189e513da0c941d98137031e45c421d811f22e21b0c0d181a500fa1ba40198fb1093643420c7ca030012008c4f289ed064a0ecc09b8189031e1e747db81050e6206920c7c5610a0a1aac00489ed004640b47a68277161243b437784c722de02543df408f8046279400489ed07660c947da88590e4640bc3d1879d039e057c3fd880b205a0d047a68a0104ee16ec2cc8423003219dc308808f094e1aac2828b0921da1efc3778095098d06264fe802313ca00244f683b3064a086c7da88590e4640bc3d1879d039e057c3fd880b205a0d045008de10b76166421186770c22023c25385050e6243b209bc6c30d5e18e40468e9108361684480821b02e6141489f87230ac2073c276410782e614145de40d786ee002205cc1c103f1028e004837711e9025e35787070ee200241d688f50dde1c1c2bb82a71dc20c7486585790181023e47a84d50ac248c450040559c3a15d42a54009833a06244e2800900aa1df435886390de21bfc06b802b069a198c1b940558012107c19c80230f860c8c0ce8189017a035c35786ff21ce1bc44e6863d05ba087c02a923b221223e40d6880906e226e202ac0230f86107c05e80d70d5e002437f86f10c7a0b7410f8339033a062417c835f1371002620f80230f8601543be80bd01ae1b04496923b06420c0c004875d0c7e028c05c923b0f860ebc04b808e8173107c19c89b90766041a051c41f017a035c2cc8597139a47cc0d6408f883e0ce435f89c509ee1a4c27d84fd177a15844e684a70c2220244068fad0f561f2c3db808e812f26e420f833902be1f5c3d987ab0e360ac44c54009938a008c3e1841f017a035c360892d06720c842bc8e1d0a96114c91d86e9023a06740c483b10df6417c16e83e507a2025c22680090936157c3984097833a06242f981ac801302e470e8279089a028c24d80970011041e20f83390d7e4664274879d0f8a1ea47db83d90e36063c4ac408f883e0ce419189c50aaa0e9491d89b907663ed43eb8fb71cea24cc1ec8221043a1c741f64055811a271420d8505083e0ce401187c306461ba409b82dd0dde4134046841b011e006c0ce808d0dda06244e2815f01fe26e418b810700aa3832083c1ad139a041c185408f938a15dc0ce86ef011e1bb401187c30312107c2ba8bbd0ac22734253842d043610f43d1880b086e06b436485a1163241ac1cb83db04ce35dc2a48af2887b107c7da8338885b06242228e91072e17ec0d6441b811e229420d419d938a1fc4380819d0efa1bdc214c57707c315e43c187ec833b0f84380819d244a0b720cec21f083e0ce41918635017a035c88781ad138a06744e687fd0bee108c1cb8fbf110e23b220fc71500ce035a1f0c0230f850c0e33689c2845f008c1d7410390a20f840088e550205044631d86b1006a205c11b8651045e38348fa86a11f1204dc20f8fe9022204d4181826e883f38340158b2b15ce17ec5984137846e1944326881923ea1a841648e0d0a963ec409b423189ee1584118441d860e004c44f42c99e4e02641d6863b046e08bc164441988320414810879d0f3e40b43e3843f1de1106604c83ad116206a40e78838882f338405087e0880f008c51843c78daa019c12f839484ab0954242847d18f1095673d849718e9081633a84f0816f48d4011884d00c100a61e38711070e1dac2b78387004601840148027010602dc09f825504091016317883c88070e9c358844087f7240472886f285eb0bd470643f98b6a02aa1fbc20b0bad))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc31a87071db100ce02a804f00ba018c015804500ca00cc03c8b2d165e2c8410f835f05ee462a03cc03300ca0154027804500c601740158ee30f663eb47e18b23164a47dc699808d163d00ce032805d00aa013c01980630056011455f807915822ae413e8d33043e3f0c3d1874310160aa416d90fe80cb0154027805d0066018c015804500ca0efc55f8b31165a387477185750f663eb482488bf0a95019601980630056023c7b280651581023e3dc863900aa0114031805d221e023c0328b0f011a0f12047c05500ba018c0158045165e2cac046c32704fa166c8ee82db0b1101962ba8e1d0aee0c7c2a54055809e2a2400c8063023218d40158a8b0852341a027c065009e018c032805d00562a2c08c8323011a023c19b821b088a0152047c0450066018c0328a7305f200ac54587a30f3e1c943e386db07ae0ec43ae863f0cfa1614540408d80ba0c8c022803300c6019453982f900562a2c5438a8320be3f0c10f83b10f461ff43a1880b08461d74155863f010a441c893406580ba00cc031802b008a0c9c032808d00f22b0413e8095073a0ec43ae863f011e2ae41128fc2811f00cc02e806300560234560804500f2019437f86c11eca18e47d886df00aa0fec222808f04360dc46818fb4812b0114031808d00f209f4019805d00ca1ecc3da8fad10163f0c82490831572086c2e6808e811b0194022829d00c6017401582f907660d7c8ee905f043609f40908b21088a0154597406580ca01fe011807e80cb0174031804505f2477413e840680c7011414e862f0012018c25a80650b4605ec15f843300e20d341ee847880cb018c19d805d00660114046809500ca023c2f98ab8812b0234031833b150a17cc541408d808a0a740048063042e18bc02e834f00662a2455f8b23068202843d98b311f5a1bfc7e18ed91465018e317805d069e00cc02280091eca04641d9808d208a028482586ff1db228a410f905f06be0efc17b8062811b01740198f6502320ecc022829d011a09441df834b07ae1f1c011879f145202fc824408d823200cc7b2805d008a0a7413b91dd05f20efc38082f480cb0be41d987af0681017602e806500ba271c004809514ae00ac0508107149e023420d4095808a025c02e80a314aa0be44e38a450aea031c04a833b1c3a294c2a58b19149e087c06b40c780ba00244e38575008a291404b80a314aa0be42f98a4f011a387420d854b020e11141a28a52814701740048045053a271c5228635042e16f4380802b14a6283c2ba8a570aee38742a58169110e0c7c32d83eb149e108c1e7409780ba00cc523409580ba2942047c033157501e60198abc80bb019c02e870100f23fa4825407980ba18d4887870100ce3fa400485bd008a28d45458b2b011e412410d821f012a2c9202ec067003200cc022829d0012025c051871515822cc45458b2b05f217cc59286390836413408382990aea2cbc2bb827d00ba19042a6817504363bfc03c86708147019c051409780ce025c051c7152095025e00c8045053a0cec04b86b10c722c642d080c70b8210e41988219062d025e03380df0146025a06fc7151661028e0518045043e019c019871515822a2c59782f901ad028e03380a2811f1e7481687a31016412c5458045053a085c597859b04fa023a051c7150171025e38a8b24811f0d94778407f943a00ce004807f011e00ac019408f8e0a18bc25a823f1f4e1a7431086272282004a032c023141d00ce01980b90726384c032886d0012084c1ef8033004628c45198a0f064e023c032804504fa0e743da880b0066420c8848a2e811f1c2c00483a7076210041ff86c11091019602780338012100c19a8009074e00cc59283f1072600240228a8307be2c8413e83a70d820194126844280cb00240228a8304262c8c1ef87b510162c8413e908322122c7a019c009074e023c38286f100120e9c03f808f1a8e011414e8a8b00662cbc13e86990dca045c2ba81750a9a2fb2019c00900fe011414e823d020e08fc146801900ca00cc08082910bc1023e0518045043e18bc31a8127064a025c13e808f076225e2047c04504fa037c17b81f7011e1e8c40590ff0c7e1d7204bcb2d0be6025a093ca890be6442454240df864a011410f81290551028e022821f0c5e2a2c59780a301af0aa443c878e8147011431a807f151618bc59780a3076209f410f82f703ee0e1c4ca90491e6e295c3d1879d02be202c7d7861521fe15d42538677168208c47d48b548147166413e8325043e3bc41b587b50e860aa433b8b30812f4424593408f808a087c1c490491f86291203fc07f0c5e18d431c83bf208a00ac82591090be60f1203fc009074e01fc6a3904a80ff008c03f904500ce056a03fc4030011011604b808f0012011403f80a30c7a0c0422b8ee903d2078c34d81d3062901fe0228009011e074403f904b04be4112051c08f0c7a011400484570e0a3ba434c85770af20c1406f408f80fe023a04bc045070e011400483a700460fc4131407f9c52011603f8045012d013e0118a12808b011456080a30046002404c904b00320eb451a8a8b009e049c06b8277020a20bc0d487850f8d013e1928099075a086c824879d0af215dc8168863058e09dc1d0815f0352013c08286cd08320ec41d686810aea073c8c4831305ee0b1c10487bf0cba158425885c481af) (ReplayFast.packedGroup 6 0x3b2a019c0230239009603a829302de0a74766808705c21c8200bc1491b31003e07d851b1d59000e02280631d92032c02880331cb201740018ec3191e005c1d4803d0e5a1cbc39990eb0e761dbc03c8e31004a3b9c0ed81dd1a5e160407181f51d7a15541ea816b1d8203bc0074025804a01fa03cc0031d86018c0198017191e0ea439687cd00f2011476480b101fe05dc76b80a2804b000c76180630066005c64783a90e5a1f3403c8e59008a3b240588183004a38c476380ff02ee02562aa8d3e80f305fc0018ec31d92323c00b8ea7012234ba001c003191d01760d981b11d82003e2ec8dec800700cc72c8ec90162005c0538ded0362000c7658587012a1ccc39b876f0fde0ee40078ec700fe00960c6805c801f3b242668078800700cc72c80a71bda06c400b8059008a3b240658e511d8a133c01280e31d7a019481b82cf1d6a0854007807b00ee3b1c71880ff0005003e0198e591ca23b1401280e31d7a01640538ded03623b24267801700ca40dc0548ec1001e025a054c0331cb23944762802501c63af476484cf002e016406d872d0129029e028804501f624a200bc03300a2011435486a501622f7400b852c806702c405980b5057234bc64780ad07823af40228033053a0a941508e891d6a082c14940a38aaa02a2028c0451d9214240288ec30146323c90d872d0e661cdc3e98ff90f9a1dbc3f786571d8a145c2928ecb1bda02e423d8ec11c6248740dc80ff1b32029c72c81bb0aaa157c054cd3f1d8d029e2c383b9076a05fc76b8ec6814714240288ec31d92323c0518ec5007a0e62051c5170a4a0542028c5091d92014405480a7099e13347628ec71ca214947658ded191e054402286a50d56018c76480b5016202cc0568bdd191e028c72c82b9078234bc75e80370cf6213c14e82a123ae3ad2051cc8f1d92161c04a872d0e663fe43b7882508f60ee407488a91c610256647806580c64232028c509008a3b240588065012a3b2c28b85191d8a37b40288c8f1ae63e1c05140978df63b32028c045016202cc64780550292366407a80510236047c0f4832907a1025603280450a56323c04a815902a2055c72c836f220a366204ac065008a323c04b80951bd9025e04b8e5900c602e47c38733211902e6284804508f63bd471840978a12011403180b5016202cc15c8d2f0eca1cb47fc80971bda028e23d8e0b1c61025e022809586de03ec80940658a12011435486a50d56018c76480b5016602b45ee8ec1012e34bc0328e590782323c75e82d3012a3b2c05181b7037238c46f685251d8a031c3b2872d0fa64684763820d0171031e0ab81671b31028e647803700ea018c06590a2812b3b0405680b50166019472c83c11d7a0b4c04b8d2f191e00dc03a8063019614641a48dec80cb3b0464781b3012e34bc03a850900c63b240658059006e0254765858702b2019462e872d0e663fe4407876f076e033c1dc8ea11c6205fc1cd8dec812f3b2407180e1191e3af472c83d5036602543a58eca812b145c0518ec480cb161c0ac90b918b9011603f8c8f008a3b2c76480b1012a3b0c032815102ae10946cc8ec50a4a0082032c0951d8602b405a80b300ca39641e08ebd191e011476580631d921d94442872d0e6e0a7415282a10f9a1fbc7448eb51c961dfc766860d0c3a30847634095815a02d405980651cb20f0475e8c8f008a3b2c0318ec9012a1d944428737053a0a9415087ef1d123ad4725877f1d9a187404b80bf899a3b1a04ac0ad016a02cc0328e590782323c0228ecb1d9202c45ee815102ae366401080f10a4e149428f9081090602e47624065991e00dc0228ecb00c63b242c38c5d0e5e1cdc39d87ef00c63b2406580b1105a02242778d99099a019202ec05d1b31011604a8d2f008a3b146478ec9099e018c0658761006e1cbc39b873b0fde02242b384ee81733af4744808f20d23bca012cd2f191e3b242678063019600943f584ef0b0a3b2204ac06301c2323c72c8055211a3b240228ec5099e018c06587370fde025427840a38a1214641f38dec812b038c75e867b1d91015672c8055191d0116022807f812a34ba022cbdd016a394428b80631d92032c0518ebd01ca323c02280b91d9a01fc37c90ee81731344102407f810a2f742ef80b90985011672c87eb0fd240dc39d807f008902e60eb88e2814739447618ec9010a2f7405a851705ee19ec64780e7012e16347bb844b09a23b1c76691cb0ab6177a04bc0631d92032c10187608067018c19e881c804b00dc0e780631d9202c40568bdd202a40dc3b28c5d0a5a054c0198ecb1b3203c401085090da6145432b80251d861024028848303c902560718272811f323c1c68e88811b40dc3b0407f9cb200dc03180b10eca31742968ecb0a36008203cc0631d92032c27740639d92018c2498eca80cb017476340639d920ff42448e511d8501760bf81831c6203cc3fb40558a5a054c28c81311b31013e28c8dec808b20b46cc40339cb2323c29681531fca3662004c04f0066023402e805500fe0114032803304fa477403180790c720bdc19380090e0e1a1431f85890b363b6432d8a2e80ff00cc03f40798066013c0318079011b008c519406380c600ac05c407980461c1c31a805500ba0114032827d23ba0bdc77187b5101600cc516905d21fd0196019804f00c600ac0048b2d1462)) (q (ReplayFast.packedGroup 6 0xc2c681e103fa38c41668077036a405a031c03d1d86003c032872d00c50196284803d1d8600fc3e986570a2e3b1201ec03f0066366425d8d2f007a010c0c681871cb20b5c718404b81f23ab201fc03f1a5e012c04c80331b323b2c25d8ec3008e3b2424384bd00ca38c4076800f00fe3a240448e190ea21f442dc842a811300cc6cc81811cb207040198d99030239647448ec30006172414485b9164a2a0c01581631f422c2a03fc03f1a5e012c04c80331b3212f40328e3100062f7482c807f0302290c72c407f9d7a00fc6978ec90cf6012c04c84bb1d86000c03f89cf1cb20804143885b03f9012e0198d99007e34bc25d8ec31d9212f40328e3101da000c5ee804b013605fc03f8e59033e163c004404b806636647658047090e003c0258c8f1d12486c39787cf1fb610ac089821f12c101fe0198d991d96019471880ed035e055476440658abe071c0328ec91d9600fc697855f09763b0c0198d99008e01fc6f68833032a39642c385a4810f0634021407f8abe05f2032c17f02f1013e2af8832807f00cc6cc8191008500f6284803d08e2126c7628c8f1d92036401287eb00ca013a01ed1ff1d92323c1fe803d007e396201ec0331b32063401e403f8a123b141fe80d3001e00cc6cc803f00d61cdc3f780651bda3b14267800300fd01960078d731f0e133c04180331b32000c1f3921d1cb23b040fe80c905ce3b3485b8ebc80b7016c20885811d9200cc6cc800f191e00e406c806508ce031426584971106021a032cec9191e03640198d9900721604007800308e201ac399873700321dbc3f78065010e132c26880c111d63b32043c019000613cc48486751d7a093c76640658b0200cc6cc800f039607040e38ded1cb238c40c0846080b715cc032858d00b501f6172827280b7019476185811d92003c02d8ded191e01d476391ff0a8e2654033845280eb486c84b83b480b7137c7648e5901ba00cc6cc8ec3008e000c02d81b101d606047188edb01820b3403c8ec700ea122c6474079a39647ec457407580f613347b5406589ce0704007800310a61b8c4ca858f00561d64087910d1319012631c80aa806701240194063a436323a024cc8f009234bc0cd8e59032e38c40d780090b02003c0bf8ec901ba07743b6903700c9018625d80bf09dd01260bf8043991e3b2401b800f092e1d940668fba807b037400780371c8100be26f81e1038e3b1c04a857e804b323c00790bc8037006c4d189a4803717d40ae4017804601840a1400f9d9200940078ec5099e005c01e8e590006010c2c0804903e200bc64783fd013a006c0018025007a3964021804903e200bc04e80a50e220f4c5ee8017001e3b1414e875f057a0aec75e9091011d012601e8e59037a37b40128017191e05440a485911b32411c125811c805f010c2c08025001e3b142678017007a39640f38c8f07fa0364017801ba08e40c46cc801b009a05242778ec31bda1fac205813f202a1424227402f97ba000c01e8e59002e009402181e7191e036438883d3001e3b14267805f057a1d7c74482b5057600ba021c025007a396400181c103e5009600b803d1cb2000c0cd8d99191e05240ab8ded1d9606f401281f90a320c34229402f9d7a26fc75a4025802e00f472c819b1b32323c2c08039001e0ff48c98ec4801f005c01e8e59001e3664024819b03f6005c01e8e59001e36640cd8c8f00061ef40a8400f991e00f472c814902ae37b4765851b1d5a00bc339803d1cb2323c0a48ded037a055c765851b02860094761800f1d5a00bc021801700fa000c22e826100bb0bb4139404397ba050c116848b08d636cc0554025802e00f472c800317ba00946cc81571ca23b2a012c4110336411c25f875f037a054424d85570482047200bc03d1cb20704012801702a2323a00bc273007a396400b858d0aa1005e01e8e5900863b0c1398025002e37b464781491b3239a402e814500650176139803d1cb200946f6800300863b0c00b8c8f029236647348ec10372016c69781f302fe064c71880ef01a601d40018e511d8a133c38c8eb500263b3417087211c69005e6f68bdd2336008c366874d0486005c647402584e60094647806307fa00f472c8d2f037a04fc013805500060172031c03d1cb200948c48d9900863b0c04f849b0111009601e8e59037a018c7f28d99004a146c04440259a5e00f472c81bd00c63f946cc803f1ada38c40c38273027a009c02a850901a63b1402f80251d8e0ff42df4025807a39640de8fe51b3200fc6b68e31030e04f4074802d000601e476081b70e323ad4171802480f30b9c0fe406384e600f472c801900c60bb42b6836680c734bc139806300f205fc6cc803f0276142401e8e59037a186c043800f01133b2c0ab8c8e810f00640018ec508fa16fc7638c8f06b6173c17484dd1ca901fe0de805c80f3366409d834f007a39640de800317ba07c41e983e91d82186c254832f1c62061c83a8eb505c60a6c8b38631088d018e0218ec300461dea02ec037122e1cbc39d80d3011234e40bf858103e5010e2448d2f0846017435b8c8f008600f472c805506c234e4397873b0ace3b9a02ecc8f1d7a34bc046873d0fc61fac40e8ef323e20a741508e891d9a3ad4104847505de0a54763860d1841015626887271d9900f601e8c8e80a30b8c022c2af052500f60e7815900aa) (q (ReplayFast.packedGroup 6 0x4c11e92350a022292009c23d0016004c2d18639002a1ac436a80230d5a0ccc1fb90ad04a600942b78553236100960058025002a03dc8cf85a30c7242b436a8705001215cc11981ef08c9005600586390d42170400586cd10da10c400a84030d96009401188a5023a3584419916c802b002c35085d2801700242b9801503da0094382803d0ae2002a01ec3bb0792042404888ee802b005401e802a802b009412f861680170e9c0058401002a160a025d13d1ca9011e01a804100ce2b02020c715006b017c0208aa5157e00d42fd8aba806b00d4560805f157e01043028aa4806b00d402f80a5157d00d601a8e1d008e0104523807b0a9501060208ac10096002489186a111810106020804b80962b040508ab880bf00243d388f1157227bc0118a1d01062b0402f8abb0b2e40145238db91f862acc3ce87d50ad62ad2041cab900be17d455d405f80be0d74560405f80121b0c02f8023157a28748028a4706463f3455288f115721e9c1bd89ef0136087c04c407b869e01ec40a8547010501ee1a78d6112ea2acc0968023143a27bc2b5810d0a6a04ac053879d1f863ed455c821b1c3a383436086ff0b1a01ec08b8dd502a63132053c6bf1111029655c800922421804552407b8c662af2019c07b04aa125c23e8033187d028e2b78008813f15c420e409d8216002204dc26b1f8102663fe84910912322204bc7030221025678790a8808310cc020408f811e0a8c1528be6811f2f441508bd2811b43b408e4089a0ce0d0c85340878fc2019c20b40839c3a013a03fc6ef097e388419681aa80fb047420b807880f705041ac4079973a1bc203bc099023901d6176842e80df01d42ff806f070901d603a8259025a2cd203ac5f50bf20964037c12d06f1015602a822924220284092401b8036269c4d085ff165501ae33080c10dfa0b9c344406585d20df202bc3ad00ad018e37f81110155017e329805e80c3105421d405f8d861c1c42e862b1f3d01760e9919e80b721cc45b916480b33384300820680ab019c908404f80460e52025ce1d0a8e0022023cdb90011010e2a38d4a807f23c4004403d80520022019c14718a900c613388de805f15cc1594027891230f2009c1c9002500962b58008802f18d434440138b4218b411d8e6f0b8500462c08008801f00c400f8244801b1c6c76e8ee28007003c647800308e200cc6cc80391d92036403587370fde003476384cd0026396427881c10079000e00880031d8612446474011806636646478039001e01bc0068ec700063b0c20680331b32323c01c80250e5d000e00b84110006142432240039d92005c001809f1bd9000e0078c8f092e00cc6cc803901b201ac3968ff9206e006400b80131cb2000c23d8e3109be01540084017802e3b140068ec7006636640078ec907fa46843ee8737191e00e43374017807e14240098e59005e06f401980031d5a009c07e80fb002e040a01fc5090026396401781bd007e050c2c680131cb2000c18681f8807f3b2c28480131cb200bc0de803f0086050c08a85ac80873b2c3ba897e807f14240098e59005e06f401f830d028500fe01f80131cb200bc0de800303f100fe0bf80131cb22f742c78043093e479c697402f9bda3b140068ec7006636640078c8f007200fc1fe802f234100fe6478ded1d8a14242858ecb090a004c72c858d038200cc6cc8039001a3b1c762840f09a6003c76480d900d61cb439b87d30f9a1fbc8e88781095613c4320855521c63b32017c7d90fba3e1c39b88cd18f5004e0098ecb001a3b1c0198d99001e3b2401f80dd0b0e34bc647803900ea125462e8ec30e6e1fbc0304013802600bc1fe403f8066021c6cc40258f9e0fe42134013801a3b1c0178ec5081e134c02f807b0066366400780031d92323c06e803900d60064012872d0ec61f4c7fc84510b9e032476081b301b624e475a8013038e072c7188ded01da06047d191d523ba04ba01ec019000619ec33a8ebd0a223b32017c00d1d8e01ec0198d99001e394428b8ec3008e103476480dd099a00f42388c8f00ea486c71785810e5a1cdc2dc90eb0f9a1fbc74484ab005e222c3068e311d7a0ab407681af1f4642142e3827f1d6900f628b805b1aee145c2a4400d806636640258e59001a021c697400d801a3b140258e59007e00cc6cc91ff0a2e00f423891cb1c62323c22a855523f63e6201ec51700f100360258e591d9200cc6cc800f001a38c403b81af0302013c01e84db0106000c16680c1039a3b0417082d905a63b3475e861d055e061414a403d806636640258e59001a38c40c081af00ee136c764803d0106003c0018da3009e0b3406081cd1d820b8416c8ecd0c3a3d72027c4cf00be03742c28fe6801b136c764803d1d8611cc267804b1cb2037425e803f0106003c0018bdd038e0304166804f03321bc42c581e10a1214646f681b10019012e00181fd0006003c0418ec900c6012c76284d9239601946f6803d1d86323c90d903700ab030c7648c8f01b20164001805d1d8206e4139805507e624e475a4065837a050c03e8e548097003c01e8ec3191e486c39b87ef0e5a1f4c81b80d900b2018c001818b00ca37b402581bd028638c403b807f036e3b041e681fc80ff133c01e8ec30106000c80b82cd01821374766864707550196267803f00c6003c01e8ec3191e486c81b80d900b2) (ReplayFast.packedGroup 6 0x1cdc5fe8917000e2082000c5cb004a00ac238825704ba1acc519800324521ac4018803d008209d40248801100a1e5c39b82fd122e1d8414e80390001012623885cb00161822020c471000648a43578041008b182430386b3078d0106400879705fe0f4c027403d97b2099c6004031807646944278735043e0d8a015c6b1002e00d424284971816302487085e310ca014c60a8b8f00562f62012c6b116fe19ec0128017006a11f45bc8b7b10ca43842f18b6500a62e0c5b6802b85aa0342012cb7f0cf6172c015800b170211c45bf867b00061ac437686af0dd61acc3048b5f0ffe1f4c5ba826716da0094506849b05962dec25d91d116f900ae357852b21a60d1a012cb6d0b722de2008c003011e2e2c5c3829f1711003e001826e800b0b4449a91a48007000c35780a30022005c007800509c2059401e8b78801f00440128b7a800b0044002826916e90016015800301461ac437286af0dd6003c1458004801f00ac0078003002e1ac4357800510de0c445958603141100ae34d86990bd240ac375869b0146000c7c18621002209945c18b6d0a7e00ac00880a300063e0c5be86b10d5e21943458b7916e216e43078b5c8023004400180a30dd63e0c020853e8023000c00b80a30d5e1264242854f1819003e001801701461ac434d86990d660a74008800f207a0994835846b006100f6246854f170100c60188477090a2de2008c049002200f40018017008a2dfc025c48518150126008803d0006005c43080458006028c3758f8300832194260403f88fa005a01ec003002e028c3758b8f0a7e2e3423f8b648033122400b40118022021414e8025003100d6248802d89122dfa00cc003002e00b400c8031980e12445bd402d8006028c375853e804b000c00b84850006005c23e8b7e8033000c1ee916680230214001801701461bac29f8011090a2dc41518b6c80232f5c1518be88007006423880a30d621abc3598003002209a41358021004a04740438b95172e2e4c5b3803b01aa05340ac806d006a2e9439685451fde2e7c6d4834f08a50096001802101461bac359802d16d600948b18b69007a052a012c01104d200b45b7800316d609ac5b6802101461ac434d86990d3e1bb435991e9034e3de401280e316d2053c5c080310bda17a424d80c916f20dfc5bb85b906a2293a018c6b10d5e1acc3398b7b0baa2cac5818067078e04b4533402d80060044010826b04d211c405186ed0d6600c45df8bc1007e00945d4804121da069c016804501b22f32022c03b03fe1abc224872d1fde05845e483e3009e0d3c88e80511785010635986eb007900fe3768b93034a05248b18ba88063000c01080a30dda05340a98031034a458c5c84031800600440108159029a0354135826908e2028c35786eb0d6600945dd8bab0a9a00ec22485810e661dbc018803d81e6065c12184c880632eb406a817f0d321a7c37686af0d6643b40d38ba7005a06bc0ef83d3009e0d3c1bf911d05ce01145d740258dda1acc8b1822680431abc00d401180061abc008801b16ea2f1c37686e50dd61acc0128153038601e4078808c8023000c3578bc708e2028c5ba802101aa265484580670e66050c01e876f176605fc008846080432f1c37686e50dd62dd40128153004201e2001c69b0d32039402080490062000c2e5845d17fa17b4815826509ba2f545ba8c0104722ffa001c0e500821abc024803f005600c426584711656012c001826517aa2dd43b4831b03f230042c09196809717542e88bfd09c2300a018c0310181012634c86e5018a01d201fc69b0dd645a4072803f01810106357826907ea013c02080e50d321a7c2a88e9f009606fc1bf40418d321b942b88074807f1a6c3759226804b00945d9403d8d621bb437286af0dd61acc03e40358d621abc3598087172100c634c86e505ce0ba437e402596ea05345e3401b8016265200bc01b0156005c36180090e121b7c6dc80491d2200c4480401b95c2005c714801b00c6005a00dc0170e2a27cc0118a49002e02ac70e8a79064e1abc0248453209a35dc01f8ae512fa1b0435e85cb0036286c17c83b323ba15641eb827714621f248cf80710b4638343ac87ab22261cac3b9835506ae44fc2ea8dab029232c200dc01714f2010400b80ab007e2b9417c86af009235dc4be86c10ab22b8c17c904d0b4638343ac872b02f6086c3b99049227e1e7c2d39102802f2b9c005c00900ce00f401280170e0600ac02b800b024604e436a856f009e006c6b0806f17650096033802b002e002c01a85a3046a009201ac0670056005c0058023006a0fbc52789fd164628b417c86d5002e01548fd828f048e0ec404a4017802a15c4015887d002d00f603380bd0ad600f430b40178c5e1c0c32a80170ae60c74035403d8e061eec005822f00ce02f42b580970c2d005600486c10d920054478803d16562cc42fd837515cd00f6004801511e21b24350802591820ef446486051651005600487030ad61b0434c8015004a01cc35c40258d821b2400a8b2b001215ac58986cd14ae1b2c5838023146a2c942cb87d50f3a3f4a00ac6cd0d96028424086cd001602840118a2d149e00d435a86d71f1a3a6441488310f621f2c541864b076623744e4841913f9004e108813480033a1c0b680008017002c38281110056002c05b800b1c1a002c11580250016)))) (q (q (ReplayFast.packedGroup 5 0xcc4c4403b8c7238742a38017120235a41614039850609bc030803a8023387438485470a8600442b8804e802300e43848011007215ac2a186c10092151c00b80510586014c713863d0509014611b803980720c3c01c8571065601942b980c080731b0401c82c11b72014402ac56b0ae6027a028ce1d0b1a0baa013c5e7004e310a027c6c100463fa402240398102024c01c8db90ad61b04384826f1fd200041c185730445012e0d18e270389004e2b8875d039a467c1e5830680030004009404980020e42022c00107b501060008368807b000445d403b80020a5a01cc00108ad00de0008744806b00044eb402d800201ca015c001033d0096000913e8043000425c401180020af2007c0010d59001e00e801f0b65001600088bb03da01fa001c00b16550006000800322590006015802500220004002867b0d5e2f340a9801a800b0004016802b00221ac4359800f0cf62e8c08e833f011100063b48001006e2f8c01680250042005c008869b0d5e172c8618007006a2e8c002854d02ea304a01ac00324521ac4359811d011205fc0cd829d006a2e3a01bc02b0cf60042002c6b10d5e1acc01c8005069e013c0f68416806b00dc71687608063002c598402d800600041394025804a00ae005922e804b004433d8b7e80430004001826f08e21ac4010802516f22dfc81e841108fa2dea012c02d0043125c01080351811008624b847100961ac40008be300221bac2088865207a48fc5c78bd90b961c32007c001001d00460018bf716e648a401080110e5e1cec00186ed17de00945cd815702a605245fc8bc5176211a401580e108a61ef42c6838720f500ae0018b9b0d621bb435786b30352021a012c0030d6604740bf80251c6a2e2a012c6b3023a000c874819b01e22f140a68bb08023000c35886b3002211243b0806d17a62e2c01c8b9b17de01dc044401180060d845f886b10dd611c424a847f17f22fcc20888650aae14fc5cd80690a3605245d840078002000c5bf8be317ee2f6491482df244500063b48007000600041338bee800f001c001800116e62fdc24b85cb17a61ddc39a827510060112003c00300022dcc5fb8497002e03642e586ed0dd619d45fd85e317e61284003826717a61ddc01d872f08de1cec5fa84bb17160b2c01280110115009630e8d3a800f000c5f780018b96009400086770cf630542f18c0b090a005c2508003245200f401d844908de1cbc608873b0976487a000c0250b9600ac238800105aa00c41338045000648a42e587ff100a1f4c39b806d0892001c01e8bdb1042178c5eb403180020b542e58025005611c4600804918061ffc40285e30fa6) (ReplayFast.packedGroup 4 0x2c59740059a96005c002854308e21a5416180230db2137c1b68044800338742a38543002215ac3608709001e02cc032800100263944298801f098a101431c80070eba0bcc01c40079c4e1b0401183cd0df600d421d801d066601042268006803f004c000800f016638742a382c5002215ac0118709041e00841c783c9075d004e000800f1c3a151c2c685710a8615ac059801710660bec011811d002e0f0c00f84670585000670e85470ae2005c2a187090002013c16140018d8238742a1800f016601542a382c50b1a15c42b980230e1201fc01b8013009a068425d81d5000210ec01a85b70c3e0bcc1c5826c8003003c05987091c3a151c16285710d8215cc03580110b1a39442a18065002e15ac1b686c10046114c36e8001006609bc4b3896d043641243d1880b1326263c4b083711321004e70e858d004601fc002800f0166151c162856b0d82131430584130cd60bc401280130095003e70e8547058a16342b885730ad61b0401180c1004e024401d807f098a182c20980250346012c6fc855d0b46003a012c5570486168c012403b8122130c4598fc91ef218bc7c040279c3a008c01d85470b1a15ac3848fe90216114c08e8017009201640134049823a3944024403b9c3a16342a380170ad61c2401d8e511fd2114c011811d0093)) (q (ReplayFast.packedGroup 3 0x7b4016804700261b6c3e3879f001e002c10f90490021003e31c802b0f15001600c80050cce07341d381ed001e15c4286401980320c642b8850d0ade00d40174019803215cc2b8858280330c2418c831b017621b4286802904e100160128043004600146a58543008644241c980230072047400c8daf225236c401f8db4803300646da403980020094082803d108e3d1201bc56f00a900d636882b6804b00242b580248067087c82487a30f3a202c816832500b5002e0058b24804f002c13d402580161ae2010c00b1235007e0058b06803b002c51a40178016295a009c00b140900460058a8a801f15ac0488d08800f) (q (ReplayFast.packedGroup 2 0x8c00e80030146007a001c009000a1c0c012802d0022004c04e8031001e0054006800b0be600cc00181d9000d00360238703005a0084284801b06ea153c05780b30ae6004c04e803105f200440108703002a00dc02e8007004e0034772801705d2187a007c509013a14ac0ba83470b5a1c0c2c98025039e) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33294 : (runProg 6 (evenMask 217) (s33294,get4 s33294 0) p33294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z5273 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,(R (R Z6550 u28 28) u104 104),Z1655,Z1655⟩,⟨(R u52 Z2678 52),(R Z7251 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1038,Z1038⟩,⟨(R u52 Z1826 52),(R Z6795 u68 68),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2913,Z7475,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4564 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R (R Z5755 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2125 121),Z6900,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7691 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z653,(R Z4844 u76 76),Z653,Z653⟩,⟨Z1421,(R Z6014 u68 68),Z1421,Z1421⟩,⟨Z2454,Z7068,Z2454,Z2454⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5347,Z884,Z884⟩,⟨Z1706,(R Z6722 u68 68),Z1706,Z1706⟩,⟨(R Z2766 u125 125),(R Z7297 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4284,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z5579 u93 93),Z1079,Z1079⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6819 u28 28) u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R Z7525 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u106 106),Z4602,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1235,(R (R Z5775 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2230,Z6940,Z2230,Z2230⟩,⟨Z3326,(R (R Z7749 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z695,(R Z4889 u76 76),Z695,Z695⟩,⟨(R (R Z1472 u30 30) u61 61),Z6146,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7108 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5415,Z908,Z908⟩,⟨Z1768,(R Z6742 u68 68),Z1768,Z1768⟩,⟨Z2826,Z7347,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),Z4352,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1123,(R (R Z5615 u42 42) u106 106),Z1123,Z1123⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6844 u28 28) u68 68),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7588 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4688,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1326,Z5814,Z1326,Z1326⟩,⟨Z2273,Z6983,Z2273,Z2273⟩,⟨Z3378,(R Z7808 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4992 u42 42) u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1577 u63 63),Z6298,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2607 u116 116),(R Z7153 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5488,Z961,Z961⟩,⟨Z1803,(R Z6766 u68 68),Z1803,Z1803⟩,⟨(R u127 Z2860 127),(R Z7418 u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4452,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5667 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z6873 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,Z7636,Z3120,Z3120⟩⟩,⟨⟨Z602,(R (R (R Z4774 u42 42) u76 76) u106 106),Z602,Z602⟩,⟨Z1370,Z5863,Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),Z7042,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z783,Z5049,Z783,Z783⟩,⟨Z1635,Z6426,Z1635,Z1635⟩,⟨Z2657,Z7198,Z2657,Z2657⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6610 u104 104),Z1659,Z1659⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7265,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4216 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1047,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1047,Z1047⟩,⟨(R u52 Z1830 52),(R (R Z6801 u68 68) u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2928 u104 104),(R Z7491 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z443,(R (R Z4568 u42 42) u106 106),Z443,Z443⟩,⟨(R u84 Z1213 84),(R (R Z5761 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2189,Z6917,Z2189,Z2189⟩,⟨(R u126 Z3302 126),Z7712,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1427,Z6054,Z1427,Z1427⟩,⟨(R (R Z2479 u47 47) u64 64),Z7073,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z5374 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6730 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2771 u125 125),Z7308,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4304,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5592,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1893 u38 38),(R Z6823 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),(R Z7541 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,Z4616,Z499,Z499⟩,⟨(R u121 Z1265 121),(R (R Z5780 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6953,Z2239,Z2239⟩,⟨Z3339,(R Z7755 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z703 u110 110),(R Z4896 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),Z6174,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),Z7119,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z5444 u42 42) u106 106),Z935,Z935⟩,⟨Z1776,(R Z6749 u68 68),Z1776,Z1776⟩,⟨(R Z2847 u63 63),Z7371,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4362,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1127,Z5635,Z1127,Z1127⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6851 u68 68) u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7592 u28 28) u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z548,Z4702,Z548,Z548⟩,⟨Z1338,Z5835,Z1338,Z1338⟩,⟨(R Z2289 u106 106),Z7003,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3386,(R Z7833 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5015 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),Z6314,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2612 u116 116),Z7162,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4044 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z5496,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,(R Z6772 u68 68),Z1814,Z1814⟩,⟨(R u127 Z2865 127),(R Z7447 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z387,Z4478,Z387,Z387⟩,⟨(R u71 Z1165 71),Z5675,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z6886,Z2038,Z2038⟩,⟨(R u126 Z3203 126),(R Z7646 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z620,(R Z4793 u76 76),Z620,Z620⟩,⟨Z1375,(R Z5962 u68 68),Z1375,Z1375⟩,⟨(R u111 Z2428 111),Z7047,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3469⟩,⟨⟨Z798,Z5203,Z798,Z798⟩,⟨Z1640,Z6466,Z1640,Z1640⟩,⟨(R Z2661 u116 116),Z7208,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5322,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z6654 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7273 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z4248,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1062,(R Z5563 u93 93),Z1062,Z1062⟩,⟨(R u52 Z1834 52),(R Z6809 u68 68),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2941 57),Z7503,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4577 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1221 84),(R (R Z5765 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2212 u47 47),(R Z6922 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3306 126),Z7722,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1435 84),Z6102,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2499,Z7078,Z2499,Z2499⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R Z5378 u42 42) u106 106),Z899,Z899⟩,⟨(R u102 Z1744 102),(R Z6734 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2807 126),(R Z7322 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z5596,Z1107,Z1107⟩,⟨(R u102 Z1902 102),(R Z6832 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7556,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z515,Z4660,Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R Z5786 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z6962,Z2249,Z2249⟩,⟨Z3353,Z7770,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4942 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨(R u121 Z2551 121),(R Z7130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4010 u42 42) u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R (R Z5468 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R (R Z6754 u28 28) u68 68),Z1788,Z1788⟩,⟨(R Z2851 u63 63),Z7384,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5641,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6859 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7599,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,Z4724,Z555,Z555⟩,⟨Z1358,Z5844,Z1358,Z1358⟩,⟨(R Z2293 u76 76),(R Z7022 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3420⟩,⟨⟨Z770,(R (R Z5019 u42 42) u106 106),Z770,Z770⟩,⟨(R Z1600 u93 93),Z6354,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u52 Z2620 52),Z7182,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3641⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4082 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5506,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1818,(R (R Z6783 u28 28) u68 68),Z1818,Z1818⟩,⟨Z2874,Z7461,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),Z4504,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5695,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u38 38),Z6890,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7661,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z629,(R (R Z4820 u76 76) u93 93),Z629,Z629⟩,⟨Z1381,(R Z5982 u68 68),Z1381,Z1381⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7054,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3473⟩,⟨⟨(R Z805 u76 76),Z5241,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1644,Z6502,Z1644,Z1644⟩,⟨Z2665,Z7220,Z2665,Z2665⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5336 u93 93),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z6717 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,Z7282,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4274 u42 42) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1074 u93 93),(R Z5572 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u52 Z1838 52),(R (R Z6813 u68 68) u104 104),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2949 121),Z7511,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4582 u42 42) u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1225 84),(R (R Z5770 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2222 111),Z6934,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3321,(R Z7742 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z686,(R Z4877 u76 76),Z686,Z686⟩,⟨Z1461,Z6122,Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z7097 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z5398,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1757 102),(R (R Z6738 u28 28) u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7333 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R (R Z5611 u42 42) u106 106),Z1116,Z1116⟩,⟨(R u102 Z1956 102),(R (R Z6840 u28 28) u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3021 57),Z7572,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5804,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z6975,Z2259,Z2259⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,Z6210,Z1559,Z1559⟩,⟨(R u52 Z2576 52),Z7139,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5476,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1792,(R (R Z6759 u68 68) u104 104),Z1792,Z1792⟩,⟨Z2855,(R Z7413 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),Z4424,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R Z5663 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z6865 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z7618 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z564,(R (R (R Z4741 u42 42) u76 76) u106 106),Z564,Z564⟩,⟨(R Z1365 u28 28),Z5854,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z7038,Z2313,Z2313⟩,Z3428⟩,⟨⟨Z777,Z5042,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6382 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7193,Z2651,Z2651⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1025,Z1025⟩,⟨Z1822,(R (R Z6788 u68 68) u104 104),Z1822,Z1822⟩,⟨Z2888,Z7468,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4556 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5700,Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7673 u104 104),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4834 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1390,(R Z5998 u68 68),Z1390,Z1390⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7059,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3500⟩,⟨⟨(R Z809 u76 76),(R (R Z5269 u42 42) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1651,Z6518,Z1651,Z1651⟩,⟨(R u52 Z2671 52),Z7232,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5274 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1656,(R Z6566 u28 28),Z1656,Z1656⟩,⟨(R u52 Z2680 52),(R Z7253 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4196,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1041,Z1041⟩,⟨Z1827,(R Z6797 u68 68),Z1827,Z1827⟩,⟨(R (R Z2925 u104 104) u116 116),Z7478,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z436,(R (R Z4565 u42 42) u106 106),Z436,Z436⟩,⟨(R u84 Z1209 84),(R (R Z5756 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),Z6901,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7698,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z654,(R Z4846 u76 76),Z654,Z654⟩,⟨(R u84 Z1422 84),(R Z6026 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2465 46),Z7069,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z5353 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R Z6724 u68 68),Z1712,Z1712⟩,⟨(R Z2767 u125 125),Z7300,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4288,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5584 u93 93),Z1082,Z1082⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6820 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2956 121),Z7533,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4604,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5776 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2232 111),Z6942,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3333,(R Z7750 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z700 u110 110),(R Z4891 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1539 126),(R Z6150 u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2538 121),Z7109,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,(R Z5418 u93 93),Z910,Z910⟩,⟨Z1770,(R (R Z6743 u68 68) u104 104),Z1770,Z1770⟩,⟨Z2828,(R Z7356 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z330 71),Z4356,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,Z5622,Z1124,Z1124⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6847 u28 28) u68 68),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z7589 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4696,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1328,Z5826,Z1328,Z1328⟩,⟨Z2274,Z6986,Z2274,Z2274⟩,⟨Z3382,(R Z7818 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5012 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1578 u63 63),Z6302,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2608 u116 116),Z7154,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4038 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5489,Z969,Z969⟩,⟨Z1805,(R Z6767 u68 68),Z1805,Z1805⟩,⟨(R u127 Z2862 127),(R Z7424 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4464,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5668 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z6874 u68 68) u104 104),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R Z3123 u116 116),Z7637,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z609,(R Z4778 u76 76),Z609,Z609⟩,⟨Z1372,Z5866,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7043 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3445⟩,⟨⟨Z787,Z5054,Z787,Z787⟩,⟨Z1637,(R Z6430 u104 104),Z1637,Z1637⟩,⟨Z2658,Z7201,Z2658,Z2658⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6634 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7266,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R Z270 u38 38),Z4220,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1049,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1049,Z1049⟩,⟨Z1831,(R Z6805 u68 68),Z1831,Z1831⟩,⟨(R (R Z2929 u104 104) u116 116),Z7492,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z452,(R (R Z4570 u42 42) u106 106),Z452,Z452⟩,⟨(R u84 Z1215 84),(R (R Z5762 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2198,Z6918,Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R Z7713 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1429 84),Z6058,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u111 Z2486 111),Z7075,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R (R Z5375 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z6731 u68 68),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u126 Z2800 126),Z7309,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4306,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5593,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1894 u38 38),(R (R Z6824 u68 68) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2963 121),Z7546,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z500,Z4628,Z500,Z500⟩,⟨(R u121 Z1270 121),(R (R Z5781 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,⟨Z3341,(R Z7758 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u110 110),(R Z4898 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1545 126),Z6178,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z7121,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R (R Z5465 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1777,(R Z6751 u68 68),Z1777,Z1777⟩,⟨Z2848,Z7377,Z2848,Z2848⟩⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨Z1128,Z5638,Z1128,Z1128⟩,⟨Z1977,(R Z6856 u68 68),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7593 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨Z1339,Z5838,Z1339,Z1339⟩,⟨(R (R Z2290 u76 76) u106 106),Z7010,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3388⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5016 u42 42) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u127 Z1589 127),Z6326,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2613,(R Z7163 u104 104),Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,⟨(R u84 Z1007 84),Z5497,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1815,(R Z6773 u68 68),Z1815,Z1815⟩,⟨(R u127 Z2866 127),(R Z7449 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5684,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,⟨(R u126 Z3204 126),(R Z7648 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,(R (R (R Z4803 u42 42) u76 76) u106 106),Z621,Z621⟩,⟨Z1376,(R Z5970 u68 68),Z1376,Z1376⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z7048 u104 104),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3470⟩,⟨⟨Z799,(R (R Z5212 u42 42) u106 106),Z799,Z799⟩,⟨Z1641,Z6470,Z1641,Z1641⟩,⟨(R Z2662 u116 116),Z7209,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z6674 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7274,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),Z4256,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1070 u93 93),(R Z5566 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u52 Z1835 52),(R Z6810 u68 68),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2945 57),Z7505,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4578 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1222,(R (R Z5766 u42 42) u106 106),Z1222,Z1222⟩,⟨(R u111 Z2216 111),Z6925,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z679,(R (R (R Z4865 u42 42) u76 76) u106 106),Z679,Z679⟩,⟨(R u84 Z1438 84),Z6110,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7083,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R (R Z5379 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1750 102),(R Z6735 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2809 126),Z7323,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4324,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,(R (R Z5608 u42 42) u106 106),Z1109,Z1109⟩,⟨(R u102 Z1903 102),(R Z6833 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7567,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z517,Z4662,Z517,Z517⟩,⟨(R Z1282 u93 93),Z5790,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2250,Z6965,Z2250,Z2250⟩,⟨Z3355,Z7776,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),Z4947,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z6194 u28 28),Z1554,Z1554⟩,⟨Z2556,(R Z7131 u28 28),Z2556,Z2556⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4012 u42 42) u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R (R Z5469 u42 42) u106 106),Z943,Z943⟩,⟨Z1789,(R Z6755 u68 68),Z1789,Z1789⟩,⟨Z2852,Z7398,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),(R Z4386 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5644,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6862 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z7606,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,(R Z4736 u76 76),Z557,Z557⟩,⟨(R Z1362 u28 28),Z5845,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7023,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3422⟩,⟨⟨Z771,Z5023,Z771,Z771⟩,⟨Z1606,Z6358,Z1606,Z1606⟩,⟨(R u52 Z2621 52),Z7189,(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3642⟩⟩,⟨⟨⟨Z194,(R (R Z4084 u42 42) u106 106),Z194,Z194⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1819,(R Z6784 u68 68),Z1819,Z1819⟩,⟨Z2878,Z7462,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R Z6891 u28 28),Z2055,Z2055⟩,⟨(R u127 (R u111 Z3245 111) 127),Z7667,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨Z632,(R (R Z4822 u76 76) u93 93),Z632,Z632⟩,⟨Z1384,(R Z5986 u68 68),Z1384,Z1384⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7056,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3489⟩,⟨⟨(R Z806 u76 76),(R (R Z5248 u42 42) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1646,Z6506,Z1646,Z1646⟩,⟨(R u52 Z2667 52),Z7221,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5340,Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z6718 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,Z7293,Z2758,Z2758⟩⟩,⟨⟨Z294,(R (R Z4276 u42 42) u106 106),Z294,Z294⟩,⟨(R Z1075 u93 93),(R Z5574 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1846,(R Z6814 u68 68),Z1846,Z1846⟩,⟨(R u121 Z2951 121),Z7513,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4584 u42 42) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1226 84),(R (R Z5771 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2224,(R Z6936 u28 28),Z2224,Z2224⟩,⟨Z3322,(R (R Z7743 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4883 u76 76),Z689,Z689⟩,⟨Z1464,Z6126,Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z7101,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3935 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u106 106),(R Z6739 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2816 126),Z7334,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,(R (R Z5612 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u102 Z1957 102),(R (R Z6841 u28 28) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),Z7577,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4682,Z535,Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5805,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2260,Z6976,Z2260,Z2260⟩,⟨Z3373,(R Z7798 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4981 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1564,Z6218,Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),Z7141,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5482,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R Z6760 u68 68),Z1794,Z1794⟩,⟨(R u127 Z2856 127),Z7415,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4430 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5664 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6868 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3116,Z7619,Z3116,Z3116⟩⟩,⟨⟨(R Z569 u28 28),(R Z4745 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1366 u28 28),Z5855,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u111 Z2332 111),Z7039,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3433⟩,⟨⟨Z779,Z5044,Z779,Z779⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z7195,Z2652,Z2652⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z5523 u93 93),Z1028,Z1028⟩,⟨Z1823,(R Z6789 u68 68),Z1823,Z1823⟩,⟨(R u52 Z2897 52),(R Z7469 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4558 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5705,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2097 57),Z6895,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7674,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4835 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1391,(R Z6002 u68 68),Z1391,Z1391⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7061,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3501⟩,⟨⟨(R Z810 u76 76),(R (R Z5270 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1652,Z6530,Z1652,Z1652⟩,⟨(R u52 Z2672 52),Z7234,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z5275 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1657,Z6578,Z1657,Z1657⟩,⟨(R u52 Z2683 52),Z7258,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z247,(R Z4200 u93 93),Z247,Z247⟩,⟨Z1044,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1044,Z1044⟩,⟨(R u52 Z1828 52),(R Z6799 u68 68),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2926 u116 116),(R Z7479 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z440,(R (R Z4566 u42 42) u106 106),Z440,Z440⟩,⟨Z1210,(R (R Z5758 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6905,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7699,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4847 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1424,Z6030,Z1424,Z1424⟩,⟨(R u46 Z2469 46),Z7070,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z5358,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6725 u68 68),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2769 u125 125),Z7301,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4292,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z5588 u42 42) u106 106),Z1088,Z1088⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6821 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4612,Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5777 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2233 111),Z6947,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3335,(R Z7753 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z701 u110 110),(R Z4892 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),Z6154,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R (R (R Z5421 u42 42) u93 93) u106 106),Z915,Z915⟩,⟨Z1771,(R Z6744 u68 68),Z1771,Z1771⟩,⟨Z2831,(R Z7358 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,Z5629,Z1125,Z1125⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6849 u68 68),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z3047 121),(R Z7590 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z545,Z4698,Z545,Z545⟩,⟨Z1336,Z5829,Z1336,Z1336⟩,⟨Z2276,Z6988,Z2276,Z2276⟩,⟨Z3384,Z7819,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5013 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u63 63),Z6306,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2610 u116 116),(R Z7158 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4040 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5491,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,(R Z6768 u68 68),Z1808,Z1808⟩,⟨Z2863,Z7428,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4474 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5669 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6884,Z2035,Z2035⟩,⟨(R u126 Z3200 126),Z7639,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z611,(R Z4780 u76 76),Z611,Z611⟩,⟨Z1373,(R Z5954 u68 68),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7044,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3446⟩,⟨⟨Z788,(R (R Z5198 u42 42) u106 106),Z788,Z788⟩,⟨Z1638,Z6446,Z1638,Z1638⟩,⟨Z2659,Z7202,Z2659,Z2659⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z6638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R Z7267 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R Z271 u38 38),Z4236,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1053,(R Z5553 u93 93),Z1053,Z1053⟩,⟨(R u52 Z1832 52),(R Z6806 u68 68),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7495,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z454,(R (R Z4571 u42 42) u106 106),Z454,Z454⟩,⟨(R u84 Z1219 84),(R (R Z5763 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2204,Z6920,Z2204,Z2204⟩,⟨(R u126 Z3304 126),(R Z7718 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z663,(R (R (R Z4862 u42 42) u76 76) u106 106),Z663,Z663⟩,⟨(R u84 Z1431 84),Z6074,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 Z2487 111),Z7076,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R Z5376 u42 42) u106 106),Z895,Z895⟩,⟨(R u102 Z1739 102),(R Z6732 u68 68),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 Z2803 126),Z7314,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4308,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5594,Z1103,Z1103⟩,⟨Z1897,(R Z6828 u68 68),Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7547 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z503,Z4636,Z503,Z503⟩,⟨(R u121 Z1271 121),(R (R Z5783 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z6959,Z2247,Z2247⟩,⟨Z3351,(R (R Z7759 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z705,(R Z4901 u76 76),Z705,Z705⟩,⟨(R u126 Z1546 126),Z6182,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z7122,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3996 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z5466 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z6752 u68 68),Z1782,Z1782⟩,⟨(R Z2849 u63 63),(R Z7378 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4376 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5639,Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z6857 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7596 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z551,Z4716,Z551,Z551⟩,⟨Z1340,Z5840,Z1340,Z1340⟩,⟨(R (R Z2291 u76 76) u106 106),Z7016,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3390⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5017 u42 42) u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u127 Z1597 127),(R Z6330 u104 104),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u52 Z2616 52),Z7174,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5500,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1816,(R Z6780 u68 68),Z1816,Z1816⟩,⟨(R u127 Z2868 127),Z7454,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4492,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5690,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z6888,Z2048,Z2048⟩,⟨(R u126 Z3206 126),Z7653,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z623,(R (R (R (R Z4816 u42 42) u76 76) u93 93) u106 106),Z623,Z623⟩,⟨Z1378,(R Z5974 u68 68),Z1378,Z1378⟩,⟨(R u111 Z2432 111),Z7049,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3471⟩,⟨⟨Z800,(R (R (R Z5225 u42 42) u93 93) u106 106),Z800,Z800⟩,⟨Z1642,Z6478,Z1642,Z1642⟩,⟨(R Z2663 u116 116),(R Z7217 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5334 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z6686 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7278 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),Z4264,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1072,(R Z5567 u93 93),Z1072,Z1072⟩,⟨Z1836,(R Z6811 u68 68),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,(R (R Z4579 u42 42) u106 106),Z472,Z472⟩,⟨Z1223,(R (R Z5768 u42 42) u106 106),Z1223,Z1223⟩,⟨Z2219,Z6926,Z2219,Z2219⟩,⟨Z3318,(R Z7737 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R (R Z4866 u42 42) u76 76) u106 106),Z680,Z680⟩,⟨(R Z1443 u76 76),Z6114,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2507,Z7089,Z2507,Z2507⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u84 Z902 84),(R (R Z5380 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1751 102),(R Z6736 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7326,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4330 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,(R (R Z5609 u42 42) u106 106),Z1112,Z1112⟩,⟨(R u102 Z1905 102),(R (R Z6834 u68 68) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4668,Z518,Z518⟩,⟨Z1288,Z5802,Z1288,Z1288⟩,⟨Z2251,Z6971,Z2251,Z2251⟩,⟨Z3357,(R Z7777 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4956 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,Z6198,Z1556,Z1556⟩,⟨Z2560,(R (R Z7132 u28 28) u104 104),Z2560,Z2560⟩,Z3594⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4014 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z945 84),(R (R Z5470 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R Z6757 u68 68),Z1790,Z1790⟩,⟨(R u127 Z2853 127),Z7405,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4404 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6863 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7612,Z3071,Z3071⟩⟩,⟨⟨Z559,(R (R Z4737 u76 76) u93 93),Z559,Z559⟩,⟨(R Z1363 u28 28),Z5850,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,Z3425⟩,⟨⟨Z774,Z5036,Z774,Z774⟩,⟨Z1614,(R Z6362 u28 28),Z1614,Z1614⟩,⟨(R u52 Z2623 52),Z7190,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4086,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5515 u93 93),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1820,(R Z6786 u68 68),Z1820,Z1820⟩,⟨(R u52 Z2884 52),(R Z7463 u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5698,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u38 38),Z6892,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3246 127),(R Z7668 u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4828 u42 42) u76 76) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1388,(R (R Z5990 u28 28) u68 68),Z1388,Z1388⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7057,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3491⟩,⟨⟨(R Z807 u76 76),Z5253,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1649,Z6510,Z1649,Z1649⟩,⟨(R u52 Z2668 52),(R Z7222 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z5342 u42 42) u106 106),Z873,Z873⟩,⟨(R u65 Z1701 65),(R Z6719 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,Z7295,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),Z4278,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5575 u93 93),Z1076,Z1076⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6817 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2952 121),Z7516,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4594,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1227 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 Z2226 111),Z6937,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4884 u76 76),Z690,Z690⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6130 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z7103,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z6740 u68 68),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7337,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,(R (R Z5613 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u102 Z1960 102),(R (R Z6842 u28 28) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4684,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1322,Z5808,Z1322,Z1322⟩,⟨Z2261,Z6978,Z2261,Z2261⟩,⟨Z3375,Z7799,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),Z4985,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1565,Z6270,Z1565,Z1565⟩,⟨Z2596,(R Z7147 u104 104),Z2596,Z2596⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z5483,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,(R Z6763 u68 68),Z1797,Z1797⟩,⟨Z2858,Z7416,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4432 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5665 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z6869 u68 68) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u116 116),Z7622,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4746 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1368,Z5858,Z1368,Z1368⟩,⟨(R u111 Z2334 111),Z7040,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3437⟩,⟨⟨Z780,Z5045,Z780,Z780⟩,⟨Z1633,(R Z6410 u28 28),Z1633,Z1633⟩,⟨Z2655,Z7196,Z2655,Z2655⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5529 u93 93),Z1032,Z1032⟩,⟨(R u52 Z1824 52),(R Z6793 u68 68),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7470,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4560 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R (R Z5753 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2099 57),(R Z6896 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7677,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4839 u42 42) u76 76) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1392,(R Z6006 u68 68),Z1392,Z1392⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7062,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3503⟩,⟨⟨Z811,(R (R Z5271 u42 42) u106 106),Z811,Z811⟩,⟨Z1653,(R Z6542 u28 28),Z1653,Z1653⟩,⟨(R u52 Z2674 52),Z7239,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5279,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z6602,Z1658,Z1658⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7259,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z268,Z4204,Z268,Z268⟩,⟨Z1046,(R (R (R Z5547 u42 42) u93 93) u106 106),Z1046,Z1046⟩,⟨Z1829,(R Z6800 u68 68),Z1829,Z1829⟩,⟨(R (R Z2927 u104 104) u116 116),Z7489,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z441,(R (R Z4567 u42 42) u106 106),Z441,Z441⟩,⟨Z1212,(R (R Z5759 u42 42) u106 106),Z1212,Z1212⟩,⟨(R Z2131 u106 106),Z6911,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3301 126),Z7706,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,(R (R (R Z4859 u42 42) u76 76) u106 106),Z657,Z657⟩,⟨(R u84 Z1425 84),Z6046,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2472,(R Z7072 u28 28),Z2472,Z2472⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z5360,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),(R (R Z6726 u68 68) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2770 u125 125),Z7303,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4300,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1097 u30 30),Z5589,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1871,(R Z6822 u68 68),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7540,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z497,Z4614,Z497,Z497⟩,⟨(R u57 Z1248 57),(R (R Z5779 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2234 111),Z6950,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3337,(R (R Z7754 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u110 110),(R Z4895 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),Z6170,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z7114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5433 u42 42) u106 106),Z917,Z917⟩,⟨Z1773,(R Z6748 u68 68),Z1773,Z1773⟩,⟨Z2832,Z7364,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),Z4360,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,Z5632,Z1126,Z1126⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6850 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3048 121),(R Z7591 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4700,Z547,Z547⟩,⟨Z1337,Z5830,Z1337,Z1337⟩,⟨Z2285,(R Z6995 u28 28),Z2285,Z2285⟩,⟨Z3385,(R Z7823 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5014 u42 42) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u127 Z1586 127),(R Z6310 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2611,Z7159,Z2611,Z2611⟩,Z3615⟩⟩,⟨⟨⟨Z156,(R Z4042 u76 76),Z156,Z156⟩,⟨(R u84 Z998 84),Z5494,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,(R Z6770 u68 68),Z1813,Z1813⟩,⟨Z2864,Z7438,Z2864,Z2864⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4476 u42 42) u106 106),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u71 Z1163 71),(R (R Z5670 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6885,Z2036,Z2036⟩,⟨(R u126 Z3201 126),Z7642,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,(R (R (R Z4789 u42 42) u76 76) u106 106),Z615,Z615⟩,⟨Z1374,(R Z5958 u68 68),Z1374,Z1374⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7046,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3447⟩,⟨⟨Z794,Z5202,Z794,Z794⟩,⟨Z1639,Z6450,Z1639,Z1639⟩,⟨(R Z2660 u116 116),Z7203,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5317 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6650,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7272,Z2735,Z2735⟩⟩,⟨⟨Z287,Z4246,Z287,Z287⟩,⟨Z1056,(R Z5560 u93 93),Z1056,Z1056⟩,⟨Z1833,(R (R Z6808 u28 28) u68 68),Z1833,Z1833⟩,⟨(R u57 Z2939 57),Z7501,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,(R (R Z4576 u42 42) u106 106),Z461,Z461⟩,⟨(R u84 Z1220 84),(R (R Z5764 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u47 47),Z6921,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3305 126),Z7719,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1433,(R Z6082 u104 104),Z1433,Z1433⟩,⟨(R u111 Z2490 111),(R Z7077 u104 104),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5377 u42 42) u106 106),Z897,Z897⟩,⟨Z1741,(R Z6733 u68 68),Z1741,Z1741⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7320,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4316 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5595,Z1105,Z1105⟩,⟨(R u102 Z1900 102),(R Z6830 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7552 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z514,Z4644,Z514,Z514⟩,⟨(R u121 Z1276 121),(R (R Z5784 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6961 u28 28),Z2248,Z2248⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4927 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u93 93),Z6186,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2550 121),(R Z7129 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R (R Z5467 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R Z6753 u68 68),Z1787,Z1787⟩,⟨(R Z2850 u63 63),(R Z7383 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5640,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R (R Z6858 u68 68) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),Z7598,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z553,Z4722,Z553,Z553⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7017 u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3413⟩,⟨⟨Z758,(R (R Z5018 u42 42) u106 106),Z758,Z758⟩,⟨(R u127 Z1598 127),Z6350,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u52 Z2619 52),Z7176,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3633⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4068 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5501,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1817,(R Z6781 u68 68),Z1817,Z1817⟩,⟨(R u127 Z2869 127),Z7455,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4496,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5693,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u38 38),Z6889,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3208 126),Z7654,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R (R Z4819 u76 76) u93 93),Z625,Z625⟩,⟨Z1379,(R Z5978 u68 68),Z1379,Z1379⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7053,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3472⟩,⟨⟨Z804,(R (R Z5237 u42 42) u106 106),Z804,Z804⟩,⟨Z1643,(R Z6494 u28 28),Z1643,Z1643⟩,⟨(R Z2664 u116 116),Z7218,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5335 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z6713 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2748,Z7279,Z2748,Z2748⟩⟩,⟨⟨(R u102 Z292 102),Z4268,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1073 u93 93),(R Z5569 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u52 Z1837 52),(R Z6812 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z483,(R (R Z4580 u42 42) u106 106),Z483,Z483⟩,⟨Z1224,(R (R Z5769 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u111 Z2220 111),Z6928,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3319,(R Z7741 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z4870 u76 76),Z683,Z683⟩,⟨Z1459,Z6118,Z1459,Z1459⟩,⟨(R u57 Z2509 57),Z7095,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5391,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,(R Z6737 u68 68),Z1754,Z1754⟩,⟨(R u126 Z2813 126),Z7332,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4332 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5610 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1923,(R Z6838 u68 68),Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z7569,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5803,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2252,Z6973,Z2252,Z2252⟩,⟨Z3359,(R Z7782 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨(R u52 Z2564 52),(R Z7133 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3596⟩⟩,⟨⟨⟨Z88,(R Z4020 u76 76),Z88,Z88⟩,⟨(R u84 Z947 84),(R (R Z5471 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6758 u68 68),Z1791,Z1791⟩,⟨Z2854,Z7407,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5650,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z6864 u68 68) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7613 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4738 u76 76),Z561,Z561⟩,⟨(R Z1364 u28 28),Z5853,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2304 46),Z7037,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3427⟩,⟨⟨Z775,Z5037,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7192 u28 28),Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4088,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5518 u93 93),Z1023,Z1023⟩,⟨(R u52 Z1821 52),(R Z6787 u68 68),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2885 52),Z7464,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4554 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5699,Z1182,Z1182⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7672,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨Z647,(R Z4832 u76 76),Z647,Z647⟩,⟨Z1389,(R Z5994 u68 68),Z1389,Z1389⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z7058 u28 28),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3498⟩,⟨⟨Z808,Z5255,Z808,Z808⟩,⟨Z1650,(R Z6514 u104 104),Z1650,Z1650⟩,⟨(R u52 Z2669 52),Z7227,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5346,Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z6720 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,Z7296,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),Z4280,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5578 u93 93),Z1077,Z1077⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6818 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4600,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1232,(R (R Z5774 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u111 Z2228 111),Z6939,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3325,(R Z7748 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z692,(R Z4886 u76 76),Z692,Z692⟩,⟨(R (R Z1470 u30 30) u61 61),Z6134,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z7107,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z5409,Z907,Z907⟩,⟨Z1766,(R Z6741 u68 68),Z1766,Z1766⟩,⟨Z2825,Z7344,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,(R (R Z5614 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u102 Z1969 102),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3034 57),Z7582,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4686,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1325,Z5809,Z1325,Z1325⟩,⟨Z2262,Z6981,Z2262,Z2262⟩,⟨Z3376,(R Z7803 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),Z4986,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z6294,Z1574,Z1574⟩,⟨Z2605,Z7152,Z2605,Z2605⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4032 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5485,Z958,Z958⟩,⟨Z1799,(R Z6764 u68 68),Z1799,Z1799⟩,⟨(R u127 Z2859 127),Z7417,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4434,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5666 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6870 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R Z3119 u116 116),Z7634,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z599,(R Z4748 u76 76),Z599,Z599⟩,⟨Z1369,Z5860,Z1369,Z1369⟩,⟨(R u111 Z2336 111),Z7041,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3441⟩,⟨⟨Z782,Z5048,Z782,Z782⟩,⟨Z1634,Z6422,Z1634,Z1634⟩,⟨Z2656,(R Z7197 u104 104),Z2656,Z2656⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1034,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1034,Z1034⟩,⟨Z1825,(R Z6794 u68 68),Z1825,Z1825⟩,⟨Z2908,(R Z7474 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4562 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R (R Z5754 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2123 121),Z6897,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7684,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z652,(R Z4840 u76 76),Z652,Z652⟩,⟨Z1393,(R (R Z6010 u68 68) u104 104),Z1393,Z1393⟩,⟨(R u111 Z2449 111),Z7064,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R (R Z5272 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,(R Z6546 u28 28),Z1654,Z1654⟩,⟨(R u52 Z2677 52),Z7242,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33294 ok33294)
