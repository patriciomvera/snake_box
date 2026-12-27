import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s42462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7305631311597431685142) (lf 90117)) (node (lf 2885984291) (lf 126450683117579) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 837768493448773684) (lf 6778626117) (lf 6778626117)) (node (lf 1144036915530088654) (lf 1035951067651424352) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 352267) (lf 3187075) (lf 882796790993518630) (lf 352267)) (node (lf 2751766537) (lf 8486466129995403804700) (lf 2751766537) (lf 2751766537)) (node (lf 8043708269824413548682) (lf 7896071254737473241142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 1103509462121775126) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 1080958477897957420) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 3557187619) (lf 864783495485456424) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 1080966172667314234) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1103509465343000646) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 963875882702389312) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 7527136367765052981292) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 9371954907919625748556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3473749) (lf 7674701301061115166742) (lf 1138823)) (node (lf 29140078370853) (lf 139647037456504) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 8265060178308352278580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890961569) (lf 1103463281693196296) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552868493) (lf 810733703893778460) (lf 8560289140584953397286) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1144000075715772444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8855392018564662329398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957033582760) (lf 134700912721952) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10537312403) (lf 981883683873701940) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 8486466136592473571368) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 9371864829330008408128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 7231790284410349322248) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1144019867529101376) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856891438) (lf 918828890037256236) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 122610379350171) (lf 981901275053113428) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 7010456379322219577356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7969849208440028119066) (lf 1409392645)) (node (lf 810740302977712260) (lf 8264916049926136627228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436399625) (lf 8486466143189543338036) (lf 5436399625) (lf 5436399625)) (node (lf 7047258181) (lf 1103463281961631756) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723245044590002182) (lf 810740300963545128) (lf 999917870841004080) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 7896017203845363302440) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1035927976699265078) (lf 14027448519) (lf 14027448519)) (node (lf 1639371843725525036) (lf 1103492970520854566) (lf 1639371843725525036) (lf 1639371843725525036))) (node (node (lf 7822230220957683957892) (lf 864791188308672523) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1080956277599633448) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 981890278594658368) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990879889489035404) (lf 116557293060180) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1144019871287689390) (lf 8855419034664868462636) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101304989) (lf 981902374564741206) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 8560226075896518934540) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3309935) (lf 8560172043696106668064) (lf 73735)) (node (lf 8486285992611741450374) (lf 819740902141902876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098593296392) (lf 1144013269855141940) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 128108608643271) (lf 1103472078591655956) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473609) (lf 1080956277062172683) (lf 891820485741428804) (lf 3288473609)) (node (lf 4228243495) (lf 8855256902879259574312) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 864793391090106426) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974504) (lf 134705744511024) (lf 1974504) (lf 1974504))) (node (node (lf 14563942551) (lf 1144014369970962486) (lf 14563942551) (lf 14563942551)) (node (lf 8120623145) (lf 7527091331768779194412) (lf 8120623145) (lf 8120623145)) (node (lf 135804653068439) (lf 8486457149184428113996) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 117657073287254) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1144008871808794668) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 8486511200076538052698) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 7305658333195195957270) (lf 155659)) (node (lf 11476967587) (lf 8053882887) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 7822284277342989189172) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 1144037459111116896) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3383707) (lf 7231979452087373643814) (lf 1400971)) (node (lf 57727649128457) (lf 1008892085149630492) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 8486367065097252634678) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274537) (lf 1103492969715548186) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403111059) (lf 819754091852234759) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8265060171711282511912) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 9371981919621785370682) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 134703731294282) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 1008911876090232843) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 8265006130714777223212) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384981) (lf 1144026463994675276) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 666609713886167052) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3408215) (lf 7969885235038023893014) (lf 1204363)) (node (lf 55528894275589) (lf 6715371533333206204444) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 918833288083767348) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 1103473177297993736) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112711552966797) (lf 954848891969896476) (lf 8560262121186212380714) (lf 112711552966797)) (node (lf 11745468587) (lf 7527046293573482151976) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 963870382527004726) (lf 1695823) (lf 1695823)) (node (lf 15235375275) (lf 1103489671851704356) (lf 15235375275) (lf 15235375275))) (node (node (lf 117108525670547) (lf 98965375451188) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 981877084455125032) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 954868680830386240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 6124994647185017716744) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279038238836817932) (lf 112159514984524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405495) (lf 8855392013067104190508) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 1035944469373681748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 7010483400919983849484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 8191246166121964421146) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 6715425576528734748700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352517) (lf 8265123228703135580212) (lf 5973352517) (lf 5973352517)) (node (lf 1892455) (lf 1103472078054785036) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 864783496492089384) (lf 7305793463174249873470) (lf 1695889)) (node (lf 11611226276) (lf 8486313014205142695976) (lf 11611226276) (lf 11611226276)) (node (lf 14966972615) (lf 8855473083357955145782) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 134701315375142) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044238822162438) (lf 963870384875814966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 1008911877701107776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310257855) (lf 8560036922513145774088) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375612447) (lf 116557293224020) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 8855446056262632734764) (lf 4362592305) (lf 4362592305)) (node (lf 8265136760400524181660) (lf 1008923972329013334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260721) (lf 7305586274501646270484) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122439) (lf 3391859) (lf 8191327234213792120864) (lf 1122439)) (node (lf 1384489) (lf 7896071240443822080028) (lf 1384489) (lf 1384489)) (node (lf 12175202411205714526218) (lf 1080962874669400116) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 1103492969312894996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 1144006673389568040) (lf 8191327254005001420868) (lf 5436219409)) (node (lf 12819226795) (lf 8264979106917989695528) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 8265060181606887161914) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 1103509464806129726) (lf 974947) (lf 974947))) (node (node (lf 14563844233) (lf 1008908580172857402) (lf 14563844233) (lf 14563844233)) (node (lf 8120705065) (lf 8264961094718503436332) (lf 8120705065) (lf 8120705065)) (node (lf 9076798002144061571222) (lf 963882477154910284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 119855828107354) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 7822239241346715402292) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 119854821310554) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522875) (lf 8191246162823429537812) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 8191102048734865047574) (lf 548883)) (node (lf 12013854883) (lf 1080990361923141643) (lf 12013854883) (lf 12013854883)) (node (lf 112163408068740) (lf 864790091213045812) (lf 112163408068740) (lf 112163408068740)) (node (lf 1585320401457250336) (lf 131949449314404) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 24740957888517) (lf 3539327) (lf 7969849215037097885734) (lf 24740957888517)) (node (lf 128104447402121) (lf 1035913683048103964) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167947789) (lf 8265060179407863906358) (lf 5167947789) (lf 5167947789)) (node (lf 66527500738601) (lf 134700912214048) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 864790093561856052) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9371864816135868874792) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7822338327135587500096) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1103503968992739416) (lf 2023543) (lf 2023543))) (node (node (lf 837755303000948874) (lf 105562445217856) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356244535) (lf 864785694508711980) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 1080976068808933452) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8560262110191096102934) (lf 1597587)) (node (lf 99517145063587) (lf 756690506016423964) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575865442438) (lf 954862083760619572) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859683) (lf 1103489669972656136) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 85770967482396) (lf 936856480001851440) (lf 7527046286980775231620)) (node (lf 12550791339) (lf 8264916056523206393896) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 9371909859828724056118) (lf 7449747535) (lf 7449747535)) (node (lf 15168258218) (lf 1103500666968145956) (lf 15168258218) (lf 15168258218))) (node (node (lf 14295474325) (lf 1080962875944468532) (lf 14295474325) (lf 14295474325)) (node (lf 3691405335) (lf 8855446054063609479208) (lf 3691405335) (lf 3691405335)) (node (lf 9003002018649834291348) (lf 9371900858127027437632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 7674539163777948139528) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 112159246712908) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117047) (lf 8265105209906579554348) (lf 140200686117047) (lf 140200686117047)) (node (lf 990912328639266970) (lf 8855473099850629562452) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 8560054939110678544396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 8560289133987883630618) (lf 10000375941)) (node (lf 100616656707747) (lf 810733701544968220) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973254153) (lf 9371927873127721943092) (lf 5973254153) (lf 5973254153)) (node (lf 57731273252903) (lf 1103489670241091596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 954855489039663144) (lf 7674737351848366751806) (lf 1695879)) (node (lf 1433647) (lf 6863008542915004121128) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 9372026953419035902006) (lf 6510223437) (lf 6510223437)) (node (lf 13503584176538181550126) (lf 1103496269324222506) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 100062269456395) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 8043591158634331406380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653084887) (lf 105561170149440) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114579134) (lf 972852292208689160) (lf 17114579134) (lf 17114579134))) (node (node (lf 4228112407) (lf 981902375571374166) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 1080958476085919788) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 1144031961552814166) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 7010483405318030360596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8560054952304818077732) (lf 1122313)) (node (lf 3288670247) (lf 9371810766343270563868) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 7822257256844736544822) (lf 120410416455883) (lf 120410416455883)) (node (lf 1044962122311188646) (lf 134700107415572) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10805715081) (lf 918828887084204039) (lf 7969930297422576746566) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 7527136365566029725736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670224) (lf 9371864826031473524794) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 1103500669115629636) (lf 811059) (lf 811059))) (node (node (lf 118757994446996) (lf 1144016568994218042) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638576115739) (lf 9371765739143089799212) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 981896875664425036) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 1035951068658057312) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 819754094939258932) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 1080983765390327898) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 5903651740395191353366) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 891795194289455126) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 9372026979807314968678) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 126452897726475) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 8855473069064303984668) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 918834387595395126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161833) (lf 1103492970118201376) (lf 7584161833) (lf 7584161833))) (node (node (lf 46732801187861) (lf 918833289358835764) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 918839883811356736) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 134705073471582) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 105561169854471) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 8265060173910305767468) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224209946) (lf 963886875201421396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3162463) (lf 7305631313796454940698) (lf 872488965)) (node (lf 99517145063557) (lf 6715389547731715719196) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047012421) (lf 9371900851529957670964) (lf 7047012421) (lf 7047012421)) (node (lf 15504007331) (lf 1103500665089097736) (lf 15504007331) (lf 15504007331))) (node (node (lf 253963) (lf 85770967646236) (lf 999907975236206640) (lf 253963)) (node (lf 26941055131685) (lf 6715425583125804515368) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1008906378800791606) (lf 6375989319) (lf 6375989319)) (node (lf 925741) (lf 134701314867238) (lf 925741) (lf 925741))) (node (node (lf 99516339626117) (lf 1144013270459334708) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 92367030616104) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 8486466149786613104704) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 6125057697579801018376) (lf 2007261) (lf 2007261))) (node (node (lf 720662262378037388) (lf 963886877818667092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 963864886311043116) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 1144030862041350228) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 7969876222341210996748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 7969849211738563002400) (lf 13221666949)) (node (lf 127005875314855) (lf 7527091322972686172188) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 9371954894725486215220) (lf 7047094281) (lf 7047094281)) (node (lf 108203214782563847118798918) (lf 1103500665357533196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 92368037249064) (lf 8560262132181328658494) (lf 1140957193)) (node (lf 7449485359) (lf 7896026211044618059816) (lf 7449485359) (lf 7449485359)) (node (lf 6510223377) (lf 7896071256936496496698) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913457) (lf 134703730999344) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805764245) (lf 1080963975187660854) (lf 10805764245) (lf 10805764245)) (node (lf 3691421737) (lf 810742498980167724) (lf 3691421737) (lf 3691421737)) (node (lf 122609976631495) (lf 1080969471739166784) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 7674701293364533772296) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793629) (lf 1035945571099918422) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953567392) (lf 1035922480349102124) (lf 12953567392) (lf 12953567392)) (node (lf 69825364418639) (lf 1080981566367072342) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211577) (lf 7674593213570546450452) (lf 3211577) (lf 3211577)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 8560226089090658467876) (lf 756683911430455428)) (node (lf 7046766631) (lf 918820093944234012) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 8855274924974350483510) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 1103490770423824406) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 963864887317676076) (lf 8560262136579375169606) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 8265006128515753967656) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 9371909862027747311674) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1103492972668338246) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 918839886428602432) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 837764095402262572) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510288983) (lf 1008918473428697164) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 972852293685411848) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 123153356161035) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 9371765743541136310324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708973774) (lf 1080987063388242016) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3547567) (lf 693636813369327638) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 720658411133599766) (lf 155653)) (node (lf 2886000675) (lf 131948912345095) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 8855274923874838855732) (lf 6778691653) (lf 6778691653)) (node (lf 1843297) (lf 9371981940512506298464) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3219847) (lf 936839987327270950) (lf 614411)) (node (lf 7046766629) (lf 963856090218020892) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 8043645207327418089526) (lf 1679437) (lf 1679437)) (node (lf 7584161895) (lf 1103469879971020826) (lf 7584161895) (lf 7584161895))) (node (node (lf 10403094675) (lf 94567060668460) (lf 972891876104011856) (lf 10403094675)) (node (lf 3959873587) (lf 9371810772940340330536) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 102262635266106) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 134703462858822) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 981890280943468608) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 7822284272944942678060) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 1035940071327170636) (lf 8120901717) (lf 8120901717)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3490133) (lf 7969849206241004863510) (lf 1204359)) (node (lf 55528357437477) (lf 139646433427467) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393151171) (lf 918833286741590068) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890896033) (lf 1103464381204840456) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95118293049477) (lf 819740903148535836) (lf 1044928579018031146) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 6641602578033813061672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989769868) (lf 954863184614424630) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638249640) (lf 1103473179177041956) (lf 15638249640) (lf 15638249640))) (node (node (lf 12147925139) (lf 1008905281637974068) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 8855401018067335692328) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522401300) (lf 7896161332227578953792) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 1008918476045942860) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 9371864818334892130348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 121510733373595) (lf 1008922871475208276) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 8560145018799807512602) (lf 2483134469)) (node (lf 810742502000967812) (lf 774704904525938716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047159879) (lf 8855401024664405458996) (lf 7047159879) (lf 7047159879)) (node (lf 57731139018789) (lf 1103464381473275916) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 810740301231980584) (lf 1044953867785797680) (lf 1187979)) (node (lf 3020201997) (lf 8043591156435308150824) (lf 3020201997) (lf 3020201997)) (node (lf 14966989007) (lf 1080963973644058678) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 1103496269055787046) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 864791193341919286) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1144006672785539112) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 981890279936835648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 7674593206973476683784) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846491) (lf 1035944471588290644) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287656622) (lf 981879284820557868) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832804045) (lf 1008923970986836054) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 8191327223218675843084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3342703) (lf 7674737335355692335136) (lf 188423)) (node (lf 8486322021408760414342) (lf 7527109337371195686940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098593280008) (lf 8855473082258443518004) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 128108608643239) (lf 134700106907668) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5435957257) (lf 92368037412904) (lf 7969930296323065118788) (lf 5435957257)) (node (lf 7449468967) (lf 819747499211669544) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 7822338323837052616762) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974480) (lf 16442572848) (lf 1974480) (lf 1974480))) (node (node (lf 14563860617) (lf 864793392096739386) (lf 14563860617) (lf 14563860617)) (node (lf 4362510377) (lf 7822239236948668891180) (lf 4362510377) (lf 4362510377)) (node (lf 135804116066455) (lf 8855392030659290234956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225552) (lf 1144031962157006934) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644342851) (lf 6863008549512073887796) (lf 6644342851) (lf 6644342851)) (node (lf 105785658223678075989245982) (lf 8855446081551400173658) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 7453232285785140805654) (lf 286731)) (node (lf 12013838499) (lf 9060679780) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 7896071253637961613364) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 1080990361923141732) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1663115) (lf 3408255) (lf 7305766428382346068006) (lf 1663115)) (node (lf 7046766601) (lf 8486511165991677591580) (lf 7046766601) (lf 7046766601)) (node (lf 5167996997) (lf 8855301946572114755638) (lf 5167996997) (lf 5167996997)) (node (lf 66528037642341) (lf 1103500666297057306) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 819754097288069172) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 918826689671823400) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1080966173204283450) (lf 14430134467) (lf 14430134467)) (node (lf 1108019663920054450) (lf 1103500669920936016) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 105559827677191) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 864785693166534700) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 8855473095452583051340) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3424599) (lf 8191246163922941165590) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7084306414808068325404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 9371864822732938641460) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714698912) (lf 1103475376321282056) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 891817184522125360) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 7822194198753371848744) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8486466144289054965814) (lf 5436465227) (lf 5436465227)) (node (lf 1851594) (lf 1103490771363348516) (lf 1851594) (lf 1851594))) (node (node (lf 117110136283283) (lf 1035926879402246196) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 8855419032465845207080) (lf 134152566636692) (lf 134152566636692)) (node (lf 9003002018649834406036) (lf 8486457142587358347328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 7010438362724686807048) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279039888305586188) (lf 1035940071326973963) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405487) (lf 954857687056285740) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 1080980466318475348) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227941) (lf 7305631306099873546252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 8560226083593100328986) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 7084360458003596869660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094341) (lf 981883681524891700) (lf 7047094341) (lf 7047094341)) (node (lf 57731273482311) (lf 1103473177566429196) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433739) (lf 864783491727163403) (lf 7674728344649111994430) (lf 1433739)) (node (lf 11611226252) (lf 8855247895680004816936) (lf 11611226252) (lf 11611226252)) (node (lf 1712209) (lf 1035927977907241014) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 134701583302698) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256777044239291965446) (lf 981884783385329718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855784546461073558) (lf 7527082324569524437036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610110882003) (lf 9371954901322555981888) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114775774) (lf 882780298319101960) (lf 17114775774) (lf 17114775774))) (node (node (lf 2080595991) (lf 116556286296075) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 1008900882584829996) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 1035945568885309526) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7010456383720266088468) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3424627) (lf 8560262115688654241824) (lf 1237127)) (node (lf 26940786663461) (lf 864776897073512476) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500821782538) (lf 9372026952319524274228) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805189808295) (lf 1103496267847827476) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940489) (lf 1144006672784883723) (lf 8560262135479863541828) (lf 9731940489)) (node (lf 12819226791) (lf 837761896379007016) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 918836585276473402) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974931) (lf 1103490773510832196) (lf 974931) (lf 974931))) (node (node (lf 14563942537) (lf 1035930175722176523) (lf 14563942537) (lf 14563942537)) (node (lf 1405158271735988264) (lf 819749696892747820) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 9076770979996205891734) (lf 8855401037858544992332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 8191246156226359771144) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 119854821228555) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 7896026217641687826484) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1144034160576069722) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162431) (lf 8560181044298291658772) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 8560036930209727168534) (lf 548899)) (node (lf 15235080355) (lf 126452897874022) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 8486367063997741006900) (lf 116561454579844) (lf 116561454579844)) (node (lf 12986944728738332016672) (lf 1144046255204073572) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 42334217805837) (lf 98965106622475) (lf 8560145025396877279270) (lf 42334217805837)) (node (lf 128104447385737) (lf 1080949679992897564) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 918834386253217846) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258153) (lf 1103486373048336416) (lf 7047258153) (lf 7047258153))) (node (node (lf 7748434236364146507923) (lf 864790088797028363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 7896161319033439420456) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 7896125303430559924288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 1103509466550960216) (lf 8523817079) (lf 8523817079))) (node (node (lf 981870491076804746) (lf 1035933476472012864) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 9371810775139363586092) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 9372026965513663807564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3440987) (lf 999881588031078422) (lf 1597603)) (node (lf 99517413499043) (lf 8855193845887406506012) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 8486457135990288580660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 1103490769484300296) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 1035913685262712860) (lf 972885277557686320) (lf 253969)) (node (lf 12550758563) (lf 774711501595705384) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 981884781036519478) (lf 5302214727) (lf 5302214727)) (node (lf 15168258218) (lf 1103503965503078436) (lf 15168258218) (lf 15168258218))) (node (node (lf 12147925125) (lf 98965107179572) (lf 12147925125) (lf 12147925125)) (node (lf 4228309031) (lf 1008898683561574440) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 8043744292016778559552) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 7231844327605877866504) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88521223348365) (lf 112158239719435) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 963864884968865836) (lf 140200686117039) (lf 140200686117039)) (node (lf 999919527894007962) (lf 1035944470581657684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 1044912086343614476) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 891800691847594016) (lf 11074117765)) (node (lf 127004935774371) (lf 8855247889082935050268) (lf 127004935774371) (lf 127004935774371)) (node (lf 7046995977) (lf 1008905279289163828) (lf 7046995977) (lf 7046995977)) (node (lf 61029808365607) (lf 1103490769752735756) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695919) (lf 963862688294420520) (lf 7969885257028256448574) (lf 1695919)) (node (lf 3288719403) (lf 7084369471799921393704) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 1144014369366933558) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 134702925594672) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 100064887078966) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 8264952087519248678956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610110881943) (lf 1144019866924908608) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204243140798) (lf 1044909887320358920) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 12953567392) (lf 94566053871660) (lf 12953567392) (lf 12953567392)) (node (lf 69825498701903) (lf 8855473100950141190230) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 7305631310497920057364) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 1044925280483147812) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 918820092602056732) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 7896044233139708969014) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 1103472078725873686) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 8560226107782356140102) (lf 14026940553)) (node (lf 91882494649641645491191848) (lf 7822284270745919422504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898653840) (lf 954865383637680186) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 1103503967650562116) (lf 679987) (lf 679987))) (node (node (lf 118757323341960) (lf 918839882200645639) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576050203) (lf 7084387488397454164012) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 8855419052257054507084) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 8560226073697495678984) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 1035951066443415563) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 8486322028001467220020) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612375) (lf 9372026973210245202010) (lf 140202699612375) (lf 140202699612375)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7231979443291280621590) (lf 1204357)) (node (lf 1351717) (lf 1144040757645852683) (lf 1351717) (lf 1351717)) (node (lf 5839052867) (lf 7822338320538517733428) (lf 5839052867) (lf 5839052867)) (node (lf 123710025179297) (lf 1144040757646000230) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95117487743109) (lf 756690508365234204) (lf 8191246172719034187814) (lf 95117487743109)) (node (lf 127554691580040) (lf 1035913684256079900) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724033677) (lf 7896161326730020814902) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032745) (lf 1103496268653133856) (lf 8121032745) (lf 8121032745))) (node (node (lf 46732801122309) (lf 954862086109429812) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187621) (lf 954855488033030184) (lf 3557187621) (lf 3557187621)) (node (lf 1531272257522516036) (lf 8486421113790339317824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 134705744560232) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 105562176946240) (lf 1286173) (lf 1286173)) (node (lf 69823216705583) (lf 918828888695078956) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558295504352788506) (lf 8486466160781729382484) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 666609718046916620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 7969714100451206758426) (lf 1409359877)) (node (lf 99517413499013) (lf 6862963500321660567580) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294601) (lf 8043744285419708792884) (lf 4765294601) (lf 4765294601)) (node (lf 1859779) (lf 1103503963624030216) (lf 1859779) (lf 1859779))) (node (node (lf 385055) (lf 85769960259595) (lf 972891874627551280) (lf 385055)) (node (lf 26941055131661) (lf 7084360464600666636328) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8855446061760190873654) (lf 7449731143) (lf 7449731143)) (node (lf 827469) (lf 1103486373450989606) (lf 827469) (lf 827469))) (node (node (lf 117108525670533) (lf 837769595309211702) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1144006672785375272) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 8855401031261475225664) (lf 52232641470535) (lf 52232641470535)) (node (lf 1999068) (lf 738665108900970504) (lf 1999068) (lf 1999068))) (node (node (lf 990879889489084564) (lf 981901276059746388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200551833775) (lf 9371909854331165917228) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853149) (lf 981902373222563926) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 8560172032700990390284) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 8560145022098342395936) (lf 13221798021)) (node (lf 127005875298467) (lf 7896026204447548293148) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159817) (lf 1035926877187637300) (lf 7047159817) (lf 7047159817)) (node (lf 108203214782563847118798886) (lf 1103503963892465676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 1035920282332479528) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 3154468903) (lf 8043600163634562908200) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 8043645209526441345082) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 134704133701680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659209) (lf 100064618807350) (lf 10134659209) (lf 10134659209)) (node (lf 8120623157) (lf 9371756731943835041836) (lf 8120623157) (lf 8120623157)) (node (lf 118211661586583) (lf 9372026958916594040896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 7969849198544423469064) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777233) (lf 1035945568885194763) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581216) (lf 9371981911925203976236) (lf 1581216) (lf 1581216)) (node (lf 69825364418591) (lf 9372026971011221946454) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227961) (lf 8191102047635353419796) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138699) (lf 3473785) (lf 8191327236412815376420) (lf 1138699)) (node (lf 3288670245) (lf 954848890963263516) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 837769594302578742) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 1103492969447112726) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 1008900883591462956) (lf 972886378545872966) (lf 1543675923)) (node (lf 1466419) (lf 864783494143279144) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 8855446063959214129210) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 1103496271203270726) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 954868683179196480) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 8855274919476792344620) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769431) (lf 8486511192379956658252) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 8560289124092278980616) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453062800) (lf 123154631426144) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 123153356193888) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162439) (lf 6125039690877872898070) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7231862349700968775702) (lf 286725)) (node (lf 6644129827) (lf 131948912345099) (lf 6644129827) (lf 6644129827)) (node (lf 5704818693) (lf 837768494790950964) (lf 5704818693) (lf 5704818693)) (node (lf 53332690018385) (lf 1080987063925211232) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 3416479) (lf 972868784883105830) (lf 1155211)) (node (lf 3288670217) (lf 8486484144393913319452) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 8265006136212335362102) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032807) (lf 134700509560858) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 94566053412875) (lf 8560289163674697580624) (lf 12013707411)) (node (lf 12282405043) (lf 7822338313941447966760) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1144016568390025274) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1103500669518282826) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232839) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 7896071249239915102252) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967257) (lf 1080976068271964236) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3539285) (lf 8560145016600784257046) (lf 1335431)) (node (lf 55528894308389) (lf 6346436651858344083484) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 8486421107193269551156) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709622460577) (lf 1103469878763061256) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112710479093893) (lf 864776899690758172) (lf 7305793452179133595690) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 6715389554328785485864) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 9371900852629469298742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957033582760) (lf 134701180649508) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 14295408787) (lf 98965107015732) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751396) (lf 963862687287787560) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510599237781) (lf 8043735284817523802176) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 7674512142180183867400) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 112156897542151) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96114251527134608588390430) (lf 8265096202707324796972) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 8855446078252865290324) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 8560172040397571784730) (lf 2483200005)) (node (lf 810742502202318980) (lf 8855211860285916020764) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973270537) (lf 963869284357554228) (lf 5973270537) (lf 5973270537)) (node (lf 6778560549) (lf 1103466580496564236) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187975) (lf 819747500218302504) (lf 118754638495792) (lf 1187975)) (node (lf 95119232770189) (lf 8264952085320225423400) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 100063612010550) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574799) (lf 1103500667102363686) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256632915856606773254) (lf 918834388602028086) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1008911876358930496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 7969741112153366380552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846487) (lf 1035944469373550603) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196298414) (lf 9371927868729675431980) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14832803997) (lf 8486511197877514797142) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 8560262104693537964044) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3482023) (lf 8191246169420499304480) (lf 319495)) (node (lf 8486322024707362447494) (lf 837755300651417628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 1035926878395613236) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 1103489670777962516) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 92367030124555) (lf 8191291225207982391364) (lf 3288604689)) (node (lf 7449600047) (lf 9371765736944066543656) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 7896125300132025040954) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175136976) (lf 1103489673596534846) (lf 16175136976) (lf 16175136976))) (node (node (lf 10805747849) (lf 954865384644313146) (lf 10805747849) (lf 10805747849)) (node (lf 8120705077) (lf 7896026213243641315372) (lf 8120705077) (lf 8120705077)) (node (lf 9076798002144061571270) (lf 954875279242330188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209168) (lf 1144031961552699403) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 7084369478396991160372) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 1008926171352268890) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 8560172037099036901396) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 7674593214670058078230) (lf 548875)) (node (lf 15235063971) (lf 8053882891) (lf 15235063971) (lf 15235063971)) (node (lf 116561924366530) (lf 8043645206227906461748) (lf 116561924366530) (lf 116561924366530)) (node (lf 1585320401457315920) (lf 126451891093604) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3441023) (lf 7453340380972290916390) (lf 1155085)) (node (lf 92919941079177) (lf 8855446047466539712540) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448837) (lf 864791192066850870) (lf 5436448837) (lf 5436448837)) (node (lf 7584161893) (lf 1103472079396962336) (lf 7584161893) (lf 7584161893))) (node (node (lf 14161207443) (lf 819754091852234763) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8855355982071061905448) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 9372026955618059157562) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 1103509466014089296) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 105562176782400) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 8486367059599694495788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 1035940072535146572) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3490135) (lf 8560226081394077073430) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7527028272577902870556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 7896161325630509187124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1013431976446263456) (lf 134699301601288) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7526974222789667537028) (lf 963856091493089308) (lf 972881979022753840) (lf 7526974222789667537028)) (node (lf 11611234467) (lf 7895981175048344272936) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 8855401025763917086774) (lf 5436465223) (lf 5436465223)) (node (lf 1851562) (lf 1103492970386636836) (lf 1851562) (lf 1851562))) (node (node (lf 10537312389) (lf 1035926877187244043) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 981877085797302312) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 8855392024062220468288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 7305586267904576503816) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 1080976070084001868) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117051) (lf 9371900847131911159852) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253867162) (lf 116556286427220) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 7969714092754625363980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 8191327230915257237530) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 7527082315773431414812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436383241) (lf 8855419039062914973748) (lf 5436383241) (lf 5436383241)) (node (lf 61029942616135) (lf 134699570036748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 864783496760524840) (lf 7969876249829001691198) (lf 1695883)) (node (lf 95119165653132) (lf 810740299956912168) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223439) (lf 9371981917422762115126) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541343790) (lf 1103489672254357546) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161190) (lf 7822230229749414133804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748167) (lf 1035933474257403968) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114775742) (lf 891787497708060680) (lf 17114775742) (lf 17114775742))) (node (node (lf 4228112411) (lf 116557561659476) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 9371954890327439704108) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 1080981565830103126) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 7305604288900155785236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3506547) (lf 747687701318516772) (lf 1368199)) (node (lf 2751782949) (lf 8855301932278463594524) (lf 2751782949) (lf 2751782949)) (node (lf 12175256455500754599946) (lf 1144013269855305780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108013067185963206) (lf 1103500665894404116) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10805715085) (lf 819749699241558060) (lf 972885279034245188) (lf 10805715085)) (node (lf 104465350082726) (lf 8855274917277769089064) (lf 104465350082726) (lf 104465350082726)) (node (lf 1008921229322190992) (lf 8855355991966666555450) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 1103492972534120516) (lf 974899) (lf 974899))) (node (node (lf 87970997764232) (lf 102263642062906) (lf 87970997764232) (lf 87970997764232)) (node (lf 1405189058732671016) (lf 8855256905078282829868) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 9076798002144061472918) (lf 963882478497087564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 8560181037701221892104) (lf 3293449) (lf 3293449))) (node (node (lf 106113677893777) (lf 1144034161180262490) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 8043600170231632674868) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862871) (lf 1035947769116541018) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244351) (lf 8560226080294565445652) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 747680008897871894) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126451891093515) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 8855301945472603127860) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401054597152) (lf 139646433427556) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 80999653353768227677749252) (lf 116557292929035) (lf 7305793449980110340134) (lf 80999653353768227677749252)) (node (lf 92919873962120) (lf 85769960849436) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510062301387) (lf 8486421108292781178934) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121098345) (lf 1103489671583268896) (lf 8121098345) (lf 8121098345))) (node (node (lf 1220629) (lf 864790093830291508) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8265096200508301541416) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 8043699256020504772672) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 134704670818392) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983818403978) (lf 1035933474257109003) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 69823350956087) (lf 7822338316140471222316) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275530) (lf 1144026463994839116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 6125039693076896153626) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 756690507358601244) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399685) (lf 8855392017465150701620) (lf 5436399685) (lf 5436399685)) (node (lf 1892579) (lf 1103492968507588616) (lf 1892579) (lf 1892579))) (node (node (lf 385041) (lf 1035913683047514123) (lf 936857579513495600) (lf 385041)) (node (lf 6862972516324592599178) (lf 774711502937882664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8855419040162426601526) (lf 6375989323) (lf 6375989323)) (node (lf 925797) (lf 1103509463061299236) (lf 925797) (lf 925797))) (node (node (lf 14295408773) (lf 98964099989515) (lf 14295408773) (lf 14295408773)) (node (lf 4228309015) (lf 1035920280117870632) (lf 4228309015) (lf 4228309015)) (node (lf 52232775721031) (lf 8265105220901695832128) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 7305631303900850290696) (lf 8121032793) (lf 8121032793))) (node (node (lf 121506840682645) (lf 112159515148364) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309487) (lf 8486466138791496826924) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305051) (lf 1080980466855444564) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7969849200743446724620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 972865486348222496) (lf 13221601413)) (node (lf 100617059377319) (lf 810733702887145500) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159889) (lf 8855446060660679245876) (lf 7047159889) (lf 7047159889)) (node (lf 56631493189671) (lf 1103492968776024076) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 927837190414745734) (lf 981877086803935272) (lf 7969930293024530235454) (lf 927837190414745734)) (node (lf 3288719399) (lf 7527091329569755938856) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 7527136375461634375738) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210993) (lf 134703328297008) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145171) (lf 1035927978913873974) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 810742497637990444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1035933475465379904) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1008923973604081750) (lf 6375858207) (lf 6375858207)) (node (lf 1581246) (lf 1144008871808630828) (lf 1581246) (lf 1581246)) (node (lf 69825498701855) (lf 1035945570093285462) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 7969714097152671875092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11342520453) (lf 3408249) (lf 7969849213937586257956) (lf 11342520453)) (node (lf 57727649128487) (lf 8486421093999130017820) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410282221763) (lf 8264979114614571089974) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108013067185733798) (lf 134700241125398) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14027071633) (lf 918828891312324652) (lf 936857581526843462) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 7896071247040891846696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 9371900854828492554298) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 1103509465208782916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118757994446984) (lf 918839886160166976) (lf 118757994446984) (lf 118757994446984)) (node (lf 1414164371814629418) (lf 7527109346167288709164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973401685) (lf 981896877006602316) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 1080987064931844192) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 8855256909476329340980) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612367) (lf 1144034160576233562) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440961) (lf 7010456384819777716246) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7305766419586253045782) (lf 1335429)) (node (lf 29140078338083) (lf 131950456012912) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912860231) (lf 7896125296833490157620) (lf 6912860231) (lf 6912860231)) (node (lf 123710025113761) (lf 1144046255204139120) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293082253) (lf 774704900767711239) (lf 8191327237512327004198) (lf 95118293082253)) (node (lf 127554691563656) (lf 9371981903129110954012) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510062301325) (lf 8265096208204882935862) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 1103500666699710496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10182836931262867980292) (lf 963869285364187188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 8265105207707556298792) (lf 3557187605) (lf 3557187605)) (node (lf 1531272257522515988) (lf 8855355995265201438784) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 5460866824533992112136) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 105561169854475) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705567) (lf 8486421102795223040044) (lf 69823216705567) (lf 69823216705567)) (node (lf 12765570287405265141786) (lf 8855401042256591503444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 7305586270103599759372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 720660610156855322) (lf 2483101701)) (node (lf 810742502202319010) (lf 7527046286976412385308) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352519) (lf 8265105214304626065460) (lf 5973352519) (lf 5973352519)) (node (lf 1859747) (lf 1103509461182251016) (lf 1859747) (lf 1859747))) (node (node (lf 647199) (lf 85771236081692) (lf 999913472794427440) (lf 647199)) (node (lf 24741897609229) (lf 7527082322370501181480) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1008906380142968886) (lf 7449862223) (lf 7449862223)) (node (lf 827437) (lf 1103489671985922086) (lf 827437) (lf 827437))) (node (node (lf 117110136348821) (lf 837769595577647158) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 8855473075661373751336) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 963875881427320896) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 747672308155727880) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084556) (lf 1008922873824018516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299327662) (lf 8265123224305089069100) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305045) (lf 8486484176279750525014) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 7969885229540465754124) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3260783) (lf 7305793446681575456800) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 819740900799725596) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593296452) (lf 1080962874132430900) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 108203214755541699262988326) (lf 1103509461450686476) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473613) (lf 1035920280117379083) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 4228243499) (lf 8264961092519480180776) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 8265006138411358617658) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 134704670638128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563860629) (lf 100063611633675) (lf 14563860629) (lf 14563860629)) (node (lf 4362526761) (lf 6863008545114027376684) (lf 4362526761) (lf 4362526761)) (node (lf 135804653068487) (lf 1144019866925072448) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 117656804851798) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 1080958476622889004) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 1144031961552978006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277113) (lf 747678909386244116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106507) (lf 3506553) (lf 8560262117887677497380) (lf 106507)) (node (lf 26940786647049) (lf 8265105201110486532124) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698537163) (lf 7527136373262611120182) (lf 14698537163) (lf 14698537163)) (node (lf 7047274597) (lf 1103496267982045206) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812127763) (lf 94567328940076) (lf 8560289158177139441734) (lf 1812127763)) (node (lf 3691421747) (lf 8486367057400671240232) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1008908579166224442) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 1103500669249847366) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397651) (lf 954868683447631936) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834533905444192282) (lf 837764096744439852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120901719) (lf 8855446073854818779212) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 5704818755) (lf 7527109350565335220276) (lf 5704818755) (lf 5704818755)) (node (lf 1144037465621479630) (lf 1144037459110953056) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211591) (lf 7010483406417541988374) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 7010510428015306260502) (lf 548869)) (node (lf 11208532131) (lf 131950724382820) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 7527136372163099492404) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 9372026976508780085344) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 3359103) (lf 1044926379994775590) (lf 1269899)) (node (lf 7046832169) (lf 981870488727535644) (lf 7046832169) (lf 7046832169)) (node (lf 5436448843) (lf 864791190724673590) (lf 5436448843) (lf 5436448843)) (node (lf 66527500754985) (lf 1103489671180615706) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 94567329103916) (lf 1044953868188581976) (lf 14161191059)) (node (lf 12550840499) (lf 7896125290236420390952) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1035930176930496570) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1103509465611436106) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 1008911878707740736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454618) (lf 8043645201829859950636) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622509781) (lf 112158239916108) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3359063) (lf 855766399954960406) (lf 1597575)) (node (lf 55528894341157) (lf 6641584557038233780252) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 8855355988668131672116) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764496) (lf 1103472077786349576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552835717) (lf 918820094950866972) (lf 8560226092389193351210) (lf 112711552835717)) (node (lf 102816082665643) (lf 7084324435803647606824) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989720716) (lf 8265105215404137693238) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16108036264) (lf 1103486373316771876) (lf 16108036264) (lf 16108036264))) (node (node (lf 99516339626131) (lf 98962757812235) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 9371909852132142661672) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 8559955857719852957704) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279039888305635340) (lf 112156897542155) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251522628260181950494) (lf 954857685714108460) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 1008922872817385556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 6272613637970259607564) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7674737332057157451802) (lf 4630683653)) (node (lf 1368103) (lf 774704905868115996) (lf 1368103) (lf 1368103)) (node (lf 7047012361) (lf 9371909858729212428340) (lf 7047012361) (lf 7047012361)) (node (lf 13134550210374361710628) (lf 1103469879031496716) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433745) (lf 819747494782369803) (lf 1044957166320730160) (lf 1433745)) (node (lf 95119165653132) (lf 810740298614734888) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 1144014369366769718) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291535) (lf 1103509463195516966) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777031044682629126) (lf 954863185621057590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 6862999537914772619308) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 8855446067257749012544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 8191102041038283653128) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228128799) (lf 1035944471856726100) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1008900881242652716) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 8855446079352376918102) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 7231799298206673846292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3359091) (lf 8560226086891635212320) (lf 581639)) (node (lf 8486322024707295297670) (lf 7527136358968959959068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9371981916323250487348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 1103490770289606676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 92368305848360) (lf 8560226106682844512324) (lf 5436088337)) (node (lf 11745452199) (lf 7084387486198430908456) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 8043699252721969889338) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175136976) (lf 1103490773108179006) (lf 16175136976) (lf 16175136976))) (node (node (lf 14563942549) (lf 963872583899070522) (lf 14563942549) (lf 14563942549)) (node (lf 8120606761) (lf 8043600165833586163756) (lf 8120606761) (lf 8120606761)) (node (lf 8191327264458147414166) (lf 8265105227498765598796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 7674737322161552801800) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 1035947767908483083) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 7527091336166825705524) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1080983764853358682) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 7674737328758622568468) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7969741119849947774998) (lf 286739)) (node (lf 11476983971) (lf 9329115236) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 8265006135112823734324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457315872) (lf 1144040757645852772) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 24740957921293) (lf 3506559) (lf 7674701309857208188966) (lf 24740957921293)) (node (lf 128104447402149) (lf 1008892086491807772) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 9371810780636921724982) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032805) (lf 1103473178908606496) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013756563) (lf 837768495797583924) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 918826691014000680) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1144016568390189114) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 134704133947472) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 105559827677195) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 123159866687700) (lf 9371981929517390020684) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3359067) (lf 8191327228716233981974) (lf 1335443)) (node (lf 95119098552483) (lf 7895963154052764991516) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013430876934635680) (lf 1103486371437723656) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7527046280383705464964) (lf 1008892087498440732) (lf 891820483057057840) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 8043555127638289121320) (lf 12550774955) (lf 12550774955)) (node (lf 6376005711) (lf 963870383869182006) (lf 6376005711) (lf 6376005711)) (node (lf 1654954) (lf 1103496268921569316) (lf 1654954) (lf 1654954))) (node (node (lf 12147990677) (lf 1035926879670681652) (lf 12147990677) (lf 12147990677)) (node (lf 3691405351) (lf 1008898682219397160) (lf 3691405351) (lf 3691405351)) (node (lf 9003002017000365523092) (lf 954868682172563520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 112158239719431) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 8043744281021662281772) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253801626) (lf 1144030862041186388) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 8560027917512914272268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 8560262112390119358490) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7896017197248293535772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159877) (lf 981883682867068980) (lf 7047159877) (lf 7047159877)) (node (lf 61029942616103) (lf 1103486371706159116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 918826692020633640) (lf 8560172060188781084734) (lf 1433735)) (node (lf 11611177100) (lf 9371756729744811786280) (lf 11611177100) (lf 11611177100)) (node (lf 62128917192783) (lf 1080963974181027894) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332299202606) (lf 1103490771766001706) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282159251) (lf 100064618643510) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 7896017206044386557996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881991) (lf 1080969471202197568) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204243140798) (lf 936823494652854280) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596059) (lf 1144030862645379156) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 1035922479141126188) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701915) (lf 117655798054998) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 7969687075554907602964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3539315) (lf 7231871364596804927524) (lf 1630343)) (node (lf 22542605918217) (lf 864776898415689756) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 7084387493895012302902) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108013067185963174) (lf 1103509461987557396) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 14026940557) (lf 864785695515344940) (lf 8560289157077627813956) (lf 14026940557)) (node (lf 62126769446957) (lf 837761897721184296) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118928) (lf 918836586618650682) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 1103496271069052996) (lf 811091) (lf 811091))) (node (node (lf 972865490509791368) (lf 102262634921995) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 819749698234925100) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 9371909871923351961676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))) (node (node (lf 123705863938193) (lf 123154362826848) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 8264961099116549947444) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 9371981937213971415130) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277119) (lf 8560262109091584475156) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 882787994900496406) (lf 1106053)) (node (lf 15235113123) (lf 126453166309478) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366468) (lf 864790092555223092) (lf 116561924366468) (lf 116561924366468)) (node (lf 123710025212113) (lf 1080990362460094566) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 123154362793995) (lf 7969876236634862157862) (lf 81000833945388945089052676)) (node (lf 127554691580068) (lf 1144000075715608604) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082829) (lf 8855355989767643299894) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 1103490771094913056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801122323) (lf 918833289090400308) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 954855486690852904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 1103509466953613406) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 1080969472745799744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956063) (lf 7896125292435443646508) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275482) (lf 8265105231896812109908) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 8191020978444014092300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3539291) (lf 7010483408616565243930) (lf 1089541)) (node (lf 95119098552453) (lf 6641602571436743295004) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270597) (lf 954862085102796852) (lf 5973270597) (lf 5973270597)) (node (lf 15504007363) (lf 1103496267042521096) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 1035913685531148316) (lf 972886377069330480) (lf 647185)) (node (lf 1417261) (lf 9371720700947792756776) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 981884782378696758) (lf 7449731147) (lf 7449731147)) (node (lf 925773) (lf 134701181157412) (lf 925773) (lf 925773))) (node (node (lf 14295670933) (lf 98965375615028) (lf 14295670933) (lf 14295670933)) (node (lf 3691307031) (lf 1080956277062664232) (lf 3691307031) (lf 3691307031)) (node (lf 52232775720983) (lf 963875880085143616) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264484952) (lf 7674566185375712411656) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506840682637) (lf 963886877550231636) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866551) (lf 8855401020266358947884) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 9372026969911710318676) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 8560145011103226118156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 7305766425083811184672) (lf 11074183301)) (node (lf 127005338443943) (lf 7084369465202851627036) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352457) (lf 1008905280631341108) (lf 5973352457) (lf 5973352457)) (node (lf 61029808136231) (lf 1103496267310956556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 1008898684568207400) (lf 8560226103384309628990) (lf 1187857)) (node (lf 4228259887) (lf 7822239234749645635624) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 7822284280641524072506) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 134703462531120) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 1035927976698888203) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362526773) (lf 8855247897879028072492) (lf 4362526773) (lf 4362526773)) (node (lf 119311441649815) (lf 9371981922920320254016) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 7305766411889671651336) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 117656804687958) (lf 1318945) (lf 1318945)) (node (lf 12953567392) (lf 8855473077860397006892) (lf 12953567392) (lf 12953567392)) (node (lf 69825364451415) (lf 9371981935014948159574) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178809) (lf 7305658332095684329492) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11342585993) (lf 3424633) (lf 8560145024297365651492) (lf 11342585993)) (node (lf 2751782921) (lf 8855355975473992138780) (lf 2751782921) (lf 2751782921)) (node (lf 13758980291) (lf 837769592960401462) (lf 13758980291) (lf 13758980291)) (node (lf 1108012517094375590) (lf 1103489670912180246) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 936836693155217544) (lf 954857688062918700) (lf 8191327255104513048646) (lf 936836693155217544)) (node (lf 91882494649641645491191824) (lf 8043645199630836695080) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 963872582892437562) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 134703328641092) (lf 2023669) (lf 2023669))) (node (node (lf 118757994430600) (lf 918839882200645643) (lf 118757994430600) (lf 118757994430600)) (node (lf 1414164371814629402) (lf 8264979109117012951084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 9371927886321861476428) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 8560262102494514708488) (lf 3211535) (lf 3211535))) (node (node (lf 15101075617) (lf 123154362990688) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 819754096281436212) (lf 15235375299) (lf 15235375299)) (node (lf 140202699579599) (lf 1035951066443448416) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522881) (lf 7305604289999667413014) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7453340372176197894166) (lf 1597573)) (node (lf 55528894275619) (lf 131950724448368) (lf 55528894275619) (lf 55528894275619)) (node (lf 6912925767) (lf 8043699249423435006004) (lf 6912925767) (lf 6912925767)) (node (lf 123709890961617) (lf 1103458883646619656) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479126669) (lf 774704900767711243) (lf 8560262118987189125158) (lf 112710479126669)) (node (lf 1400875) (lf 1080949680529866780) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 954863183272247350) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16108036326) (lf 1103509462792863776) (lf 16108036326) (lf 16108036326))) (node (node (lf 10182981046450943836164) (lf 963869285632622644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557072917) (lf 963862685945610280) (lf 3557072917) (lf 3557072917)) (node (lf 12544182333624451366932) (lf 918839885153534016) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 105562445381696) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 8855355984270085161004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 963886876543598676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7969759136447480545306) (lf 4630585349)) (node (lf 774711505958748292) (lf 7895981168451274506268) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094343) (lf 963869283015376948) (lf 7047094343) (lf 7047094343)) (node (lf 6778806341) (lf 134699302109192) (lf 6778806341) (lf 6778806341))) (node (node (lf 647215) (lf 1144000076319801372) (lf 1044949469739221040) (lf 647215)) (node (lf 3020251173) (lf 7822230227550390878248) (lf 3020251173) (lf 3020251173)) (node (lf 14027448523) (lf 9371954895824997842998) (lf 14027448523) (lf 14027448523)) (node (lf 630829) (lf 1103490771497566246) (lf 630829) (lf 630829))) (node (node (lf 117110136283269) (lf 864791193073483830) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1035920281325846568) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 9371909865326282195008) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975227999) (lf 7010510420318724866056) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990878240020267148) (lf 1008922874092453972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1144019871287689398) (lf 981879283478380588) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 8855419057754612645974) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 8191264172823892541452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7674728328156437577760) (lf 1105927)) (node (lf 6715398561535624495238) (lf 8855256896282189807644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535097922191368) (lf 98964100382772) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 108203214782563847118569510) (lf 134699570544652) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731785) (lf 1080956277062172679) (lf 8560181070686570725444) (lf 2214731785)) (node (lf 7449468971) (lf 819747497869492264) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 864793389747929146) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175136976) (lf 134705073340464) (lf 16175136976) (lf 16175136976))) (node (node (lf 10805764233) (lf 100064887242806) (lf 10805764233) (lf 10805764233)) (node (lf 8120705079) (lf 7084369473998944649260) (lf 8120705079) (lf 8120705079)) (node (lf 122609976533143) (lf 954875277900152908) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 117655797940235) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 9372026947921477763116) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 1008926170010091610) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309881) (lf 7674701299961603538964) (lf 3309881) (lf 3309881)))) (node (node (node (lf 221195) (lf 3539321) (lf 8560289139485441769508) (lf 221195)) (node (lf 57727649128485) (lf 963856088875843612) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698504387) (lf 7822284278442500816950) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498665) (lf 1103500666028621846) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 8191327260602071187536) (lf 5570224147)) (node (lf 3959857203) (lf 8855301938875533361192) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 9371954898024021098554) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1103503967784779846) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 963875882433953856) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 1008918474770874444) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 126452897726564) (lf 2617548835) (lf 2617548835)) (node (lf 5704884293) (lf 8264979113515059462196) (lf 5704884293) (lf 5704884293)) (node (lf 1144037465621446862) (lf 8855473106447699329120) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227975) (lf 7231844335302459260950) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p42462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eba40bc7f3102d47de03e80dd0582010c04a477581ca020c919860b23ee1dd2947c0310036104a902c0fb240901e60348078a51b040c01a4b8796a22f0c1b28b86a517053c0895283840e08fa91ed23d05491dee032928281831dec0605233895648ca944c4c101a9489e26180d48f13489c04c478390be1e0a3bcc061018201843ba8779110221c43b2878900e60514134832d04bd496e036925aa50f1e8c0f1528587ca11b2903d207018147a616d91e88ffb1ff4408c88310214a0e199824ea5031d042f15209818248240a3527f86761ed293ec039013149ee30185e0a4f3139c06a527781de0b3a3bfc77f018149d63a083a6a4e71dd40604245848a092a434c88510d21bd2568c39315a149c6030826f007a01ca937c7690f8d47ce1e682f88f6b018490b883d0f6a0924007800523e5485e030876d0f1a485a903d207049949b63a083a48fdf217c3f751f9802a03048fc87568f7f20f43df526b84120b2a402c7f31009489e91380c08eef1ddc0605269a472077a933c7690ee5499627f85cd0b2d498e2e68dfc85430204150526191161f8e44287e2a4bf018406f81c503be05143d1d20b0f45497617583c0a4b7199c218481983ee18ba3b0c761103149660eb83d6a4af15bc0b08564a4ab0e3c1eb47638ec6208a929c4f30c1d49462cb888b10632214418487790f221da3bec77d0181493e4168847111d2076442881ca2db0bfc1bb47b98f7245b4178524d84aa0d32925c1f107b1492627186e2a48f1c742e88746a48b0e3c1ea5243a3c20f6a920c30307320dda8f0c0ed23c148fe3f487f9106e165a443c889110e46fa911c0eb244548f606091f90f7548ee44087b88f6321c43d852398f461da64388768a45f0194139922ea46f018c0609209029948d63e182f8a46703a406047e191121f82918c7bb24220bd2917c03b00e51dc64418770a45b479417a522b91061eea903d2070f6148a60f883daa43b019490e52278eea22043b7522581ba0b0417a5223810a012c055476181821d843bf52218ef203023ffc8710ffd487e2fe8564a43b080c125521b87ca1504210521981fa1f2a3acc04d226d1d5603180e1050a03043ba87790eaa1d643b28789242f01cc0018144a28b01348a25215812a0bc4909c7712423220c3e2520f811612fc06a520da41203023e5c7cb0181482e4388788a3cf03941e791e6a4131e24903c8710ef11f2e3bd916502891d7e3af87caa3c302140d991e0a40b018c18f836b028a1f5c3c2c8810f09480e031803d01be47be03991e38182478c3b2479390be1e4a3d6d1ef0f5948060e58144a3ff0f3c17851fd91021eb23c8c8830f211fee44087faa3f703043c891f991061dda8fbc7550f3e07828fac1df0182478c3cf4195810e06523c5c78b10be1eca8f9c14500e647c63c291ef91021d928f6c75f0f6947ae1758350848b1ed4060875f0ef908f611e801d048906660438198a3d3080c1244199821206628f3c2f123cb03043e191e391021dd28f0c0510155477e06383c4a3bb01b4175820704bd476e03682eb040e09828ecc7130e8a475e8908736a3ab013c89b51d3810e06628e8c73102a60c3c1a751cf8b0a135c34a917ea39b0844109870a8ec71d8c43e51cb8e1a1cea8e4c1d70c1d471e03b8174a38b054c1a851c38e2a1a1439b51c182fe06928dfc7130e8d462e8c587e08f9f22143e751bd825e46d638791b4a37703d40fd51b983ae0f6a8dbc721083e150a8dac305064d46ce1e080d30bfd46c68d1860ea35f0d945aa51ad841600d28d5c81f0a3946a6029823ea34f1c7c3a351a58c1a468e40e88851081468638685010b121714098852aa33f1c341838137064d467627c851ca33716e439d50f58d86107c87a51998af2107c87d486b90d61bd28cbc4e70dc5207e43c881e905f20bc4448794a32b043c385519381ea0f6a8c8c81b231f2224417518d905e462e4448872a313150c8c3c81b104f222441347d190f21f428c2c5c7013e07bc0de518385d20ad28c0c5b908f2127a8bfc73722fb1834279c87710f2210a275c4eb019213ca8bdc57522f313dc28d5177875a0e1a8bac55f0ab2044a2b6c3ef0ad90c963878324a2e745cc7b7843f1ed145ce8b58f7308863d9a8b8c2f522df1eb48b6c8810f851fae44087eaa2d7115421e8f6ca2bb17e48ae856aa2d301bc216872d0855459e400916590be1e2a8b1c42d22c31984332870aa2bf0c1c192515d8bf21ca42fe515b819a034401a420b84160834385515980de13142155157820e144a8aac5bf0945454e37f87050ad1454626185f8a29f173c3084839910220e28a6c5bf094d452e06281faa29318748a3c4c309e14516034829300f1450e0918233006915b604584c50901159e2b687010acd4506311873aa27f185c39d513181160fa4898513d898244ee03783e7085944e626084f0a26f01a40798078a26b1874899c4c30bf944c624984bf090144be260842aa25b1bec895c5c70e7544a610782b4a24f21d4425c885109544962df873aa2471c24380825906a14486439911f9112221a88ec1110325446e88d8da50aee371a88dc57b0b02367288cc5050a0e00d288bc30307220dd288ac20f05ce099a889c5cd09fe1652884c57909a24422888c57d0b0a34d2887c35f06d22b82886cd3d0af23522885c4d309ae35fa884c41f08b9) (q (ReplayFast.packedGroup 6 0x4d5603f8081071e0de41d6896aa6a74d148e589c4a6a30abc1c2534f860e0e129a6c2ff06f54d2e09e832aa11b01fc03e88dc86fb2854395895706fa0d7c4ca48dd83ba069a1bec72913b628542bd872b0dee1c0c03f837d11ba279c80fc5cd24ca20c4420900ba4b2183a46ec957010623744b59177070a1cec2d1818f222a055c80f900b066e42329a4c81f0a363e7e2038a0091bb0c0c39d807f00fa02042dd88b506f61f9c3cd9259034d0df639489db142a1cac4ab86f70e0601fc041807d01020e3c1d983ad12d60c0c1be87e7106a0d84889835b11ba279c4968325064e1cec02b82350462048c09785b901620ad40c88f9ea68f130c27480d4a68b13e42cd534385d20e041e2534180ca200c3ff91ed24424cfe005824aa67b020c25b8846a677021407680d4a67316e42d8533780aa02b2970c0f525c14cd607a9226a2cf018c2a0886722ce0532999c2d7079a0e7a998c70f04814cbe31a86aaa65b17040e050b7a65a42dc22890aea65b10ec22290b2a657012c056501fa016407a994c5f1264f14242d5532582120642991c05b047e08f4019813d08294c862fc931f8e521d323d0c3350289078604a87a103c14c76087830703214c6e1e681c7245d4c660e8833b02894c5e28485b50bca16aa98ac1570aa605da989c103035a0642988c23d047e0c24193530f8322065408885aaa61b0ae41009230a54f0164953530b8dfa1cea908c63d24214c26387873aa60f170c8e553058b8a1cea981c72b0e954c061f983f10e1548f604082dd06e648f297fc5bf093d4bf613b91e8a5f7480c20752f9898210b297bc5c503794bd642b88330b2949c60ff92710f5a0922979c30506494bc62648432a5df1ca42f6874ea5db499c04b52eb866e47a2974c5c10e754aa616d820301020194910877d0f621efc95452e784d201e2972c06b01a94b8e06984eca5c318740fd52df8b861cea96ec6350d614b6e42f87b6a5b304040ab52d780b6103a96ac64908591e863b887a0a5a7013403c52d1a406104a1a9c75f06a54b0626492c0a59f0f9c21552cd85aa193c965c6d90d954b0e26492c2a59318d433952c7866e4804962c78b04991bd627c86f4a587157c21852c187ce4ada95fc4c908554a7e94f91e8a57b0cdc90052bb85fe0dd295cc5c30a554ade2af842a8eb745943ad52b5898213b2959c3e70a9e10aa958c3e7081d4abe0198410a55b082c11f517185aa193c36c917104954aae2a0814c8deb1fa437a47838f061d6a954c249054a0cb41b783bca54f149c20952a58a66192421952a38416090a950c7290e954a7e3d987dd06d548c6169923105454a76017810b064e090a942d1e90f164802940c82d10b149f60758078a4e70dbc1e383bca43703bc24d80aea42b0f9c20947b981020ae410087b8a40f16fc0fd520387da0fac38551f380e647c490047ab8e5217b43a54045808a1eaa8b9c49d0e751eae100831f054608ac3d587bca2d72114306488581ba010c1608884a2c703d4276514389f20ffc28d435385f21ae4178434b86961c0c1a9510d8e6a0db23bcc06d0ef11ee616987b89113007c94e488580fa48523c4c07d0f110916032824491070194903488180de458a43cc1c5240521c6099914290df0b5c8f9486d81064a12435c4bd2501219e25a921a90cb19e48b94863a2224432430c07d24f9216e22b916a80e70184039424980ca092204cc07d01310a8e04082a2830b01fc0c2418780fe061a04ac07d012911a604184688843019c210424f80ca093a125c06504950936032824c829b018c0a6414780c6051a0a4c0630291052e031814a828b018c0a244678106119a235c08308d5025e03e8096854b0204152446d810611b242bc87910d5215643c8854905721e4415480990f220223cbc8850f2d1f6e43887da8f5721c43d54847910249ca407c88110b51fe6440880e8fef1fe43fb47e98ff21fa23eac7f90fa91e763fc879c908b211c4224835908e20d2416c8471059208e4238822901b211c406479b908e1e6a428c86510ad202e432880a909b2194426475d91121d723f9c88910a11b063f986c090bf1fcc431483d907a21823efc83d0fbd20ee42f883a8fbb217c3ee47a590be1e923abc8830ead1ea644187a88deb21bc37a485990da1bd23aec8670de91b0642c86c0802b1d7400a475b8eb600523abc757002948be06f8061245d47a603291e8a40303f40319200a4b7130492d51838112460a897c06f225d44e60799138a29303d48a4448181161202058c085016102be04280ae86531c3c194425f80da097a133c06d04cd098e036826284c301b4130426580da099215ac089056944a604491288a571c34295442d80de10b20abc06b02ad02b604280ac8157021405545318e1a14c2296c70d0a5914a638685288a5f1c3429743278e1e0c9a195c70f06554476043911c8327021c0c94191810e06420cbc087032d10be037842e886301bc218442b80de10aa8afc70f22bd45661f79158a4d303cc8a2511580da44523dcc7b9054548be9348072a42318ec01a41b7836e1cea3ddc0e1245d1e8e90887ba83bf1e8c0ef51518c3a454294ec03304854a6e011803108594a6631284f0886701bc219529384e64a4a94bc5fd0bfe4a5628485b08fe320f43f8529381c21ed2948c1cb24670cdc3da500b86660cd48054baf8ba2) (ReplayFast.packedGroup 6 0x421e10482b49e933d247a98277210d3d261438271050a3d22443c88710e54f1e03593c6a70314249c053c9a7860354043838a891312242428f8ca78f01bc2b353c581ea03b47c94fdd85aa0b647ee4095a4ce02529e1c08905d203529e0c10f23a548260319208a77f016c01a53bd8c6e1cbc38553bb81420b2a3d1c2d305e21e8c15042a385a6080415c82a2a773034c0648261276f007403c53b58db60be29d9c10902ad4ec62a793af899210c24d5c4c5135548360e2920d02954eb61c082e907794eae1c09182a7530ea41868384a24344843a353a78b8e02a40e053a58d2e1a2c56353a395961a4462e53a1a73a174440d911f0e8549661c79258a73f07dc1ed500f866a403a9cec4f70ae614729cdc6330eb94d4e27b9352a36313dc2b985d1236214729ccc5730ba24e5e92393958c1e4df6422888ea6a715cc923851d262f207c446508d825e0c9a734c137064d286e2de8528942b14242d64a01820606424f9c7971081279e2dd873a93b70ba41e149c58a0614a24d5c3ef0859105e02c8410881b103400f8416925b03bc057437d80aa06a624c83e9081d01ee50a807b06fa27140d48571125a14ac280857d13b524b61be89c51402170c35d89aa91ff173c30748498b6e140c295437d8b0606a6500884910ea0df450d8713035122d623c9316909320c4500837d143601fc04186bb1356212484685b926fa27ca424ca010d7a23fc35d89ab106201ec041807d26a6279c42491cb138a1cec3878e691caa24b4054811911694d4e03f808326a54e4e0c6938f860e0e2a9c5c6ef0a354e1e27b9385903a146a9b9c5030a5d4d9e1838328a6cb0c1c193534982a6492e398856ea30b0c147cf4a118e620d3a4cac5010a5925ae280852a8c830c1419441f18b9646fa0d4c68f0e6d01ee08a807f00fa19044f9807b13ce25ac0d488b5025e24b40f88365132907c62e081f10e761c344e28a01270a1aec35a857113562844271862e9f3f1cc40a9834e92d71e5403f807b13ce020c8c79345138a1c34320936691330abc1c5407b8c8227cc2da936f0c8227cc2da811500f616ac50088498d764d2203dc5b50bca276c03d896b0e7601fc040870f0e1a24b44e282ff0aee13dc1bd851d103e1f9203dc37d1436172c389807b11161d1c1c78849070a226415788fe91331af4500407b8bce16d403f807d0f2e1f8c0d488b5113225ac0c6807a91330df450d807f01020de41c783932496265203dc89900f621241c3838b05d203540f79185037a26ac04e937290930c1c18693651259190608a837d14361c4c42489c50b023e7c4208843103a21dc29187370c8228027cfc1151f3e21244e2858127164e144f3860d0b964e1c43a87970fc6207428e86f3271d4e462dc84790b554e3e03f807d010206a41bd88b512d64e362dd9380a70f0df450d8849138a160438993870e6d4e2e9c289e706fa286c27a85090a3a276c7d3c81d0ba2255a424cf9f06fa286c42485030a023e9c4f389db1062173c2bd895790821832424cf9f022a01fc03e8131116a04dc49681a90f3a21242c2837d143618341ad85cb0ba2255c4ed93898e62054c2c48568a70306342d64f9f8b0a3e7c4e2837d14361c4c9c3873710ea1e5c9c0813111694e1e3478a00a703045403f807d03514df64f393698b9e16627d3c07f010613d428193689f3f132c08a8581270a279c7d38841103a148c1fd8f9f230226aa7d3c1150b024e144f3837d14361c4c03f807d1f4e18249be88b52702148c225873710ea1e5c0d453819036447c9c0538580fe020c9a2938389f246ae8d58832a6fb04549be896b0c1216049c1888b27014e0e03f80810fc6207428e86f306f54df62dd86090b0204540c693811116207428e852309ea4df42d8538183ae0df450d87130e8e0e3c1e583d713294df67cf934988f226aa7d3c581022a0df450d807f00fa020430785cb0b9e17444f389db0a123e9c43a87970fc620740d4851d116a1bcc2dd837b269216b27d3c581022a0df450d871300fe01f439b937d035222d42dd85ad031a06c498983db00fa02047d3896b06fa286c4ca83931f524dfe17483c0a6fb1e6440f844b0a454dee11a92f2827704ec2975379899618329bac5810a3a146c08a83fb0382129c0eb84cb0c294d260c6896a8b3b140c2d5437d86fa27cc9a489e70b6a17a42ce88370fd201fc040936f0ea216b41c7874b06f21bfc4b5935587021ab29a4d35526924dd49b8874d071e0df44f9859d106e1fa444c807b00fe02041bc896b07724dde9a386e2a6eb0df44f986170dc54dce35f88fea6931674419837d13e64dcc2df85bd1356271427c874b0e52276c50a857726914dce3a593718dee1cea9b7c6fb0e754da62cd89e68b3b4da41be89f30b3a1bdc3a541ef83de03529b6c13d06514dae098852aa6d30df49b3c9f3211a1cea9b2c35b12ad167603f80830b9617a42f689e713b613fc2ce535d823206a29aaca110d6a2802846c07f010616d42de908c86fb0df4500508d93ce4d144e2437da6ba0df403f80830d7626ac2dc85c70b86279c45a89c50e9a4d1441b879d0fd242349aa8994a6bb0df403f808301024d744b58a010d7626ac3a5874d0b960e3c1bc87e7106a16644f3873b26c711e49b0c6f90d554d7e3f08794a6bb280435e88ff26b70abc39d93598df21ab29abc2af0d59))) (q (ReplayFast.packedGroup 6 0x3e947d6903aaa5716f429555298e421c5c38e8e1aaa4f1a34a8f55258e621cbc21754cf8d1a1a0c34a8e0ca9771104a704865a976219242dd4bb1ee6216c7bb54bba99e52eaa91c3691615548608c9352aa3f1a6434a8b38812b3eec7b2803901295156088945483bf1e2c0a540fd81fa067c06d81deaa3b07fc1708248a65703ac995551b841208faa8cc5030b59545e38592032a2b18e401a51d78e26475c3a1551387ce44baa88c2e10666220a04ac0d9012a01caa87c0df00e5077e0e283cb03be1e82a86c3c126060ef2a85c4c70b5217f2a84c63b08ee1aaa513ca272a1228dc1128a42aa1308841118a50944f28945188227144d541e01d80e100e554161038266aa070abc1645501aa0226f42bd89b6aa0316042bb89d2a8c7195ca3154ff8b8e0702a7ec5c30a5d53ee37d86f70add53e60d780aca9ef13e428d54f5903a210430a54f389ea15baa61c1ff298553c63d7824aa9df16a40c954ed8c3e1ceaa75c1c501ca4822a74c32d2759539e48e841f1255226e468889b023223027d2c1a3033a3e92a72c1d70c295276035806f0ace0344424949d0bf9538e424840ea9c35384226845321e5538686d845921bd481e06285c7240d532e2298eea9e6f16e425147578102080c3ab4f35804e005c2de94ca9e673ccc79b84351e69537e037806d0e5a19caa5bc43f296d1d8601180170b1a050204cc2c10131136e3b084daa9bb1bfc2b754db8ec61cdaa6cc7090e0615baa6bc0e104e60b5442392090eca000c03954d58886113c7ae54d3a9a6437422d90dea9a7114422990f8a9a310ec223844521d5533e2228441088e4402a66c2030489487616d921ca4e309bc93853e58e624f92a65c5bf081d53263d487c4a98f0b0491654c59eda10dc7b2401180221082a61c26b28d553060138017297f1c342095467831a519aa3ec72b28f952f63748658a0bb4174220905ea97752ec22b845921f152ee878845b21e552e640087ff22ca48840048146a96f10e47af54b58d0a1a3c4ff54b38e0a1bfc2b554b18e1e44aa406c463101a21f2a57c8b903ba266aa56c8110f5d19d6170927e8ce319d437f8670a957170c4b554a99f0207147be5035838a40d281cc03923dd3eae00684209f473e8c81c81a11f553e8e0d1819d1f45529e3898742a94b11e435554a38152129a3fec3e527b21ff423354a1872646faa4fc3e508cd4f5e0e593d6a93b1ca4a45549b863e191aa4cc845273a183ca4bc115292b075c0b64fe189ee46da791c5b926113c860378f21088211347f04f2180de01a479184351e41524e2e19308a923009c00b8412a91f01bc034948f21fa11647b5548f888210fc7bd548d82ea05cc097914aa90f0344037806b0bfe521c2fe548b80de01ac280856aa91301bc03580691eea3cbc29c8f6aa90f14242b55485849e1e2c0a6547781a20314a3b54838a4a1ceaa40c06f00da01ac8158337213545ae3a3916b111d51fe1d683d8a8fb01b403583b7061a0d52a3dc5b70e7551e6036806b060a0d42a3bd19b09d951d60369475050a0a04836547580da01a479e827b1e714a063909281236d51ce27b91b70c1a51c6413883ea8df01b403583b106954cce0e39332a8db0f2413882f8a8d70b5412254698e0a1c2410c5467861a0e1aa32c1ff28c70b8c1255461803e009c0168033223214b2a2fd15b0859517633393dea8b718d433654598be60f128fac1c7079647d2a2bc72b0e9951562d391d2a8a7473412f481588d21b2c41e8814a8a3164c0c3527583aa0b9493a544f80c6074c3be544d81da06bc055544b8a1651261fb870aa88f0b6c1274f318b22066c1b7817f032a3cc2a22c5b908e24ca2a21c85f0d955036a0686ca9b17362c35d8e0aa8830d94621482f905e069aa1fc7270e9550f638a8736a8771404a1cc7310e1550de2828410a86b054c398942ea867170431554318e560ec43a7542f8a1216ac4d5856ea85b1c4c39b542b88f21292a14c5cf0b29509e05482caa84b163442452dd8116022496e53e9810a02249f45423865650860b283daa83f209c2a25015a04e0ccc80a541d8e4e1d32837c937023222f2802d005066e41baa0dc08b010e16ec2d740158fbe0052a09c08b010a00b400c9412a8332164411851aa82f208c42c54158b8e128a4d4c6bf13514c869908750a823100c28d48f5a82223d2a09c4130949504635d88fca81f16f42c3896aa81b20f43be49a98d7a26a2a05c6eb0a3950061cc9400a30f461c28e54098faa2092a03c5cb0e95501601c8072a807086c14a54018b96469a9ffc08501120b2a9fec15907b54fee04580870a1217cc2d953f981164fde04486aea7d308d41664fa9810a021c7d0cfa91f413f463a583c49f534fa47e881a11f513e867d09036a7eb13c425153f380520064387870d02814fc62e78596a7df07a41eb53ed810a021c2e081eb03794fae3b1851c9f97215c4464fa19f96068c7d053e9833a067c7c54fad83423eb29f3c2e7041e0982582cb1708022c12374c6e90dde150a9f2c1530a0214a42b4856b099244ea10ac215042e1c2a9f1c8311082183a9f0c08105a61df29efc207051e09829eec4b307ca10843fe846ca7b7186c2ff53d9896e0f9432b8420a7af03f490453d58b7228529e9c083096a211a9e8c1330655181630285e0a79f0e040c853cd8e361d129e5c4c109dd) (q (ReplayFast.packedGroup 6 0x5b26571836319195b1e06985f8ad8b0eb43a756c386b6258290cc06324315b0626885850c195a160989684ad7f0ea4aa256bdac860d6c1b28c84ad7717442bd91d6ad7305e42cd56b7861a0edc1c356b5861a0edc1c255af89f256ba1ebc3a907ad5ace2a1882b106536ee2e78dbaad631aec62f56af8e1a4c12b56c72f2d5718e43855643ac863522b54c5d70b9e3722b0ad6151a855a8638287012d415a9e1b48ac0aab3556460c56a586b60d9c56f56a389a21832b50c25b0ced5a7e22a844f0886436ab4ec5d71b855a6e3838384ad3315f46e1568f8b6e140cb47569786b63242b4ac7130e2a363ab49c35716dd5a46396870aad1f14a442483e9082d5a362c48dcead1716dc281805b00ae14bab44c0d507560f528bed17d28595a1e27b8dc0ac13582439b568583d20702b41c35b198d50462bf9410ad031aec615567f87d256b2b3ec3a92c8f0964b23567b958e0d845f8567981ce47d2b3bcd4306c62cb2b3acc0d2ce70da4561567186d22b3ab37c731289559b61b38ab6acd703b4055566986ca2beab33c6f70df219b2b28c5bf2ca158deb1b884eaccb17443a1566386ca2982b30c2fd0e461d72ad9c845105a208c38e84f70ba256cab2fc30d2cbb1cbc1a855c3ab860c82b2dc73102a615a2b2cc4030a45595e04681aaacab138c315565386ca2d7ab28c4e30c4d593e02980b0ac9b0d94535554b8b76552aa24c3f52891592e2bb85811b85592618683a9070d591e3979544ac8b014c056561986ca306aaf5d5db186e586469755dbabd6576ab21c3571979590633d943cac7f0d9c57c561786ca585ab1ec79d071605e446e963b811a0b2ab1cc0ef015958de4118522ac6b1c5c69f563386ae326255dc361157558c6603835f17cd58be14e932b059d58b61b18b0eac570d9c5785629a32613b2b13c3691579589625f86e2ac470ea41ea562184360234167561f86ca3462b0ecdfb0ae6373ab0dc30d277958661ab8ca2ac2f0d8c599561586ae32dab09cacd06ba2fdab08c7130e363832b07c36314695606ac08986ac1b029c165560b8e521c2ab04c8751062444ab03c69b0d0a2cd2b02c72d0ced580e0ee9068ac0319e439b55ff86b60d9c57055fdaaee5642afdc60f2bf313cc39b528d811614a429583e9251936ee2e88dba8277170c205813aab4b0d6c661555daaba5694afbc99b06b624fa4abc83112ad57d66ac8363168157ce1b48abeabe30d941b38b02abdf007c12055eda3a606faaf5c36506b631faabbc3652aed57a61af8cc2abcf0d6c64155e58a1600d2af1c3651aa5578608a93a6abbf0d7c60955dd986e576e604835f17d15636ac68c10ab7b56f460755d986be2fb2aebc3b72bad4dd62e3887510fa20744229374abaf1cac3a955d58e4e19daae9c6ed0e6d5746397834cab9f1a04a1e55cd8e0a1bfc2b255cb8d2a1cdaae4c6c30d024762ae3c34f2b8b04240c94d2b86ca34aaae1c6f30a3957061ab8cceab7f03d427855bd86be2fbaaddc3651a9d56e60ee81aaab6f1c6c3618742ab6b13e4a14518d89f250a42c0918d285956ce28d8543086a1832432c50d0e15216e432885aab630d845f755afa852464428d4dc58bae3712ad6c05b08254e162019384ab57463c41f47d18fa220caad4c4031de1569e2c08522aa5b54b40ba55a586ca568e1ab895aaab7556c48855a18ba2183aacfc3931a055676a1687370e2e311a9cbc5d10ae60e4c0ee9396ab37100c8bd55998afe30f2acbc82310fa50b2a0bc633282d565626586e2a9eb15cc08c81dd29ea4e72ac9c1430a8956466a883571989563e1b28d36ab1356246a9558d86be2fc2ac5c3651c2156261b28e14ab0f2a7c08c8db4ab0b0da456555838d864f32ac0c36513ed55fe1b28d44aafb0d6c65c520d80c64832abdc65123ad55e60ee81a4aaef0d6c643557583ba18544f981a4aae7040c0a0557183ba3562ab7c8770e6d55b61a58732aad730545fa835f18d143d626b90f4aad312f43c4556780b60b3aab2c1192ac72724ab0c35b128d557e9308744aabb2444499955b86be242aaacc35f17f1555e1ea81fa902b3a543048ef283c312dc40a40db81b6078291ec1cd24794a4613b9290a53b040494e49b58e2e26d2a36c2d728d948ce13b9232a76b03a49da53a18e3a4e82302c4af0c094f962c493e4a3ff03948ff516783a6459a8b8c27522e14a4e16a9292a977132ca5d54d3807601ca04cc04301311d5e0328756a96f111ca5b54d1a9a2534aa28c1cf28a150ae2dc942aa8771c34a1d47a183a21e82437c0e510dd21b6259886c90d70754435486780ce219aa4ed40f2939528e2e394a2aaab16fca095553872a469a9c0c5bb2701218606c8860a4fb012c93e512985ce44a2aa8c05b0821553e0298242aa9b1a74216554b831a16b4384838aaa9301fc040934ca567132495955478e0645daaa2c30d0699550e1d89456aa8300bc00d8240a957104ca558410aa7f081c131553d866e511aa9dc87d287954e61a5895aaa6f1cbc1a895338e0e19ca059c33704ee03ec01d9533028a02ec0599535849a1eb40395533807609dc3c6916523da1dac12680b500e554c63848350aa5f0c1c1c3552da5b205daa23c1ff04da09228c3c203288d40ee2f98a149f5b015c0a049b589ee26d42bb9186936b15dc27b8546917b24dc50788bd136a04642038e649f4b) (ReplayFast.packedGroup 6 0x4c4a1246ed8dda0ddac14c6ed0e8d21963968864b04f44a4c0b5825810e02241c55823a3a606f2c09c08b302560860c48127037d607e1ca839316b960761c98376b037130c2ff581987ca195c0f058178ce25e548ac579d83165e72b6fd7952dbd605694b85aeb0270fa401a581181f6051ac07c42307f160361fa8480b0171c2419356eb8b0a5baac04c06b00695ed63a391a72f695e36a94978c925b138c4965487a90e4f1ac03c1532e7a28441758260b00b132421658039a1e0e446695439860a50e2572c36906be2b9285acf4f216210ec85a521f81a610b490f580188723da2bb3d2f90dc95a1ebb396871b415ffe58d857f16655f4639797d70e153d267a497d0affb33f42e88cf6aff70f9ca2f4ad387ce5f92568d7d315a22b4abfcd31502d95fde3b195a6afeb2c941b18d3cafe75a9c60597f186ce2bd2af9d6e52be63022bf7cd2f072633cabf6c3512fd7043438557e98e622192bf3c12700695f96184830b00694486389942d071e4482bebc30f2fad5f8e03680cf2f41486e02a921aafc32f2c2bf8baaafbf1cc40a9971aafbb0bfca0c416f829e05babedc5092f515f66b9691b6afaf0c4401a57d5898613b2be9c39507322b9a86cd0a921b20dcc82754d780ca535ab53c3652d4d5f46670839919195f3e26886149b8317446e057a589da1b8ab0bd6172f495f364fe89ed0b9a278ab38c9cf0ae6278aaf8d6712be22d0c1b18d5caf971cc428683110e155f2627f85d7236d5f1e56d85cf15b904a62e29119006a04a429557c5adda0d94b7857c382a6596c2b3850b08595f060549414af7f054c1a557bd825e0caabddd3490b1d557e1c9955f06f131ce1c9839518e55ee6b7696f106ca0d5cb7cd6f919455bc6b788d2f0afe3522b78c5832de15ede6ae85831a615ed638d8cca999b333439b505587920f2c82a57b387260dd2bd8c15702e5335e66b839918fd3d261ca839318f5336e66d85d719b109e67a4828b050e09e479e4105820a041c38557718e265dc2bd7c1e701a95eb60de8167037d59c6b388c6caf57171c25257a98b7616aa567cbf906c22b3abd3c8d70d0e27c2b1fc10b0ad5585eb0b963f1a915e9662b8ac506d2303abd1c3932b055b2626896c8af4301ac1e0834aaf3f02740de579d8a2216b2b73c7151bad4e9655c93a4ad930ffc2bf90e2a74b5b249d24ab9adce2ae2bcdd6c312715e661d580d4aeef5ddc69655dd86b65772bcbc57d1a455e56396866eac6b50b439b83652c695e4e38987171bb55e46389871919a15e3e0c685b0af1b1c6c6ea578b818e0f0abc4c227044a2ad2bc3c6a70cd95e161f3842eaf07138427493c8af0319f470b577f86b62d2abbec35f16c15dee397866eaef30d94635577786ca30d2bbad74b064934ce27c84f71a655dce5ee822718d15db6bb68932aee31c7438f8caeaedf0324300576dab46266abb5c6bd16b15da635e8902aecf13e427f8d9eaecb0ee43a6576389ca137406a5761aafa314a8d4c20923515d7e1ad8c4aaebb15ec6cc5577aaee5632badc1d724a55d66396870b2a2b18dca8a5757ad5a00d2baac18d070d5d4e2be8c3caea31024297574f80b61044019823ea49f493c2a251778de6165a80fd177075a05e480f574d82860d2aa0fd41f10e55a4eb498b90ae9708c411c8034ae932bdc1af8adaae8f2bcc1af8ad6acdb59b45ad5745959e0d6c572574388ca1652aacd55906b60d94647574198da35741ab8cd2ac6758cc68f573f885219dab9ec73123895cee28593bcaaff55fc629573986be2daab9bc36518615cd608a939cac87590c62b55e78e32242aaecd5e706ca5762af3d5e718195706ae08c68ac6758cc6145615ac2a313a3b7c7f90edd5cce1af8b6cae6317dc3a5572f81d21b6c16c922cae5b209c43952518e3a13fc2eb92510e8d5cae05294feae530bf43928856ae4f05e40dd5395a72a1d1a6dfc5cf0ba236fa5d7c5cf175d5c962dd818d271a5b8eb7185b0ae4704b405281beae4315fc20194f6ae135c24a9d571fa60210cab8ec5710a395c6e2b4856b099217f2b8cc7250a895c5e1b48ad4ae2b142cb055713860e42324abc9570b295c46285870aae1b207cb86851cae1f04548da4fa78afe3e9c8bd570d822a0c9ab85c3ff09a215fc8d294f6ae1320cc40f94f6ab6f1744adb570780aa06fa4edc38b13b60e1ab82c71729b645eab81c3ff22f55c063a587838996172c306411d8f060472b7fc3571a795bf60f483daadf71ca4b62553b89f2165a9f8c4f927e12aee411953a95732ae41af8aba95732ae41b48be4adf315fc65e56f799460d6458d56f586ce0d6c56b56f386b62b72b78c5851a4d5bbe6f284f91b4d5bb6b768c570afe30dab76c5850b0630bab75c58319395ba6b7396c9ad920d5c1ac8b00adcf0d941b3835b15a55b961b2836715e55b8e26385fea7eb021404580c3019a4fd2b6dc06900d605d2b6bd6db0afe1614b6b56e1ad9e0e12b6dd6e10b065b6ab70cd970afa369ab6fc42b0ce15b76035806902e55b6e2ba8dc8adb30d6c4a656d78af2367a666c7130e321c5466656d580d201b414d55ab8c1a56ac2cc5613826214ba61dcc3b18a217346234c3b8ba2173c61d53a5ac26305a9d1d3a5274559c6b388c18ada71404b0556d1819217e2b67c313062a00d2b66c087010a06fab65c7190e2e3202aa3d5472d89)))) (q (q (ReplayFast.packedGroup 6 0x222c17f8277250a1f8c1ba49f793ba15e451085d10e220cb41ac873311c627d48b584d7291e1a7450e49f580da01ac19a83332021154637b870101a201bc03585510b124f1ca3d915c93df161492991c293a70d6c4aa48d782ea01ac0348023002e235a4a6c14102e515462a896dd00d601a4011801702821d160f481748aa31ca439687310e221bdc01085710aa225345108933142627243a289d313de27c60b383da93df0084036806b00d205b40f488b902323f6c78f85cf088227a4a3b8fd893a727244ad89331442033c037806d00d6008c00b900929020cd42e7908b13d20f149c088b9028204647eb47459266256c4e48a21019e01bc0358023002e0cdc1998745205640742e783c513d24e0445c814102323f223a2c9c91266256c17e8a21019e01ac0348023002e195432b87451116223c40e8869108a13e44f489d302da04540a08523270210ec1e28f2a93a7075c0f48615117210d44dac1190a452536394872d0dee2534010892b127215c403580690046005c8e1887d108a5bf40a0816d03ae183cbe785cf122e466c490494d804215c4396873106b625548e1887510fa207442296fd128e01ac0348023002e0504451816d0232075cad3861507f63c82491c17511af05cc0f4814081bf1ca4037806b0a1226d2010c0df13a63ca44a6873128f23ca44a680210ae2037c4e9873113ee5e9c46b806f00da01ac034892306960d44a37838f05361c244fe86792692172c4434923ab02248a010c0df13a61cc4037806d00d6005c0108025296615ac37d87092fd926d62f9856e92d301bc03587072966059c19340dfaf4e235c4b4892300da01a406f89b50531037e06f89f12f4e235c4f7869d13e925a606f89f100de01b44b4894d0e5e261e29e867692d30d6c4fb40df81be5e9cb6a88d68a7b01b4035853b8e0e1bfc1a840df93ee01b40358f29129a0d2c29d892306ca037c4c383a912d114ee794894d2f4e14ec46b40df9e522534036806b06960e3c33c80df13ee1c5c1b282ff130e51bc4fe89ef0afa18ccb20888710ea14f44344f2d85fe1d72794cf292f4e235c036806905293ca64fb97a711ae0d6c4da892291f716dc2d548af80de01b403595368a770c14c3c88fb0d7a27ba06fc9f72f4e235c036806b00d2037c457892306b60d944a6898706960ec41d4838f13fa25a417f853b137b19e414d453ba01a15c479489f70e2e01bc0368737110e4764439853b0cae1d744f88631310522be80697a711ae22bc0b3832b136b27bc11a86bd11f522be806853300d601a444bc16d026e163a06fd00d13ee01ac03480df06b60d7c4918987112e05b408a89b4912f5e9c46b80c500de01ac011801702ce07a47e49365065622bc0c882351fee02ac0d08f9c81bf01bc03580691e5a3ca429989f7112e0344036805f129a0d2c06f8fc9236a248c1b28987076227f42ff90192056038416a87bb0bb2176c8f140df80da01ac4a6834b201a27dc037811502ce400406f8365124626d609b89b51379037e037806b00d23cb406f894d1e5214cc44b80d100be261c1d889fd0bfe40ac0e485d903c61e7c42382d5203140364fb806f00d640342be9028a01b27dc38b85332f4e235c036806b00d205cc08a900d137a540427b851d104621f4b00829aa01b01ac0348173022a05d44fb81370262248c8a596d913ee1c5cbd388d700da01ac034834b07620ea41c789fd12d20a6c14a82ff0cf2086c19087cd0faa447c43f87470a6a50b2794c06b00de01b480480691e525e9c46b80d1018a111c220841f202640344f8869d09e127d635a89f4af4f27dc1348025311227c4bd3871506ce0d84491894d060a39a41939807137a04544e99501311b13dc9f5d3eb0e6d622e05682ceb1130d9c1b08923129a621e3979478b10b4d5c157969ab1071cbc33b58818a6654044e4857313ed60268da8240a76b0b649da5293866e4a4abd5c0a92f555e3e2dd978e8133037404c579d8b765e724e2c5b713891f2e03187caa973018ca5c551d86665472bf6c7312fda0d44b889808b0ff1ecc3b58073000a092a9ebc07f27ad46b602691acb0fb08d414e58638b6a618ac3dc70f25d161e611a8324b0ef13fc0bf8596b0eb04dcc36440f80b2103ac39c15706160c9ac38c07701a961be0fc9866b0db1634a95586b846a457a238c4710b5561a61ea986787660352c32c1f907b1618e2f4862ab0c307743074887910e50b2c2fc5cf234d617602a80590371616e35691290ced6166042808b0949615e043808b0b616006a688f6130023ddac2ac3c1069d614e0aa856b300a15a2bf4d7d72fd161460a78350b09f054cb2d8709142161361468350b06f1c043818112b0675b3c01a812103121434c1b40eb8e5e096433740af81d602ba856d7e32ab94166c198d2ea0ab415485683cf20b1608e0f39822b0975af4ade53298b764ca25fcc35f06ca2fe2c24c7070dfe0d3ac23c25104315e36389978cb08b13e42905329a6520352c21c4bf09d95be63978672add75bacb7c584183da0f6ac1fc5030a0e474ac1ec5c502625b32b54c31123a53706b548dc11bc9600ec018d5cb077031406884ecb073142c1fc583782a2044ac1ac30d2e795c463989710adcf54a4b7358338aea34f2b16d62d185158aeb158c06b063081cb9e582f860a4ef2bcbc5832f2d60b62c28ac4b057) (q (ReplayFast.packedGroup 6 0x1a47b583390c961d0c5108701018a07ec0b3819b1fd25db4856803b01f6047c1a5938d0f020e3c4f48785257a49427edc3390c963fdcbb6872f200d1d0e06885330bfe2884010899b0e0201bc036806b1fb643dc84e902f13921d0c447884530c2402e4dd88b89fef192c7a349f78c9627dc7a3c339133624cc4ee87312b4527de19c864b1336008429989331e52194639595a28c970ce432889110c9600844fb897f0ba2268439595f693ef1cc4afb465186ca192c01083392ab61cc43958ff71239192e19c806d00d619441b2835f12161cbc395834b1256192c49c465180da01ac488835b127e1cbc395834b13262684325c38f0d0a221a2a8c6ad053e4d3219cd01f0c9615443289015067227dc7a391e306ce0d6c80551e393da5b0c27f872f14325f648e1500b81a217fc01091e320161cca8f1c711114e0e3c4438679291e45aa7a3c06d00d601a44f1836706b6234c7a38948a03f00842c289f6937717149b5464b867200844fb85511376192c2bd95011e5f3f64797464b8aa2194419c89f70c961ccc1b3835b20172314036806905361a744a786b512b1192e32589bb1fb301ac0348023114e0ea40c8896583d21d76098816c8c9726ec0bc85510ca2405419c802113ee1c4403580690046192c3ae88a7071e0ea43a38191111607a43f1816d22da04544b3935312c91d76ab18f2f0e22402c39b835b0cf21d7498b8fd8a01756cc43e464b93c6273c32588a72d85192e27b8711071e5b0c39783a9143225c417f916d0fca21dc41588570e6e192c2a149bb8aa227dc80a80d10ca217fc38085ad0b6e16eca808023002e050419c802100d601a44dd838f02da075c3078841107e207488f91bf22ba278a4ddc8a70e665404010871100de01b4338867913761cda453c06d00d60d2a328c6510e9200844fb83390e4e1cac2a8901f13a621f44229015201519464fb80210672154480f90150dee229c32889e70ca21c9c39589d310fa2114380806b00d2008c00b81910b5a16dc307814129293efe0bf92648ca31c9c39589d310ea3efc1c7865106b620c43f186ff129224ec88992bb2117119414f86b29f7f1c9c3958fbea03f1cac010857b1e5d3efe4e989bb90fa211480548a78e561c9c80a833913ee154437b87030042008caa388a703263efc39d85c52a0226ec80f89b69f7f16044e9887d108a183c0eb947e914f551c3958727202a0ce401089f70aa21c049b8938d0b6e16e42d1950113a621d443e881d108a1834ab08f2f002e0314056939d22f20464453848f090a3efa80ac339004227dc2a890150e4e1cac845857b0b9a274c43a881d06b6252c3ae89470dee51ea845c72b1e5d03fe07f80fb0a39274e8e189d2a02b154480a85511f92172c19c89f70e020084036806b0af617441ad89610e5e0d2c50c838f075225c481982ff2116163a8aec02100d601a44e7939d022a04640b681e9117d422e2e585b70b5a05e48e19049a3160dda819c06b00d2008c00b9032a02b3f242e5833913ee1c04036806b00d2008c00b835b12920d2c1d49015206705cc0ba81e92626050480cc5b70b59405637b870100de51ecbdd4f2f86b625223aec06b00d24e7408a811902da07a4451465186b6252a19cc0210aa21bdc48e83390b9a248432884f728f6246a328c551123a0084797872b12161c9c49589f70af61c4434291c3083e21ec4398851104e151c19b865d0c66249219ccf2f0e56242c4fb80210aa201bc036806b0672194484d90192011195627b85428ca31544797872729cd0ce6395890b0e4e24ac48e857b0e2201ac82486570ca21cdc4398339066e40ca19cc72712561954395890b0e22405429f83390eb940563a487271256195c395890b00da01ac80a50498e56242c037806b29021d2419b833320393cbe4fb80210aa224742bd80d10bfe24e42e88f2f00da01bc84d80691ed601ac815833704ee242c4608f4786960e3c4de88869e5f00842a8891d1272174406885ff13ee15ec036806b00d23cbc7a38447110e409e1c789f50696242a808c5ad12413cbe388806b00d24034495872f1216400429f8f2f088e242c4fa8886a01b195cabd500193ea46fc19b924e93ef27dc4994ff78ba224e24fbd00d0aa227dc800872b12b62774c4089c90e2200847fb9010a0331d24809c33521153fde27b8ff7273a206c41383370a8d404680689f70aa22774c40806f00da163c84c4ff780d601a47fb500d8aa227748008727200f107c5094fdb80de01b40358fdaa00300844fb8a210aa23ca406885ff13922774c40806f00da01ac8008fdba13a40bc87b8fdb0e871c443a387430676195c4ad872f142540064fb85510b1d3fde08a8119117207a40b64fdb80d601a4445888f103a52627ecc71100de01b40358747071e19c4ab64fd78876439a7e4c0212f9a17442e789d09f3b01bc036806b204e401c32b901c93ef15444fb4f29944217444ee4f1f8ba20f1c037806d00d601a4a40902b1ed6426c4ad827706960db41c783a90fae491c4b6878523fa222c90091e90fc64d324fbc6f7004227dc393872b13ba284c4ad841f1e3e52042e6947b13d13c7e37b80d128f617e24fbc6f7004203442ff930513ed27f64a485d112c127de037806d00d601a40118a2113ba17444fb895b0e5e0d2c509838f0752107c923896d032240ac7b5909b2092) (ReplayFast.packedGroup 6 0x5f9401a8123064d403631b84270ce5402e27b85772b2e1472803c3053062601a800d77d17013f2e7e587469fef131c2404fe98e121c0c2b44fdb8e1e60ba7ecc3af07a93f2612c834a9ed721ecb204f478c6a19ba797c34b02be0f4a794c1f307b53c7eb1286aa93fb49e437149f788fe16aa4fac05b302527ce2f997da93db0d5cb7649e3999635541ab8c6493a74cd4260856493a3199c89d4971866e4bf24b3d115268619ac3a5496581e601a4913492387de1ab431a8432915f022417380d4842f0ad410b86aa8ebb0424a77465183a64aaa325c0f30c325f5219cc0ef097e125c056801f090106b60d6811f01a20ce4386873b0e9616dc2fc453f8b6e546219cc339023e0084036806b00d2008c00b96d70b1e05d40b98115028207a4aae835105f6192c328899b12f61c5c1b3939d0a7e2322328c06d00d20d941b189c911c64e7441287d528060c82325c65113b91456390941886732474010851512360ce44858725035a047c0368069126655741b088c10eba192c14d478180d601a44b2464b8af219e439b887d108a1c3403580690c96520c0b6464b8af2008c0eb81e90c1e5f3c2e585cd122e5b1449085c30322140c325475d804224742bc81ad023e01ac034817503ae5b5433c873710fa211430785cb0b9a5b1449085032065145628a833900d601a401180172aba163c4914525903a201a19cc91d004206b449987170af651bca3e890f023e01b403583510dfa0bec384834b071e1e0443a887d0fc62074422837702f2149401089110672134496f891686730ce4325875c8f031cdc8e18679115e24aa3aec06b00d2618430988a103ae1d72325c5cb0b9a4042292c91d004201ac034858f12365cd40b943398b6e18342e68920836b033c036806b036906b62928339035a15c406885ff023e0084067806d00d61e044b3836506b6192c1b38717004215c4036806b00d225c41a583510dfa2744474816d03ae0a6c33c873710ea21f440e88450e76457430785b71f9127461c780210ae21744923888f108a01ac03491c902d925c61ad806f00da01ac03489fd02da075c307884310ee1cdc4e986790ce1259e0368069127217444e888870cf225c429e890b06c20a6c4604781867206b408f806d00d61e044f8891112ce0d7c1a8890a93a301b4035902692e31744037806d248e221c446867910ee19cc8e1892a92cf033c036891106be242c18697a08f03033c036806b06ca0d6c4f8864b927e06d60da97a08a7f01b4034882510461f5443e83210e6e086c33c82988a4b0ce40d6811f0a4a2472293c63526ad14964f1857101a217fc036806b00d2163c1b2836706b625fc469894906960d447ec838f0e120a6c33c888720323f2219cc9dd035a03442ff811f0042033c036806b0672045429f8a211266149c4ad834b06a20e3c384830d248e4d4c4b683c1111627247ec87e3026214942d6916d117205fc4f4452794421c7408a857100d2520432589c90a4e27d48b58441086a3d8a325ca2113ea4d4a29fcf2900410ce60d6857101a217fc010806d00d601a40b681d714423ca4307883f223e491c1c789f52a7106d61868350835b01ac03481730672278c01081ad0af628820d6c1ad067224e406885ff023e01b403581b5213a40bc510833706ca25844d0813106a25afc7ec88bf0e1240cc4b8904d02fe27b20dacfc90b6e03442ff85030b5a0084062806d00d601a4011813102ea06440fd96bf14420d6c4fe41ad8672278c49c811501a217fc08f802100da01ac0348023002e59c44e78141273a2074420817503ae07a40d681b51342183c7e485ad06ae1c241a889fc867303442ff80210046005c19c81410a7e1744a44988100d640bc036909d00d205d413b8337035a06cc8268fc301b200e48f9453f8046005c19c8141123a01ac03489dd06ca1d144bf4339823e0ce47e4853f123a27744e8811500da01ac034836506b625fc4a4834b2d7e04c40ba838f12ce22ac0eb91bf23821e5c445453f86723f2406885ff023e0084062806d00d601a4011853f0c9627a409881751172064c0fd8f1f0f0214e484e904d066e05fc4ad96bf12d91e060358579205d192e010857b00da4274035902f2912008c0988193209a072c94990c08a7f1c74010806d126624842bd84ff213a4004485853f0262228229fc9210042008c0cd8193209a05fc48796490f010ce606885ff0c9614fc19c4781a296580c488453f8a0616dc2d680210a7e402c010819b0af201b4035909d205e03140358069066e05d44ad8fd903f514fe38e85030b6e16b40bc811500de01b403580690af643dc84e902f0a7e40043c0817503ae06944f9860e8f0301b484e806f21ee403428185b70b5a01ac01189bb032222ccb2f88a286732774281891d0b6e0ce42d6465186ca25fa325c50301a217fc2db85ad0042174448e89dd06730d94797897e823f0ce4325914b023e15c4b6d464b8042047c325858106721c043a18651234225ea3a1c57113765402328c021023e192c2c0873106be46844a3464b8672047c2b8806b00d2192c8a581748c97047c3808f470ae226ecc40411f8c9624cc19c899b0ca23fdc29983390c9627dc3a1858f1fb60ce432589f71fee034429985ff004201bc0358069023e41943ae94ae823f145403689f700de03447fb85330bfe3f6c84d806b2056))) (q (ReplayFast.packedGroup 6 0x66404296cd034222b20dac571312627b49aa976d0dee1bf438681b52f060f049bf82eb0dc20d44371869d029e138c7ea840d125a07ac0af8a813032625c32b9898925b0454387817700ea4514164892d265a29a40c881a115060d94527578393da1bf41da97830dc55db637b86fd0df65f34b2d91c50bda17ac17593c907814d56386870f26aa576e2c195daa6ab27b4c4985710e721be4387976d26aa18bc27097e9a7861ab29aac70f03d64d54bd3d21f18894d5637c86fd0f560efc9aa89daa43f1c346cf8119150527b6c498571022a1bdc386870f0df65b5cbe686e10d3a4fe44f685690ad660144d584c900620f9c0b880d5243e1d341d983bb2f71487e2648739252e487c0f483d50756064290fc73903f606bc25292b50dc527b638696d70ae21bdc37d89ed1d32159426086e29d33130c37149ed8dc21a744f689ab26c127b6c4985710e1a5b5c37093f92f9a054c34e81152fd227b437184ed1d324f0c1ea870d0e1e5ee274cc0330df61c34b6b86f70ae215949fc97cd01aa054c0a886f90e1e487c1fc8e9905d660ba74cc48305a21b4c38786e31d32126c0af82cb20320a5290fc0d50e721bdc1f484750bfa5d94371874d092e0eccaf692e11d2e10dc74a49ed8e1a5b5c2b897cd01aa054cb7581510e1e5bb439c86f70df627b4b7883db03d20f540af83ab05d60ecc0c886e3243e4a5427684933032625cbd39899886e3af2c4bc4371ded606671984511dd55e9e32b835b2f4e2a6a4f6c70d2dae054cb75870f13d93a6674b8ea11d1e606474c57e98e1e1c34b6b815303ae5fa2c4aca8f0232369a4e9d7cd0dee1bec4e980d4b12715c4c4987391b2f13a46cb58939e5201dc2b881150e1a1c3cb6b956d2f716246387870d2dda5f8411398839b5a15fc6fd49c78b06620a39ac9c70e69623e37c98898112022c35858838b0a368a4e3c9c7310319e43705831809e4852c17c3d52f715fb63869214afd30f6cbdc49c7938e24bc2b881150e721c3c2bf97e918be38446fd8119152a07ac314862f265a17ac07784ef092e126cbd586b917a55fa649781150e721c3c3468c691c0a046454f81eb0c5218bc99685eb01de13bc24b849b2f561af45ee492f8e1a24ba4e3c70d0b061a3c34a8daa925f36b43468db4916f045439c96cd0e1a1c3c4e388b7023224babedc70d2fb61a043458da8afb71c346d5867b1b615f6608c8c54a0df045439c870d0e1e5b3483789ccaf9b1bdc37d806b00de15aabd3c70d0e1e36cc6cdc11918c91cd66cd870d0e1e1cd46228d9f02322a0c4ee8dcf13c219e42b887390df21bdc38696d703d619f434686290c5e37546ec934704ae19ba53fc11914fd366ebd385191b355e9e6cd85832f4e15c46cd870f159a046451a81150afe2ccc0f597ccaf4f1a4cbd357cd8e72070493e8176af4f15c46cd81150e721c3438785830afe116ca938c5f1bf6384408c8a9503d64cb4317927d09c610347184d9b8e1a366c349869b1b59366e3868b170d1e2c6a6cbc1f50c5d2a06386870f1502310408c8d9a94fb1c343878a7d187a04646cb57a18e1a1c3c4db88ab02322472534c70d0e1e348c605811914d1479607491e4af2b1a9cbca577d855e0acc11f5735813a0b3ab6dc67728a60cf438556d98a9e4562a29c2eb28a55b0e1d683d4ad7f0edcb23567194024ce2b01c2ab07154abe00e92aea993014405850b3889a42caa4ad7e900692a76263932e95171c9c337422b88ba1494a7b420181c20b4c100803d057209f417894c9045522161e682d711092a16a47827d292929d65458585151629d433c86e10d2a2a6253ac3b1153a0e3ca16888710fa173cb018845150a16e41ed8a7503ae5f3ab01c5cb0ba2173c54094351509580628095a38e62054c2b5547b8e1a51ea8bfc7170b9a45fa057c58d0a61012e02580aea71314049c45597a81e16f42c3958180b214a28c4d17909ee4622abdc39906060dd2ab6c15302e5558e31a86acaac3171429752ff89c64bfaaadc3332a8f0b84126553985d6097aa9bc1c701ce1dfa7eac4c108613a0e12c82969c8b189c07a86288343068474181a31c8906860d0819d1c8d3f367e68f8e9fa703cc897802d01aa0ebc1e94fcf9f2a3f3c0cf8fd49f9b3f4c0cf8fcc966b3e3421b8f8e8d0f1a1c34c469796722b341138ab4844308841118c5e8d0f1a1c34b8b370d022cd234bc67b0d162cf2343c6870d221a5c70546998d322ce43468b408d331a643498e10a91f00f4a4747c98f4a1f22a8cc27330fd1076033841d108d54060168410a9e3085415a4feb9fda11047f551cb8b7a472aa57c2bb05a60bc2a4cc2152305525693782f0a47348e40394ff5838e3fd2a47c27d00e552262c68176a90704340ab52fd80364bf2a40c30306ed4dae1a183d2a3cb0b648f293b48f47080415c87a28eaf0b6c3ab534d9f123e0c3dc8f86a5fb00c420852bd806600c418b9202a50f07149438144a5570b4c17c52538c9207fc1255013866e404a927c20f05ce097a913c4c507de10ca900c23d250647a61828057064d478e00680130489472625e84b10c19457625e86d08eaf1d5ca7850c18cf61972856c479267142762da85e90b59426e84d8c7d06ca2f9a84dc35f06b6301a832c5b7207540ce0a98174a05704dc19550278b9a183a80fd00d2fae5cf280cc05b0485405612b80d4a023) (q (ReplayFast.packedGroup 6 0x2a0428c84d718852a0632482690dee1bf419682591d8a0d4416a824d02be47f471c876529a522b651780410dce22b47894a2f8e1a07dc2c748ad8dee1bf438697cd145e07a428c88ad04b20d440af829a915b2a04bed867b11595f363878c3f0d16310a145ce271d5e39cc14580e32f4f534c07d91f102915e867868eb51c7a5db6220844d31263c02b7bc4411e015666387868f0d0a316a346cc692b321a3478684d70b16315a346c70f0d1a317aaccc70f18be1a347894a5b81f6074c0a34a2fb1321d0c08c8a2706ce07a45174a2783d227b23a1d7f506ca5fc228cc35b06ca326c640811903d2296a020c1150ae2010428c976d0e865664bd097a702a6289ab7ac70d0e1e5bd4b7b8c36adeb1c34b7a870d0e1e2afe5f48361157d56c61b395b0af4f04542b897a12f9a07ccc2b8a278e1a1c3cb7697a7144d615e37b86fb0ad215ac26487390dfa3e7c1d783b101aa615cb8d57cd8e1e4e940fd815301e205cabd0c7390dee1bf438786fb2d9a07a40f393a502a63e7c8e2965b0ad60bac26480d4ab335db428c80410e1e6264acc97a103d2585c2c097f4af430104c4c976d31411d0ebb685710df65f34bd0874313b91bc63788646ab331c3438795991859628653e858113d9627e2d485f8b13b038c0708edab13749bc17c576d8a3207d40fb80410ae21bf4387989b274a5db47cf589b8a3207ac0fb80410e1e27b4b538a68ab831c3c9d245198ae2045428c81768447317c566822316b1146608a85192b816266386870f1626367c1b38c2cb12f0d9c56b55c18ae205c41ed95c0944f5bac1ac835b163514660208571022a1ce428c927d03825e9c31791d51d2a14642b881150e721c3c93e955b03825e9c31791d51d52289c72857a78e1a1c3cb7681190afe160c5474a2783460b3c513555b8e1e01341208209047a49f41655139831a592239ac49701de12fc27741a1855e4ea2020c04103421cd437e870d0e1e556cbd38077273e5bb4b6b91390d3e199c8a2973d07b65bac0af831f1d460cdc7395139af4e4e7c03a97ed1dea44e42248f0caf4f15c408a870d0e1e05dc0fb81f32dda5e9c71e831f1d6a1144c49cef53033016cbf657a78e1a5b5c03786f90d3e10a4bf483d4aab70104aad8041034215c408a86f90dee1c3438786fb02ee07dcb7696d7063e15948a4885b0d3e58141478e272bbb3aac2208eaeaab70f6c2b886f70e1a1bec763c1f702be15acb6b40418df21bdc0208ec7052201d4aad97ed03424bbe33b869e9d8f1cd402080752ab65fb4386840d03421c3c780843d1e1a126c72e8ec7051a3ad477082cf063e0b045a6858316b13b1e39a8e5d022a1ce4763815f2b823a7c0e0858303464bbc9aac6b5153d3b1e76385710dee1bf437d8e810ad60d4419b9355195d556e020807700d2068439a87390dee1bf4386870f2ab63bd428c843708925704af58f011e1a0d4489c84c109de0954c2c9762aab7010403b870d0e1e451414895dd2ab60c7c6048583182d577637b86fd0e1a1c3c75485192b820d44af5555baab60c7caee555b8dfa1c34387973d2ab61464af5555b8e1a1c3c75e8ed5063e57ac1e785831d2a2fdc0af83371ced530622884571ddd41be17182d51dc53b360ff82d504950106a6081a104d21cd42b881150e721c34387817302ee01acbd395c10082160c22b906f1d9a5fb4960805b2ab6189c757831f2dd9556ebf6805b02e605dc03584c101ea44f4c0c80d49d9b3bd4777869f0cce130407a86491d7a3b348fe87652a0e3b52766d55b243a3b949e18eccb033095c14a404184d20104a6097a730321c340398457088a036477d8eeb2b22394ac0cd7a729826064c17c4451dd560663b38771022a15c40b981a100825304ae081770dee1c3437d840d0906160c22b84451df6126c8a48e530aca036404b819b13d95ede3b28072af4f04542b897a6a98315c408a94c11c625e9e28c95c102e5576e05082cea9831c34aed8e270e6a38f40d08571022a1c3c0bb831f2dda07d4aee93f90d3e5304bc1c66705295306a6086f90dee1bec2b285eb01aa095cb0255dd8e1e4d5462255db83421cd471e869f0ae2045437c86f70e1a0a3c0b995c10a3238c402d92150ced5706386870f2bd6054c9aa8d9eab23126c20640418e1a00dc01d8041008e38c470f840d242a126c719843d1c6d4d1e24d9336a5df1c3c62f81191529487e133829494ff1c3cae04a4f8e1e564462f49ed8e1e5e9a456c70f14fe30fa0dac6b50d6e35a20d0c9ed273e27b4c4985710e1a1c3c0da8a4f2f9a4bbc9fc921f01aa22b40d09651081a57ac28c8ef31dee3b54772874107925eda90fc7390bd6138431341a1a6b206d44568a4f13da179490f8571022a1ce437c870d0e1e1b8c271861d02e206640dd86ab05520ce40d095db14f21afc523521f8ae2293cbe681b513da624c08a86fd304a0e1c1c2921f0bd6179406a82a70dc6138c30e81712b8a4cb40258176a43f1bf4c1287390c52189c15889d2949f27b42b887390e1e293c9aa906f188a277490f81eb0c524d1c31753558e1a5e5c38783650b0630b2527c1b5115a1c343878a4f195e41641ab8c44949f160c386870f2bba326a456c6f70dfa49320dac571312627b49aa976d0e1e06d41dd83b72a1a17a42f788ad03d65e8453480d520de24b61b2891e915b045439c817125ca) (ReplayFast.packedGroup 6 0x293c94b8053102a3bbc1be84130066553cbe0840c902b1ce40e080530e1a0f6c6978d5108061c3c26884d71a3e35649d386e72a9e0a4c017803302da4c542098814a52f1c346978d5108063aa420693a71d371af45c84a4f87b62a0493386e71d4a3abc75a86dd1ab127b638789ed274928be35a8dd893db054c93e816c923f28bc1458363063e079c74d8a4f0082247c08a87390e1a499c6cf8dcf13da2c940e0840300a64a5c346844127160f3c74a92151d2d4e2e3868ed5242a3b5a94bc6f70dfa058cc2652678dee1bf48e2815302da0a34aad4a4f9d4a0f3c7464a2f85160d5c1e381e7022a1c343878caf2bd6293c52d8119197a298474d84d119324e9c35e8b6e8517079c020870f051628bc6224a5b8e72162c3174a2f8e1e0f6c60b8e9b123e162c62b84d70dc631a248fcedd079e3a72145c1e700820a2c38783db18160d7c5f58e9b14b65a9c48e8c3f0e1a30b448f87390d1e100c93383cf1d3a3a54749858f0c56172c9598887145e3a5a933c70d0e1e30b461f84030d1e0f6c605835f17d63a6c52d96a7123a247c39c8edd1da63b542c7862b0b964acc4438ed7145f311c22085ef077661c4346428b83ce0f6c08a870f051630441b4835f1d362b1c5f88153150205c4373858b18ba135c629428b83ce010434783db0e1e28bc3738ee11d3e3c3478983cf051528be1ed870f0dc63dac5178e9a9ed71ad460a4a818dee1bf48e28153052205b2517c35f0e1e28bc5fa835f0e1e56645404a2f8dee1bf45174e9b9d360f3c76d4aa38d7a2d1253fc6bd154529d671e96f71e19296e1e583c91d2124be9c586468d1b38941e78e2c83cf1b8c34681e700821c3453a892f1b6a046454f81e91ab2296c53f492f8082079c346892f0dc629d418f8f6b02d605842c58a5b0d3e1a9c3249267252e07a426b96bca52f1c3426b9894a4cf38dc7578e7d051e02cc7614f6b80823c2c76e86db1e292186933886097f31ad462f4a758e1e317c513c6b518d124be37181e70e1e31145138d3d06ae32bc346804114b51a360f386e70d1a376435a8dce8d1b1b9c0f380410d1a0c7c4978f1302d65e82497c6e70d1a0c7c37b86fb125e29d40b5815f1e163b742b58eb10dba013470897ed2b5129d618f86e714ea1164757845308b2111c77798191df529d64978e371c5a389c36e8e11080610fc71898191c651a36387868c851730542c584d7181d079e0f3828b14ea1c3c60886b50dc6305253ac1e700821c3c1af8a750da63dac52d86b517e12a063878f0b1dba1b6c26b83c923b256f43d58bf894b71a9c34f8a5b02c23c2c76e80e915013dae53a86d306be0da40f380410dee1bf438792972d4e2facbe68f1302c23dac1a8529780821c3c94b93a30d2a3c4c78695998b16135c5f753a38dee1bf47b591c4a52f1b4c38793a31e263c3426b858b15893dae02082592b323daa53ac36903ce01043878a750dce3174565868f1ed73c4c0b597a104360a7253ac1e70e1e29d43718c4294eb0d7c0f386f70dfa1c3c3718bf5145f5fa48e2497d848e0a520f3ca7506ca0a2c0f386790dce22b63478d4e83cf29d41b3836506b60c7c14586f70dfa1c340f38d2315e631fc4be8d2d238a054c7cf86e705d60a3c1488a2f1c4e39cc06b97a683cf3dac53a8365063e0a2c02088ad03ce1b8c69d48ad86ca0d6c38793a51916100c452c6e70d3a22b464441e7822a0a2c1b28119114a3dac53a8367063e1bdc37e91c51f3e0bac0f38a2e914b1ce4b6688a483cf03240f380f114da28acbd084030d3a0a3c7548e271d5e44ec2208eaa9ed70d941ad828b0dee1bf43868d37190e264469491c51f3e04641758a2f03ce29aa53ac36506b60a2c37b86fd0e1a1ad469b8c87132234a48e28f9f02320bac535869503ce28ba52dc6f70dfa5fa41a848b78b964e42456c6330c8e21347b5451988e61aaa145c51907aa0f1c37b86fd03ee07cc0f488ad238a054c1d783b100da615c0b58a5b0cf21b9c342828b2fea5664bed811914e90a2e33c86e70d0a0cb4387802b0112006404288b70596096412193a3063e0a2a52dc6f70dfa471402087390e1a1bec517808700560064014802d0116033494b97bb28be199cc4c8f1a945f1bdc37e91c500da010406a8a2f0dc65fa4c4c48ad83e607dc28c83d5078e010437b86fb27f25fc445686e331321a9c34f82690c92296c034816b02be0a4476e85690ad639fc76282d909925e6c96398672a163a2a52dc3d50a3207cc9fc97f1115a1b8c02083c731321a9c134869f14b605847858edd1c7203a4c494a5b8c92296c76d8e2d1cea02cc2208eb90cce3b5a52dc64904d20e3c16c8a5b1c6e6274a69876d0ebe1b5417c4a5b85b2010407484b10db64ed43e387c30ed2482c40794d30d9e388c52d8886b1333c4c7708f0d02d603a471e82853127534c93793b4afe319e4bfa959906b65fc2bfac6f90dee537cbfa80d5085219b2bfac6f90dee0bac33757f18d0a1a3c66057e98d4e096434f579b83e60f5437c806f09924f0c3584a7d8dee1bec92b48ad8a320f541c780410e1e4764456979b07aa07cc37c97e9145f010478a816b1c7e1b8c78d8f0f0d3e10a42208f02915b07cc37b83b327f222b4b9880d4915b1be437b806d00de1b8c9778f1a8a3301045178f0b1dba22b437186a70d3e03a451780410e1a1c3c0fb81e914fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4cc798f8b067e0d1ca309301225d63de0a984ad09563e3c8ac8f90b1eb12c47cd58f382ee3e040a9806b09523e541e58fd328c33e3c82cc4bb1f353f4e7e9912f2a265184bcb9058a77f0a147c45203a4064efac63c06d1c82523c0398f83006e081c01f803524063e3217bc0670956020c0738435087a3e347ca804f1f1263b4c7888470f3e1f0cc7584d7079e0be417b827104f60adc7c298c71f0563c60e281631ef963be1a18f84b1d363a47cb58ed85b23e6ac75c3cf03c563a62a085351efa639e0b18f94b1cb055c7be53b7840e3e0c10893b6b14b3e1c7c18f89058e0ae4c7342119c820074019821304226394107821b019203c40798f89058e6292c73c27f156562961078f8705723e547c98f810c1600cc720842b085a6294333862d1f3209fc55858e5b03e10ac0648078b1c7081c1468260b1c310dc7c691d50522637e2218f98b1b7003c12440119f36636c0af8f7d1f1200447c2829102d63e5407897a1086e3e32c6ec36f0789004616c84bb316e195c19b824d0f661edc8b2880500220522401c26b3172195c40191ed28c9636ec6c8539262d63660af8f7cb1af110421e8f1d262f05ac7ca47c1857209ac17a439785a6020415182b90f8248ac42f87c50eee4c5c1cb82f6b18310e47c654cd892a1cea3a4c0812999169e02d8e410392071c0e281c31f2e3e2c7be8f7f098618642a9806b010e04242ff85f927661d242d3833f04166302c6ac08101063e1c7c884bf27855ede126888323fa0004bdb58d3b16e0b8c32b84bb048e10649348f990ce201ec2218f9502d6058c7c08f7d01ca071419b8882b16f09d413582731f323e0c78e94f124d23e4aa78c271087e3e642208f1d05c6195c21e91451f2a03c40b18f811efa0f3c19b93b522de093296dc0e503924b6aa21c4931f1906660cc8f87288648720ccc4c900d2390417493c3070203c4a2a8f81038a3df42af8199264a4ecc2d08347316e53c296dc6d90c9e09d416a940d00164b6aa21d4430f6d503616a80652819634641e86cab19f157c8ac58cda5263df293fd27f1ef9632e0eb81c503863df47bf94ff0eb9632639e85fea5b71b2c96d824ab18f0a3494158c585f20f3c7c0441d80fe05e403598c31e3a058c0af8f951f0210f421b844303863e4c7c68f9901e649a48ea84c327863e0c13482911f123e1c15c8f8505aa03948ff921d083a1f0ac61c071088a10ec2208f951f1a3e4c0b085530986186498a85f9003600c4086841109264ce2c60d203006962fe1368f82b17b0b94258842b085a14cc2af85570c923e5c7ca874103aa1b3c302883b10b962ee36c8f88b173195c1ef84bb084149ee299855f2a9a3e5c27884bd0e82075493d58b7813a0702c5ac13114013a6606a8e990e9562ce37380f3053962c639583b70e9962bec578f610882438ac57c43508763dbac56c6bd17455626ac48c6097471aec5d158ab9a8a1604694559fab3e3542c54ccc71aa60e4468258a7b14e321c1cc8cdeb14f0e541c98c76b03f15542a6870a96e7607c5af8b7307322e4ac0fd81f16e20e445bf58a58ab215748e6580381d248c2132d8a504c93d267a49802a18318cc86058a5aa0a0a72c51cd2f14de046460b58a1afae2842c4cc7310ad1624e3878207048161c600f842cb0af03ec3e5584d8bde1d2ac0cc1530b1d59a6b348ac6b02b01440a041a980aa1c340d457f58e1a5642bf8c05902815fa629986030b1d5f6e38684e12dad5f3637b86fd06a15eee6ea869116415e9e26380d4af43013c03c579b82823882b7bc0552fd94c5e16f86cca357188c8b150d781de1274bea506789f246ac2ca504b8bfa54cc06a4cf5821e0642652cca519ea0e446984cb199f232c41c88d3e81b7067c06d502da62e53da7e0c441086a3d9207ed04b21ae40b483380fd1f815b96206841307d2455479b85fcad7b112c87856ab803a5a9e019841291870d9446155bd83ba4702ad4c5012d21275648c836512f126fe09e85c52d9926e64dc85770b0227524dcc9b90af626faaccc11903553f3e27b85770a393e967d28fcea5ef021404392f6aab7021404482ccaa9f0f141ea5533819a022c0439814a9c31c0c383866ca3f3096414d4fcd8d6a283a49ec393072a24f20bec679088e53820bdc17b02fa47e27d1cfa31f994e8e3819532a71f3e0c3218f8ca71717fc2da85b0a5431f848b652978112021c9c752678e4e516a91cc5090b652a060198031062d29a612c869d052d296e11a97bc949f04940a8858902e527b639396aa923f00c42878191267122b635a8a6c914b07a409893a6902b102423a84a486fb08d4164428b8be64a820f3d15f26ca015cbbe41e58cee4564355411b8d722daa08bc28b06fa0d9c1b281e7022a1ce438683db022e5b9457a811913da0704515411783ce045439c83db05160df41b28041063e0d6c40a8a6903821c346918119022e046c69b83670d1e100c45288ad1dea3a5476a80e51de20a4c2c78e310c0648e40f248ad8e720704029870d0e1e103420993a70066553a452c70d1d4a3a347588eaf1d5203a42c780552fda180c7559287088239cc0b18e26902b0f6c40a8a8124ce1b9c75a8ea51d5e1b7445648158e1a1c3caf58c870d1e100c35a88a519150df6145831f03ce045439c870d0e1e247c1ed8d3d1aa234bc52d81191a9229bc0e089ed0806) (q (ReplayFast.packedGroup 6 0x447c080691c82641c7c99547321609d47cc866111023e6c17193d7049e077c7bf8f8b04d2630c043837f021e01e4be891d3018e516213ad547320e3e4c0088f8104ea63dc0efd8050c92132421585330abe3df40e281df1f16642c3a493d71f0e1dd47bf5547b20e63d47c941df8676077caa3427584ea3e22c83c4c90856157c7cd98bf80223e047be81c5317e6422c6cc0e501c23e040088f1ca3ff0b4c15c91fea89f0b64a2758d181c2523ac5ecf8d227a3e3ac52c0e107920b5c542839f056e0ae47c3836f225154762188f8e850f0a1c7c4480190762002a8bc4bb097a12dc7c78f972db23e42a42c3351f154836a5c920d010200347c384210c924f9aa27c6d905f14f3e0eb814302d94b3603793f901aa4f0c16882eb1f0e3e147c48203317a092c3db885f25994e3e03c8f1ca58b11047c7514589564f3a886c6db1f111f5e14883a5887e3e6216dc33503fe09b417082490f661ec48b29221050700240a2414b866a3df2008c0111f32513c0a5826900223e640788283045b4b4c7c1414b82be45149628f8b00223e647be82db1f2e05ac2648f951f12052c19a822c8297451403480f127f203547cd8f8905a24b147c587db0f8e1f5c3c287eb03a20cd41e483a5276a052c39e8f930a6618742ff42dba28a4b147c58f7d03a23e6c172874105b63e243eb833507921fac1d242dba28a4b147c580111f323e2419a83c905b644347ca5317a71e62928a2d14504d23e140088f9927f201a47208f9b0c9e4c5c0b5804f1f2a057c7be8337320e115422187b31f263e3c8b2913d2a2613041f3872d2dbe14cc3828707029203e4a8b531780223e647c6816b089e3e528a2c0111f3205ac7ca84551f26113c8ea8f8c845b0f248864011802203c41168f8505223f7400f8078845b03c48a28f83262e09a41168f8b2a3a1ecc3ee91651f120f24199815f1efa0b6c7ca8f8b03a20db42be814aa62f08b47c580f102d65e8403c8f951f1a057c00f98c31efa07447cd84491f26642489752c581e24c5c03c82911f324b14a27cf8f02d6110c7ca5317809e513c14893171f31513e00e82eb04c2513c7cc8667002300447c7544f809e4c5e7c692c508723e3a962c06901e24fe417580d509823e4c22a93168f534b140a5422da89e08b2362c9ab1f210b6e0e882d7079205ac78e80e124660a147c292170fe21d7c1d2839f05e20be41b782b722523e1c04087550d8a3e6a151c2b705e508b603480f127863e1c8a28f83045a3e2416d81ff04d2091ca4282490f5e48ac151422d80d203c49e18f8705b645147c181ff02d65e8403c815f1f2a3e3400f80371efa0cdc1368f89058e092415c87af166a1ea4215822d132a100c555544fa89e3e1414886672771513e26284c1099212a47cd8f8905c603c48a28f9101063e5c7c9827101d23e0c0ff824702be52147be824923da513ac5ec64f1f3552167c2833731b145be7cd86db096203a432482d101a614ccc5e8f7d00c607441278f8505ce3e1cc6893e0849f0744031833b0016488491b87b1001e093a005c009001652123e0c6db01d20b4417582e91f0a3e1ca7898b71f0648748b787c0b17b109cc5e546b8102080ca61946b1f0609a413992d31e39644e36986db09e23e4ac88c1c5038e5fae7be83431f1549ce1a1815702165faa150c2d305722a1493982a0b1cb14cc2a098e4b21f3e04c86d8d727894e2e2238f98a32b4e2c300477580de3e241c094551c821dd47c891590b5215748e986a923291dd6c86838128aa13249e180d700c6390404184ab0efe205c3ba8f9525663e3424493cf87c211a23bac0d700c612ac04180c10f4a0224305877503c6066c1e393cf275a006c01886352fa1643603189ab300a4ec47c880311f2a4f3c0cd8774b21703a47c459098a660b8cc8499070c9e3e64934953d1f0564263d99165066e052ac83c2e3066e0932c5fc26901e64b4cc5f58c3809a62fa7eec667277210b23aed32d0eb91fe622084451f2618647ca45dd9f2e177429a8f95087611043fc8f8d1f261634272840c8ff33e5c2ee85351f2a05847c091fd017e018406b843b0882111c20f8f8d1f263e647c487f9050a0f3c7c88fdd09263e2c1e984eb320a232c34e807a8bbb3e5c05f806101ae177422093c51f02630c7c481c91f22020c9e9990505aa63bc7c545dd9f2e20e430181f51f0207242ee859103ea3e040e4806101ae10ec2208f8d1f2644c47c48f9131da4f4ac61c80f107202fc21d84411f1a3e4c898849309d63e242c886d31f3621ac16c8f8b0d960d0c32b8f848ff3075c038817701ae03247208f8901ee1fe47c785571faa10ac01883f102ae4ef4a9a834105aa3e123fccf89079e0a14030808301ae12cc1f2843b088e3e347cc99030eca1dac3fd91fd0ff21e942108533320a3e2c7ee93b31efe630c0e18f9703c617342364fdd865a0d0c7c28fdd049964160e382d7108d640e7c4828503ae01c407b817701ae031ca87948f006e00147c185a728d63e14103828f3012097ac80c08105ba48821a3c45b1f3102fe1a38f1d0952054c05f8f93095a3e3cc7fd2cf31fb11347c640bf868e3c7405b80bf0952054ca309535865a39049678fd508563e34324872f260200fc1a08f8504ee54d21a3c163068d63ee0b098f9888a3e52c7bc2d51f1163ce30c85fe868f054c720815f31ee) (ReplayFast.packedGroup 6 0x4c06980c702123dfc086810b006202f40e781c3039a3e5c7c08f8b00220bac7cd8f1d1f123e14139818531f63e3a0c2ce41259a157c7cc91610865004e0848f7f006211b40098f8f030a073c95b8f96830b00a4011846d01aa06147c093c51f363e2436d84b101ae51647c281091efe01fc20e940c830b3e6cc7881848bc7157c897441d80263e3c236803125a906160848f7f038611b40098f8f00624b54a2c8f8500ca04247bf807f262e00a4011846d01aa035c3be883d00263e3c2f18f911f361dec086810b006239043a48f870d521b2c38598bb0ac63e64332843280273e6c3bd8029004611b406a80d7030a3e2ca2c8f8500ca04247bf807f262e03e432b84bb321a3e040e180c10efa10744419341048a1e4c41e8f97065a004c21086d10bae1cf4c6e81868bc73e6c014802308da035406b94591f0a01940848f7f00fe4c5c25b88010e7a178c7c78657321a3e040e1877d107a1b422f1c46d006210ac400873d1f3612dc014802308da035406b94591f0a01940848f7f00fe042c98b853322ea3e5c0e78593018220ec2f148019f3612dc014802308da035406b81851f1651647c2806502123dfc03f810b262e03e442e8f8f100205548ba83c51f2e0dbc0e791fb28a1200642e8f8f1f3612dc232877b0052008c23680d501ae06147c594591f0a04247bf810d262e03e401884330c9220048ca8f9690bb3e6ca2c8f850cae1dec014802308da035406b81851f1651647c281091efe4c5c07c84b310023e5c20e81c3321d1076032807f11061df419691ed08392006032807f039e220c060832d0f260f141b794508ef751647c2877584e23e22236c46d0c0b1814c6f8f1c8c0b00443ba8f8088db04247bf846d039e070c7cb8f810992130c7c785dfb1ae3e4a236c46d098a12fc7c78f93088210f4c738f1c88db04247bf94591f0a3e447cd84a900fe4c5c032877f102e1df441e846d0b263e5c26484c31f1e3e4c32b83e50d96134c234446d895200c400d846d08d60f8424184111f1906160848f7f039a51647c2931701f2008c0148f9b0c0a035cc8580d51f26130426184bf1f1e3e5c7c886570e82164c3bd85351f2a061442e915c830b642c7c984c31f2e12fc7c88593016e1e4c41d81850bbe076c0b08f808ef74f64400886a8c0b3e6c0848f7f039a51647c2806500fe4c5cc8399090efa030491091ed10761ffc97885330c0a3e3c32b842100261dea302c53302123dfc0e680310abe155c7cb8f950e82181497c8f92a5e304247bf807f262e0734a2c8f8500ca64243be883d00624bc47cb99150cae10bc7c759158e824c5c8ae52f1a8b23e140848f7f00fe0734c84803125e23e3c32b9511322762dc7c459098216042425e84bb096e3e5c7c78f9122ea489ac83cf9b28b23e1403281090062641c3968727321212c425d8f93225e3e3ac84c6491f363dfc0e6807f262e1df4060883d0f261e9436887411f2e2a740e680f9004600a406a86010bfe164430181f5030e3e041c981e2b20f04340858e410c6a1c2ac78c10b021200c425e84b109763e5c7c98f8f22ea44bac77c7d731d3110478e5459829e0434085802f1c82099ca2c8f8f2d4319a4335870aa8b300bc12f81091efe4c5ca2c98c31e3a637cb5081cf1f2e130c2208f92b1bf03847c456a1b1863c747cd84bb00ce09a403f96a0b1873e6c25d806704d201fc00882911f023e247cc81c3079e03943be875f289d5166017825f004600a406a94591e3a1f5c0798f92a8b300a401180d501ae00bc7cd84bb00ce097c13481091efe01fc98b94592d4347bc223803d2a8f3e641478f82a8b300a401180d503863e0422093c4a62f15647cd5289804600a40799288a46b1d2c916c6ff0d554056109820f006610b426286b2966b0c3cb5096ac85c7018c03298ef1ef90a0e7c281ff1f1e518c3db87b123da201459a98e91f0a3e3c0ff94630f6645943d884bb05c601940088f8104ea3e4cc8590151f2a058cc788f7d24420cdc1415015887a3e3a59ac4bb05c6195c03280111f0210840068b351f2e09d47c9990b087a1df4c788f94966b00447c081c924421dd60728f88867f09ec7c1427583be3e3c0088f81098603cc13a8f9531e21864278877524d23e0c7c4827b00223e047c480e51f360b6425d92691f061b4c079806700d20cfc7c288af1f0e220604082b924590cfe7c48f9b05b249a47c180f3067d1dd626180f304ea3e5430c86e109e109d60ef8f8f31be3e249348f8301e6130c0ef8f8f31da09d48ea826905223e147cd833f80223e041e781ff01ca01a4a3187b30f621e943e391ff05f23e1cc8993c30c063e2c0e381e284eb2cd40efc0111f0201a426481df00620f9c1f7833f1f323e243ba827502e23e541e7855f1fa6055a3bacf8907de3e4404183e71f1a3e4c255877508923e523bad8ed00223e0407293b131e2199c7cd8f850db6019442383cf04e248d219fc1df07ce3e3419f844b1f250cfe0ef83ef07e20f9c01884c900223e040348e4104ea3e543ba8f7d2586157c0ab8fd3277a0f2c19f8f8a8eeb077c1f383ef04ea00440a1817084eb13242a786190c9617e42dc84a483bf132403498050856153c7ca81df1f0a199c7cc93f908aa3e4c079901504e9156616c8f8884eb3e6403480f323aa4b4c457931683bf1324215855f1efa156429998050c92))) (q (ReplayFast.packedGroup 6 0x52c17580131efa074c0058f8f0a8202dc7bf8111021e4c5c07c802f1c8219443c788050c0a48dc0408083001a3e1c7c884210c92099c35483450e15052e3028f8b00163e3c07c80131efa052c328878f100a482c1d38f8503a6150405b8f7f021e018c98b802f246e64040068f8708420b9c32482671f360d3c508872b0e82279220ec6491f550e9e7c48f9b31b2004c7be81d300163e3c2a09317028f195cc5b80c1a682478c21040b79f3602dc7c280131efa072c03f800b1f1e4c5c32b84bb01823e24c6c86d1083a3c7419d81471f1503060058f8f016e3e1432b80131efa0e9c19b80c0874f004c7be80b71f0a0cdc20e410db226220a060c00b1f1e004c7be80f9004600a406b990b01aa3e4c26184bf1f2e459c7c840b78c0a0e9c0098f7d016e0bac0868f8a816f01fc0098f7d03964c5c0318179016e0e9c060916500163e3c07c802f04ce0984196831131de48dc32881131f2614cc29c8f970a223e5426184338c3217e21d3c00b28c102de0058f8f005e10cc1758605016e097c1969059074d02de7c481790c0a004c7be81cb00fe002c7c78063262e3e6c05b98c309760a3c78e88471f061d94a4744338c0a3e2c7cd814b083b002c7c784bb074f004c7be807f03960e8e07c93170f9506169e78f80821b072c03f8063262e03e406091650296051205bd83729c219b438281128017004c7be8063016e39040c283a71f0a04347bf81cb262e01fc005877d107a199c7cc8f9b0c9262ec365400b801606141d38f8504ae008c01480d7321603542608f92821b043c08896a08017002c0098f7d021a05320a3c2e91f123e1cc6c82730e9104360a38f1d016e0614005832d00263df4031802f0cce493c12f8f9b1f323e247c382eb0db263641448f8b03a204349f083910ebe4aaa0a3c00b00263df4a4280131efa00447c081c5016e0614005832d00c64c5c0a3826907464a247c9990b074e3e141468f9b1f063e2488683cf03be22048f28f8700fe259c7bf43a780263df419b800a87471924063825705d23e247c28f8731b251aa0a3c00b065a004c7be801b005e01e4063825f029902de00580131efa521405b8f1d095206140118147073f4f0cab1414781e6077c7c984af1f2d02de05b8185028e3e641448f88828f199c7c282731f1102de05b80bd0952061432480131efa4c5c07c8031085614cc0a3916530fe3e143338f9b1f32545c2364185806210b4005832d00263df401780d304ce053619b8f848017002c2648f9700263df425481d309823e4cc8580f9262e13147c880830f95002e0098f7d262e00c400d842b085a14cc324800b1f26053478e8011251203cc7c08079038a09a412b87a91f0905367c4803108561434299842d00263df407c81850a9e3e5c0e9814d22ca636432480131efa4c5c72095191f0a5a840878f9b1efe12f49eb41859f126364018842d0c9210ac98b8f95030a4594a8c8f850cce0d1a005c00b1f2e077c78e80310856002c1c6cf970a9e073e22b8f948017642c018842d0c9210ac286853300263df498b80f91c82074c257923700fe002c7bf8f85021e5a820c2c0131efa03e42998148821b04347c4414b8026052a086c0131efa07440408063262e03e4018810d1efe073c7c8838d1f0a0cec1d181850fda48841cf83a7266612ac25a83c70e7a3e047c98f9725c2062c89a43a3895213249f08f9707463e6a1c6c10d1efe044408780131efa0744031802f1c825a841c680d30952132413393e11f2e3e6c19683a38fe249d21c6ce41021a3dfc08781112d424a6a0e7c10d1efe044408780311c8213140e78f852d4210b20e7c4c500263df40e8931701f200c4101833b030a1ef41524185a4161ec40a692a5230d04360098f7d03a20a7c03180f902f204340c38373039e3e14101818524790dce26484c51f2e164c7c841cf81024c5c0098f7d03a2018c14f8179030a4f8441e8f9b039e192433392cb1f31073e0098f7d03a24c5c07c8031086614cc19a9236830b12a47cd84bd096e3e5c7c889230d5a1c1c8ba410d80263df40e8829f0102018c98b80310f26030425495630859004e7cd8f890026034c086810b006200bc72081851f0a073c7c783732d4210cc0aa826286e7073c7c781851f0a004c069803104ae10b20e7c1851f0a107478e828500c204247bf801305d63e2c1738f8706e663640e7807f262e12ec3be875f071a0f24c6c87a3289e551a1c6c0f902123dfc00981851f0a0bac7c582e71f0e0dcc0e798d900fe4c5c20e8f1d00c212ec0608793030e16443f7810b050a0e341e483a323ca2b9c39e87411f260f4c89a8f96883b04247bf8013030a3e141758f8b05ce3e1c1b9810b071a031c00d92e71f1600447c083cd31b21e8c7c1828d07a62b9a0c2c013018e006c0c2826904e64e3a0c2d8d9039e004c06981091efe01fc98b8031030a3e5c25e841d1e3a1b447c792d531b21d247c382e92a223e2a368d8d90cae530c7c194f131a63e4a20ec1cf00ca04247bf807f262e1df48f6841d1f1e518c2f1c00523dd107600980d3083911b622d8f94883b00c40a8842a830b00c40c284b109763e4c2f18f8e830b0194c6c81cf002604247bf807f021a042c98b80310efa47b40c28f8b039e04247bf807f0026034c01892b71f1e195ca88418581a6031c1748f870406518c0c28f8e839f) (q (ReplayFast.packedGroup 6 0x4447cc8f9b0db24fe403481e31f2603cc03d84c101aa63641348f8305063e14457930d1f0d0a0e0888f990db20b44c6c80111f02193c0ff824b22e21ec415c87c71f0e21bc1748f8a84c70d4c0c8407b9f3601ec0f18f9304d204447cc80111f021b6416c82751f2e072417b87c90ca101ee7c782630c0601ea131c1111f3219347cd407b9f1e078c7c980f304d20444034828304c60204041807b1f0e3e4425f88af0ce10a0e25c853884c700447c082631f160f3403398d902223e64c8287c3067d098e03380f331b204447cc80111f0201a4c6a8f9b0c9a1b6416c84bb05ee1f143e18811101e211c36781c903861cf47cb8f7f2266542c23341e384d204447cc80111f020f3c1318f7d038a0b6c0888f9931b200447c0828303c61e9c3af833fa89e3e6a141c0111f021824141426382223e640b1826285ef636400898c485b710fc7c7428383be3e5a131c4551f2904460088f8105ee3df403181c502223e4cc85826304d20a441498f891f0a3e0cc7683cf066e511c3d987b123da45943d287c7028a194417c8009099e1df2131cf9b1f1204447c982631f1e0a0c21e8f9485073e3c0888f93067e3e14c5b84ac84c704447c984b11f1263b4c8580111f020bdc7be81c500c60f3c0ef8f970c1219443d3879f0ebe211c9da8081001209c47c392871f0a0cb492741119f123e6c17b8f7d00223e0407982751f2e12f49348f83038a018c03498d931da098c08882911f0a0cdca2382db0f623e2cc6a922082233e6c17b80f300f2007c8978fdd0221098ec7698d91f360bdc7be80111f0209d47cb84bd038a3e3c1418541003a013ca5c8f8d31720f7c7c2842105221924906832d04c50bdec7382f71f263e6c2ef80f304ea3e5c25e860b24d23e0c29980111f0201a4303860509823e2413d86510f4e1e7c3af883923fe17847c3874127863e2a302c2f71f2618147c74651b1b263aa141cf9b24d23e0c079807904d20a44141460b80223e040e4853984ea3e5a17bc5df00223e040058e410a7207240e381c31f2e3e2c7bf855f0ac23e3c17b8f91098e632c2d4848123a60dfca2545df8c163e4c00885df1f1e3e0417b8f910a723e040e481c31f2e3dfc263875d313d182e2ef8f8f02c63e54302d2691f063e6c7c4827b31c20a0a2efc00b02ae058c7ca80111f0201a40ef8f97039214e47c984c11fa60f3c7c445399f1214e4c7680111f02642c265800b0bbe3e3c1e7816303be078c7cb862d0f3e12bc302915902ae3e449e982e307a62612302c0111f0239041e781e30f3e20e40ef8f9731da14cc0a985630ab6178439e8605108e01944c28f8507a60a44a294605810201fc4c48f871efe4d0c1e945df887a639a29cc0111f02182cc73433f80223e0417b8f9108323e2419f84351f190cfe034800b009e604c103833f095b3e3c0088f81095a3e14a7886571f0651943d887c70a7112b60088f8105b212b4033990b0fae177c3af81631efa07141e7877d07b6232a2efc0111f0214e61e793b4895707247c0446d83a60754bf543a3a762073a1a9c36f26650a860fe82a11f0d0d167be81d124fd0b761f986aa8297111422898bc822362fc7c2410f86a61db2086d8cd1e3903e627785bf09e102de03091152a0a3e1c7c1808105ba00f48f74013a3a63dfa005c00b1f1e41647cd8f8900163e3c07c8f850cae043c7cb80b7029604340098f7d262e008c01498b7018207141a28f80816f043407c8f8500163e3c0098f7d262e02dc3028f9b0cae093c7c582e91f123e1cc5b87c1243a3e4c3db880527b262e47c891311f1902de7cd80b71efe043c7cb85a91f22164408680f91f0a002c7c7865727b90436302800b1f1e004c7be85391f2a14cc0878f97016e3dfc0118029021a07140e88f811f1604441a2d3350bbd044630d80c701a64f6c2fc83b3031607ea086c0131efa03e47c283370a663e6c08880f91f0a002c7c793170cae04340058f8f01f23e1432b810f1f2e02dc7bf802300520204041807b1f0e3e4426385a901aa5dbc35495d4822303e47c2810f1f2e02dc7bf800b1f1e034c088808101063e1c7c885a91f36180435486572baa01ea088c01307463df207cc10f1f2e04441738f8701024c5c7c498d900263df403182eb1f1607443bf881708da211c3cf80d301f20d147c083cd2412074429985f90c06078a236c0b71efe002c7c785910b5221b47c8434582220b9c7c38081262e3e24c6c80131efa018c1758f8b03a21dfc40b80d3021e3e5c05b8f7f00163e3c1a285330a723e5430d83a70bf2119e7c8859110d90d160888f8931b2004c7be82eb1f1607441738f87010211b2088c34509563c7405b8f7f0222002c7c780310036008c014802f1c821f5c12f826108ce5f42255c00b1f1e11041a244678cc60e921d3c4c7313d0d160878f97029602dc7bf800b1f1e004c7be8063262e03e40188023005200bc7c9933509863e0406a81c501e63c741a285330a723e5430c85f90b2216a47c8808307ca1ddc3bc8811007e00f42338f8d1f06120caa84345821e3e5c05b8f7f00163e3c0098f7d262e03e4904808308763e447c685a92261052e011802901ae642c06a84c31f25043e30280b71efe172c0a5810f065a00bc1d38f8505d6099c1a28f870102004c7be81d300163e3c2a0846da62e03e49044345a87e4d0a087c3a71f0a) (ReplayFast.packedGroup 6 0x3e3c2628f9101061ddc3c8827309923e5c9e987c300263e4c7cd86db05f20f1c069810d1f0e051c7c5814d0e7a0f0c9bf832d06de0e041248f7f001e0dcc0c3414d9f1204447c282d531b2004478e8061017a001c7c784c51f22020c3bf885f00263e4c7cd86db0d99051e7c481111f0a0b54c6c80111e3a01840038f8f098a3e442648f9727a61f0c0098f931f361b6ca36410d80263e4c05e80071f1e3e240888f8505aa004478e827331b2018404082030e924f8432487bf107a11347c683e7085a3e6c06986db23ca0a9436683c707264aa47c54013800e3e3c0088f1d1f1204447c2827331b2004c324913d1f1a00fc08688130ed201ca086c0071f1e13040098649085a0f747ea810d1f22053405e8e4108d2120c95a81471f2e07248a08f80828f157c30e94a8802704347c88f9b000e3e3c260806f029a051c9e18f8702223e1410180bd1f120b540088f1d04e6002c90e87af0f6e48ac408885f054a1b2c1b786d309de120c23585910302004a0a6c10d1f22020c0a68f8902223e1416a98d9021a3e4404180111e3a018405e80071f1e09cc324913d1f1a00fc8f7414d817a3e240888f8505aa004478e827331b201842f18244828f3e2c26081d103aa071c7be8f971f024b0c2af861d283a17fa086c0071f1e26ac3248111000e3e3c037920f1f123e6c08682ed1f160fbc04584c1017a3e1416a80111e3a63640058e4122b245a4299824f1efa156c2ab855f042a3e543a98035006e0d1c0868f8b000e3e3c8ac80bd1f1263640888f8505aa14cc1278f7d0abe3e5c3a081d507de13040088f1d04e601848f7987f11d620ec93d410d800e3e3c260806f2786558c4d540bd800e3e3c05e8f9b096e1b1205ec0071f1e01bc2548f8902223e1416a98d900223c7413980bd068a0e7c7c540bd800e3e3c00580bf02ae157c7cb84bd1f35001e0058007017a04340a38533017e055a003c0111e3a002c2228f9503c6001c196814d1efa055c2a9816109563e5a0a6c00702220532003c1111f0a077c7c9819900223c747c4827305aa09348fe87650f6e217c40281e331b23e6c21d8f8d088a3e5493880731f06001c2d384211f0214cc0b08f7d03a63e5c261914927b61b4c39e86ce83c704447c281991f120b540088f1d04e66364005810d028e14cc0ab832d2f6d066632b8f9a828f051c25984b91f2206647cb41479f1204447c282d531b2051c7cd419983be3e4c26180111e3a10ec3fc944309d904367c481111f0a0044086411180223c740888f93258a04447c9819901a6004478e81e313a263f20f1c1111f2600440f18f1c822306641738f871f363e24c6c80111e3a04447cc82890db207f49868f8283fb04447cc80111e3a01b4005820703fa27d42298f8c83fb081c0088f1d03320b9c065806d0016114c7c6805b006a0fb4359411183320b9c7c3808105d63e2c7cd82d11f12004478e8e4102223e3c333925b25f226ac1f98f91096e07f4147953f065a5c441a08f7d03a21d520fecf8731b2004478e8f8304fa0f243dc411183320bac7c582e71f1263640888269051e0f249a6411183320b9c7c38f9b04ea08b425d82eb1f16034c7c498d900223c7403081fd05063e0c9a68397079a1b4c0888f808507081c02d98092a7d09d600882111e3908b60cc82e72ac5084621d8f8c83fb00441428f1c833301b40cc8f93241e3e4410881fd1f1d08460cc8f9300da13049fc80d483fb06647c9806d08ca07f47cb84c3115e1aba0fecf8900223c7422384451f323e547cd81fd0392074c7c081611ef907f616c83e50966020cc6c80111e3a018400592210efa1ffc3f881fd10ce10847be98e506860cb47c583c924d907f616c98d900223c74030933d0eca19249ef948f1f0506660088f1d0332078e22c8f98833306647c781df802263a20cccf8931b2004478e80610cce51741d18f831f2e00f413e84af1f36405416c826708da26ac7c8808323dd04460088f1d088a13c43128f9480f747341304065a4e63e2a008cf9b00f604447cc80110c92193c3268f851f1e06647c198e3018e01920ccc1111f3200443268f8f0c9e3e14324807b0332031c1088260833304447cc807b002219243268f8f0c9e3e14032c079277261c2008c0651f2604447cc80111f1e01ec8ea98c080cb00447c78111074900467c48065098a3e4404180111f0213247cb81c909823e4c30481111f321b5cc8584a9019201ec16c86e50332237c26d97a109110666064807b02223e6413f822c80cb04447cc82871f1201ec0328f85276e00447c081991f2e077c7c581c7079a09d47c984b102223e6436c807b1f261b9447088df23c9077e0888f990db201ec9fc80111f020bac4b2825f1f261b94c8882e30962077a0ccc1111f321b649fc855900f600447c08069097a07240cc8f8b05d6035412f80f305c63e4c37281df91c20f3c8f24199897a1d0443786cf101e1f0a032c0651f2e12f40888f9900223e0496d8f8880cb04447cc855900223e0403280bd038e070c7c58f7f31760662032c1111f3215647c498d90db20bdc03293f900d2002c3e387c30f624cf412594651f2207f47c183ef009a00d203dcf8904d204447cc93f900223e0403498d903c63e4c079807b098203541688f9b05060a347c280650c9e0f3c30581df289e3e5c3e3875f097a1ec499f877c8507)))) (q (q (ReplayFast.packedGroup 6 0x1c9cc2644ad8e42209c3f994bc89571c84374865c891306442d9446da37e11ae44587e3106245dc1bb441d80de2b4a1d2c3a5083a2c2a234d3010855119e17583bc883b0ffc58243dd80b24b421d2c40316090e8e02a92d087430384a8783cf31350e7e393874e872f12fc240438d80c209cc16a91ee86e7030c0fd4107820e57921a9c1f3238d0d1e12a83af2f7d0d162f5862d0982159a1a0c3051fb65d5a19fca0125290146028963885ef040c0c942ed81da0b8e02880ac85b74c0421742cd8e5a09648e281530e121bf4383856b084e5f4403a81fd05290af66398c808577612cb2142b98d7e1aec5df42a58b9e4f8c2cb42a19b823822143d4cf050e1a3c3428e0a850f533c70894cf2f010a0e23c86ae84eb00bc00d823e84c70abc16641cf8272073a127c237059d04261d4964902120d3a125d7e50651092620594fc848b47a4979422d860a04cc194421182a6162c0ef825904b64bcc108850b084e15aa108c1e303fb015c026817283c700d4091980883bf0c14b9e41cf84764d9a0d1c5bd0c5d06664ab860d0dd657e20c3c08b2f4d00160028fb31f5e0ae47d841818302441436c90bc830b35cc35d8de683031b5c36d90c6829b17346ed414b9b7a17446f041479bc636fc6f94145861a5aa2088c7010e120d3a087c41f0cbd04367ba8f790e823d6a060d8af089a3da205fd84d1b2e035205ec58912d502e62e29612816f0abc358406588f21ac2008c03522321024ab0400f893e1294006c0ef0155002e38386ff069900260d6811f290d001e0d18884800b001485182bd20e5001616082bb20e100067c498ed000e000400298f5278900160068f7d00220612000c0111e3a4efc032800900023e14002800d1efa001c06b80111e3a01848f78037000600fc01e87cb1f1a3e0c19680be800b002c7208081010601fc7c38f911efe0e048e985a30e7500063ba800701ae3e2400783c7021e1dd400380d700223c74039806500020012007c7750012003c0028065800e00347be81c51f024f140e98f9700223c742268f8d31ae115c7c792b31f2900167c48775001a3df400380d70192004478e8061244247bca6b87b1000a14cc125841f0c925472007c00d1efa001c06b80111e3a020403f80b91f0e3dfca7487b480133e2400780111e3a002413e8273017a3e0c1038f848013001c06b80111e3a00347be8f8b03a2002433a8f848013003c0068f7d1f1607440088f1d00c2001c06b8009108e1d940328f8d016e00dc01e8f83017f081c00380c7018a030c0088f1d0016097c01a83e7051e4e2c7c740b7801a3df47c581d100223c74030800701ae00248f7406580223c7401f80b68013003c7c5800d1efa020400080091f0e01947c18209017a02dc3b287850f4102f600380c700223c74134827304be3e1205bc00701ae00440398f1c80cb3e2c0088f1d001200347be81d1000e035c19a80bc801f00347be8f8b03a2001c06b80c500223c74005832d001e3e140328081010600247c38f91041e02dc7c689f51f063e2405ec14523e2523a05bcf8900ca01fc7bf8009065a00347be81d1000e004478e800b016e4f147c083cd028a497c3c6819b0fe2098a05bc011089a3c72032c00d1efa07440088f1d065a1d547c4400f801a091c1a5400d801e01947c785571f2a3e240068f8505aa004478e8273000e035c22b8f93016e052c3d2864930fd02de00780651f1e157c7cb85571f2a3e2400380f51f020724303865080cb004478e8f89001a3e14007853300ca3e5c2a998f880cb0b540088f1d04e6001c25c80650392643a032c00701ae0664060400d801e001c0088f1d001a3e3c2ab8f9508ae02f2006c00f02a63e2400380d7018e004478e800d0eca523c7c1820704be0a3c9c5400d801e054c7c4853300ca3e5cc7680111e3a3e24142923b000e035c06380b71f160034324826527be445413382a11f05003625c87fb000e035c0088f1d00c21084220800d278a12ac42340b789721fec00380d7018e004478e806103aa211c20e80b680cb001c008800b321a4c52007c00701ae031406180111e3a002c7208157001e3e3c7c480651f0a0d0c1a483411f160b5c1e48285318e1d943b687eb0bba1d7c17880bf1f06081c9018210817f0adc1e482d7065a001c06480c700223c7415c98a51f0e644410782b51f020dbc0fa98c9074101960078f8f03323e2416a80111e3a09cc0078f8f0016055c05f832d000e035c21d824d2f6e111c7c6844123fa02e47cc93c50eca640c7c0400f800e0044007816101ee002c0ab800701ae03240088f1d1c8254d47c4912f1faa63dc16b86370e5e01947c2400f800e004400780bda78a05da009c57b0b02348a007cf950022115c78e400780223c740038f8f00263e4c00780bd09923e5c0e481d31f023df40b081ce817b02f40098f93000e3e3c00898ff1e3902f600780131f26001c7c780111e3a02f47be81d3071902f60098f93000e3e3c0088f1d0aae073a007c0131f26004478e98fd021a3e1c04480131f2602f40038f8f00de3e240888f8505aa004478e98d900c20f9c007922101063e4426293c301aa3e2c0a3916f22b1051e0038f8f01063e44262913a801f04347c3808900263e4c0038f8f00de3e24007842d27860354215916f1f15003e3d880111e3a01847c498d9017a04447c282d5000e) (q (ReplayFast.packedGroup 6 0x4a9459c92a986ba3542952c36106be2bea94ecccf1ab20e446854a2994524a7452b836114dd4a761ae836914c128a65148a3506be28aa94dc04d04813f6e1fa8fdaa52b1d34300511bac5a347a58ec5770b022c7281ec72f040e19b412086370f1d40de6ac8ccf06ba2d02645c361191540d620f857521a5400e03b81f501ed3ff627486e29ff7446c7028dd90ae636d27fad11505293fce6fc8dcd0ba2384a6adcd5b2ef238720e1cff30386072c7fd4ff3a06a3fca7f8c63d055a1ab20e6c1cd039607140e89036839b3fc40e181cd1ff93fc67fa8ff09ff340f480181c31ff140f60e581c520794a2615782caa50f08d4195437f86fe33d2940cc590bae30f293fd69d1bf949ee31d863d1e391e0e8c087832721323e6479152a4eb01e4063825ea04b0cdc81252738dc61d2c07997d4a4e30d0c368526d8a1215a292fc5391b092f765e986b517b9440e88186d921752b5e56e8ae30b022b5a91fc3d530de0f6a5d0cba11b0e1afc5e94ba18d7a1aec5d0523d953a17e2292c57522f6149422e44ad895a20fc306523bac1e29ba91bc2ad0c7a611a915c479265d484e2bc84ff0b9a4a02906c31125150866156863d0431482e2e59348a3ff0fec4da51fb8e36173c3a351f38c6647c62019418a3d705fc82c51e98fca1f9c40f879b106a46740d286072a75478e8d188fea11f423c43a4a5994b21aec52e51c7990e1aec63e51c58132484c91251ad8a0202f42c489e51e3a0f9c29451a98b9661828a5c017004601a4035914b02da05d42c481408ddb1bb439b51958b0246728c8c69d0dc1461e371869ea2ef03c49695175803254028b8c715283145be2e7846ca0e320dc41a87e9111e41c28b4c6b70d6a36228b3c39302fe47043ca911f0fc241c28b2c29f2ac54586018801f0281457667686bb1a01455635a86b719d544c63989130929b005c01180691299323ec0294b29607323c1b08b02a28b48fca40446d82fe11b2833c11920cd450e2b6980d0ad544c62b5910d82220bac41d50d781965f5c86b50f180b64852524d6631491436e11782370069435e39891eb3141430606583c0a17b0364a0250a38a02286a847c81d233941ce1c99071b052607282cc391290140e635a8c26a0432c2c35a8b0ca02b587c611500d967235441b18c5e8ec71d8c4da4fdfac560d94b134fdd98a629440ee8c109fa7138c3734fc186ca34723f9c7f32aa53ece28485f320761ca499285689f63426cb194faf823e522a7d5ce052ae22a7a7cdc52328121d227ccd4090641285650a942e9f2f0ffc26884632f9e569c03894969f2b561460a4f93a34626d27c8cd4f2b16317250ac553264a28527c7d8a731513e36abc935f1f113e2e62e95a51c213e261c9916c9f0f569462e4bef8b0a2fba7c1c3131ef21c240378f1d2d9e3e0c2964f85832216c27c1c315061a3de402c804f2f613e0627f85d70a853dfe1cc92469efb1c5c27f85cd0e6e5cb42a14f798b12456438386aa9eeb5dc43928cd29beb37046fa4f1d824a04d401a4e458aea56ca084c3110211390638e96649bc710fc7e04de18e1a56a240ac5b71029247e23a891e9bb70374a574dbd8e2a43026cbc1f7291135ce259949e890b12148a242db8df20b6a582c5bf26e12b4e16291a88c2f185c86b4a8b8b865d42538c635151527962c4960093a31cb480648af80da22ba2cec73d2f190bb62db859c836706cc17649bb8e525cc24c4c5012b2d2616077934692d701a48d648bd8e1e22f24b3d1bf2f692596258972e92af006c94e49238e1e50e247dc7132dcd23ae2e3972291c30c3cb5648df8d1e581a059cfdf01664082456c3e707e214ba059c0b3211d2216260875291074564a8984a2910303b499b486dabb25852435c501234223ec0c9486781da53e205ac33704ee47cc05a92c690bb16fc3174847a4161ec4c6d93188f230ad4a84879101a65b7c216449980aa0fa424c8410907b0374a63483b8e0254c2060c0c1315e111421e84371ebd0306060883b08a211247b3483ba1b6115c7ae40c18182437216dc6ff0e0e0b6a41cc1370179201643a84f92709200627b93748ff317448b547f3a6fa61821c1c3832c1a5b3a3f8c17f27e11fbe2e595fa8fdb5d6c39b47eb8b9e45aa3ebc4f52b2604423e4d41f0e6d1f062c689ba8f7f1cacb5b830d076e571a3dec4f9233a165c08a97268f73160c8a147b783d650ca3dac42f21f11ece2df96548cb318cc33e86588183030487847a98a065a2c95644ef9c8a13bc31347a78da244541c247a580b65a9c12141a5823206923d1c40d082601548aa47a1aad61e846458365199d1e861ab835b1ab11e7eaac97408f2701f403080d920711e4615a863501a610b23c7c24520211e160e481c7110d1df6698811914e11dee4568a6a8ef303542fa92348eef03543bac5f50e951d76994847d01a91d5e2e185288ea718948b1474985fe0c8203dc34f06a20bac03d4741852a1b4617582668407080c3ab46cf82fe52022cac19d2339121e27f8487091a16548c891788d8b0e3c2e5984e8d530ea433ac30d1f3d19463cb91c08c9f0e645be460b860621a2304c5f30c0b16e4a1a45e38be6178628493908bbf401c97945dda36a4bcc09992828ba7019438290ac8b4f0e4c9234559a4221ac229cc4030802358a267c50308f259c429744b98b0a13342e9917c895f) (ReplayFast.packedGroup 6 0x474035806d2aba0d2c1c7883b065e01a41b2817302ea04540eb800928fa265c4b6931303d6427445c89e9238205fc9508794801301a408e806b065e0d940ba8173022a0d8c471806d2aba0d2c1c7883b004e008c00b97e300122884b2f983503d616745098141143610143a395830b962874b288410880b0fec03680691116212c3e7829b052a19e410d83210de2282a102c81b104a447c3fb874707a2176c949411d80d601b4aae834b071e14f441d832f004a15c408e97e32cbe0c341a887110e62047c10283651442284c4ee858d083e27244cd83e31036447c41387471f02172c4f485b526ae16b49d586ac87c713dcb8e42058ae224e4499892b123a1a148e1888710ea16342eb881d12362484b8194a5122d04762b8832f00de01b40358069107614f44d0893306d2047401081ad13ca4d2406f891b0b962484aea892b0307470c4f7887503ae20744bf816c823b24cca3e890f112601b4035872b06a20bec1a5838f107615c402f89750b1a247448d871709ee3cac33c873710ea1f8c40e886906ee0dd4102811d02f24274490411d89ee146c7e783e3080a05fc0c1811c9e575b5446049a18ae20cbc1b1836511c6265c2c689c9133601b4a3e896d00d226844f4919d104a1f54a018748934301b4035872b06a21bf4198499b80d601a408a811902da07ac45c4997865e0d94036806b0e560d4437e883b00de00840d689e52692037c8a589c90b9627a4b85912b1361264e037806d00d6261a4c6c3372111261e809901c930701b403580691e7e0cdc795497f822a46724bac06b00da20ec0379835269217b4bf1496384e23d0a49fc06928ea09b4488c2711e7523be06880c525310cbe4c6832f0d6a265a464c06d00d64094849432f9336033c464899311de24fcafb891112ea258c1de832f13420e647ce899b1192264c47795f7122224fc4ba8963065e26841cc80cf077a01bc0368069004e005c8098337083e3cfc4bf844508764244844897b8b12104a197c8ef133623244c995f7122225d406783bd065e1d324bac68522be4d948cf821b022a25ec4c68583080618ccb1b864691df0cbc036806b06a214f437e86ab0dc6263435d873b092a25d2464c32f00de01b44648987127d2326197899b00de01b41b088c90d3a4b22197c99b01a201b401386ff065e264c397893f06c2232434e96de865f1c0c197811f11de225e062806b00d242340fd889702e923be4cd811f0e061cc449f8361119261e447786bd13190cbe381899b01a20314037806b00d2005c197897f0e521cc449f95f706c2244446498790b164234b6e8175278e02ac09b92e12dca0302197c99b0d0a1bdc036806b0afa0cbc395834b13420e3c44385d713060cc62da873a865f107c4cd857d0e2201bc036806b127e0cbc84c90090b1a0cc49e9432f9336107c2be806f00d60cdc19790290b1a4f4e4c6897b0c66100c9e7c4f728314f16037806d277f18d4aea53b9a94a1c149c853b785660e2a9dac0592e0d4e3e281911c9b2f39a403496dd1b2e16240d6538baed2282a99bc7170e3225225e8cbd10d7e3612734d2871cd21c1c99b919f07aa4d9e8c186ac8a5f4d9c7348709026e0cac9c5937d0a5d4e2e9b381371cd21c1c99b832b233e170c2db823f003e4e2a344d38f0d121a4c706538f967219f459f538b8d5612040699385856a1ab27ebcde31ee63f5c879537d80b64c429b8c5d12bf54d9e73493f9026e0cac185933704760f6c0f983d5006a1c1c35586ad08f64f0a9a6c6a70ce54d1e2be8bb0a6830a3c977533fa50e2e827b6c6bb1afd378ea5d8de31ed94cf667586bf16f14cde1848e68a667137c273904aa5371714298528181e205acbd08530a4eb619c98f50c582d618aa36bc6d70dba43128f2c6b51b69312634786951f0d30ee61d9281189147362da85bd0a2540f638696d71e253e0e25891e48d3305ac1ed466b8d321a3ca8f869b166d084e6f485cf1bf504a670285831b49042e1f3804f00d204a4109810b04b2096c03c80c3029e00d2085c04f0252084cbf6866b02ae042ca4196a08cd704a4109804f00d210a493a4213809e5fb41f39785085a158c2ad80d302a64734133412987ce40f40949115085a26ac069826704261aca094d03d009e5fb41f380690cd6104c93a80cd01a60324264842900f2094c88c96a122323c747bc8f83025254ac0b88fd12aad49d61f384130cd65fb421585010b1252ac09291cd27f200d281ec04f207a01e412897ed07ce0964a2f83112f0a6014a92938925a140f61f3804f2fda01a406180c92fae10b4215825b0cd24b1a146c04d040e0a34c49807924ea031cc71903d0e5e030c034929b060a4c043c7532988725af298cd17707b54c5e2e4873aa61b43ac87c843522013e664da81191f3140f6146804d00f2031cc7180690186081c93a8207207a198c12092a50d554866074930c8b4b01fc90c44c78b4a131cc06530d81ce414a97ccdfb1b9e36b49a98e14a5e305fc92852e7a52e0f0296dc7310ad652cc38492c6a5ab34f46ae85d71a854b362de8530a597446429752c7ae22525257ad2c7259634f41b08af4a5970d7c1ae8b24a58f2b64657836919014b1678e852ca56f065408952b3860a0d3a692c4ff1a494aae01894eea54b022c7ed878e990f1c2c287c5110a1e00d256fd2a5198a2b7c1b48c86a54b))) (q (ReplayFast.packedGroup 6 0x1c3c8a083da80df16fc984405f80be472c037805f004a023e04788d90d764c1c467408f9b2e0022037c05f019e017c09b81ac80bf01bc03480df001227c402f406d8b9653ca02fc00900d201ac0b681d7016605cc2c785710042024c012806d011e0474a37834b00be23a41c785cb0e264e5208ec06900d605b40eb81730ae223141ad88c1064e25a43aa85cb030627bc33c811c811f0024034806b02da07a40eb80b302e6163c2b88021012601b414d86792922023c08f91b5064e1d540c1c5cb13de57ec389871912c24f144aa411f80da01a414d86790042024c004806b023e060c2e5853d069651bc1c788871272273c08c88be8a7b14f4ab295e72bf514f6451835b1141060e0368069053619e4049806f00d6017c2b784f503060d6cab288a28307246c48587190e6e21d440e94111249037ea4880c081670024035806903ee05b2049c00901265bf445c4093939201bc0349491018200244f8802511c6023c08c8933016a4e2a047c06f00d23c847f38fe308763c92012c08f0126008401280b309ae1b8c50e4025811e009400483db03ae1ce40498021099660eca3b85c313d2272427c857f0c2a210440e9411141502ce315806d00d2420c13b8f4e812700240378069004a3cd41ed86210c460302012c269004a1a12047c009273e02cc03680930b1e023c3de828504ee4212049c0b3004201ac034836106ce14f448589472dd61a6c04988a30f02258406f894b0dda172c9e2818312a91bb606f894b0e5200243aa874f2df60c9c1c7893b022a05fc8ca881b10461f8443e86ec8f0300841b0853d128e0d9c485869b2dd601aca16887510f621f440e880b108a3e5c4a287810b9e3c8c4a54781a85a21cc88f8713001257ec92c91be8a7b0d9c004806f00da01ac453946f03be20ec9a4838f12725bb42e5869b110d02ce059853d019e06b41b08137236a2522067c589019e5272059c53d004215ec38b8533001201ac0348023035a0d843c0919f026e06440b691b503ae1a6cafd85cb0b9a02ca44ad18f1f7d224e09e936d0e1214aa012d309004909ae1358e288f7b01a40368f4504e23d423aac06f00d65362378c5cf0f79009600b802504811b36036806b2f991a1649f827728e918ae0368069050a258a2ecc43b20c5024e004806b00d207a404940b580da01a405a453d8b1a1016004806b00d207dc0ba43e38b6e4dca197c8870d99081605482ce823b537c46d40cf826e3eba05ac235052902ce29f894a812704bc0b64091860e5d5202fc06f00da01ac41d924a804f04f4c05956080130024197809306be02444a783fb080602cc4a34009865e0244049835f0012017c2b88369118a253c03480270166251c05a86bb128a033c08a852310461af435a887d11da25648e1987d0d3a2552067c0c500d601a400b816d250e07ec90380ab0c4a129a05aca5b080902ce02f8009018a01ac034858d0b1204dc44b816d0e1202e40fd4027865e024c1af80910012017c1b488c5129e009c95392870809024e197809100be00240678027002e256c1ae88e301260ef44b683911326260c223843b0882232405a80b3083e25ec4ee40b380da01ac034802714261a74953816d11de02ca05ac06d00d6263480d4093860e61e49c54091865e0024a3c872b00be5f8c0488a21310e284c035806d107614f449189dd083e4d9408a871106960e3c18285710e1e467c44b816713920f8c40d911f104e1d1c7c094ed0b9627a42da862a81234d9408a915f28f21cac035806d310e20ec29e89230ae20da48cf8091143227644e194b5201502468e188751096207404888d31f9e2342048c68504364dec04889d71f9e2702048c6330c8e1af420188f680bf0024197809328f21cacbf19365022a51e4395871100d601b41a5838f310e20ec29e892300de01a40ba91bd233e075c02f89dd142628844e4841f09ee15d47b490992052081428e405fb10e01ac036883b0a7a248c1b480b500be023e2c1857d136d017e035806d107614f4491805f11a64dec47c86bd13ad017e08a94790e561c44035806d06960e3cc43806f00d2017c08e89cf11a2270c44a937b0d0a107c47b91e1110e47647b48fbd0122023c2ed85d90d9247ba08ec06d00d23f3c411887d23861cdc4de88da816b01bc0138017115222cc4558583083e104c458840321b9024e035806902ea075c08e8009065e033c0358069004605cc0f58115026e024c9e385cb0bca17b40c983c32a5e02d445c89e91442459c4b640b586be228c4a5896122ce24ea049c009065e02d4049835f06d22314c3c894f080b1af44764093816a045408e80090e1e0cbc4ad89dd117227241ae84f70aea238c28e9879104a240c3ce81ab012644944d840b5822a002419780cf00de01b40358069060e4c7419183bd080a256c4ee89c912da15d41c8904120ea40d47ad9091204600f405a440580da01a41af8369266e25244a388c50afa0a647e7867929b50476004806b00d25232004c06f00da01acaae883b023a002420281ad023e15aa202c06900d624cc0ba81d702e60cbc1b4889300da0d2c1c7832d00de25d448e857d080a5f8c49c965f1256539c34291c31ed240a48ec888710fe1b2436385db0fee1d541e84405923a15f438b81eb1142075c08a806b00da20eca3e9313121e42744908f2b238219e4ab787988013) (q (ReplayFast.packedGroup 6 0x128a841c98921054216ac0852aa1071044851455b8e0a156cb7c50638cde19c431b92be802304c4008504b825a243a820c103032d40d62eb94a0a0530a1c33582590e5e19e47a35025a88234ea80fc12b006940761889850a03756ec62e5013876e519a808d58f187d4026b268a50979f1ae45e75005abc631827f3c5d1272908b611c822c9fc70fec3c14fbd860a46d47d9c87106493ebe6a6836518b53e7627182052f8259fca514f97a6ca0c1c192823104721c3c31a8f69820e5a427a1d6ed1e830d6cb754f3f8a1625820fcc1f907b53cee23f80b6927f247449f4f35860e073c44c8f2b83122352792c18d060e276a235c39930be173c0bf846a9e4317149844f1d8b6a4c2274cc58b2ca139a62c390a28b2b4fc42ca88fe8c1713e430545e58bca49b242ec4e310b9365e23f86aa939f02a42e381bc8a7f0e6488f87e1234e172ca4081790a7d270e4e180a9139d174e0bc829f0ba51e062e38780990f0d7cbcb4a9d881a0fe2262d45b098a4cba510c05304812876ae28354816b02d43a640c5a63e1d343a887030dfe03141c34a1b87b24c7c3a891510dc51d1637087450d45286602d88e2942b48f4a1f4a1391c600244a7814f256d282e146816c905f20bc2cd462b8e9a1d2c05ac62b016927fe14f80648a5f04dc734852e858f23b416349fd9e52266a320c1370c8127de09b91b4918b17cc46249f5aa1210ac93349e98492243a4eed02b064e08ec1198709151624ca4ecc0c703f5275e2fb80d4939f1714424852b0a0e57b24e1c5c5109214ac29885070a0a474c4e14623895e188a4e4c5cd2bf5270e9da8410802304ec00849c1ad1e0bb24dec0a92bd90426b248109032525664dd8958936f0eb43a6400980124b2a4d8c00925b52686004933293370024c3449978012321a287c0090a1d264e00492c6931b0024952498380124b124bfc00924f514be004852e92f700248d649758012436a4b6c0091e3925a600490d68ebb00243ae478f80121e3a3bbc0090eed0e0e00483828ab300242ac421180120842125c0090495078e00481e2830f00240c341078012041a4b1c0092a2925860049758859b0024166495b8012407a1a0c009068102fe00480be92b3002493a49558012483a4a7c0092405253600489f480230024008494b801262824a4c0091d31251e00497d0928b0024825493f80125b8249dc00930cd24e6004968892670024808492b801260ca492c0092f5d24860049812923b0024bcc491b80125f9248bc0092ec5243e00497d692170024ba5490380125b3a47cc009251923de00493c291df00249e448ed80124cea0f7c00903dd23a6004933490e3002443840d58012035201ac0090069238e004911891b70abc46d43a7a6ae0abc38386ff0d5e0e2c1d3874a91b702d43a548d98c765c5246bc30d076e3e7a46ac18326ad234e27b85772e191de600493f908f20a0c46882a9232e1de2468c4790506529410b86ff117f0ba43a640cfa7f2033c45f96290dc5233e4538326917f00249fc85e90ea222fc2749866819f002406980c9019d23263a8874b0e021bfc39585ad275a1ab2462c729142a3eca202c5e9004210143a887010e561ab49d6909c91834c3c2d748bf83ee618a45cc12f274d22ce1428f4091631c3c18284689157045432048a989c616fc40c409f8b8e027cc1148a78e061c1c18488a3a6ce1d32450c38f22d91a6e00493ff112e1b8c39d84e709be1254c33869b0d55226e232932e912f00249fc86f70df21d343568f1f0dc60ba493c47bd801244ac9ff94270df23c7c15489fc8f0302a4bd581bf08ca5ae23b0c63530b5182e305863f29ed1d5e05481be8eab00249bb462b85d2085c3159498816b1abc05a86ac8e8b0024a1f941d0e4e18d499795630d0a2a742b6862b09024f0c34e95d530b65b6c00f98930de749dc37146ed8d461b82366c6f306e91a6e37f874c8d0b499c2b6932e8c571c04263874a8c47002491f4621855e5a6c05b453d85060e0485645118012143c4fb8034880b1bfc01041ad8e16060e0049210823f1624424411d8246037a035c1cf00d5037e004977481a30024118974b0c76321a067c47d0ef103161d386aa816b18ec7fb40b38b7211e49c885af225a14440c840938af657ea047c3b127dd01ae004954b271a0aac287406988121d5a02fc3810329009600481392fcd008e12d977a804317a43a5401788064012004c02500be024c01196d511c602d40628009004215c446084cb00d601a400b816d03ae1854420881d011e234444d835b232a231446a983b0d9a466a00bc167002d002600480b324521d8205ac405001201ac03480d111ad008e02f80b50ae219e404984cb004a0024062801703ae07dc4778021035a033c30a88411086207443b802311c6226c468940b0e6d008e420881d0cf21a7408e88b91266272450581192cb1005e03580690046005c0b687610282034606781ac818b00240f483db001102d6004806b00d21d1405a805f080a031205ac09300d62532049c05f0126017c05a80c5a60e60ea05ac0df016a017c9c596d5004219e400484cb01a2031427883db0d3a075c2c28615023b210c43b8841103a50f439b89ff13861baca0840df8012017c265802511c6037c010983b0b0a4c1c79183db11a223540eb84f90c2a210440e941111b1037e02f80938012) (ReplayFast.packedGroup 6 0x2ae11a93db04d20f1c18c832d236a0dac3ee876b0cca02ac8f0835326d60a6a640d87302e511a63878323024611a2576d1dd07a91f7e8758f77300211347ea9100850b425c21d909884bf51a48ef84f084030f1c0fb816726260564b6b904f20623ddc83e81cb2186080494990a9249e427a05dc1f70b1e5b5c7bb83c70632430c14280bb04ea097c0ab81fd20624a0ca8d947884bf0f1c18c832d048a4804a8d8d248177430c070828503ee0f1c18c82b7046602ec12f909f05aa0bc43e387690fb6534c1b58fef066e0564818425fa3ba493c9f9825f1902034c86c95bf0dae2bb205dc0e1050a0f1c18c832d236a0dac0ac87db0fbe40c43e3921701760bc2a3cd09f066e3492a3bd52d273e163a6edcfc52152376c86146659eee42f47e244698cca4c048ad8468a0db0a14140827720d9000601d803900013d367a584351e993f5e14d86d107a905f60be8fd68e831d041ea547580b2016c1954fb9807e3ee2a37d0bd29a60002a36d4d1298951ae6e78de90bae385236bc6d7220e430c36d9100829b198cb6d4147829a051a703c4d11b21371e01c922e9b7f56fc1ed41479b8e381c2eb8146829b36fc0a68146a8d3034c1e250478876411a981c3ff0a491796398858b02a61792674c5ed2605339667285cd19d115de69485771a6d519e0188190a8cb1cac010529b82624a6aa30ca9302fe379aa2dc30d123e243a9ded3bd12c6251a69cc7150e2e34e2831c72b04b250fc34e9062a8b3081410d8646a8a321dca1e531d932a14b4a4181728c17207430549dd826e2772283d40f0a0d1e068ce94f7022a1e02640d31d190120e62e18838a89f1af45a44c3d8b1630f2a25c36115e1511e4408176a8873444a7b8d14a883556cb9a80d4917307ac45c4c2d8b0615f46164d338afa367261ec1eb10b918be61e8c2d0af630ba298c131304a51044b645078b7a16342988507250218ba691cd331a45141e2c6952b02e6141c0ab544186260aaca1cc2f7071550de1f497a8a53707ac2e081c101464e9c3e0858d286e4a6aa19c0572a3550be48d8324a7e74774927934ea6fb528c49097c0a2ff4d2c09e937d004d3cd626b8d78823b0c1c08e48dfa52e3cd2035d41b00d51a2646f86889eeb1c5c7ba4f818e3a3e027bec57b1ef918e62bd917e804718e4011514d89c64532449c5c511252a2e2828a8a82f701fc0bd4791a2521e42108c72d0421078e0f1824092b71cc44ad51ef80c247ba1c6c0e107190d063878340917b4fcc45e47a98e1a1ea21d0c2850741133e2dc84cea1fb0394c824bf388b25db2542c0e11509274e07a89d293c72fcc4f14ba5afc2160c2c28ba499371c4c38c97910d6a331a643cc870b0615f464d50ef87f21c043394f7ba1de43f421d8f7aa83f029c167540d9f1e1af45b9540ba87e0ecc47486e4a813324c1af8d18907b01f441e49fd8bee27f2a02c6372e294b9e06592e6a80713c4250518ba3160dea9f1c137301661b294fd2971f2d3496854929f213d23be1dc88ee9a473494691510f9236443a9eec36127b9440e98f85f712751b5e36b91028f030fec3c053e1826217140dd53ddabfe2fd2887c933005e037a08ec11d26c9322e8878c8b15fd4f6e11c93d084a7094c4714ca7a7b6329c64e53db8b0215ec64d4fa582be3e929e9c1191f9d30f62c0857718794f2638b87191951483e38b87191959094e15582529b7736ec90753c798a6160461853c58e321c546604ca78aee329a9e1c1b102d9435e051824e9f670074117988a9b8b0c1c7d9936484cb099414d4c89ac96435a0a5c14b0b9e37125f9cbf306b6577a5f9cc8906ca2fca640ca01064d04e609c823904623202129c25328d104e6192832b0272246a640c91b004a0c9a581c36519012b965728b0295cf0d841af8ae6a76b07f412152a7aca62d127b3d2a705913d768df884882fb05f4a5b8f5d08963d9a9d5c5890a02170c034938d92da02f209fc91b027e0c9a9c5cbc70d7e35e29bbd4f718994dce2da8f84a6db46ac1ed53678afa160c6cc533b87aa3ca44dd893aa66f0ffc6c24f698246258c7b4533580ae4d92130c20704c102fe963872b0b7a163405f5333823234b2993c07705394c3e9f382c8a5b7014c02b81c0a59724940e04a2b94562b9c0bf8af6a59326ec96398b301a94b1628692c4a58f0eeca2b50698be64c9a826c8e3209918be0bb91d50c5d2c761b38c6296272c7458941298b0a04a2826c96d30d93f0e7e1904d033e41a269ad3e70d5905be090816e8027004c69a85771a4d4b163989852a57f0774be752a7ac8a0b2a952c04f02e54a8637f807aa53305cc8bb8170a51b1744c30527f89ce137c06a527b819207ea93cc183132549de8c281df24eb09541e041f1871e07c2936c365188148fe1e5860ea47b0d9463352118066007c11f520fa4fe377a903c1590695480e6298367165d470658f8367187d085e10b86ae834716340fb81a2a37f140c2db8f85020616c2814d881205146b606485fca2a31c34281870aa2971c344718946a25b5fc40b6511996760d9c63050db8b561ce438550d7aeba368a589cb130af62c52851c3bb01a9407e1da80d491f3421447c413f827e407a84ec133047d424e2e190930a5314ac294840912d9424e2e1850511c625b42058530a11318e4382863712da14aa510c2c914420b2a1d1c49f0746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c1d293f927b642ca100c0ab074a08341ea8f2307b64fe412f930904ae50fc9b283c5018e080212bc0ab074a08341ed816702b2095c19180571e461c3c12f915310ca0824ab1425787b63c8c19293f904be3fa2106c25708aa0e949fc820d13563dbc1ee832b064e1c1c20e84a128ba2b4c35843dd8a9a1a943308057242a0f72330c54d0d4a4fe40558325061210740998933084636fc1eec9f1089d08361d293f904ae02ac213820d06564d94193870706160c2448d890b04761a9c3c886ac841b02ac12b842908aa0f7402b92151b7e0c8c02b8661084e1c3c43886a7047e0834c0f844e87bb02ac21383dc8cc31c3c42d8057064608c443286610cd20a6a42dd78305390f7619281331235095e1d280ab27f2095c79183db24ae097e3719197220644d212bd3f904ae02ac4ab86a513fa097c02d817d07b6452492b425fa7f2097c1d283272a12246a12fc9fd08aa4fe412b89570d4a0e941ee825f08263da212fc0ab0e521bfc908885b26ae097a7ebc6b51671097e48f825f2266485c1e9485b8d4a27c442d43dd88aa27f419193f904ae255c352870f07ba3da64f890ee93fb02ac19583250e121c0ca294957a7f2095c2a6c54d24de0c922a6c3091fad095e055825723221534193832500ae2bb44fe802f24011536055872d0e121c1c1ed93f306562bb433b425781561cb412b854d12ae0c9c02b89fd041a081c9a64957a4be095e055929f12ae08c411c89fd064e1c1c99d8f692746095caa74f6981561cb49a049fd8e1e0c8c7b4495781564a7c396832b064a1c249f992b113fa0a541e982570789153692f832488ab524c1d2c0ab074a4bcc97d8957200e02ac7f784eb074a4bcc8da824525f6517c182870f03be5a842a6866708a9517e18287310e1e4c04280812b04163784a2f4957860a02ac398870f26020914979937b04623f34a2f9805005214344ab946d31314bee05583a50e620c141228fef09d61c3c29792fb02fa3fbc35383a501561cc418282451fde13ac3878fcd0d3e14bc97d817c9f9b02ac12c81de943f3f3450f546d8e1e607c1f98932a5634ac42b74a19881a05f2212d2971b890e967f7852f074a109450c945da4de0caa50cc4eb081a1a7c132829b05d60f4c0b3844e884b0e949fc852f1fde13ac055872d084a0cac19382390e0e103448d8427268205f2212d3f901561c3c2128057064608c47b4442581561cb4192829d052a1c243339452874b5174193870f1fde14bc38187090d4e0e942128278874b13ac335840d074a2864873545d8a5e3fbc27581330d4e0f6c0b38454a8a70f6c9f9c16702b215aa958c15d0ac949be1188fd78d3e3f5a92fc6a729c1495e90b83270e121c0c92b521782b2059c2b352018e5a258c33b441da8ea10727f7c0ab0e1e0f6c1ea8fef25e646d4122830503be054c1d781671ec24ffc90091e1851e1b827f7cfef07b60f540f980ab27f22564a3491dfa2c61b8a7f7c3db03e602ac9b2816702b21b8c7b2d2b52faa159a7b0c73106a2081c4d8810728ba4c04b5097669ea317249844f4f9ea23d3c228845721613d3e7a784491e953d467f78f509ebf435422690cc88ab216c958844f9eca3d8422d844f08aa3d7a877d80129a25354a365047a08e43bc21d844d21a1411e8658f550882432279fd343247121964328f3f00693dce2268441215d378631a8de09ecb3d847b2845108923dca7b2cf6508ae439a7d3c44d208d2c3651a8ae316662cb4577846b1685286650c84d109ae2c3250ccb3109a62c22055d6fd0155224e8ef840d22ea4abc09e8893143214aa7bbc4031f4d3dbe2608dbe9ec33d847b7844b089a3dda7b7cf6f08a644028efc5c50b8e1032877cf57086a3d62055c52f01554366019830901bd3206a3a808b07d204fa247d1590d651096a2983d48177602c29640ab81760caca1080aa817702ac05d823524461092234c08b08ee443a212d39f2dae163c14986e1084a0a1c7e2846909d6103488090eb091e1b5c92f446985261b842128287273e5b5c2c78077046a08c40268c8121b2104c018863b08d20f5417482b528424d9286cd10121d6128421a915921f1320627880cd216510961498077046a08c4146804d0c6a4fe48879509081a605c31a90ef084a0f5454ec91d23061aca055c0bb01564bcc1928309153a46443a04a9d81764f6c05592f327f20c9448d829d052a51dc0f9869f04ae035423d932e88d3248435840ab817602ac1ed939f27b6163c640812327f2443c0c186e32a123c7c8b140ab817608c49ed8469273e0a6c2c796d7015651dc9fc81f3221e0f5431d82eb0da20354212847b0cda54243808a9c815747e414380aa88d302ec11893db273e1a7c2c790d9190211a49fc910f2a12103406050d981764e7c34f93db09d642ee96e90b3aa12443a05dc665017542a68858d911b6a5b24702509faac61a8a05dc0bb0dc202ec387873b07b607cc0fb86a304034cbc24a86e2817702ec97983190656457c353866b040251da05dc3db0d4e19ac05d50918d5a1abc0458182a0631ac423b891aa0471a743a04f61a1d6438c22c8f60a01f01642094fefa16642ea7dcc2c50715125624a9842990346d464047dda16e0b543ee80391f713d1602b92ac850b0a147a243339fde0cdc19990229fdf403c84847dd81c209cc3b5c2f924de01ca332d3192845) (q (ReplayFast.packedGroup 6 0x29121fac18301124242058d30122b65c7a025c0b130f602c4b89804a8373034c1e1404b8162012c9fc81388097012c0588a5b003e00c401995091352424423d82b5018e5e92025d5090162012c27682dc809718ec35583e907ea02c40dc804a8aab375c0e68e108097009c275869f1432036c2c78169211a296c381804a83730fa431d80270aaa06e43364555804e06e49a097bc83731c0c39683250b1e06e2276c08b07de04e20dcc4eb112613b2025c04b02d6058c0dc950b0add0af615e8cb089db030414980da857b0af41cc8c7319b112465d286bd03eb271cc4140bb80ee07d40ba40b1817602c41eed2972a1204720a5c14b07b90fce2ba8dac872b2e842c185a2817702ec0589297023a00c418380ab0e1e1cec2da89cc81b70e54b4f80db21ce10f486f40bb87e602ec27686e501624d940ad807702d202ec2489297023a00c48af830727b602ac3878f65139a1ccc0684395872a4c32276c3f301624a5c08e8033060e02ec24889e087e702c494b811d00660c1c05d84910f4e467c20680ab26ca457cc3593db0e1e0a4c27683f313560fc498087330aaa158c2ae817523763d3c358873b0b9216cc9d685a31742160c1998a9d0792471a2d1cca50d761af45ca44ed881a13b4060873b237617244ed952d0b461684ae6983889db00cc206815d0b1e041c39d85c913b6168c2d094dd307112468af9297023a467c0558f970d3a163c24883ef265d124633886e5051a46eca964395a652438c21f90dc81b7112421b90f28177325c058c0bb00de02c4c3c8309046a036c1be962f059e0aa434e932b243d073635a86bb1b21036e05580b1046a40ac9438115072a103405d860330f20c241df93db27d219948208491056e1a7c1439327053a41dc82190cf05c605940ad80491f6e416c0e680da89230b3c995805110b6411a05dc0b127b602ec9f490b2872b3e3c7a48395130e1a3c2018523104621f464d873687f337bc6fa8dac86574cac7fa40bba7b602c49f4910f046a40ac05d40fda2d2384a05dd8790e0e4c246cb85c8816302ec387912501761c3c39d93db01624f8c05583bf081a31c47c7832b0e1e1cec2da93db01624f8c0558ba111ea32948878583006218ec0cb86ab07de03f47da90cd0922502207ec61f190203f2195cf8f27c610341df832b064a0fe438386ab07de32045d08ca50b0613b2640c61f190132965d386bf1abd31c60558ba10d7a1aec8004a59883a4f8c9ed84692aaa443c4d4c63b0d551996887850f006219924c3cf490b060e566528cd707260e5463843f986560c9409181330e0e0c24c44803481770fe411c8231017611a4355863b27ee24ca05dc3f9017608e411889870c7624cc47ac9a911e9261e11c870f0d566224887847f262d03f6823816b02c60a4c1468fa101fa261c52c4c8182d2411a1fcc3f9064a0c24383832b0266048c05d8ddb190137d61ff84031b0d32060998c81174137be20084031ac9376e05583bf0d56320449080b1281a13b45d285850b061af46d144eda0ea3ed486682c3092219145cd43f981760cac19287090e061c1c184858f1bb605a4099812301560efc35584ed190262244d58921221e4ac423f91ad281a0fe26edc32b02660c94383841d190311a435540bb826e0c9c1858707205608c405583bf017616246ed86ab190245640ab940d064605b48dd904686470a4c37040bb864e1c1c19180ba9bb74c1c20e4dd78d6e1ad46c340fd9bae03f421a90ce9baf10fc21c90ca992f0c1cc3c841c97a31ad464b4b9fa1aa3d6c22090d295a75a3c8df4a9d9ebe3d6a4fec4950e7527ee21689ab01a6085a276c69d2ac618d4c13932e87f318ec1fc904708f613b24f8c0310b6e11fc7c249e18f4e0a6a4e6c19313b5255e7ad843b21a5246e894829492171c1c8184871923e16e4a9980348f2335f42c08d628d4b498c6f54669937227344fd857313c1199623f93728cc3376c3e387db06d5184e147920707a5161ec4489928ab711dc358454dadc616b222acdab233a379a20ec41d0d721adc35a8b9a883b2f4435d86bd173d052e0a58def0b9a375a1eec14b1c050e9635c86bd1c210a8623783f881f337041508df50b9a3772055c0f90156199407c9421250d02ae07c83a5263203e41d2828d009a4fe4055829304620f7419387090e061c1c48d89d100ee0f5420e842313562a7220ec3db02be05ac2b543dda84203e21d2d42301f35bf407c432399021aaa16fc4d70c25097e99b8daa848b368c1ff8d78841b10042018b9484030b7c94841e39bf2100c6d240f9a73e03e2095c5871cd20f9c84140c3805a104c06140f981560804979824501f24dec11981e327fe1b8409586a283c7080497980f904660e949bd80ab0e620c14122870f08aa4b44061900702570c14387973b03c503e605582010e620c1412291b525e60e94387820d04be03e41ed83d5260e059c0ac83af25a23d841a8802d051e5d9c87740f984020e9409580f88187021404580c3019a500a07cc0ab0e620c14387824525a24bcc11891b50e76490c07c8323132503e604580c3019a03e425043238c76443a095c20101560c1412291b5074a170ca1d812b27ea060a106c20101560914979820d04ae097e94181de84af1a748fc420d84020c1412292f301561c3c7e69283047e1a9cb2e855b11c1080610686e10402) (ReplayFast.packedGroup 6 0x3f5487742ad855a0b22234c6ff0d590df674d8d5086731b8c19c86aa85df1ab4357863b0901002e00580ab26f60bbc0258333aac60aa429383bd28390bbe00593e9046a0bbcaed8325250e1c1c099910f12160a1415480d485df002c52d800b26f608d4167832b06f90ac66728ce6850b11ec355422d9bf21aec6be410d883e36f205ac5ed0b165f0a007c34302e9002e05a89f7021a0ccc05a82ef001e40a41ee8239046202ac11691b5024611a42c386ab25ce002a116c11d237a08e4118832d015609a418c828f22523f4c8da812308d2161c355808525ce19a41b9984902ba4154330410d816a0ccc08e89f702190476055918503be08b49738255006204741e0410d85de02d48de82390462003c38782850246043494b811d030610cc84886ab056211ec06a8ffd262d043605a91bd0ac60a1409182ef0666593c11c8231001e1b4c21990910112421c8c1878f01a60d2c4d4860102b605742b683950219158e17791e1001d0a168da80b4821b1034451810d0ac60a1485b83c90fb9228ec5689c68b3f0b648f34587aa1200d2116c22d060a02ac387918503be4b9c12892788867424404481831b2e00d2199c00f016a1c3cc58872b258e4fe43a582ef0dc6421c93f86af0c56167c39d42efa5e602d208dc6e3210e460c06397d50ea102d602580b505de467c09b88ce816b003c02580ab0e1e1ca4145931f0f561d2c08d83bd016a1b8c17494cd0d5d0bbe0558333190e0bba199c00f00961c3c11c86e301be4d9408d8123227e1384274909111ee1d4206fc04b0dc608c4055870f01be42341998405086618ac37f86ad23061b843a8829325c254b2219c4e309be10cc35686ff0bf21d2a219d1830bf21d42202c40508fe26a2202c23904624fe449943338dc60ccc2c3862b080a1bfc4d486ad08f610cc8c187508b0f138c2c744058c560e5c9164333880a163a177c00f00964fe417785872f7a457c02593f90156037c19481330246424401a9129230654243a886e3052a4b840ad90550666471a177d3f905de161e01790d885df457c06f8329026605a4091891b2121037e38187071145003e17789f7001e0bbc06f8259060a5cf49b386b50b0634ca22ac72b0776493206fc0df05de0c14055870f045a11541188901024622c48c2858725ce060a458c00f14b222c2480d1b505dd22c654e8c8881bf003c2b882ef060a02ac38791bd045a4bcc11891b5024622c40ef815311b20a340ba80df22b60dcc2f697c291630bbc007822d25e608c48da8123060a1c3c4588a59137122c63958183006a5124355400f85de27dc00748ab8e56284a32dc7170e2a372a22ad2f305dd003e17791bd001d0346319865a801f003c94b811d2a121072007c2ef060a02ac455800f0e5e0964ae8973d0c6a0f0433b80d31161003e05588ab05de08b481480d1083a28645228b8f11f61cdc43a84550b7e003a068c8ab05de40a45bd88fb0e6e21d440e841d01a2237623c922c91570bbc11683050e1e1cac45582590c6a4b7433b9301221d22ae177822d205222ac480841d148a16fc007887511b9003e20e881d10622db400786b91b56379ca308a06801f2e9c5df8a4329ee05fc1fd934508ca003a5b6c831103a1ad435e8b7917522f04503d34529ee11941fd800e920302ac17790291432291422a88dda87a23745e78e0a91bb1ad435e8bd688ab107443a887d103a211446e879912025c3c22a49018d72290c0ee88fd89ae185246ec87d108a21d4418881d0f2e187c27686b50d7a2e045bc8ba91782185446e934529ee132c046846507f61282455c2ef0e5640a45b680d1104621f4a1e87370e2e2ed435c8dd281a3107417788ab11fa1ae46d58dcd140e034247ec2ef11fa2e9c0688bb291571ad435e8ba9176e2404068cfcf01a222aa5c7c22d060a1c3c0ef819504a2161c1fa870502464a2a5bdc0ab24ed2de627686b50d7a05fc5e040d188f208c4355822d060a1c3c068850f029e6124a4c828296db08b4182870f11b24fec8874a9d8d6a187c35e85811751291652286b50d7a2dea2e9d0590ba6445a522cb790d7234023cccdf90d722f1a177c0ab0f320bbc50c439f86fe0e7a462c5b71189234e394828b0c55123e393848e8f332864b9c86b92bd10bbe35a86bd2e65046e08d919f0096031494b83b922be1b8c387873b24fe0c1c055908d0dc617248dd828b0b1e0c8ca96411b860e42340258307252e0bbc1c7838726ca040c06f80ab0e1e0c1c46c9365022a0e3c1c38179233e046c50c835f197632b452f8ca12af2234c3cc411b8e1e0c1c46c8a450d6a0d7c08d4a4580261ad452242ef953a012c3878307252e047446c919f06be0bbc3fac6b50d7a2db2177cca7060e32e45b58a5d198632a464f82ef03ba13dcb8687f507a12e0627681dd0c3d2a760558a18948b5b2c6a78d371a5213dc34a93ea9433286435c86bd1a9d28665c786b51715278635d86bd17312736b478f5c916f142445b49c79b121afc5ea49879fd63c9a15cc2b91ae1255e35d86bd17011766799905d089a176247ac5cb2771123e31a86ad225219ba16dc2db091d0e961d28bdc912742a41fc90e28f4f3f5436f473380720e82338c6bf14e519964d589a913f5187e35e86b51791158e30f856312ad187e8648f55088a43322b1c451086e3d5a2aed057079e42aa276c6b50d7a))) (q (ReplayFast.packedGroup 6 0x1ea552d36b02d92a7643a887b0fc6202c54e916d19f23424678910919fd2a766338c471856442462c4a71a75259249f395c506952206167888107b529666f994f71b6d28b69bb8c34943b0e64c2f49edb12e2fa23d4d3dd0f51253e60d94f7183d248ead896f315891f26491836706b61f22491d82d06c22fba430c36117cd03161d680c48f93161456e47a995c20d6c565478f8b0a3082391c5852ea51a8643090bc8d0f5e5c1b28c2c8a1b1434394963f2c15198ebd080f102e117a62c28d7c8bbf36c420f8d9c8a2728741c344758b0653da1eec6bb0d7a2d821a8c6bb0d7a2aa21a6cab30d7e2c2a1a0c36915490ce623a8bb281830e640bf9144816315b4355404bae8e0da41b08c7e804b45548ae4023804a46f4012872b0016008c94b83b72d6e457c9b287bf2d6a55140c78207026608d49f34023804a0c14387804b016250141ee81df287e054c00592f300464a0c33181fd0a96248a025c025060a02c4060804b064903060588025258e1cac005870f145a484419c877528ca0d04ad6842b0b1e2cd411f80190266013406a817701ea0302011c3050016008c84e83268673002c0588a2d242250fc012870f067217e406684c9166a1e3a19cc0b1001628b49088025060a09d4395870f27c6144c4f6835111b502c619c80b084c31c5c3e440b1804a0c1438780b104c250141a683dda7fe3ef2130c0b1004a28b4130834d236a08cc11d812327fe08d21a6ca2d01620094005834d04b64844941835180321e3a1a6c0b10e4629c21a0c00b0f51098651680b1004a0984025c2330095098651680250e5617a409b813311b6455c516800b242108d628783408163009400585df004a1cac182800b0e1e02c43508a2d23b6081c14682612566032c069814f129e5c7c11a90ee81630094395830500161c3c80e83510bd204cc0ae815b0d421a1c516834d046602c487793ff129d0d36012872b060a0d440ac815b02ba04cc09b834d07760cb400583192422421c46d827922ae51941ee8d2521860f3c8354a458c6a5e52516d2f30049236e005870f255917a68da80258bd20c1c84680250e5217a418392970e1e236c52285090be64d9495893011b8926564d586ae91b7009439485e900161c3c516850914b23d148af47df8b12265209ec4c30ea1009601285e9060e1f7c44c818f2a0608ec09e47df8bd2002c54e8275266a04f23acc72703cb18d40f2413d8bd2002cbbe9090804b291401288df0bd100963ef800b0bd20c1c5228325252e1c3c90888db14b204f40129157296227b499186870eb1236e00586e1142a1a8a3acc6a10eb11f7e38792e91489079e00581e68eb310bc2c787df0eb2036a3efd6d70b1e1f7a234c2af08d2236a54ed15f0bd1296e5568fcf155529669b285e8948b17a49b2830728720abc516c5e90016457c9b28307286650e2509ccfd19e615cc67b4a07845a27f635b8d7893730d746654487890e18324d4c00b22fd17a605585e9135250722f4c3390bd126a61de82e92ac517a605585e8931b0ecca0e466194621aec51645e98016198481b866100161ad42f4491b86be2b52485c36906c2471a45fc6b91569229e06382e91ece0b2c24ec49d0dc51e6635c86b515651c8e00586a68deb1aec64c46cfac3a36b22ecc5d9166e1adc585466999861adc64946618016187c35a8c8a8c3f002c56f45e996724aa466245d98d76408223ac6bd0d7e35a2227c6bb15a90f765898b33164a15cc58d411b8d5e1aac37f811a8673002c376423991c661b2025c98d265d002e19c804b232204cc005823886734a1c025800b23220e9211cd0bb0aa908d60ae83268463187c3cc40df81be0f3c2ec40dfa16a3dcc7a6404b81be0f7402541b1855e50e208ec50f08ea4ce4bd481b13036505206fc04b2962012c08e80df046208e409193f90b0d037e06f8668823b198406fc04b023a037c11a98791e461c1c19c82ce81bf047406f804b060a1154202d3f9027349fc37140df823a037c055872902361eac387847b0d5e031c4fe86e281bf04e406f811c82734c1c025411d8096002c055870f023a4decc3c928705f604549f491250bd24f6c887891f02721ad470b8db5199e37c420286330e461bd209ccd511a062a546f48dfb02724d7cade4405953e342c94e8ccf0d9e37c209ccd03198a47ac6f4411d80160e9208dc8bf08f5012e005891b023604e408e804a8273046c202870f14b6234a08dc00b121626a4202870f089e4fe44f381390066296c453811b0649113e22789a9b0f61012269c4d31e691016005840512370c1cc3c8ba09217012c9bd8ba08c031aec6ca4405880a012c9bd8600919f567c70a4669a5e6012a330d1b5009517a611a902a880b198411a937b080a1ca405585e88cc3101438788d2880b02ac202937b046a61e438185e985920aa423dc3bd0e99113e2f48660880b113c23d840525e517a609b88ce88f7198409b80df089e198409b800b0fba17a42da8a010b5a1c04010444f8e1e113c395862a889f002c33081372082532420683f9089e037e45380df0649113e143869f1f7619a4822819f20c2059c0b2847b089d2406395984d01aa13a480148cf80161f72458c6bb1a3d224e6ea8db30ae638023eec40d2dae163c27588928cd34d5454a466180164cfa300c00b1741046e315811b08d1158e33e8e0088f7) (q (ReplayFast.packedGroup 6 0x2b41ea8f2907b6075c16380cd13760ac4a1f93c90b9657ecbb040ad804a02b40bd42b18e4e263433c93270eee1a120bdc0252a8605ea116c0ed00164e7c2c2976082f705ec076800b045909161ad8c76845b12241a8417b9e521d02076c0ed004a4e7c0bd898d1e520f541ed82c7137650fc2fa8a1482f70094076954305920cac16740ad815a1072076c0250016550c1ee40ad8d3a4fe44de83da804b0094814800b18926204012d39f015a00940768dfd152e16140058c61114645a4709950323220b24a3d8d051c1e0a7c6f582ff287a05fc8c540ed815a4e7c0768d790b0a02b4076822d0016308ca1688750592540c3f1829f02f633aa116c41d273e02b40768d790b0a464407680ad1b06269c4d2800b18464e7c6bc802504d20f1ca168873223e0d6c649962319d619945858add1ad21744923841f1c8245f41ce8f83217103b69cf80ad045a03b42c28a0681db08b412280ed273e02b4012942d10e60b3ca81932b0a7e096414a4245883a08b68c880ed848a08b4076424581da0914012947b273e02b41ea820f071e16246dd888681db4e7c0568025001603b42c28c5306b615f465c8b0b1b8503b69cf80ad004a50b435f887d178e2114b5185cb0b9e17445df8bb30b122702056c0ad0b0a03b49cf80ad0ae2009435d857d1ace0ac4b4b422d8d3e58ba076c22d01d90ac64d18347271227940a984c906a60352116c0ad0ae2083c11642458ae2083e167932b05920f6c1ea86e1052a06cc34e820f24e205ca116c0ad0b0a1aec11680ad004a4e7c1ad8c910afa29a45858d66845b002c5a540fd8016309c8c88c24815b1a3c05680fd0d76092c9cf8d81004a0b3ca3d83db0dc222046bb81d703661a743ef9695139235ba07ec8a3015b03f4a1688750fc602b420e950305922fa414f817ba48a4aea07ed42d10ea1f8c0568025273e1af435d80fd05920b3ca3d829f26560f541ed8f2911021b8414a838f03663ecc3ef869d110e4aec3689623056103f635d942d10e6447c012800b04d24e7c4f088f111e646445ce83dd2c462dd43328b0b15ba2e5c2e892471c82107c8be839d12ca42e2056c02500164e7cb40800b285a21f435d8845184251ec60f91b911fd009605680252052002c6244025845a4e7c0fa817b045a4e7c056841d140e0b3ca81808d0592009414f8245285a03f2122c87510fa1e5c3f1881d108a4aec1c783d303ae18541228d5f2b3229ca122c6b7091a2a4c4da8daa845b1a3c9cf80ad045a1aec35a8790845b05ec9cf80ad083a092c35d86b5045a540ca168d6314ee33b443a81190f9e2074ad3821d8c8a1d220bdc0ad01db002c64340ada73e0e54c4080ad01da29a4b11888503ea228c2d1933d285a199417f887510e61e5c3e787e3103a447c3388119136a14747e78749048a01241ff83fd09ea35a425c8b9b134a4d2415f82c3043a172c1ba837b035645f4a5382e501ce05ea076c395310202b4076848986b6324c35f8b6a872b62040568489273e5b5c2b88a3d02a60e5416783db265606cc0b94a3da73e3d02442d3ff05920b3c1ea83db05d23ca499581b301aa0a541a18f1f02e61b8c382858f110a23a49a444898912588c5349881015a1aecb4a873710ea1e5c3f1881d147a0b2416783d507b60a7c046838f03ae4aec531959919c528f635e86bb0b4628f410689b48913002c1ee80ed859e1b8479480ec815b4e7c00596ed015a314c6308c23285a134443e8845078b53941ed40ada73e002cb7680ac81db3ecc9959022815b0f145349623273e002c35d8b4b059e30846158a4d2d2a2ff416483d507b603b41c788f703ae02b49ca916f1e3e589400d85cb183e1c1424443c580162d2c16483d52a060aa41e24ad38b1a2b4ca124c97992e321e5ee8c86994f100c5e74a438d7e2d52338c67114852d2e35e86bb16953296b52967a99371ad43d4486190c22af2163c8f7058d325e1b385d88e830b3c7d9932b0e81321e62e86b718450f7635e86bb2efe0f724f8c50313e10cee01892c485c30cec1704c818016401a63fc70d2da50a1631d828498e714cc7ba455b8c76156a034c50500d131c69a086a6937b502ca0e49a1ad9a4b2a46dc5c7137916be46d92a28b4b138c4d045118b5e14420e5c1cb0b49319e7ef911a98b305949404847823247a23fcc71d0ff10b8617088468707021c1c14c47a0265c92619c1f307a530b621d8ef098271c04bd44bef8d76309a5f4c6b522b92f7635d903884971aec35a8d92824f00c4093824a943b0e3cc42453fa23e281c35b915d198614fc6618a1d1bcd2f5e8b28d8286a32d5435f8c22869b0d441a645af810e022c2d74bcf8b065c125e4c9e50cce5cf25e0c1d710c92e562dd8b94974f2e9c9a44bb59a5630ca5d3c9d715fb0eec12a97be922b0064492985c919b2bf41b38c128e4744441b28722918723341b488c2919b24541b388cc918b23142f995d6973325b41f149838a0216244c145a18b7a4f92289c72b061a0edcb5b95d70e761684289477d8efa30625cac5f328692e3e38b871524da34e25c0d23d1aad2dee0a9858b02e52de61b38b4896db004c1b48b1296c360d42c582912ad92d3e5a69179169d2cd62e2968490cb05dcc0c816c8adf219401a8709084e15ba585d3e50b6e2b1256ed81b0dc52b1628085892fbd2aa60a981732b46013cbfd407ba64a) (ReplayFast.packedGroup 6 0x484a42fd31f077210123f7cb4d05c22d423cbc779294a1c1437f853d0e991e3e5a68403169d1d0610d95028de716fc9ad46cda6c6466a365c6b50d7a2d5a348d2592bf5190623c80b70c421c1429e461f94a6313462a846b30be2874601461794722da45b18b670a7f16048ca93f1033a23fa255cc4d05c230d207ec0fd0917002c35d80ab089d11d64769288889f113c1af944a889f5c5c63e42e1880611d2158c7971a22100ca2141e7a6ca079c183943881fb1aec84d868f01fa1aec158835b17a10ac607e835b05c21aec648844f23220ac2227cc950b0a50f443e83db108a0e760eb95950c290b8635d939f213503f635d909b0d760b84345867b01f90b8635d939f18422f9c38c80ad17ba2d2c1ea83db03ae07cc3c795fb23be59142e580d31e3e4a2437f8fd081fb1a4407e8abc858f1bb41ed93ff0e4e26340f98948855b4abc80c40b58ba245f2056c0ad016a024c68c82ad0016548a156c0ad016a024c80a412ba0162c5a049c2ad25e60ab435f812b058e024c17095030a7d0b861869029016a02b41ce8d37171635149a8857b0ba24482049c2c7055a40a409580b5015a0b840498365187e31846298fdd0e2e1cac2bd87ef0e95024e3898365187e314c7ee809285c329ac69b8c111a8a337c38b857b0e6e21d443e881d106221149e98fbf1a5235042db82e11aa623241cfc5cb2d810b862e896c0858f0ab435f86b7025602d416382e1073b540c8d742e182561adc35f82ad058e02d41708365190e123463042e182561adc35f82ad058e40a405a8365187e30041c9857d285a221c43a85d7103a312cb818ad318610b1e81480b5015a29ac69b8d4f1716304424695031aa60d9c57d91911a9a15f420f963510ea21cc40e882727a63e046948ad31a810ab605680b50c3e55da095c12b016a02b4170412b82560d9405a839d18a6294409582c70d7e321c5aa950318020e7c2278c61072645bc156444f8e621c3439d874b089e0b3a1cfc0b5015a55da156c2ad18950b1e05a812b015a0d941ce8c531fba4f1c163812b06ca02d41b48ac7015a55dc8148a692f9e3ebca288842873b04ac1b280b506d22b1c056957712521afc116950316a90b1e35b8c5c825704ac00582c7016a02b43208ade83330944b9e412b815a02d41639577205227949c484190b9604ac6a284d12d8216148be88431aa620241cf845d1a82122c0cc42adaa06162428085b71092271419f9085024a0ab449042c7815a02d416382e180164bcc56f42c7815a02d416386bf2a062e2a163c0ad016a30445358d2902322644abb836720522bec11698ab1a8a1adc6a78a6907fe353455d95a6845b054c2c580bb016217bc36840b18bca162c38487070162568a0edcd131a42402c68840b58e8208b405686bb016a0b1c8148723100a07640ed8365149a308460e81dd0e2e57ec2e585cd183e16dc46441db815a0b1c81486bb016a08b40ec872b0e463f7c68987170e6e21ec42886b51a3a0e7420f8dbd24e625f20ecc7231fbe09a40ec8365149a30ac6108c1d03ba1c4c9b841d994ce25dc4b98d17180e344c69084b92c6a1c5c2e8887b10e6473c44391d72bf645f4428882705ca54dc0ec81db2442217c365841f09560b842a4422d815a1aec05a8fdf058e08b49c485cb0c2e0d945268c2103ba27bc5ee8a691849185e16380ad0d7608b49c4870d0d6a255c68e82cf0e76113e30b86e2845b02b435d80b513aa3f7c16397c5045a113c1b28bdd16964b1c4dd86f301a9113e5338d111a2e301c08c84032b4e208c35a887d1a3a470c1ce422d815a02d4be286bb058e40a41168365183630ac610942d169621d422787e3103a2ff4164941107260a7c366422d94ce344468b8c071a42046420197f7285902d605686bb10c20b1c05a822d06ca246405f8c86845b25e405f86b51a3902d635d88610b1a02d41639029045a0d946158c1d0e2615f439b844f10e627345fe911f206a307a116c0ad0d7621842c680b51fbe0b1c8148c071a261c5c2be873710e61ad44ab8d1d2a0633544e68a6905fe08b49cd8d1a90c302d405686bb058e40a4402c80506ca34446538d12900b306c6538c1c816b0b1c09580ad0d7602d43cb83650b06306a3cbc5831a2102d605686bb058e162c0a985e51fbe40a43cb85ed313226ec89180b48f2f1e5c1b28c1b1856307c402942c8f2f299c6888c071a4234543c8c1190eef423ca164755883e43722f7c72b0e96515c2f790a28e834bcc163412b82562792368d73d24ba3e7a342c72b04b207921cfc8c50be641941cf8de08a7f62c4451448d8e564fe41ee444faa062d2a1fec635128d0f7696387550e950b1e056890b015a0b1c35d891b15e10e768c88d1a872b1ad43d0432b86560d6c581432b98160d7c5f542c7815a002c35d8fb0845b345427f8d12815b02b419592f3192e0cac979822d015a0e541b38c23058e290a1cac0ad06564bcc64b80ad06560b1c1a6432b815a08b40558ca48127174404942c78dda4ffc161c3db07aa07cc1d780d5057f18d478f422d845a4bcc15f80ad192e0b1c1b382c316950b1e1a682c385920f6c99786e3055207cc4aa42bf815a08b497986ed192d0ac6430836706b62b52116c0ad015608b41b3835b089d08b635d886082f75d141b38ace81db0ba435640ad804a550c116802502f603b49cf898d0016)))) (q (q (ReplayFast.packedGroup 6 0x58c0b5965d069620ec9f0890f236602e4a1b814493231cbc12c901d00ea258c09896bf1386058caea8f792cb925f637e92e892e71cac4a4477d92e61df24bcc72b258e40744a48ff10e9610ccb684973ad5e052e0a589730a261a7c1ea93ff12ef0ebc09c4973829602b41478237128e0d2434f494787aa4ffc79483af01aa3c7c37f901d0305250eb1a959c9263245c06a891b8142400a3bec00b1285052e0a5851384b20d2639781e481870064061414b8d3e251c92485130d3e251c48d828f0522002c5c790290d0e25cc39b8875103a21cc2c7950312621c041a4817502e64c4c8b0900f215a17ec0a590e90c8a41ea0a5cb8f1876052c1b286330efa348c7968cda9263540c12a897312624ffc1289509006a029c127491b92f21bfc9ab89790dfe1a7c4a3897327fe25dc0a7891b069525e680e894727fe25de4bb829500ea3fc42c34977aa1225d24b9d3ff12cb4b1c09c49478016144c4a1d029100b1aec40245138a261a74983893c927f01d4487493d8016021a02ec0a7026a102c02e49318622053cc2a491b81da0f0248cc9d9078110262e1855b081211dc16284a48a53170c2944513a60e002c056822f046e0a3c8e5902903b21cac289901d0d76308460e8c25083e10cc7be8c1e83b31aec0ec451386ca1c8c5c7870d20521cac289901d0e6e1aec43a8a671a26345c66a843310623efc68a491587820442400c91506ca31546218801186924566a38d2d100234ea317c5091fc5145e40e86b50c5e18cc28b8645063e148a28bc81d0f9e212c32395c3063a145c434490b9b6e36746d288f58ba2491c92c860e8c5f374c54c93d31b61033600986b5019a310c60a8c5514a630d48bc81dd07f6185481384cb23023132066c36514da34ec9e98d2c8027004c1b2862e8197191c31986b51b15021e35a86bb1f822f72016c5c7010e00b406580cd30b2245420948f38e0a060c0c590ac91e305a40b593a68c17171c9b7860a918b16ecbce8510912f5bf407e44718a0617d4238487f8b8e53fc0de812123a5217e096972a8feb2c4c1b3862e8c3f11cc48e460b88f25e3a279c5190bf911b66168efc868300ccaf741f9876624ec4a486ff1e3d05ee35d8d8e81fb1a3c07e930702f607e410e802308da03f4af583410c3e05ec0fc821d004613ca1a0c17b03f2087401188f502f607e410e802308da03f430583410c3f1ad43d0885f074d182e0bd81f9043a008caf5834109e70e540bd81f9043a008c07e88971102329c195446d82f607e410e80230c3d0d060bd81f9043a008c479421d95ca002c3cf417b815603f4983821d02f60d6c9cf96ec843b03f410e96c3260e08740bd835b0e3207e461c873710ea207407e890905c2314210ec341043a05ec38c846d0e6e21d41ad871901fa1ad461a8c0312623ca41ea860b127631342fa80b288db05ec1ad821d01fa1a6c3cb87190d7a1cdc5a68b4716a2182c43a421d82f60d6c0fc80fd0d6a1af4635894716b505ee0fc939f043a05ecb61846c82f70874b61939f03f205ec65f86b519a246441ce84f31999188623c8f5c88db161465f421d843a0d0698380fc843b4e7c10e834101fa1af423686b5196a32ec63c8ca114be2fd40bf861787aa211c450446da7f21a6c5b48b5d16c62d1451c8b67232e04648ca8959103622545b24341843a1ad407e85e308f21de4656932f18f232849078a5f17ea4f4c27b8cc905fe505a10ec1f901fa1ad435e8cd1128e2dc20fcc0fd11e207e410e800b1452079c1a0836106be2b9cbe98af7145611b48b792510d6a172c57c8af51d32322a1a0c1f90e7a23c410e81e7077e002c51480fd0c2e188409b86bd068227744a18373127a3ea2310c04b0c4216044858ad68c4350b443a88310c420da4be38ad1110d18866418c6f0fe2321230bc21d00de03f210ec1f911e21cf4aec87f50576173c10e835b06be292c4628585110e0e3c35e98851691087607e930711e207e4aec87f50576173c55c82692bd616048c6942d110e119430b838f056e188410e485d8e1a44923fac1f90c3f03f435a92490f4107e607e93070c3e07e448d459596322cac59885951465187e30f81f90fea02ac48c858112451fd630f81f9285a02ac43e884512460e761ce83da8c2f21f442288751062207435e86168c3f07e407e806f193607dc42e87b30ae2172c922888683f307e407e800b0c3e1fd4157950327fe156c9dd8237127e11cc357461f87aa0eac8cb86e309be255447b86ae83f3002c0fc8f4310fe23c40fc800b285a1fd4439911f12ca0d6c35a861e92cb50b443a883111e21ad463c8cbb196a32843f88a5e90ff23c40fc800b0e7a03f44a3887f1e8650b24a3c3d51e5251a447b86e305964d648b9487f90fa211443a8831103a1af430b835b0fdd07e639e80fd0b7e1cec1ea81f90df251a447b86ac8feb21fc3fa491b8156326a48cc9ed06b62afa484c5b907aa1cec37d853c90ff0d6c365421d8b0250b443a887d10fe1f3c40e88450fee08741b28a4930c22f8c486890903ba17541c9861523b225941e8421d97ca31bc52b8119043a26d2485c36919090d061a08b5e91eb0d6c1af944e91e71af495348f18d9a03f2464c8f5110d231660c8bfb181e11ac60648858c663cb2440d31f0e76229c1de453f981e3024606853f14951df66a58d310efa4e7469f48618c66) (q (ReplayFast.packedGroup 6 0x60d412a852883c703dc0098815019a25940a981e307760a7403a89a683c7004c40a8153046e078ca84896883c7004c0a98815019a259411b89a6819b0334a8180f7019a0eec009881503c6054c17d84730782612435543bb84aa0a5a17dc0f7019a4c9c06a40cd8026054c1dd80cd306a0954146816d24f611d2066c3bb2052004c06688151156078c11b821b02a614640b6828d2e7a0beca2d89a28a3308dc0a989d9134d0eee00980cd03c608dc0a991612ae625a44a5890f11320f020f1c0f70026078c9938afd13760352154d815059d078e00988150c121efc45580f7019a054c814821b046e1ad4154877b03c6152c1f584a100ee0a34bdf853b0776146406a44a182da276493d95bf09410fae90a841307d64d22250c17d135623b4250454b82a6172c2fb93b10a962e9c03b816d03ae56fc30789871b4a5f6454641e384361cc408a816922c256b40f1874b0b964ec46f1860c83c736940f18cfb1f3631523bdc84110861dec43b95d2855340a407b8013019a20544558237045e054c789833b136225d47d683f10ab655b4b2d82a900ee275a455c013019a5f1240ac0f70dc2021a16ec73710ea212c40e8924819b03340ecc5c327c903369c489e5099216240a98731015a08bc11b897b0b6e450c56287bf05ba0762009d3ff0026033481496172fe615ec5c7873710ea2074400d59b2be51c8e9638529a4fe1b7a0ecc03511c62052066c013260e052a009c0f70dc203340ec8013171e40a439b808701521ad440040cd88aa07640098b8f20521cdc43a887d103a2114066808683b35abc0ec845581ee1b820ecd02908aa4c1c0ec445588aa11c6187821984a208bc10c445581ee1c8c99380ad00ba14a42e1847128b6115406a45298e4602b402e88e30a5203dc3df8815006a2a2c0b4829c80bb01d402e48158622053c09292b68e471c8c8148b8f0e6e21d4425821b046e021c45585c30e5640a4238945b22a2115431880d50c8e02841fd8815173122ae2e182370f7e161c3868311024a22aa2f6cfd901a903de4a292dd128a03dc161cfbd1fb64cba07bc2c3273e0b0c07b85ed064b49240a542c3a7fe0b0c7de89452a120c923ebc7130e2e34fc1b48b26864b46f48da8137060a0c94119870f0e5e015c0918963132e3d42161c0f70bda4ffc81482c3134a1f5c351896512ee14feb0b95f32f8a57c4201942d10ea21f4425881d1062211431a94a505c25044ad386ef0c8e086c18f82052ce614fa4dec153068207f44a5890f23b65cf24d2c1530b1227943518bc9084e0c3c487898312da4a92161c0f70bda4ffc81482c30fae253c4bbc97707a9253ebf98947994e57ca3ebc0f70bda4ffc0a583db057f0f541d781f301aa0afc35142c381ee17b44a29307058509261c787d70c6a3fc4a84914b12da0922161d3ff0586052a4a2c0f70d4524661ed81f31ecd17b607b86a68b2b1fd435a86452f261cdc43a887d103a20c44228a59145a0d9c2ca434b80560064120414b8d76319a07bc14b01ee0d2c34e858b06760a4c2d08141249202b2149c58b03d625f481982912e7905060058237051e0a4cb9e8b7b12fa05021a5c0f7273e1a7c07b814b059b0964398858b02a65efcc1a91230ad217b486082cc81ef03dc1a583d5075e4ffc09c8871adfa02b411b856f851e251a1a5c0f702961a7cb3e82592a861cc40a9973d203a14ec37e830f06962464061893d059e0814053887109e615ba49ec69f12ea109c63849198d3e4b74aa1869f06961034b7e954306960964b9e830f0dfa054c29d8731203a0d1c00580ad046e0a4c4ba8fad0ade219421381f3030e60e2214c353127a15aa1a5c34702a616244f29389158a0d4c21485b7128903de07b894f27fe0d2c12a81388697052c07b894f27fe25941a59835123226941644919ae7a1bf4c1a912b1231269ea8483c112952466398800b051e0a4cbdf901d1f5a2464432494f8296054c005834b2f8a03dc814869f01860964b2e82fb0dfa0dcc895873b0b72268c35a86450956208c43e894e895712ac1b2831f0a4634b24d1c6b50ef621d44a7d42d1ab51dee3e7881d09560d9419093330ef50dce12c81530a761cc480e97bf22460eec1b995db174e24f621480d486e725d421395d486974c1c07bc00b06e65f141a5814b205224f434e80f702f61cdc43a881d13460b3c164809d0d760ac42dd94350be223dc45797be85631df41588365129d26969bf97be9347002cbe290290e6e21d440e884b0436249635d877d0c8e1bbc319851b1ac105ee389871502f503de0a5800b127a4ffc34e83732f8a0d2c39892c713762e544a49441124a027403b821b051e219407b98352f7e5cf408a84cb2a1a0bec2e586bb0efa268c42088750c1a470c6bd49a38f9e2074190894e8efb094c201961886e70d2c8d0814a8697052c398800b015a08bc1478293203a05bc7d6886523761b8c043416f82a616244f2938902ea05cc970837312da109c8c3414b82960d2c2e380a90efa268caa1922927de07a445282cf27fe163c1d493a710be06f4117816f023b474c08e803493470d2c0a5800b2d5e1a1c4c88f9d0a261a7a4c8d6af0efa02a42418269056e163c8958e590d4238e23bec29304090d2e0a596fd0ef9094e20184011a21051612c983d0e1a1cbc80e807513220514186825327790516c1e81311386) (ReplayFast.packedGroup 6 0x4fbc2e293e125b60ea4208983f01710276009805d2a8623ec07b86e1043640a402f85c3013a1cdc43a887310fa212c88f88450d6a03441fd80c32052004c07b86e1043623ec39b8875109621cc88f887d108a017c35a80d107f6068406540d18c8e18cc0c240cb8dc20d0421784cf0bf6051c7bd40c3a4fa4b4c07984a6813b01741a5805f0ae23fc4849405f81ee1b8464b405d81ee017439782591d0608dc0f292dd12b5017607b8013010e550c370902900ba017c35a809d2ab60a7403a80c30d32042a061c129081a2fbc29c80cb21d60c7c0b48fe4813b017437081292a8640a410d80cb0186027470c811303d24fbc054838f0752232443f409d846e086c1a38153010e0f1c15b90290c6650f443a887b1096214432383fb013a0a6c068824712960f4c08898491b7a07cc20c82a101a902760a9873100ee0a3406a901d107614ec04e846f301d03461c7871504d240a414d8247067a36f40688419097610ec71e8f5313260b6438282f326921f0c2e5880f065d042e1a3815306a6042ca2280d48227386454c8c631b6250b42018762819704a40bd85390e6e449c065410b8e620cecb8d850b0069017e07b801300ba1b84aa18269078e0adc814832d11f65b5c2c78737218621d443d887310fa214488f884500be1ad40858297040a091c0c2890b01a20b6417987c70fb6145c1b5410b8d6a03dc009805d0dc2550c814821b11f65b5c39b887d108a21cc88f88751096061448586330806191a02fc05d2dae40a42c786e1081a43ac35a853880bb021c370954320522c2c47d810b114a170c9fa90930ae21cdc43a87e30d6a078c02e8297053a0b24471816302d205ac14f83d315160e3c1d4833d006a044c0bc805f06f2232468641e3a0521b84aa188fb010e424c2b8873710ea212c35a887d108a21cc88f85c3043608dc0c286330c8e0fec004840912d9061670c8dff11ea374a085d543161623ec0439029021607a459a93ef0262171497b81bb01460e3c1d4800902f2270c1fd92fd124215c48e982ed0e6e172c4438a9c8217550c58588fb0dc240a4056821b045e1ad4085873710ea21cc425882701960fec6c586bb049626b46b581a12f9206144f88b9882171aec2f4408b92d20f02043c251045e0a5a009c0f72052004c04588c3010e054c085858b03c657cc2c184031e2643ac12e900f00b200cc21389b084bb198c0b941e3931216f44ad825b12f5042e043808b1186004c07b902903c6052c08587230a7d042e04590292c2e03dc00980870b0a078caf9814b05ba21d4a1695f1148a149c2f1810b04ba00b216ec4030b0a212c40e86b52822148c3778647063e3e52085c10b24ce153ca1f410b83c657cc20196170b0a054c8148f1321d618d452292672f96042cbf8817283c7230c386850111c21aec9d58c66810f115404597f31186004c07b902903c6021c4a385bf0e5e1634124d0890cde096c84941e381165fcc8148947002640a404597f30e2e585c2bd80870e6e21cc413911f118603dc0f195f10ba2092492341e3810e1cbc26289f48117004c3978259203a03dc04589d125ba02764ba81e28117144c009c0130116162c04e88c3137a0b74102814a85bb004c045858b0676027446189bd02a603dc81485a12be6160c201930f21d620ecbf896ab1551027607b86e10026022c0a9858b017602740f593ed068a035412a91312f7e14ec4d588f70d650276009808b0bca162c07b90290b420cec04385bf0f56027416e840106460fac8e143238b060c8a200cbb51702160ca1683eba0fa1ad443a881d09550b762018322813b3eb45bd828d26165cf2045c01301ee022c7e99029100a472c009408b971e004c07b902901165fcc2be873710ea2074043809d083e20042c680690f690276466836506d22b22045cb8f002603dc15b902904d2021c24185bf013a0214045941330b2128c2c683fb09960b742be8fc50e6e1a8440642dd925a260204ec0872052027434382dd128621d440e83230d6a566c81243238d6a5dda16ec013010e0ac62f7821989ca246a04ec09d019b08dc02e409d802602562c68069209a243c10c401381ee40a400980cd234202744619617029657cc0548581012a1c8caf8942d10ea4dd442586ef0806516204ac0cd2052004c8d0809d029602a4af988c3033603dc15b8205068226f447895ad080602541b483671ed50276066801307d64ffc04e8299a84e0a6412a82e92f7d0a66102822f21ae0a64495927f00624df214cc9650782027c7cf409d802603348d083eb27fe5f1407b9029013a05ec39b8875103a0b7410d93270d760ac41dd875c813b4ffc13491a103361cc407b82b720524b1c96489490646103414c809d01290fae1348013019a468407b82b72052021c24180a92f8a44ac7898e5d11e21a8471e409f8dfa44aa016c0a9013e00b400d91d311d5027e2e380c9013e04844d0402da34200b44eb83eb29462554bd5429988021df20f1d73d127e0a62066c01301ee40a406688c32c2e052c0ec95f30b02078c20187232be250b443a884b103a0b84a0885230dde191c10d831f05f60e3c464967485f74c3cbdf41e3819a004c0a581d92be6230c20180f70e62078c987973d203a0c3ca0f858683c707640a98731205255041a095ad1f5a3bd4250896b051a20ea066d3ff002603dc40a80cd03c6))) (q (ReplayFast.packedGroup 6 0x3e435d8d1f1afe29e46ca8d7519de07748b3424ba216381c7024215842a0b22124c125026a25b44ba890f246d029e98382590e5e029c1064247861a0edc9a84235a60e08d2120c17f054908d60ed823523220664b57800b002609041f18249048e0c34157838b25125714433932b02d9092600582372a06091e35d8d6d1afe30a46778d8d1aea0bfc4304241a5fa4abc120818312421aaa120c055049d08d6983820d802607320edd30703b507f600983a483cb03dc4f2842712d9078e6b6841f1b19076e0098ba0833303dc28085890fbe0cec554414598da315c60b8c450b4e3012094c5030a99042e39582590ced032e8d08259028a0a5202fcc6d188a49446274013a7f2004a02bc2592cb9004e02b80ab00ae4e7c02f80570026042c06586bd2a8659b45d286bd002640a4a168875106204a4354819903b62d445a68a3716a61fc45a341db86ce2aac557879114490666814801302521aa411e80ad0a122324856838f19ea3e7a094d42d10ea207435e878f06ce296c55581191449032e02f8013021608f4065410b80261af40948ba50252015c009810b033240a4a1688750026015c1a381db02721af45a585a3041a05ea0edc6bd0d6a1b2c5d4840302f5066608986a90d7a1ad40cc81da82270d1c08941db978a2dfc5ef8b5b175a0bfc8c884f917b6100c319917083330d1c35480f7056a1cc435e86b52a8614245d18bdf0b72019423c93910b4a1c1c37c83a2821704a435e805f00ae004c814810b2a8606640ed410b82521aec35e805f00ae004c814954303b650b443a881d03c6588c0858add01662e5c5a593d30b45078e35e86b509da1b2c5db93d31751076e5d68ca7177504a635e8013013a04a42c293468253004c04e805f00ae40a4a3d954302520666b11942d10ea20c435e810b03322ef45d88b770bae61da0ccc713175e0616348888682531af435a8bdf179a2f145dd91911efa107c5ed410b948228ec44f8a3f113a042a089c3b1286230cc4eb410ba85a21f44228873223e1c4c92385d11c820e6cafd860d239259e202fd6fd00af017c009805701a3077c00585dc80af004c02b80d10d7a2de455340d18026042c02bc0570026044c92480d08227004c02f8057013a044c00990292f8a061435e8b4917062e4c201942d02f621d2089c1290026017c04e80572052044c0c2cafd080a034209fc7310c1216e481d82592d7e40740c84113af8a0d9435e8a3716a62d6c0ee8713285a57ec43e85cf108a2e1c28481128253017c02b8013013a40a409497c50d7a034409f8b491706100c0bd8875287a46445c6417b9096207428d85230dde526a09fc6bd002602748148365027e2bf409c413f96b650b443a881d0fde182c4648393168d04a607b81530b160b3405d81eb187a0d14819869f00ea090c1dd80d481ef0c3c0cc409d813a07649d5830f04b65cf204ec5010b12468438681530e6202b40fe85ae80bf03dc02f812900de02748de83050046002c009902916da1cdc43a887310fa207488f8827108a1af40bd8b8317122e145c9939d0ba213dc09f81152bf6151419481d70286282a0bdc369156e2ab4558928d144904a64fb80f7a05203dc094894e81ef04a43438013205203dc5c7873710ea207434386bd0f1e0d945c1959b170904fe81492470ba20e3cba6826082534c1c02f411386ca2d4c51b91a9272103de07b81118e5e0964053410da65e45643b0410b86ca0da453f40f78026034636580b986ca2862053c69d1e8d017e00980570016255c1b4834c80af004c5a5836512ad004e009870f00ae449402f409d8046002c3eb405f802602ac07b86e10026002c35a86bb0bb20da468e405d8466102409f4057802602ac9ff80131f7a4c24a848013001646d409b812325e6015c0c18fbd060a1c3cb888b6d004646f411981152052172411a88fb0e6e21f442286bb03b60da43308b0916224a34583401380264e7c00996fd013a03dc02f805d015a556c39782cf0592028405380b912b5017602e80f70026027402f834b0e5e0f6c0f980d123a25efc51080b9898a22ba02fc05d002603dc370902900be1fd405c80ad0b1e550c81e907d20521cec2dc85948173017402f809d002655047d6858f25320f5439780f706863d1a02fc09d002603dc02f80ad2ab602e439782cf0592028408583d3021a059c545410b8e5e131447b405f81ee027402e83410696017c05c872f0026043408581f32776082431a824112da19bc0268aa4821b0f4c0b38161022227a41a7410b81ee027402e834b0026034639783af098a035205cc5c30e5e092202fc05d00bd027600996fd013a034402e8013015a550c17d955b02a60b3c16480a1014e4f9c47b973d107614eca22890f09e6108c9a4409d81a2027402e80f70dc240a410d81130ae21ad405c8633287a21d4425864702160d9c2018c348217100c58c40d18252042c04e96d701ee163c814812920fa017400986e12a8623ec39b887510f6207442886b5017203441b3826d021a310a094c09d0b1e5b5c02e80f720520d0421795ad21f243ac07b86e10d6a100c2ef4113869626f2085c05d01ee1b841028c9681a328cc5658b2327a62c6204ec05d013a46844f2938903b260141a080ac813b1c34982809d01971c3496f80ac8187091cba640b9963a2cf204ec05d0682004c04e88a503d2) (q (ReplayFast.packedGroup 6 0x524622817b10820e7210fcc651baa386ca908a9a8293100c1524113adae163c6dc8db319e6367c61b8da70c661aec17f841f0ba2484c6b28da1123e2b7421790f681c7005405380e30226052435a801323ca0a1c35481530016385c6348e050652342c70e86330d7615fc0bd82ff0e3636444459419049e13e41c78df1041f6124a5241498d6a0522106c1e910bd052600980a7002a038c08986a9068e1cc40a9912304b210a42b891e52cba002c6348e050652342c70e83a5039a052454f8cf5136a42b440d8df1231e1fc20a4c25902a614ec398901d03d2217c102893d12b5038e05380130a261ad4143869f065208d200ac20d0026038c3988343073600544b2800b00da06940a48f6c834b1aec61441498afe19f4201817b10825c04371406d8d76363200ac013014e0834071806d0686002c20181a50c6619f400a8c571c121c6c35d8d7f05321b3454796ef02320b742904015841a0d0c00980e300da069433e86330806002c2bf86bb0482005460b8c29053229540ee86cd189e478ca7b4015834a004c10680e3068601b405384030c6619f42bf82410e361aec1cd832d02920e8c134882110462134323820f0452087c18d84fb09fa26644ce801506d90e8ea7b89b505321b34543431b84360c6c18f820505920b3c291829f011a206c41287e10f3a5eccadc950314c905260bd888b1082054c2998013065a10344d98d1f135e0524323884f104653dc4da8d7514f216eca1a85cb247e1d1a0a4c21b063e05241678fc7202e06cc1e78ffe8483002c3008c6d1aba0a6455081dd136a04644108825109a1e743239621035506961a1840300260834071806d0736002c7008d5518ca386c2bf86bb1b1a0a6454d81dd136a209440e879d10820694c3088ff02f2172c9ea8dec80db0834071839b0686100c00983b707a619f431981530e62002c009857f0d7a2e845ac8b9117c205ec38d888b00da0c347cf838f23f61d1c1208bc280db2df433282ff0726506403687468737054c39882590d3a14ec3374343841a029c0098343258e1aec2028d648687029c009820d1b4e34bc0718db907360e8c1fc836b05f636cc1a1871b0e8e223c14c884514f661840ee84490c210e8e00980a7041a038c6dc839b1b4e002c61b8d2f0da609a41b582b705f636cc319867d0e361aec6b2829914f607741a1874711162244447884b0fc61fdc422864707a2184410d831b043e600ca8197b319e50e6e1c786752fdd0d0e2e585cf0c0a368217dc2590d3a256c11b829681c7038c20180a7041a004c07183f905f625946dc42fb814e0834071801307f234bc1cd8da71b3e5b5c2c785d10e3a04446d9867d083e0f8a071c0a7041a5b5c00983a307d603ac07192c70e56004c17d834302721aec6b64343883e1c84a03918885f74b1c00986bb02723632071c013014e08341d183eb2dae03ac00583430c660bec62b85631b9238240bd84f72a52107c403882910a6462422f845d0a8e196432e85db01c61b2491942fb8026029c10683a307d65b5c07583430c66002c33e86bb054a35b469e8c451bba05ec2ce884105f62a0c4da98611042208c2e58dc1109a4e4427a820e85f75b5c2c785c713223c4c39d42a58cfa18cc27b952922f20bec4108823054a31b21a1d6d71c0235546ea8e1b1c8a45e4447881d10820d0a1f5c3eb1b724b1c200c1390d7635921f5cda71a5e367cb6b858f0ba21c740888db30cfa107c35d8d6507c70eec53d81dd272a0e3cbf7830d26a10eee2e380a913220a8487c43a3814e0834b6b801307460eec3959063076e19f400586bd16b22ee40bd841f0e421d2c41485cb0ca90eee009811107760f4e35e8bca87770edc35e8bb905f62f821dbc6bd17b10e8e053839b80260dae35e8baa86a70c3418897ab015250ac23b904b11b50d2e10d95da868b014c00643439baa224c1798e1a867b0464ae1420d841a029c00986b506510cbe4ba82968653100c6da432389ee145217dc57f0e36107c2e8918885e7174491f924685bb208441182a5909a083a150d1591106129212ec15304a2568c12dc9ab0d55094631d8c8e841f191c18d8858841b1ad410680a70016004c6ac8c691c0a36d42bf820f0d3e0a1c0bd888b074a08d41288e1d11ae2bf42f18d0b005a37c454f94f702fe0464412879d2af10946127838f07263e7c1868d0a849f385c38d91fb0e8e37c4120c5cb0c0908d670b8e051b6a15fc2c78dd921d6107cbc290f8841f004c70280a71b6a15fc1068259074a144c1b9973d306a387437e809f1a16466c54f8fab1be213e412041498452087c18d941909f613f43ad814883b715fc27b85d1236d029e8e580a6812b033404a40a780265abc0538235026a076c12783db0dc2059c983856f041d093e5d080eb2a8604d4585812512fe161c78f8251049e01dc79788f72121093eb11858704a22804094829b052a184c1c786bd148e2f845be8bb925e22f0a094c5b70251076e11a80a700265abc0fe816f03b5092615593a883b7550c12481a113e22b1407c85fb0a2606b6275824b050e1a7c88240eb8e5e096434e901d053601d44b180ea814f076c11a80a702df542412440a783b65abc1068235014e004c09281350e1a09240198505049e1cac370874d035a0cf4939816f12f1093e0928135161600cc08a824f061a10cc0d8424f93e2) (ReplayFast.packedGroup 6 0x386a007c015011e07f4124814d002a023c124800f00f6092400a8013028a0044186824711324d440bc818d071e017a008c01503fa051400882050491004600981fd00f6305c00a95f1180a0e4c0a282492c2e1aec61480a90022311461b82db273204540eb94fe828b07f400a95f1002601ec1248a55028a0c341128247861a3e7cc1a85270685089660b9617188a0abc9a8963d071e22449234145802607f400a961700f657c46028a55182e051461b81bf0652313a0dfc3930b9e1fc40bf9070828b004c0fe80152c2e01ecaf88145271227942c484c90bfa4c1c4e64145982e30141c98a5503ba31140a2871d0ba24e644459395186e20c435d85711f7e30a43108c4e80f7092400a81fd011e01ec0a6c7bd029501ee00a808f049201ec007d2c7048e003c14581390e89003e395874d048e06fc3bc87750dc21b8c376927322c61d640a6858f001d06fe395874b142a17e426186a30dbd0536386850313e210ac0a693be80f701ec0fe80152be2092400981bf061a149c44c935102f206341c7967724a21d0cc03863d26ad06fe03d81fd002a09240df82058296054c366820507820bac29d80ec840b054c50897bf30920c3c18883531a6a236c997812d124106fe0fe80152be2585c00987430e3a06fc1b18aef057e0bfc1c9888b0fc645b4bd98179053e558c59f863310d213dc27f8b1b02522cb20dfc1fd002a1d0c009807b2be20924b0b86bb18ce00446978573037e0b74be084791a8506fe2658f768023171c0548131040a06fcaa0983f1fe2004203dc1fd002a0924b0b807b061a004c00a923b2be2149c9a88225306a0d0e8ed9502844b4d441c7889902f20abc3a19251248e224435d963d18ce19046a1407b802600540fe923b2be2585c112807b0d76319c366834306c6338469798a31a861d243e887f086872c045778b1b165a077408c85cf22cd01ee00a81fd2be2585c35d8c6700f61b34562407b8e1a004c00a923b0e860d0c1b18ce10692350c281807a86930bfc38e817f09fe3efc419883710ae1fa431885508687174438e8b0115de0afc0ee839311164e5441885711f7e18845964225ac2e48ecaf88225063e2c045778f8d02fe2cb4194c6cd0295092600982492ed50afe58085a715dd092600a81fd00261af455a8363172107f6047801503070f6c15f86e0817b1cbc086407b88f25294856932f0e0e1bfc03d408f8026289c04780150026065a047c0bd03d20f5c0fe80bd0492023c0f4801500261ad40e68b411c0a38746da8d0b0152171c10693a7044a0bfc0de811502060c840bc81830f9a463c3f093f106f627fc6f8424983d22cd49f088a501460ca44718249307d0ca609880150026558435392af049613acc048fed063e41e205ec015002602f40cbc6b52be902f60fe80150026550c05e86b5039a2d047028a9f1c3a36d4ac381a1044a342c3a487cd0fa6463c3f08823273a376439887f11be211e42849339049e05e445040bd802607f400a870d2a861ad40e68b410342089405e8503215a133c48f93250816516c1fe92a1294902f668582ff0b86387454f8e051be205fc2e783290f9a0c8408a80bd0d4e17ec83f90512a82065a194c5c3231e49946ec8ff12a124e32084c3a914e21cbc084432382322c6a18dcbab0232291a180c1d72cad0b76a5197c107f61194ad742dba6a60f2c8d842b18b722302140d4710a8909ee28088e112f5030e1c780c283db0f6c1ea81ed075e08a2136c26d20da244479c426d84f609b41408f3c84c70c3444c93570c7606240c189750146098a154c17f189d096e0bf916c8357096c3a4821b059e0b24046829f03564d7c95d425b8f9a1f4c3f0879b257606ac14f963a849f42b49928cf5069d08a606a9625042d087e12c965d06fe3f22052c0a52bd9062ea5290ad03160fd20bdc69d287e4b1c4eb86e501e6095a0a0d2b9082214b200ac013002a029e9ff86bd120d005600a939f02f662c40bd8015014e002c10f822904b60a9433c824f0b160cec149814105522d82152c30d0dce1384274901f26a1093e00980a7002a05ec10f822904b60a94186824f081a0fe400581a50da60adc13486bb1b1a35b40f19503055e226494486330482149411b82db214a219c1809219246242ba152c6bb049e359212dc01502f608a40538013039a093e10c82358b7e0c3415793510ab60ed480f891708e61e8c24f4229843e05ec1868015014e002c009822902a6162c7cf80bb203e17ac2b3915304b508a61b582290d7a19f45ec4229aed61af45dc8bd9080613dca94959b0c660b720bdc01502f608a439583dc845305ec00a9249045208b400a42298026029c00a821f02f608a40059249046909062ba8322846b100c30086bb0b3a35b46c68c2919de13dc2ba86332fb908a635d92491ac905ee0bd82290026005415881cc8453087c1148013002a002c11a858b04ba1c243684235880628bc27b952922f61ad440d8c691a16221470b4229814e004c8f2421f802a0964166834882f7004c00a81fd029349245d041138d3a3f4a071c6c3274100560098015014e038c089834702923ca42f6800b3102100c35d821f0afe0e74420881d02f653dc6149445189d05261a384008227004c00580a701c60054b7e96232a8603ac08996d707aa0ebc35d8149043f04e46bf414988060f541c79881043e))))) (q (q (q (ReplayFast.packedGroup 6 0xc34c1a8f9f04aa14f405693df0dc10436059800f011640a42c290050296041c284942d10fa2114009866503624d241cf9014820f4024a16887d108a041c7ee810c820f0d9408c80b98eee3502026c0b918b900960598107004a1a7412c8a6904ae01344ad4025820e588c0f681e5001e588c059808b03e2009410d89c70b0a40a4a16887510fa168c99e86710f9e207441888450cca1fc415c85092692172cb60833d184507c608380b3068e04e20f2c0b3013a022a086c8ff1895041e059808b0b0a40a4015800f1c2650b4439911f02a61aa407b8347056a1074a849563270a27ec382984903e2492a059c1070116003c0c280b30e5e07941029139021908160c2823d015a242408641e58e5e003c0c281e503d20f5c08641e5801e1cbc0c2810902190616b34836906ce3042083c107022202ce083808b0b0a40a400788fb0e6e21f40f28185016640140998e45202102ce81485850e6e21f400780b30b46228c72283388167588c56e80b2830b40a42c288fb0e6e21cc413800f030a08120f2d47b011640a42c288fb0e6e21cc413800f03ca08167d790051b7657ec44383cb1a6e5f246a041e5811623ec2c28185a052003cb1196fd0e6e21d441881e51b7606120f2cdd1152e34147df8dea83bf2cdc1b38c5c820f00ac04590290b0a5e4c39b887d108a003c7098dcd1fe63914b608dab260e3612045c00f1bf6022c0f2800f020e317a0edd27f0945041e045836303b6003c5e982211aa2041c28486a91a0605346d681f503be0bfc5e981190d7e3e643a48d8707f61f4c4228782829b1c342db814c820f003c70a8bd3141228346e781071b5a017c35f8e0d03fb48ac6c341db8116076c0f2c00f18be0d8caa18d5083c7014cb3541db801e022c134823d18be2f4c6f482211c2a0d8c2e78d51020e36b40fa81db0d52340c0aa81dfadfa2a520aac11902a9076e2fd858f20f507369838d86832f0d246814155a7061fc2045c00f18be022c007815516721cac0cb8775039a14242f9817b2692575c4d5842d13e6519c91c41cd832e041c83196d7001e373c7068dad083e1c84963872b0e96172c2028df52311065e015800f1c2105560078b390116003c0aa85710af207d44248dcf0b6e07949f24155801e00ac7088e1528f636b40e68d5102aa373c2848197061a3e7c29e8ba0832f003c70a839b2c22354446786652692172c9ca8ba103ba065c54a415585b60c740aa41cd801e36b40158e112c46340c17f81551b9e464428496230cca4d241a385f11e5203520d8c1912159055627b871d1c8a216431894a51741022e0078c5f011600ac0078e11258e04e45d04107801e2f4c98386bf1b0d022e0078b390116003c6f481070af207d46e780f727562e82083c00f1c2a173c0158e111aa2041c54a8ba10b8e04447069611002a373c0918197061a3e7c1c793950e8e075c0aa888a832f468407b800f1c2a584446780132a124e5401a81d700ea04b44324015af9220b400a4107801e38542e78d5130c2210c41f81111056447c70696112f921d1c6e7838f0cea233a045c02b065a0f1c1b687d91022003c70a808b0af207d45628dce8117003c6f48e112dfa2a54b118d0302fe06542e78ba1069204443328dcf13ca0d1c6d6927f0452419cb848fa700ee1214798402b820e00ac1b3800f0115055640e88310de1053613d93e4805700ac3698230805700ac3cc414b801e0274099d7371a51048e54a91a11b5900ae01586d3001e041c35c91af1431041e36983a481a31614a16887d108a221c92c82de817b4954ae4402baa8600aa045c6b916a900ae015808b2cfa096407b834702a60ad429d86ac8117003c07b83470d520ad4045857103ea140412e408b81161ae45ea408b8da60a1c26b83a50d5a45f44ca8705241500ae00784d7005615e435c8bd517a6174403dd02922f9017e2bf85d11c8a076ca39888f105220ac26c84cd1c82491c40e88430d924e74307811923e900ae35c8bb2802b223c415884305e5004e00d803102aa022c4a54011952e318408c8dae801f0054008802b001e006497993ff047d0046007801100264bcc1088c808027003c00982c300260044007801500f609d4908872f060a1c3c31a870b239a1cea009c00f0022005400991b5026e1c3c89281cd0d461a243d383f9081a437c35d81e28023003c011870f00be02f48da92f3047608cc00881071f7a46140ef8c812c364972008c00f017a0b0c00791b5022a017c0118015002603440088137024619fcbdd8d551c020b6c6d940d1801e02f48da81150046017c1828015002646f47de813701a2023e31d808e81a3048c35d863b1a6a0344099891f1b2a35b46b282db1afd04ce2fd80f90d46428413890c681a3352469e8a6f1a5e338468f939d123e206c44a8d42817b003c068800f237a004c02f80bd0046052c9b281150d7a04ca0a5c6bd1722291c5e58be117722eac9cb8b7c817b46f4011919f017a1af45c88a4717962f845dc8b7d072607742ce81458ba215e49ca413397222f2c5f08bb905b62eaa091cb3316022d0c58d82db1649029e182870f01a246d47de812302664bcc28589611901023e79d81b080f74bcc007405f8156003e00980a7002a003c9cf814b001e49240098a27002a017c0078325002600540cb805fa73e003e0078015310219aa008cb430cfe) (q (ReplayFast.packedGroup 6 0x354405a872b258e613405f81e323222524218893111da13a403b840d01bd02d6007802b2b12003c0048dcf0e3a00ac00a81111c1a107c8e5807b01a203ac6f485b50d9a07b41fc840d1dd60cc2015d39f002b003c0048dcf002637ec01580152b1246447068721258e1cac62f98810e9a0e9c4b986e3071e1d2c68180d7099615e420f85cb05fe1834256884110861f8c404882b10aa0dd48b684610a921ba4100865c80bf2594ac4401580120444004800f18be373c706800f1bf600ac6a88a09141a15e402f80151b5a51ec6f4402b801e550c8c883db07aa3854a9481d7071e0512004c00900564e7c0078f910aaa009635b9014801300ac007832d001200946fc8dcd140a36147c88e111ff636acaa190292f261cdc27b8ff31c265aec443887522fa57ec13082e50962207426a878501fe1f2a012c00900560092043c00f1bf655fcaa18dfc80f704cc6d64025801e13acb6b87dd0b1e40a403d8717004a1cdc43a881d010e550c09997032029021e6d797031b1101ee2068dc31b325b246b44025a85a21d440e80251af25c0c6d1402589a602d2004c02b001e00240128df91b9a36147c88e110af21344aa193ef0e2e3fcc709838f22d500960158013001213ac2e28131001e5bf40a4811309a6021c3978259203a0094ac480cb046e25d44b188ad02150026007802b09d600247c881490226134c03d95890d0a021e0a4869f050e047420f90f3244e4ebc17691050b9a043a03dc71d0ba2473c2aa4009801e00acaa180091bf237346c28e111fe6384c268857b00f5002601581b5002600ac289800f0d3e58bc04382370186550c007800922d217ec34f84eb1b7606040714009aa8604a42db81a1316a27c4208800881c70a1c2fd8dbb23ae06b2061c57913f902566fd8c5f152a36b4706811901c500ae009802b273e086413480950a26003c0a480d10bde030a068d36707e5030e00795891f2204740a48013046a030a066d785093d030e007832d019a04cc27b80c2819b317c6a88dad1a0613dc066409580260254015c00f002600ac06885c701520a8408981490af22644b57858f02421cbc12c8673203a18dc1974121801e05240898579050e0eec20f811d9f5e3832087c0a51bd103462e380a92a8607a49f7820d059e4e9c0de83a9045e048408e40cd883e1b0c341871d2f460e4c445888d0fc620ac42a8f892576151c942810e8057003c015811302923e4426b93070b1e0334012868501a1009626b85790e7a1c742e887f9239e0092066c5790d3e0a1c0669101083e3f5487c4149a022373a089d57f1bf503366d480cd1a9903466fe8a971ba231846a98daf09ae53d2066ca9129ea316a015d5430056003c28980cd1bf237346d58a0514063174709805f1c15033614396d7019a38546e880111b5e23ecc4640cd850e5b5c2c7869f01a20334361910681a35b5c6fd8dcf1b5a2a5470685d103e256da015c02b002503366fb8dcb0ba20342015d5430342144c23890930ae20334471800f050e05bc545842f006a053c9068195294a4e44c2485cb30360e3c0158e11110e384a015c02b1c2a37f447d91ce805723246fd8dcf21ea3832009c00f029208140c2802b02a6004c2f2858b040a0524814800f041e1eac08981eb02e2052c0529005022a160c3bb411381ee054c2c59249276a02b2015c2050292003c0c282050292003c01581130d7e40520f1d2c71201044e0a4800f040a40442be87170026083c814811309c63ebc39b8873104e21740998bcf1fc20fec2e5914d25fe1eccb2887b708e605ac0f188ed04aa0a52107c2050292003c80d86b90055030e38b857d2b9621cc413887b10a240a420f95c90d86151c061865e840b4e7c00941f189ee222c446881d105614747f08d9a83db4ebc913842f07e216aa0a4c01302920e920bdc5bd12f503ae27b85d71f02462441483fb07f220c4ba192fe804b003c01240b3a446593c14e409d8f9e1d22045c8bf168100ae8d78b8a804b0e3cb2388ce8027003c04580132406004c045800f2afe004c012808b2052003c62996fd2a862a246fe802b013a0d1c6d181f5023250b49c5877710ea49fc6ef881d23fe4602015c013001e00940458c532a8637f4b7e8a89205203ac6e18df70afa50b443a8873103a209cbe48ddf28f64f4c6d14025802600ac0078df880270094009808b001e550c0c240258026022c015800f004a406c0f6817b1f5e1c5405941ed801e00ac04580252036004c831865b0167022c81485850e6e21f4422800f0056009480d8013258e1cac007874b0b961014b609014804b550c009c08b001e004c88c80130116003c0c2808b0026003c012834d06ce0d42012c0b30026003c04586a9004a0274086858503da04b6814942d10fa211443a8831103a1cc4007812d180229443f88c4b0a120796464838f049d04b61b38aeb146205544da862f1651043658b8367186101360a68ac4804b003c015808b03be004e059808b0b0a40a4015800f004a40140a9942d10fa2114026839b021a004c2dd94350b965b044439015071e083a009c00f07363ebc8148585200a50b443e884510e6447c0968013061a3e7c1c791fb014b35041b28c4a802703dc00980a4825b405415c85cf2d8102962e38587025a0292086c0b30116003c012802b205240140a5804d073616140838509021a) (ReplayFast.packedGroup 6 0x27e10482430016546a04ec57b2c1102568ac8fd50199021e09881eb265901ee09880ae80ef0d6465e405f818e0ef2026cdbb0d4900b6018814080573d5c21e8f5880375b44bea4013818e4b8a007c02f0036090a004d3f9001e029c004400f801246f400483050016003c0098023005600b48da8fbd022a021c0268f1d00ee40a41b4805f1aa602e469440779e3a008c54a8dcf1bd2023c70a88cf25e2340a016c02b0012008c009800b001e01ec08a804d00ee003c004800b004600ac03d81150026021c016870f0d7e44946c3404da0520132043c00f010e025403bd02900ed025670a8dcf1aa236b416d8dfa810f2bec58f8b2f16760b6c58b407ba36a002203bc3691aa634dc8058d2880bf0da42bb404d963e2cec0958b38805b2e2c559836917a500ae4fb8008802702ac004c00f001200ac9cf8009001e00acb7e8009001e00ac00481830012003c009802b830a403200ac5cf234a4672009c0130012003caa18077002a0534015805f0d5219ac0fa800f0012142439886a7009a155454a85b908f2093c48f90ad03620cfc1bf802f0036601c1fe8c5f023239ba00ac00f0012004c03b9543002a00b203bd2031bf500b6084800f00be07d4016405fa2323852016c00f005601340168c5e809b04b464b402d9bd2340c0aa8a94805704346d64015aa862b14009c009001e004c0c2920303be550c88c91c10ba21c4c8e740138012003c6e7900d1bf6384462f95431c2a004c00a80950d6e07f200ac00f1c221adc0e64013801e373c54a8109032e37a2008c20b04290026009800900220054015922919d225f4149973d1f3e0a9493a402b802200540098009273e162c2f282cd0676064c924822d0162226200ac02d002a40a400880090026003c015957f23420bec14c858500f63ebc80a943d09a20ffc43a887b10fa207440588450a46118cbe7811500e22f02016c02b002a003c009801100120bec7d790092afe40a42c2943d10ea21f440e8845005a405495f96c11822172c9c4807b07fe26d2016c00f002200ac00a90290026002417d957f0b0a25940ec900500f61b34083402b802a004c00883d5075e04e403b4015802a003c6fd96fd0022003c00480f700260a646c384d10336048c2bf82fb21ae1cc4131802b172a1d2c6f485cb2e1500aeac488cf2c2245ac3f585cb118a37a200ac011001e37ec54a80151aa2077462f8009002600ac6c3802d00f607d41fc80b4805b003c6c384d105f605344f293890b1206646f4856d0b960cec08a81350ab2184415788410ca2340a015c00f0022004c00482fb1bf635440ee8c5f03b2259403d81f52b12046401286cd1bd1009602f88fe802b004c004800f2a860f6c1ea962303ae0e3c6818c5f152a01346d68119035500460129029002a0024008800f2036162c0a982cd01ee02ec7d7817b0bde01ec80286c30b06572436291d6804b002400880150026162c0a982cd01ee02ec0bd85ef0aaa08d4050825c802b4e7c008c011002a003c0128015001e002401591a103ea004420684eb205209a400982b72a861aa40f493ef071e00b46fc8a051406384c6c291d9110e097c25c84d10baa42c42cf905e805b07d48b4942d017a21d43f18c8722aa1adc5eb92ba8057004400a800f00560096012901a8057004400a80ad0436003c81480092a861aa402681f5190e00ac6808dab15260bfc12f8f98805702b410d915522d21adca168a731abe21d408c809c8023002407b93ab002a004c00781f5002200ac80d957f09ae00b4007957f0b8e054c814900522fa027c2e585cf00ae50d4052402b81521aa40154011801203dc9d58015001e07d481480130022406cabf807b2012135c0439589027e0dcc0528faf09f21c54ae793eb10fa04644228fdd0c29021e03d957f020e22dc8be4011801203dc9d5800f002a07d481480132a860d1c35480111bf231747098d011b562a4c08c8155285a379c43a94450f9e207406a834b2b85004600486a92a8603dc9d5800f002a07d481487310022314c0438da315120464389877727d6377c27a81e48023003c81486a902a6030c6308daf1a0a2a5c00880cb0dd61c5428e8e0f10363f2410f91230fc20e3c856916d02fe37aa065d1cf27d6172c27a84f9272237aa061d029285a21f442280bf89ae0f1205acf93257d005600a85548143443448a40158012004c0508015005b235c57e83730c1200b200ac01500120284009809f1f3e5cf412a8263078102860078015001203dc9d5807b18be3e4454a81191aa237ec54a81dd03ea135c30a9575108205e440e851d233a13d48568de880bf468c8ce40158aaa003c0099543001237ec62f8e15260e0d1c35481f5002a02a4015c1e9041a21fc284818a802b340c6d68a9502aa37a4a22891f01aa0284aed95ad28550026004805f002a40a4007802b029202d405f848d2b1102fe80a857d285a21d440e9703239604ca05ac0092492017e00a9029001e00ac0a4811300be405405a800f2b121cac00a81490e2e40a42bd873710fa2114a0396c0816b1c5c2bd873710fa21142e896a280bf0054007800900560524814811300260adc241805f0e2e15ec39b887d108a21cc88f86d32d7656842e8924705e64724172917d131e262c3609536805700540048013005601de43886e0805725dc00440158012004c00a800f0056))) (q (ReplayFast.packedGroup 6 0x41412c81e500460c5c0a8822d2c1504162c480190e1a002410581e50a020502008c01100321c34004820b03ca1ca496e932f0c6a3fc401a81050b124eac0a5850c80230024105870d03ca004496e8ff113050046004820b0e1a079413a8c7f0e52008c28085890fbe004412c831684eb18f49fc89828033007400c93ab0012082c011870d0136220413a855481373fc49ff89590506026c00f42838e1a0024105828303cb008c0f24283a7fe3fc4141803484174c1c2c4870d0e521404a81820b052616dc83288f920d10a4e15789bb05dd007e00f956713050a0e2c480310052260a13dc2a9180909de93582ce84eb03f4086415182a24fe401a4271806a240cb014263af163d9a12fcb01146a0774599425daee231cc6ee42598202323c082425784ae11442248f7084af439422b8f6284ab124c355402980524bf2128d3b31f49093e5f8811914b90926a9691d5259a04d489b42478b0a5a62121c32702da0c2c98a4241880609047a582772101090613888b2847f01b40048897014108d65b5889716dd08c635a81cb80123312014c02f0052424c947402d90924e3c0168192821700240858cae81cf039c0e5418b8316002457f8ae106be2d02117c0091491032e1b180ca82df00240b741138052044a090d3f90241027638b809c845b18d412842298012113a025c0090095089604f88d08447002457a422180121e7a10fc0092135053e00495fc826703d40a740bb826602ea03dc5c500f50876004821c84330024b744189831231a210ac0092de90846004886c841f0024bdc420d80123e1a0c5c0ab03162d02104cfcb111618fc9c342058402315c004889718a5060640e8831030104e63a688a70271080600482ba83ff1ad462941fd8012248a0f8c009112e0aea0f6c39924a1079654088d8830f061c99741e380120d6466741df9ab2061418c800b01962d020ecc261066a221a0e6c1cd19fa00240ec41cd80162ba40558009039907665ff835b18e9073666e835d18e906fe71e81bd9e0210ec77a40218b6a1cec37b80208127120c04941b5a57a105a0c7d24f23ba0b220a6c359189d04fe17e8240817b02f458740cb86ba06c204fc60b006f00dc2dc93090c8211e4141809f11125a2c06595ad093d032ead68345094900de01b828281131cb4351403788f216e439d80890c8216e42c884830df61c3c38686f726725e3c2d5818f070200dc79b84a509c6137c273927f2fe222bc16897650dc2606c29980cb0da609a434e913d029a3a947718ed91d723b5c0ff813f28c505360a68ec11c963afc7518d730ede02620a6c14d036a471472941b583fe06d43d787c528c6489472f41b590221dc46b980991ca9053675b8ead1d5612ec3fe40cb8a661be437b86fd0e1e1a8cb0292c10a9e0d540658e6100823ac2065c0cd0196329201bc6fb26720e042dc85ab2f1e1bdc044864124461b8c27184df09ce003493f8985115e007c01b97653036555c29986e107b206d4aa6814d1d423a547488e8d1d2e200c74741b58e1e02e20a6c6d304d255340a68ed51c5a10ec76b414d829a3b9c7198f031df23afc0e38083096e0e320a6c1b5029a10ec71341b59c623bdc7768ee51d7a12ec04181c7071905360a6843b1c7d0536033880309763b0475d8083029906c60048cc500122fdc35e8b6f036206d463d830726ca023e0478424836b02ac00486f50012008c64681b114c2334c387895f13ba328c0da9125197906d600481bf034106c6097908d26ca0c2c0d886cd11b506c600486f4835b04bcbde81eb0b824b6c98841ab80121ad43708cce83431b3465b4199801254e41ea40f9a55603e20cbc3931191062e00487a883133174096c12d030b00243d0418391e652920c0c4f90f0105ee27a939082df03f456f4153801232740a9800b185e0d6c6d3415382a6002464e4153962a05bc0a980ab1a4d05be1ac8c2e82a7002464e835706ba30bc0058b1480ef315c03b8b32829f1874bea414d90de43f43e1414b87d2538c2b6414985821a8202fc05f11ed0516737873a827f52b46b941338012225c652412d8012225a095c0092bd6002c025412791ee4a52091d58718d1044e0e78307031260847dc812680db01b400489e30226002c59f411380da044c6aa406d824601b468383d50756285c371927f1b1a1aec7064129a6a20abc2ad8383071101b6b7e8a9b273e04a46d9806d1bda05fc0048ccb1c0211ac70d80230c2e3192094c06d1bda00246658a17239638042358e1b260e36340948a1b0dc6464c0fc41298d6e385a036ce0d0d9a01b2091ce0d0d6a385a090d19712b10476816985e822700244dc40df80122b7a015cb9f01be00aa088c0092bd5043e0048fb0821b0024abb410b86ce2faa084c35906c23112083cb2506b62b0207fc00906563114b7f8cae81f316a47fb40f78ede025a075c4c301a9038e0048f8a81bf115c22290d081a3333c44b8cc2819303248cb8480819b1a5c06682212f122d62066cb3904422f4a065c0fd2f12088a063c4ff0bae4bd2061c009077d02f66148359193102ee0048ab8817300249d240b58c9e2dba058cb0115de0e4c5a140afa4d21b8a053c0090dc2225c31a9889265e1a740538ab922fe4d2c0138ff125fa2532053c897157227748bf404d81f2225c02640a5a23e47ea026c04d1b763742050c00913c5) (q (ReplayFast.packedGroup 6 0x4c7401497b0811309a4084807706b20d8406496fd0196041c10285cd0af2044c0f98a5509fe059462c97a10b8614b405e80890e0244742688c5f18da26dc0ca869304f6413a089ca550012044c93e814104a205c20a0d27d026a049403c96d103263f0a089c0092a5903260899307273e01dc1ac8361040a5bb462f80c90dc20502089c26900ee0d8405e83592d610226134807706c202f41ac820501961344044888f108a46e48a74089a48a617a03bc26900ee041c13480bb04d2002466286bd046a06ac1ed83d5031e427c351808903e623dc31a973e80ef14cc0848269001202ec08985790aea01dc651815183ee09240d1411384d2042405d81b10012331429986bb193206ac35388a9034d0426134815106b24e7c0898367021215c406580090d4e1a8c66281a70b12328c27c86bb2822326440d932f0242463c23295b519a5069e1b3800906b2331406582690226041c2e686bd046a0f6c1ea82c703ae0e3c12e939519a505469cf81090ae2032c134820502a2041c2c784ff0b9a02ec0ca84d1260e30a20cac6a30362041c50a8725040a31b48b5860d066a0a020a8c571021208142c480c9819609a400480bb0d4e1a8c62f8089126e30dc201909f265e493c2328151019256bc4ac8c6c82131b8413480bb021206541ac8bf8832b09a405d8230830709ec8a24113801207f465e40cb83060d8406580ab0225060e00480cb196e0d9c0558bec819700240c18c8306d2032a0c1c36106ba350a0c0c00906ce0d6c56d417786b632ca0a8c3ef07ee19da0a7c55722b1052e14d8279029605363708fd70315052e055829b04f21b849cf800907b6075c3e481fd0e2a062c340873710fa211447e413b86462b32089c009029a32da085c00918f630141ac8aee817b002405e41098312078c0c5410782160424083410b8012042c56c40e78046029e1ea80b8813b006404dc4030221020e1d698848103060416e884126f101760048083010201741b28369121a002c463408380ba0d7c040c0810156002402e889712a20d6c493408180ba0024040894112260d8400588ca81030174004835b128101fe2e6911309fe1c8420f85792d6501f62dd83050e1e06349c981cf02260aac28782712f1e59bc623405d814e01744ce807d126a002c06588e480fb01741ab899c80bf226418a88d480bb017404d91cb139601f43f3807f12de1bcc02f407f80fe0204922837880fb027445d809b00fe020c03e879b106a4d749a289351e3a27aa04ed229013701fc041807d01ce27ac04d89cb268a20dc3ce809d12de04ec01183ad029624d209dc0e713f202744b7808300fe27ac04d89cb268a20d44478a230276277c354895d30be0e3c0a789352e2654bc17b9364829f020c03f80e713f227ac04d89cb268a20d44478a23013a25bc09d89df0d522574c2f838f106e1e7403e814ba6ba4fbc45d413b93f2039c09d808300fe27ac04d89cb268a20cc415881f0ae645e4ad584351f010276041807f01ce27ac04d89cb268a20dc3f49549013904ee041807f01ce27e44f5809b13964d1441b87e90b9617342e789df14465bec011896f2a9224d204dc0e713d601fc041807d0a5e24d409d8a232d5e22ec04d81a7105e1e5427f918f0fc2277c2cc95490e52172cb62896e813727e407389eb0276288cb57870d00fe020c04081d70296166c889859909ea277c2e586070b121ca404d96fb0e9e0654a4c903e829704ec511852f126a20dc3f4954928fe25ba09dc0e713f214bc49a89eb00fe020c9b48837106a1fa4447954912de00244ae985f071e621402e40e7941a1b3435d89b2814f00244ae409d815624d202ec05d1209017e4d986bb1419017635e8a0c809726ec145931f05de11a402f4027804e008c0f88009112e008c07e804b2d5e0442025c585004602ec00488970d76100c02e821f01fe178c10894f7104621f4b2080a123221ad409640278d1e002444b804b043a009c08881f10b021aeca16821f10ea207417086cd0421012e0138009112e002c0258583001203f4bde821b004e225c005804b043a1a3c201942d10ea212c40e892e80bb1a3c65340278012225c07e809d001626fc4d4934b004e51d402e86bb0451027600480fd0b8a468444b821d03e203fc053857b0ba250b443e884501ce5b0410f813b013a0844a998182813b15eca16887d108a1744b608873104e5aec44382e50e263e0404e97c9239e106c0f040e78af650b443e884510e6209c43a88312d76174444382e50e2613d428181d904c2150c10884bb24ca18e407388fe814f002407e88970cf61a2c05080a70309050635a8188820b1aec10f40b79cd6398c36d8e7080a34c1c008c011026e007a015c6b70309004628085890fbe00a4957801102ee013c0a0892107da1aaa00fc10f0d760066086814f18bd0046a0796af002203c40fd4011a81e5abc4ec927b23761f7c9579175023e162401480110032002428083c3032617f400f814107ce1594381832713b6043c35d8f8f00550066b57932b0b12006400480112d5e4cac0d982e300a204dc0878105082e0f9c1f6978b093216240ba8a4f0e1a00ac0a58561016e06d20a5c50110d64ac438183870d763e3a082c2210b1239a44e28201235a08442e784d104ae43fa00cd4470fbd0046b57870d0a021ca410580111fe2006400481e50b12) (ReplayFast.packedGroup 6 0x2401480b901762bb459c86a7029619bc11f42198e1a1c3c04e83db07aa03d400493f904320a3c10382eb04ce599c26080d484331be437b829b041a1304638420da73e36fa104c70d0e1e02720ecc70d0e1e00640888407021d06f603881d9037907f622d84511de907c677884531e25079601f803d1d51078e0e7921b037e07660ec94cb1c65076621c84471c61073e72e8e53088e387a0dac61b2ff106ce229844b1c6d06c664486ce834b1c3c0d241af866a32320d3c3352e310696100870f01fe1744110418780321ad40c2417d817603320b7c0592429054e7148e330cae38fa040c5cf010104fe2e784f91f9504f606e82c105e1028e3a6847b01da0ba437186f90d5e0654009408586264eda02fd289010a028c795805e81b7036c013813c824f160c0b740db81b604f435a80ad0046061206dc0db309a00843d592490e960bbc7fe8126827b008c056810c81b7036c09e80ad0046054c395958d0d7658c209ec02301b6317c06d802302a6069206dc0450dee449406d80ad0046041408640db808a05f4924804500421ca439386ff0d56489c39586ad222a04fcb43806d01b60fe4206841f212a45ec87086531036598437a813c82fb15540a9cb05008904fe39480450dee373c35d91251ad904f6662813f1b9d036e09e80db06d636b209ec0230e52011401080db2d0e1c4461b872b19460bf46d08dad0e4e01b431988570fca1bdc0a68cf325d229ec0bf9059273e05c206dc0ad025501160118045015a009c086404581b6237409e872700da011439486ff0d56489c2c7840d07f21d520a6c6ff26ad04f63948d6d0d76373a078c6bb1ae9036e07887292d0e036c393806d008a1cac38886ff0d5a163c355911508ca489c0a9841f029a426487d8cbd027a37ea0a9ccaf1b9e0bf48f9414d883e01fc8cc90991bd232dc09ec65308060bf4a0c40f181b61c9c036872b0e52054c6cf8ca31b420bf44308dac81b7008c62f80232ed6008c61b80450e4e01b401186ff18be18cc3948c4509ee1cac5fb871126ae301418191f0816700a459c40458e525b5a002c00503e650fc4c68186800b00140f981f70d3e1b8c0d3813d22c50016370814d000a550c9ff83d507660994078895912760a147f88267052e08dc022939f09d6104406d4045a44e05f2002c6e1050e05340f480b303e607dc37080ad27f22564002802311120ab4275842f01b500160048269053a0a5c0b2911509d6092c85380051fda42fc83c82d30089053635180ad005205320d3d3f903f102b6b7e80ac82fb132491a40ad87b606bc056914901ea1d443a583b30dfe255435540adaa86225c0be9307015a4d9c3d581f4815b550c44b81af015a069c01180bb041a0f541d986d702d609920bed543112e06bc01181aa81b705f40b580da835f069c37040ad815a1c9c0d3874d075a123a056c0ad095e26340d783b130ca4ffc06a41af912e008c0d7895306b624a20d7c623015b02b450a92dd2675069e0d392dd273e02b40d3933b1429069e33c939f0012225c9fc81a72676091a0d3c023015a5b0c44b93c507aa0e3c0d38245004602b4b618897278a0f541c781a706b632cc660943d10e61f8412d8a5c834f2fc46258a51040a30042c2830302fe412439b40cf8e9a465c49d40ada7f23ca405685f5133502b60569841019e506c49d8750819f11f46098774815b1d2c394943f246a489c23f8701272202b4067802128f64b5c0d341ab990e0d6c33441a78b1e1a7c27580da834715741e483cb20a5041e0e98106832b5334371418f8b0a15fc6d0418383063104005818e8307060c036418f80522c820c1c00906b632aa0b8c111001600a457940d381a60ecc990416f8b0a054a0a8c1af25c1050637c92ee80bb0174c2b412f80ba43f2089c05d23dd042e02e94ea8213017426d410780ba4822073c05d0efd032e02e8878819300a40048b0c80ef01dca178233126501de11d93d0805300a40558076811f385454a8dfb08d6340a044c39906061c7c27b85d1248e15cc104407781120d841ae8d51005209a403b8137011e0324815883900225d3c3ef40c9804602241b0835d1a92467c0048f491aba267c134822310c61744923888f108a5a8c68f89dd1d35023e004850680ef00a4044836106ba1c3c03b8d51224a22c203bc077005202241b0835d1aa234bc20180231aba0024b788d49011e3d2408e80cb0d9a22c2047c30726ca5c4c047407781120d841ae837c8053022403b836106ba305c044807700520d84134800918be03241a0947b07b62bb461b95ad22ee0902064c08906c201dc62f976b04d200241ea82cf031e49f41364089811209a4004807701762fda044c08904d2002418c81b10192039c09797bd211a07ac2e0830b06124cb40dd92db24fa4f04121851081cf02ac0b740c9863206c4055971302dd022613480770362022405ec0ab017501de1b38076811309a410c80df004e06c203bc31904d201dc014821880ef0d640048cc50d9a1bd2014c0cb04d201dc1ac83610192041c27f96fd005230dc9cf82050b9a02246368e45111e49148d3402981920424134800902a2032c084807706c20d64b7e82690192041c39284ff040a17342bc811303ae00a40ac80890bf631b4817833527290226065836106b2295413480e7075a0e3c0c1810a8053022408480c90012)))) (q (q (ReplayFast.packedGroup 6 0x627401e82690e721c34387840d251e05f477d84471e1a1a7c324814b2b5a016c01983e91112128c9be82c52fe23b44735921d0f5a534a0bec70d012a00f41f395ad0529048e09e803d04d20254386844d0882048c75e8ebf081a5bdc87884831c963a8c76482d90db64712091c44108ae113409e803d04d2001c386870f02962fcc34f864902fa3bc40048ef70db6061407196fd07b603f40b381231cc905f639c870d0e1e103494795ad00b643c401983e91112128c9be82c522c23b3c733921d0f5a1eea0a5c03d012a0a5209ec03d04d20254003870d1db638b475c989d027a1d948fe844d0882116476a8ed71dc243c434f8ea520de494a09ec44d1daa1c342208ed707ce5bdc807946e807b00a40c5803d2a4e1a9c770403d8052062c003803d027a052ca9386a71e19052e3538bf2827b00a40c58007027900f604a812f0316001c01e813d9c6e1b743538e3c807b0254097818b000e549c09e86a71e1a00f422696f71de904be097814b1c4e09cc751414b84fa09aa097ce2d1d4a09bc75c412d8e1e081c0e740d787b65bf4b3540958012025437c91150d590256003870d0e1e025406b812f025a052c71e8e370cce0a3c7198e3f059e389c21a86db1c6206240c2928f00aa0c7cb7e979a829704b415b812f01ae001c387814b0cce0a3caee817d1e1e0b6454283c7045905f638784411e060b6436d8a85078e06120a5c007025e035c04a8f0d1e3609a437c86f702fa19b2096c12f04d2035c04a8007029604b43338f0d1e3605f60be8bf31d6905f636d82d90e1a113477a840d2dee120c8e28e5c825b001c0a5812f01ae025453a828f2bba04b478184411e1d04b637c870d025a3bec21d8eef31a210343b384830ee2026472b81a90d5504b6387812c829704bc06b8095000e1c3c71e8e37051e38fc713812d8db6038c0969772827b001c3538a74825f04f406b8095000e199c786812f1e3504f637c86f72f0d04be36d80290315035e04a80071dc23b6c716866708823b5a04ac007012a38b422c8eda812b001c04a86d90dba3c3a04ac095000e0a2438681b3088e116477d8eef242a1034b7b805b1e1e120c72b80d71d5d0256003870d1c6e1b7404a8269036610fc7188e33081a5bdc90a84831c3e016c71f8e2701af0b648e24095800e38dc36e870f031609fc7138207047a2884814924e800f001c33c814b053a19aa033c0f511ed00f675a870f059e05f2003c007029600f404a869f0d4e192413480671c72035c718843710b638ca06bce271c7238b439c870d081a126c2419413059e387c0de809909ba13943b987b101aa3b34053c2eb1c51019e0a5803d012a1a9c34f885b04d21c340df81e31dba019c77e40959c7a3ad4789805903c500f601e80438e1e061a003c043000e00f60b0812e800f001c1ec8e2d0e1e08b471f40078e1e029c003814b0539001e06b8043012a052c3538007007a05b4097c70d01ea452431284f10b1e1304a7d403d82ce216c1ec82690e1a1c3c04e812f1dae00f4775412f825e3b4c7488ee31cea12ec17280ca825f0184c688765007a3b9474a8ef7097604ba01ec70d0e1e1034947849b2fe2066cc6887670ee200f48fb8e4f2636391a003c6a704d2035c021809502961be40b0815d10b6071c00387350d55001e06c946f0eda1d7c003843b1dae3b9c0d18e5305ae04f2003cee51daa399474a80071ca1071e37c870d01bb095420640d7808602540a5870d1d4a3ad475386a705ae09a442d8eab08763aa4206849309363ab472484b301ae39cc0b08793038e3a3206bcea505ae07443c9404381ae052c38681bf008638e476e8efd04fa019e21d8ef1081a126c24181491cb1010e38681e31c5a38bc71982d700ce10dc718840d0926126c2418e351c3e12cc02180dd05821e240e381d51c4a452471d41e38e1a11442228eeb1dae103424d827d0906052472941bf9c4e3aac2228eb081af02540a580d710b61a9a0dec70d024e624206bce3d1e260166260873903fa4b3cbf6853300b201040a2409583ca035c34f8e3d1dd23c5c0df80951e2611140fe913d1e0102567708e3d02963ad413e82d70e72189474f81bd012a26ac2ab8f071d0212d406541bd9c7a052c0de8eb4837f052c06b869f1c7a3ad47748ee1037e18941ec8e9f079a078c0decf01043e06f20f1c70d02e244f477a83ff04a634620dfc1e501ae1a7c71e87391e26111478084c109dd035e275814b01ae0b3c077849b09e21a7c26081be81af120c0f181e5029613c434f80d701de38f47708eb51dd23c5c72e8f1b00c200f416b81d5058255a206cc0e101b239320f1c48303ca052c25484c10d3e078c71e8ee11d6a3ba478b803901ba0b0403082d703aa1e220f2c69f1c7a08c477a81bd08a24ec40f8404983ca38c40248e26846344f434f814b1d6a3ba47809149043f38f401e8ee104fa0b5c39c870d1d3e071c10f84b31e0e06a41f484931cba103c0038144843f38f477080e10225073e510823c8297052c0e78e31043e13041068ef71daa1c3c116c6d50309087e37c86f718e206f20c3c3db030d073e0e7821f00b65fb437c86f718e2599a10fc69f050e38f20e7c70d081a1c3c10f8889056e016cbf680290df21bdc241849b0d4231c40e7421f80b652fa10cc05b0e1a1c3c11e83412662105424d82768297086438786f90dee) (q (ReplayFast.packedGroup 6 0x25476a8eeb0c32139c070858f1dee14cc2a982d9097639dc9eb8e8701d60034134827d04e63aa475e82e70259003673b8ed5000e3bdc16c848300061b4c00680491d52026406591c5078e3a540a88e50801b39dc76a80071dee0b6407084e70006130c369870d0e1e003c7288053001a0adc05482f52ae61f1c73287692a0d0036029800d289a4f0a007ced51dee0b6424187390dfa1c3c04686a10f26129415b81d12a1616a40078ee511de474a000c4830e1a1c3c0008ed700b6126c72980390d420adc16087a51d5500e676b826904fa08647554001800e492402d80070dc2126c06c8493000e139c00184c30e1a1ce4a09928f0882111c026858f0aa614cc37c86f70dfa1c3c01c80cf263e0a2c47789d705d6474c16886772f5a018435192e12fe212cc134800128de044c3b28ff903861fec9ec40398006130c0038039013e17f201cc49b00061c342c78553251e1ce4387803923a644d4bd6912c80c33b647848e7b1d120b6425d93d68073126c06c84930e1a000c2c785530a664a3c39c94130906001c37d85911f0a076c0cd82d100c23b6472a8039012e1dcc3b498d1217a3ab4134821880c3036403084b307ca35cc40988170ffe1da407384210c921a8c13490bd28de390c0b381c51c8d01362418003000e1ce437d8f0b1dba3c4c2718493093603847828e59007201348998591013e3e146b9819b01ed01360038f1509ce000c26186f70dfa1c3406d80cf12ca1d3447795c108ce1a74762865700d900ee2368451305d00c6144827d025e199c75a4003800600c402d80070da600a40268073078e4e7c9fe83db03d20584370809d0d3a03b401d803d1e2a3b7416c809881db1c347328e6d227a29f4b6b409d80521c3438780bb146a5ffc09d8e6c80e71c3c3868111000e016c0188003009a01cc206809d02c20564064cef11cca01062ba8040813b3b5477987390e1a1c3c74a81c9079e0274732815d0c52083c778409d8e1e006401480090e1a00ec917819b027901ce003805b0062000c02687390e1a1c3c37d84e3041e01cc76f8ed51dba05749478493093605842d58ed9038208440c985931d0901ce386870f00b6001c271820f09ce00c4001804d005201cc04e810102ba3bc47888e9d09365fc40e483cf1cb2066c6e3409d80b600c400180290e1e001c02684e709c61c34107807327f249fc04e803b0002126c732409d85a200a436986f9074202641e480ed1d2501ce070848302c205647788e6d03f6126c01d950703364bb472c404d841200fc9fc80290da60f1c1ed81f302c2013404c82d105b24b944e997db1e2901362288edc800700c402d80070da61bdc37d804d0a6615a4a7d84c100e6000c01f8029311e08241e383d507b607cc033816701aa0b4417580991cea3ae47318ecb03a660443c58970813303843b54003800e016c01886f70df601342b494fb00e614cc04c80031da9026638680990819000e07080291cee074c77b82d9097a041c00181128133001c02d84e7009a1bdc37d856929f6162cc4784c10e721c34387913d07ce56b4249943f201e216c2d5816d017202ec0f48939019101ce260870d1dbe00a404c848300e63bccb7b83e72b5a396c0a48eb280e71c3c0148edf01c21b4c386803f00e61db43af8f1905b20be41e3809c81331c34206875302463bca026c03100b6001c02680991e22052c77f870d0b1e10ec271840d1de5052e260843122b24cba04cc04d0062016c2228eff2a261144779404d8062016c0a5804d0132111473c4099aa26114473b404d829600c402d80070e1a013473f80990b1e10ec271840d1ced052e018805b000e074c02685370a82026476e8efd25263b1492d86e081331c342c784cb0e721c3438786fb09c613849cf8625081a0764087811100323bac76a8e95260610c48ac83cf0d1e50fc2d592d4809b016c04c87390df21bdc37e870d0e1e1bec00480ff27f23ca41ea83db0e9601342c785ad21b605cc98984bf123902669cf870f01fd00c639c86f70e1a1c3c37d8e3b0062388c04c8e390ad214dcb6b862903ee03fa04cc05b0132001c386858f09c618942068e3102470f6c0ec4099806238ec02d94fb0b1613042998e2303a61c34387988f024638940b391631c42120cc0887870f1a1dc48f680991c62027407a802907aa019c06a8e2b05d64bac71440999c5a1c34b7b83e72b5a387c04c8e26824738b4386870f03ae0f3c1ed816d02e20064201816f1c6100c671d805b0e721c3c0918e39006214cc0208e2127fa056471286290c0e0802018c05b001238ec01892d91c4100c60918e390012045402097b10a6a00c48978e328247002439c870d0e1e05740b08e2107b61a3400c8123276606ec09ec0fd3145048e38780190e1a04443468e210e72162c0138403314638c4ac881c0812b3bac77784411c61016e3718006807b1c3402085332dad001e01e8095052a1c34091813d1c624a3c20680071c6e1ce438795ad00b600cc1f383e9111238cc251937d087a605471c8e210012045c299858f02ae06d471185411c7504f600381231c6e04f4386870f1c7e1b6c004818501c65bf420180fd1b69048e09e803d04d2025400381231d860b540a58eef298210ec0d98f0b1df63c3434f86491dde00fcc4e86f900e61d948fe824d066e39f40a786aa8297001c04a81231d86) (ReplayFast.packedGroup 6 0x27ca138b33165a28d4c2f963d1121000600780010e1a000c371800d000e013c90a80392cce0a1c780843d1e190036001800f0ae2000439c844904120f6c40c8165007a39aa003c0030dc61c3c7778ef71daa005c36d939f0309000e004800f00021c3438780f30076000c260803f041e012410481110b060104018800d1cca3a540ad83cf1cee001c06a8c8d066e0bac75e403f8076130400080f3001e15c437b870d0df60f6c9fc83d503d24e7c106899b02be059448e809d2dae4ad4370954d123e5c6a01dc00f0ae2000437b870d0df600fc01d82091d8e0f6a01fc0010e1a013c2069509082500ee00780010e1e3bac2218ef50072005c9cf80b905221a7475e80a10cae3bda00bc00f00021c34387803d041e5084732400f8002003c0b1801700021b8c007870d0df2057c1ed820901ba3bc200bc00f0002005c01c800302be058c1ed82091de1005e007800102c6000437c86f70e1e3c5401f8edc801f000437c86f70e1e003c78a8edd002e00ec01fcf13050e1b64336866f00060a347788eb10c86038a01dc017001e39fc76e8f150076000437e86a700721a7c1488057000613247628ef1066e082410680d10db63c2a00bc00f1e2a3b7416c8e7f00021b4c37086e3015e03cc758801704d20a44762953d00ea1ec43e392251cb25fd47788209078e0a8c06b400f8076000401f800f0dc2010cb3386e100021ce438682871e363a047708f0d1e020b6425880630db603a421a8ef5081a05ac24181691d3e05140e280fb02125fa4085404381e618648a3400f807e00ec00087390e1a00e436986e3015e03cc0b4864b002e05ac134829100ea0f6ca84841326c2125c0e0800f04123aa201fc03b0df25b64355403b807e1b8401d86f700021be4387804302d63c5476e8f130db20a1c0c2866d09820832021c6e1008500fe000803b01e649a400b8291008e00fc7528eb71d6239cc7598ea31cc20b640b5833703a612f40268e8c808f1bdc3a580010e721bec0b2816907b615a47888629034900fe000803b01e649a400b8075052209a402397f5007e05ac73f8f111de239b4762833703a608241e39204807f00ec00080f324d2005c03a80472fea00fc14886f70e961c3c1ed8049014208241108ef71d7a39dc7798e651d2a1b1c16c833703a60136072805c808f00ec00080f324d2005c01f869f0da60a4413487390e1a011c0b583db0382003c2069215249253ec2c7400f8092003c1048e508093082476a400f801e0b648378ec8801f47142418093001d011e01d800101e649a400b803f0d3e1b4c1348f151dba39fc7888e5905b212f403181d31079005e000927d00f25e8400e82cf0e1e002401480bb017208545718b39019a066400b403f800200ec07986f90dee1bf414880570d3a19dc20c84c100064f2c106800100e219e401d84cb08c2202c43d86f70e961c3438782090222088475e8e77045650b419b81a08077000438786e3007600fc299816b02d20f6c08b80b7030900ee01d86e30dee1d2c39c86f90dfa1bec78a8edd0ad2189c7888f0b1dfa1b6c0a3915921b500ee20c94fb0076599c0238f151cfe3c4478985410c9a060a023c41929f600fe00087390e1a43142c7403b88321b8c01cc0010dee1a9c1488140806300c4000400f80021c3c3868111041210349958e51001e3a54018c16b02ca0322007ced500021c3c05c80750e1a0f3cc518a6f1cca067cab98e86801b1c34aaa93ed22ea22f2003c0091daa3a5473b8ee5079e06ba001c0010e1a60c2000c003000200c401d400180720004007844508a2115c003800d09c63bea01dc039000215c400180070dc618740ba4039800e1b8c000800f0ae2000c222803902e60004007845b0dee15c438696d70df6000c22280390ad601642618127000e1c3c014820f02ea5ffc0f491612a9900e601e870d2dae1c3c2af803b1ccd003e00080070e1a1c3c02d800f1c4600e4271803d1c4200ee9fe820e8073003c711800100061c342068e31086e38cc018d2c3319e4cba007c05b028600042b881750012000c39c870d0e1e187409996d7041e5baca0989d307aa0cdc053400180061c340008e39007238cc0078e31086a0f7c71b84c30c32163c2a9988f1c4600a410483db07aa059c47480671c420bac715804701f638a40a98202801f1c3420680070df20954371400180061c3400084c9001e00e476e8ef1081a5bdc1f3913b09063964ad6803102923ac201cc003000e00e430c86e2801f0004001870d00b6003c76e854f0c32163a007c00100b6114c00184c9000e1ce438680e1001e504c27180391e263c5416c803b0abe39fc024803f1356542c3338e8b25223b1201fc0030002016c003800f09c600e42298f131e2a0b64241803f0da63c141f08209078e013435182690131013600386d30c920782024c6f7019e082201dc0070006138c38687392826132437b93af0d3a17fc06789652b8100e6386854f0b1d003e38683f901b600fc0018001000e1b4c09980391d3a003c78a40398992153cc7940018006001c3698001001a113401f843b1df63b5c0998e971e06003e16c83a0801b1c34206803b0006001c36980951daa04cc30c97d51d2a03bc77b8e5105b21cca000c001001a10ec76b80071e060b64369802908763b5c01f8099078e0822006c03b0e1a1ce4a098003000e))) (q (ReplayFast.packedGroup 6 0x5464c40bd802a30a205dc0151ad902e600a8d1e816f005451a40b3802a29e2057c015153d02b600a8c16814f005460240a1802a2fda04ec015186d026600a8b32812f00545a14095802a239a049c0151755024600a8bca811f00545c8408d802a2f82043c0151c09021600a8e1c81070054687407f802a33ba03ec01516f901ee00a8d0a80f3005463d4075802a33ca039c01518d901c600a8b6e80df0054667406b802a29ba034c01514c9019e00a8aee80cb00545874063802a2ee202ec0151649016600a8b5880af005452a4055802a36d2026c5030019010604f81e6807f172c01cc5e1001900560048014804b1aec087401d80125a4a00cc019009a4e7c6a84019803237ec012801d1a06385401c8dcf007e00340208349152901066fd80391b9e00fc006804100aa5abc6d64055803a340c01280191c2a15cc0aa80551529010601f800d1bf6006470a80391b9e174400e8d03009a35440048cc503da3dfc0478179111e07a49f089cf108a36b40d884871b0d00fe01c8dcf1bf6009400e8d03003238540208a9528f636b4a908399039500e600c801d0012331401f808f001a1b3401c404fa4c2520201cc0190012331401f801d011e003402781f50a12340c70a83990e3e37ec0268d511b0e13448b58ba10aaa172c01c404f8a66007408f968d237e11e44e6403f803a340c00c8e15198a0e6438f8dfb004a0bfc02091a1001a36b409f985f09f218c444587e310624aec8459428804b015c62f401d803a017404f8058803b015c0268d51273e317c0278a95001a00fc0268d51003238546fd801d1b5a04641ed81d703ea0092027c019007600b4027403f80c62a5401f80191c2a373c38e804d1aa20e945d0809f07aa005c983800d28d60e3c6fd81b124a24be40ce939480c7015401fc05718be373c0048cc505fa00fc00682af0032385438e86af08ca4d5c31880c680c3621415786af2776187a01fc64100b9006600c803f074a020c030939f1bf5018601f80610d9a1552030c02318be340c17f803f001a018454a817f0aaa4c1c6d68847248a0dda030c03f005a155201fc06101664644371806d00c6373c01f86ff0d56119403284e30f2e37ec03f800c80cb01845d0403f8166464403686e100c2018c6e7841f0dc63f542658679141e1d343a583ad076607e420288e9042e03bcc208d8701f2131c54a93031f4600fc6d68125026a4242031c72905160484b61804880c31a6c00283da80bb01346a8804117420abc48c405b804616ec0c6939301223c9403582a700fa179c0f7979f203d01661d286410aa9013e70a8dfb009e361c020800d2d5e5c2c6d64057801602ca02ac02d1741013e30185cb0ba2084c9c08dce803b38541098ac5198a013c00e883f223e28748d3404fa342283c5d080072755007670a82131bf6003450785332d5e0024662808f009e5a3400e83132755013e6c3801109a246e4308404d878e006606f800b0031000600094cc8093000431540478002234a021c0010661010600089e6807f0004a4c403d800206da01dc00125d100de0009140805f000439d40278b72003200ac02f002a122c005802701fa22e40d64015806e00ec0178015007a045406d868f01fa04ac10e836506be160c0828777001a182c0cb8be2807b009c07e81eb007a4e9c082403d86be0d94551403b805e009c07e803b305600bc013803b00421a3c07e801502e2160c201821d03d61aeca168875103a00f430588c9116a0af435e84f716e6578428f403d821e002c114403b805e1a3c00a800d006e036c0b8858305c2208c43e942d043900de01780fd026200bc01380fd0b8216343e0808703d601ec9f6929b0e0a126402a921b03761ac411c862d05665152017c015021a002c06f4015802a225c01b8489005d00de017889701564e7cb7e8015006e1614abe4037815a225cb418897015a0d6c65c8c9309a200dc2e585d10b9e32a40068509035600e648c83d51e5223dc9a196250b6500de35b917d3102038a00ac0012dfa4e7c0178897015a00e409396830e2600ec00a83db07aa075c1c793950b96173c0068195006e0ac200ac0ab005e4e7cb7e8039024e02b444b803b06b6331c0688c9f049e1c4c34a84d7239e00549f585cb02f6003201dc8972af900e644b939f005e55f444b80ab0b0a00e4389947b001a173c8e780e307b662043f64039815a225cb41802f815600bc9cf889718ba2fc438c80392b9621f442280bf03fd00be05e80ab112e00e48c88c5b238621d443e881d108a00bc1ce8204807316149cf8204805f0004198800d112e49248e58c230f7230c2007c2af070a06e4177400d801e0024006802f112e32ca017c02f0016002444b975e805f00a40c080ab1585003e6f480f1000244ac007402d800244aa007c00f00190076849802f003a01a4298802d04e100c610583a6801b0034108400f8012003a00bc0012249003e007801700622a1c65b8de91b420bf408c939f1bca1af45e1818f080626d47cc882504360f6c3ce8301059d00c6018800e802f003c00b803181fa05da00bcde9260e03c2007c00d189e03f4625400d801e002c006400f8156002400580292e9100360148b2c800f18f401782b3010a01940c9400381560b240048023269e5e2c165800311be5912001c0090046002c5808ae316864d3c1c7830700de) (q (ReplayFast.packedGroup 6 0x5e003802a802b13fc03980a700ae02842eb80c0800f00540034005800a00569838000802300dc0204001800200a40088001000f034406a80d88003008c0198021000e006c06a801506de000400480cf002e00641008111041e00b42018013136a0554a90881b01de03fc88f94010071008e00d800b00520254a8480768043001c00d80d50002012200dc017002a000400c86bd012602345d280910806006c997806d0c661c6c010802700464f3ca0c806309ea00e400685cb02f200241b780b500e2013c4b340238606016a010c71b09f2173ca7b94192e12206c1b880a480371194ad7803c802b005c00080190d7a006c049808d174a01f40488403002a018c27b91790ba2206c004911f104e01c40d3924680370024000800701aa000c00d802d00d1006e000800701aa000c03a81cd0afe01e400c84030106033c08e80c7004200fc3f94007803200c402a80d70806011c05580170066010c003807b00be0024057806f05fa1d047cc40078062006406b8047002e010c04380ab006601542018001010a038400d80af009602a401e803509960144043808507321c7c003803f22d5006e17f89b51f32206c004821b0fc201bcabd829f0591000601880230002061400080310032015400b804308060384017933b0035008600180cb01061c740638075039a037407681dd272a00848d880cf2e1e00ca003c085019a021c044807b00c2001a028c00900dd011e01880e28037021c06685cd22f2206c023801a8087021c2bf805480830644006402b814e031c00480f0800b00040118041000a00aa020c00100460f6c015402f804e00ba01ac0270945000e00380033109001e0049289310a5e2c02f82af27f20064a818f6700a6001c2ad8903006a226408193650729005602c801501a2010400780510086037a028c00f00a2035c032802f004e003c020800900d6124427c82fd0002147441283d50faa0e3c1908019044e1914046811d01210196004806500d7010c038406580820c640328018808300cc020800b0052022a020c03300820342032c6bd00ca00ca007d30701b2003c068401b80da1c8420f91888027006c03540118022004c087406586ae023a02dc00900e10166016805f01a101460218092805700ac087404b8afe0202023d18f0c6a011c23286aa809300a404b800b0441011e04391130199011602680370a5500362d8800c807b11e400640378b6e0032019c03d009201140238017015a0004039804b040a00dc00480a12aa6222c3f18051014e174c0194051800604a2025c05700321aec01680bc80670034018818901ca00cc024c0d5008b0164021c6bd003100ce0538043106e1fa492080328087029c056839325e20324021829f0d5e006423286bd268a0164028809c8087029c1c983790fd2224402280430e8e173c1028017008f006435d80bc80871bac39f8042808b0e4caaf93cd0dd601b444d859a8087165c41b88350fd2223c839403d8062062201bc5cb0b9e174400685e1019100ce00480a080631ad400c4021823246c200dc357045d004e00580648003004c00d802d0002008cc5880190d76008405e4001803600040168011017100861ab80be80370064000801b0046007e35e801c80030024b6180008037002400d93f9003e000401783a7018a04e4025401b8e5605340004013801200060098001044a0342000c0130002011c02486ff0d5a1aac00d8033072e1b8a00dc01f056a460cb6387508003007c00080d30809000637180010235004e00f80d50dc6008400980a3260e0112009c01f0096004c1de801b0ea100863cb80d50032008c012401d803a016200fd2490032005406a848d066601b4319803b00461eac0088021001a02f405d8469017202cc05f84ff00fe0bf4b94817f07221f941bb4015802e0342008c6bb0031003e06a80108007002401b800300624c1c06a978b25125abcb2295028007003c00180d5003d003e00180d500464a5c183801500b600240074015855e000c06a80090046098a001c2af002a00a40014015805a006404f800d055e00dc06a956300da19f4319809b007a540c10d8647109e208cb908015308900f606a8110802b00541024037807600bc4538043002e00dc06a82af05964cac01e830d08d20f0a01ec38b287257140b640378dc600dc06a80f503f600f406180db05d2509c00940db80120f0a061d3ff07725abc0228948807b035401b80f503f64ffc06196af007a011416582e91291030e06a80c2806f00dc37140d5a73e1b8c06d80d5005e1b84351932f2c4a4db206dc0db093a00ba06dc2cb0dc6139c26f88f707a9035637180eb0012464403683d51e525bf407993ff005e229c24a80d524fe130448c80db081a172488a80f72dae163c86e90970cae43b207bc9591e7d03ae79496fd07aa4ffc37180eb114e00ba079c00907aa5abc1ed86e3005e4c1c8d58919000a0abca3440f186ae01e200ac0153129007600a801c8033005400c4003802a000a077c015034103b600a97fc81d3005412e40e7802a097a072c01504f5038e00a81de816b005405a406d802a01b2058c0150161022e00a808a81c3005450f40df802a0c6a06ec0151425036e00a83f881b300542aa40d7802a0e92068c0151741033e00a8f48819b00546ec40cb802a33da064c0151889031e00a8ce0817f) (ReplayFast.packedGroup 3 0x1800500663c8400040058002000c003813100b2001400480cf001e171400c83190076088407f80170402491c44587e30d7645b408781790d7a1d5c00e4003800a002c00c8007001a005c001801e801b00040078007000a002c07f822100120dbc067800d002a4bc4009400d8012001c002836f019e002c1108019001a0004026800730da049400880050016006401e8024801b0004007800701fe0804923888b0fc61aec019810f22da05e4006400b8002003c00480e9000e00a4005919f026e088c04b80670162006c026804530ea15c40738fe70131006e000800f00ba4bc405b400d800201342e1803d0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42462 : (runProg 6 (evenMask 217) (s42462,get4 s42462 0) p42462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h64 h76 h79 h88 h94 h100 h114 h117 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7195,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4675 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1724 36),(R Z5334 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2453 u79 79),(R Z5845 u124 124),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7580 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z984 28),Z5024,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1919,Z5434,Z1919,Z1919⟩,⟨Z2671,Z6226,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z415 65),Z4244,Z7844,(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5125 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),(R Z5574 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6646,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,Z4436,Z615,Z615⟩,⟨Z1487,Z5236,Z1487,Z1487⟩,⟨Z2254,Z5737,Z2254,Z2254⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,Z7260,(R u65 Z24 65)⟩,⟨Z875,(R Z4730 u124 124),Z875,Z875⟩,⟨Z1791,Z5366,Z1791,Z1791⟩,⟨Z2493,Z5958,Z2493,Z2493⟩⟩,⟨⟨Z289,Z4058,Z7630,Z289⟩,⟨Z1044,(R Z5056 u124 124),Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z5470,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6346 u119 119),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u76 Z467 76),Z4282,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5160,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5607,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6740,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,Z4466,Z657,Z657⟩,⟨Z1575,(R Z5266 u124 124),Z1575,Z1575⟩,⟨Z2325,(R Z5766 u124 124),Z2325,Z2325⟩,⟨Z3470,Z6923,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7366,(R u1 Z40 1)⟩,⟨(R Z914 u114 114),Z4930,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1825 36),Z5385,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u54 Z2572 54),Z6030,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4126,(R Z7727 u88 88),(R u7 Z317 7)⟩,⟨Z1088,Z5079,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5494 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u54 (R Z2795 u53 53) 54),Z6426,(R u54 (R Z2795 u53 53) 54),(R u54 (R Z2795 u53 53) 54)⟩⟩,⟨⟨Z491,Z4319,Z491,Z491⟩,⟨Z1381,(R Z5190 u124 124),Z1381,Z1381⟩,⟨Z2207,(R Z5626 u114 114),Z2207,Z2207⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨(R Z704 u94 94),(R Z4566 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1603 u79 79),Z5289,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u126 Z2390 126),(R Z5794 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3525,Z7029,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7466,(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,(R Z4964 u124 124),Z966,Z966⟩,⟨(R u36 Z1843 36),(R Z5407 u114 114),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2642,Z6114,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z340 7),Z4179,(R Z7802 u119 119),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5099,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,(R Z5519 u124 124),Z2064,Z2064⟩,⟨(R (R (R (R Z2926 u88 88) u118 118) u119 119) u128 128),(R Z6526 u88 88),(R (R (R (R Z2926 u88 88) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u88 88) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4366,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1403 28),Z5211,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2234,Z5712,Z2234,Z2234⟩,⟨Z3328,Z6859,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u12 12),(R Z4616 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5312 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z5818,Z2426,Z2426⟩,⟨Z3589,Z7145,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z7220,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4685 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5342,Z1743,Z1743⟩,⟨Z2463,(R Z5852 u124 124),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7597,(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5036 u114 114),Z989,Z989⟩,⟨Z1928,Z5438,Z1928,Z1928⟩,⟨(R u36 Z2676 36),Z6270,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4253,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5141,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z6670 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4443,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),Z5240,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2272 76),(R Z5742 u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3425,(R Z6890 u88 88),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,Z7274,(R u65 Z28 65)⟩,⟨Z884,Z4906,Z884,Z884⟩,⟨Z1808,(R Z5371 u124 124),Z1808,Z1808⟩,⟨(R Z2503 u128 128),Z5978,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z293,Z4082,Z7683,Z293⟩,⟨(R u117 Z1053 117),Z5062,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z5475 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2764 117),Z6370,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z473,(R Z4292 u114 114),Z473,Z473⟩,⟨(R Z1339 u94 94),(R Z5166 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2183,(R Z5611 u114 114),Z2183,Z2183⟩,⟨(R u121 Z3056 121),Z6751,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4532 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1580,Z5274,Z1580,Z1580⟩,⟨Z2336,(R Z5774 u114 114),Z2336,Z2336⟩,⟨Z3489,Z6937,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7380,(R u1 Z45 1)⟩,⟨Z938,Z4937,Z938,Z938⟩,⟨(R u36 Z1829 36),Z5390,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z4138,Z7769,(R u71 Z322 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5083,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z5500,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2843,(R Z6446 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R Z517 u12 12),Z4334,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,Z5195,Z1387,Z1387⟩,⟨Z2214,(R Z5636 u124 124),Z2214,Z2214⟩,⟨Z3256,Z6816,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z714 7),(R Z4582 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1611 28),Z5295,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2396,(R Z5800 u124 124),Z2396,Z2396⟩,⟨Z3548,Z7046,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,Z7483,(R u71 (R u65 Z115 65) 71)⟩,⟨Z970,Z4982,Z970,Z970⟩,⟨(R Z1894 u53 53),(R Z5415 u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z6146,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z4186,Z7812,(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5108,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z5535,Z2076,Z2076⟩,⟨(R u57 Z2939 57),Z6594,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4394,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1412 28),Z5215,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2238,(R Z5719 u114 114),Z2238,Z2238⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z796 76),(R Z4642 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1692 65),Z5317,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R (R Z5826 u114 114) u124 124),Z2430,Z2430⟩,⟨Z3596,Z7155,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,Z7224,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5346 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5860 u114 114) u124 124),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z264,Z3886,Z7601,Z264⟩,⟨Z1006,(R Z5042 u114 114),Z1006,Z1006⟩,⟨(R u54 Z1943 54),Z5457,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2681,(R Z6306 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z431 65),Z4262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5147,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5598,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6690,Z3018,Z3018⟩⟩,⟨⟨(R Z646 u79 79),(R Z4448 u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1554,(R Z5245 u124 124),Z1554,Z1554⟩,⟨Z2295,(R Z5750 u124 124),Z2295,Z2295⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7288,(R u65 Z32 65)⟩,⟨Z892,(R Z4915 u114 114),Z892,Z892⟩,⟨(R Z1816 u100 100),(R Z5376 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2507,Z5998,Z2507,Z2507⟩⟩,⟨⟨Z298,(R Z4098 u114 114),(R Z7707 u88 88),Z298⟩,⟨(R u117 Z1064 117),Z5066,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),Z5480,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6386,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4304,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1344 28),Z5175,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2188,Z5616,Z2188,Z2188⟩,⟨(R u121 Z3060 121),Z6774,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,(R Z4546 u124 124),Z683,Z683⟩,⟨Z1586,Z5278,Z1586,Z1586⟩,⟨(R Z2346 u125 125),Z5780,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,Z6980,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7395,(R u65 Z66 65)⟩,⟨Z945,(R Z4946 u114 114),Z945,Z945⟩,⟨(R u36 Z1833 36),Z5396,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2623,Z6070,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z4150,Z7777,(R u71 Z329 71)⟩,⟨Z1129,Z5088,Z1129,Z1129⟩,⟨(R u36 Z2041 36),Z5507,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2851 u53 53),Z6474,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4347 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1391 u92 92),Z5200,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2221,(R (R Z5641 u114 114) u124 124),Z2221,Z2221⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z6835 u88 88),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4590,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5300 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2407,(R Z5806 u114 114),Z2407,Z2407⟩,⟨Z3566,Z7073,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7510,Z141⟩,⟨(R u28 Z975 28),Z4990,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,Z5421,Z1899,Z1899⟩,⟨(R Z2662 u119 119),(R Z6166 u119 119),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z365 71),Z4209,Z7823,(R u71 Z365 71)⟩,⟨Z1203,Z5116,Z1203,Z1203⟩,⟨(R Z2081 u100 100),Z5541,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2946 57),Z6614,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4418,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1459,Z5221,Z1459,Z1459⟩,⟨Z2242,(R Z5726 u114 114),Z2242,Z2242⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩,⟨⟨Z800,Z4654,Z800,Z800⟩,⟨(R u65 Z1700 65),(R Z5321 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,(R Z5835 u124 124),Z2438,Z2438⟩,⟨Z3611,Z7173,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7241 u88 88),(R u65 Z20 65)⟩,⟨Z859,Z4706,Z859,Z859⟩,⟨Z1765,Z5351,Z1765,Z1765⟩,⟨Z2485,Z5867,Z2485,Z2485⟩⟩,⟨⟨Z270,Z3955,Z7614,Z270⟩,⟨(R Z1020 u92 92),Z5048,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1957,(R Z5462 u124 124),Z1957,Z1957⟩,⟨(R u36 Z2685 36),Z6326,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨Z1288,Z5154,Z1288,Z1288⟩,⟨Z2151,(R Z5602 u114 114),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z6706 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4461 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,Z5261,Z1566,Z1566⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5755 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z7300,(R u1 Z36 1)⟩,⟨Z904,Z4922,Z904,Z904⟩,⟨(R u36 Z1821 36),Z5381,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2548 121),Z6014,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4114 u124 124),(R Z7715 u88 88),(R u7 Z308 7)⟩,⟨Z1077,Z5073,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5488 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6406 u88 88),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z483,Z4310,Z483,Z483⟩,⟨Z1355,(R (R Z5181 u114 114) u124 124),Z1355,Z1355⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨(R u126 Z3205 126),Z6793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4556,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1594,(R Z5283 u124 124),Z1594,Z1594⟩,⟨(R u126 Z2382 126),(R Z5788 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z7012,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,Z7457,(R u65 Z70 65)⟩,⟨Z952,Z4955,Z952,Z952⟩,⟨(R u36 Z1837 36),Z5402,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2634,Z6086,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u114 114),Z7792,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5093,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2048 36),Z5512,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2885,(R Z6510 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z573 76),Z4358,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1396 28),(R Z5206 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2226,(R Z5650 u124 124),Z2226,Z2226⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩,⟨⟨Z762,Z4602,Z762,Z762⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5305 u124 124),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2418,(R Z5814 u124 124),Z2418,Z2418⟩,⟨Z3582,Z7102,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3861,Z7559,(R Z190 u100 100)⟩,⟨(R u28 Z979 28),(R Z5010 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u117 Z1905 117),Z5428,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z6206,Z2666,Z2666⟩⟩,⟨⟨Z387,Z4218,Z7828,Z387⟩,⟨Z1207,Z5120,Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z5558,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6630,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,Z4428,Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5229 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u36 Z2247 36),(R Z5732 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3385,(R Z6880 u119 119),Z3385,Z3385⟩⟩,⟨⟨Z804,(R Z4667 u124 124),Z804,Z804⟩,⟨Z1706,Z5326,Z1706,Z1706⟩,⟨(R Z2449 u79 79),(R Z5840 u114 114),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3620,(R Z7187 u119 119),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7201 u119 119),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4681 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),Z5337,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2454,Z5846,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R Z7583 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z985 28),(R Z5027 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨(R u36 Z2672 36),Z6234,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4246 u124 124),(R Z7845 u119 119),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5126,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R (R Z5575 u114 114) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z6650 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,Z4438,Z618,Z618⟩,⟨Z1490,Z5237,Z1490,Z1490⟩,⟨(R u36 Z2256 36),(R Z5738 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3417,Z6887,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,Z7261,(R u65 Z25 65)⟩,⟨Z877,(R Z4731 u124 124),Z877,Z877⟩,⟨Z1802,(R Z5367 u114 114),Z1802,Z1802⟩,⟨Z2495,Z5962,Z2495,Z2495⟩⟩,⟨⟨Z290,Z4062,(R Z7641 u88 88),Z290⟩,⟨(R Z1046 u53 53),Z5057,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1974 u118 118),(R Z5471 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6350,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u76 Z469 76),Z4286,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,Z5162,Z1322,Z1322⟩,⟨(R (R Z2162 u46 46) u58 58),Z5608,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,Z4528,Z663,Z663⟩,⟨Z1577,Z5267,Z1577,Z1577⟩,⟨Z2330,(R Z5768 u114 114),Z2330,Z2330⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7368,(R u1 Z41 1)⟩,⟨(R Z915 u114 114),(R Z4931 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1826 36),Z5387,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2576,Z6034,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z4128,(R Z7728 u88 88),(R u71 Z318 71)⟩,⟨(R u54 Z1095 54),Z5080,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2012 71),(R Z5496 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z6430,Z2830,Z2830⟩⟩,⟨⟨Z493,Z4320,Z493,Z493⟩,⟨Z1384,(R Z5192 u124 124),Z1384,Z1384⟩,⟨Z2210,(R Z5630 u124 124),Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z6813,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u79 79),(R Z5290 u124 124),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u126 Z2391 126),(R Z5796 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z7031,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7469,(R u7 (R u1 Z99 1) 7)⟩,⟨Z967,Z4968,Z967,Z967⟩,⟨(R u36 Z1844 36),Z5409,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2643,(R Z6126 u88 88),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z341 7),(R Z4182 u124 124),Z7808,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5100 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5532,Z2070,Z2070⟩,⟨(R (R (R (R Z2928 u88 88) u118 118) u119 119) u128 128),(R (R Z6530 u88 88) u119 119),(R (R (R (R Z2928 u88 88) u118 118) u119 119) u128 128),(R (R (R (R Z2928 u88 88) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4370,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1405 28),Z5212,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2235,Z5714,Z2235,Z2235⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩,⟨⟨(R Z783 u12 12),Z4618,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1669 1),Z5313,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2427,Z5820,Z2427,Z2427⟩,⟨Z3591,Z7147,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z7221,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4686 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5343,Z1756,Z1756⟩,⟨Z2472,(R Z5854 u114 114),Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7598,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z990 28),Z5037,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u54 Z1930 54),Z5440,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2677,Z6278,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),Z4254,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5142 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5584 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6674,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,(R Z4445 u114 114),Z632,Z632⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5241 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z5744,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7275,(R u65 Z29 65)⟩,⟨Z885,Z4908,Z885,Z885⟩,⟨(R Z1813 u100 100),Z5372,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2504 u128 128),Z5982,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z294,Z4086,(R Z7698 u88 88),Z294⟩,⟨Z1054,Z5063,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6374,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z476,Z4294,Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),Z5169,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2185,Z5612,Z2185,Z2185⟩,⟨(R u121 Z3057 121),Z6755,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4535,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1581,(R Z5275 u124 124),Z1581,Z1581⟩,⟨(R Z2342 u125 125),(R Z5776 u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3491,Z6939,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7390,(R u65 Z62 65)⟩,⟨Z940,Z4939,Z940,Z940⟩,⟨(R u36 Z1830 36),(R Z5391 u114 114),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2616,Z6050,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z325 71),Z4139,Z7771,(R u71 Z325 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5085,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2030,(R Z5501 u124 124),Z2030,Z2030⟩,⟨(R Z2848 u53 53),(R Z6450 u88 88),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z518 u12 12),Z4338,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1388 u92 92),Z5197,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2216,Z5637,Z2216,Z2216⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z6831 u88 88),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4583 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1612 28),(R Z5296 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2401,(R Z5802 u114 114),Z2401,Z2401⟩,⟨Z3550,Z7059,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,Z7484,(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z4985 u114 114),Z971,Z971⟩,⟨(R Z1895 u53 53),Z5416,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2659,Z6150,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z361 71),Z4187,Z7813,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5109 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),(R Z5536 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2940 57),Z6602,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4403,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5216 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2239,Z5722,Z2239,Z2239⟩,⟨Z3355,Z6866,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z797 76),(R Z4643 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1694 65),Z5318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R Z5827 u114 114),Z2432,Z2432⟩,⟨Z3606,Z7156,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z7225,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4702 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5347,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2479 u64 64),(R Z5861 u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z267,Z3911,Z7603,Z267⟩,⟨Z1012,(R Z5044 u114 114),Z1012,Z1012⟩,⟨Z1951,(R Z5458 u114 114),Z1951,Z1951⟩,⟨(R u36 Z2682 36),Z6314,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z436,Z4263,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5148,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z5599,Z2131,Z2131⟩,⟨(R u57 Z3019 57),Z6694,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z647 u79 79),Z4450,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1557,Z5246,Z1557,Z1557⟩,⟨Z2310,Z5751,Z2310,Z2310⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z7291 u119 119),(R u65 Z33 65)⟩,⟨Z895,Z4918,Z895,Z895⟩,⟨Z1817,Z5377,Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z6002,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4102,(R Z7708 u88 88),(R u7 Z304 7)⟩,⟨(R u117 Z1067 117),(R Z5067 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R Z5482 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6390,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4306 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1346 28),(R Z5176 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2189,Z5617,Z2189,Z2189⟩,⟨(R Z3069 u124 124),Z6785,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z689,(R Z4547 u124 124),Z689,Z689⟩,⟨Z1588,(R Z5279 u114 114),Z1588,Z1588⟩,⟨(R Z2347 u125 125),(R Z5781 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z6990 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R Z7437 u88 88),(R u65 Z67 65)⟩,⟨Z947,Z4949,Z947,Z947⟩,⟨(R u36 Z1834 36),(R Z5397 u114 114),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2626,Z6074,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z332 71),Z4154,Z7778,(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5089,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2042 36),(R Z5508 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,(R Z6498 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z529 76),(R Z4348 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u92 92),Z5201,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2222,(R Z5642 u114 114),Z2222,Z2222⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6837 u88 88),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5301 u114 114) u124 124),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2409,Z5808,Z2409,Z2409⟩,⟨Z3569,Z7075,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,(R Z7520 u88 88),(R Z162 u12 12)⟩,⟨Z976,(R Z5006 u114 114),Z976,Z976⟩,⟨(R u117 Z1900 117),Z5422,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,Z6178,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z367 71),Z4211,Z7825,(R u71 Z367 71)⟩,⟨Z1204,Z5117,Z1204,Z1204⟩,⟨(R Z2082 u100 100),(R Z5549 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2947 57),Z6618,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4425,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1461,Z5222,Z1461,Z1461⟩,⟨Z2243,Z5729,Z2243,Z2243⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z801 76),Z4655,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1701 65),Z5322,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2439,Z5836,Z2439,Z2439⟩,⟨Z3613,Z7175,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7257,(R u65 Z21 65)⟩,⟨Z864,Z4707,Z864,Z864⟩,⟨(R u36 Z1767 36),Z5363,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2487,(R Z5868 u124 124),Z2487,Z2487⟩⟩,⟨⟨Z285,Z4050,Z7615,Z285⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5049 u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1963,Z5464,Z1963,Z1963⟩,⟨(R u36 Z2686 36),Z6330,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨(R u28 Z1290 28),(R Z5155 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5603,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6710 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,(R Z4462 u124 124),Z652,Z652⟩,⟨Z1568,(R Z5262 u114 114),Z1568,Z1568⟩,⟨(R (R Z2320 u46 46) u61 61),Z5756,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,(R Z6900 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z7303,(R u1 Z37 1)⟩,⟨Z907,Z4923,Z907,Z907⟩,⟨(R u36 Z1822 36),Z5382,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6018,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4115 u124 124),(R Z7723 u88 88),(R u7 Z314 7)⟩,⟨Z1079,Z5075,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5491,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6414,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z484,Z4314,Z484,Z484⟩,⟨Z1358,(R Z5182 u114 114),Z1358,Z1358⟩,⟨Z2200,Z5622,Z2200,Z2200⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z6795 u88 88),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4558,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1597,Z5284,Z1597,Z1597⟩,⟨(R u126 Z2384 126),(R Z5790 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z7014,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,Z7459,(R u65 Z71 65)⟩,⟨Z958,Z4957,Z958,Z958⟩,⟨(R u36 Z1838 36),(R Z5403 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2635,Z6090,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z4170,Z7798,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5094,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z5513,Z2054,Z2054⟩,⟨Z2888,(R Z6514 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z574 76),(R Z4362 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1398 28),Z5207,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2230,Z5651,Z2230,Z2230⟩,⟨Z3323,Z6852,Z3323,Z3323⟩⟩,⟨⟨Z773,Z4603,Z773,Z773⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5306,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2420,Z5815,Z2420,Z2420⟩,⟨Z3583,Z7104,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z7561,Z194⟩,⟨(R u28 Z981 28),(R Z5019 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u117 Z1909 117),(R Z5429 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2668,Z6210,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z4226,(R Z7829 u119 119),(R u1 Z389 1)⟩,⟨Z1235,(R Z5121 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z5569,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2952 121),Z6634,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z602,Z4430,Z602,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),Z5232,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2248,Z5733,Z2248,Z2248⟩,⟨Z3386,Z6881,Z3386,Z3386⟩⟩,⟨⟨(R Z808 u79 79),(R Z4668 u124 124),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1712,Z5327,Z1712,Z1712⟩,⟨(R Z2450 u79 79),(R (R Z5841 u114 114) u124 124),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3642,Z7189,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7207,(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R Z4683 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1727 36),(R Z5338 u124 124),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2459,(R Z5850 u124 124),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7584 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),Z5031,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨(R u36 Z2674 36),(R Z6250 u88 88),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4247 u124 124),Z7846,(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5138,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z5576 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6658,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4441,Z621,Z621⟩,⟨(R (R Z1495 u94 94) u125 125),Z5238,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u36 Z2259 36),(R Z5740 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z7263,(R u65 Z26 65)⟩,⟨Z879,Z4904,Z879,Z879⟩,⟨Z1803,Z5368,Z1803,Z1803⟩,⟨Z2498,Z5970,Z2498,Z2498⟩⟩,⟨⟨Z291,Z4072,Z7660,Z291⟩,⟨(R Z1049 u53 53),Z5058,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1975 u118 118),Z5472,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6358 u88 88),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4290 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5163 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2175,Z5609,Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z6743,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4529 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨Z2332,Z5771,Z2332,Z2332⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7375,(R u1 Z43 1)⟩,⟨(R Z916 u114 114),Z4934,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1827 36),(R Z5388 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u54 Z2579 54),Z6038,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4130,(R (R Z7729 u88 88) u119 119),(R u71 Z319 71)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R (R Z5497 u114 114) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2833,Z6434,Z2833,Z2833⟩⟩,⟨⟨(R Z514 u12 12),Z4326,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,Z5193,Z1385,Z1385⟩,⟨Z2212,(R Z5632 u114 114),Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),Z6814,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4571,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u79 79),Z5291,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u126 Z2393 126),Z5797,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z7032,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7471,(R u7 (R u1 Z100 1) 7)⟩,⟨Z968,(R Z4977 u124 124),Z968,Z968⟩,⟨Z1871,(R Z5410 u124 124),Z1871,Z1871⟩,⟨Z2647,Z6138,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z342 7),(R Z4183 u124 124),Z7809,(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5101,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5533,Z2071,Z2071⟩,⟨(R (R (R Z2929 u88 88) u119 119) u128 128),Z6570,(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R (R Z2929 u88 88) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4382,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1407 28),Z5213,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2236,(R Z5715 u124 124),Z2236,Z2236⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩,⟨⟨(R Z784 u12 12),Z4619,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1672 1),Z5314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,(R Z5821 u124 124),Z2428,Z2428⟩,⟨Z3593,Z7150,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z7222,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4687 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5344,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5855 u114 114) u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3883,Z7599,Z247⟩,⟨Z999,Z5039,Z999,Z999⟩,⟨(R u54 Z1936 54),(R Z5441 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u36 Z2678 36),Z6294,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u65 Z428 65),Z4255,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5145,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5585,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6682,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,(R Z4446 u114 114),Z635,Z635⟩,⟨(R Z1499 u125 125),Z5242,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2281 76),(R Z5745 u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7285,(R u65 Z30 65)⟩,⟨Z887,Z4910,Z887,Z887⟩,⟨(R Z1814 u100 100),Z5373,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2505 u128 128),(R Z5986 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z295,Z4088,(R Z7701 u88 88),Z295⟩,⟨(R u117 Z1056 117),Z5064,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),Z5478,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6378,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4295,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R Z5170 u124 124),Z1341,Z1341⟩,⟨Z2186,Z5614,Z2186,Z2186⟩,⟨(R u121 Z3058 121),Z6757,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨Z1583,Z5276,Z1583,Z1583⟩,⟨(R Z2344 u125 125),(R (R Z5777 u114 114) u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,Z6942,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,Z7392,(R u65 Z64 65)⟩,⟨Z942,Z4941,Z942,Z942⟩,⟨(R u36 Z1831 36),Z5394,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2619,(R Z6058 u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z4140,Z7772,(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5086 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2035 36),Z5502,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2849 u53 53),Z6462,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨(R Z1389 u92 92),Z5198,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2217,(R Z5638 u114 114),Z2217,Z2217⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z6832 u88 88),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4584 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨Z2402,(R Z5804 u114 114),Z2402,Z2402⟩,⟨Z3563,Z7061,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R Z7490 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z972 28),Z4988,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1897 u53 53),(R Z5417 u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2660 u119 119),Z6154,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4194,(R Z7814 u119 119),(R u71 Z362 71)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5112,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R Z2078 u100 100),Z5539,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2941 57),Z6606,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4414 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5219,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2240,(R Z5723 u124 124),Z2240,Z2240⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨Z798,Z4646,Z798,Z798⟩,⟨(R u65 Z1695 65),Z5319,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2433,(R Z5830 u124 124),Z2433,Z2433⟩,⟨Z3609,Z7165,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7226 u119 119),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4703 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),Z5349,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5862 u114 114) u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3935,Z7605,Z268⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5045 u114 114) u124 124),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1952,Z5459,Z1952,Z1952⟩,⟨(R u36 Z2683 36),Z6318,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z440,Z4264,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5150,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5600,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z6698 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z649 u79 79),Z4451,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1560,Z5258,Z1560,Z1560⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5752 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z6897,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7294,(R u65 Z34 65)⟩,⟨Z901,(R Z4919 u124 124),Z901,Z901⟩,⟨(R u36 Z1819 36),Z5379,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4103,(R Z7713 u88 88),(R u7 Z305 7)⟩,⟨Z1070,(R Z5071 u124 124),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5485,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6394,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4307 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1347 28),(R Z5178 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨(R u28 Z3091 28),Z6786,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z691,(R Z4548 u124 124),Z691,Z691⟩,⟨Z1590,Z5280,Z1590,Z1590⟩,⟨(R u126 Z2377 126),(R Z5786 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R Z7440 u88 88),(R u65 Z68 65)⟩,⟨Z948,(R Z4950 u124 124),Z948,Z948⟩,⟨(R u36 Z1835 36),Z5400,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2629,Z6078,Z2629,Z2629⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4158,Z7787,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1135 7),Z5091,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,Z5510,Z2045,Z2045⟩,⟨(R u54 Z2882 54),(R Z6502 u88 88),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z535,Z4350,Z535,Z535⟩,⟨Z1393,(R Z5202 u114 114),Z1393,Z1393⟩,⟨Z2223,(R Z5645 u124 124),Z2223,Z2223⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4596,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5302 u114 114),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2411,(R Z5809 u124 124),Z2411,Z2411⟩,⟨Z3570,Z7078,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3859,Z7535,(R u76 Z181 76)⟩,⟨Z977,Z5007,Z977,Z977⟩,⟨Z1902,Z5424,Z1902,Z1902⟩,⟨(R Z2664 u119 119),(R Z6190 u88 88),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z369 71),Z4212,(R Z7826 u119 119),(R u71 Z369 71)⟩,⟨Z1205,Z5118,Z1205,Z1205⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6622,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4426,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5224,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u36 Z2244 36),(R Z5730 u124 124),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z802 76),Z4662,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1703 65),Z5324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2441,(R Z5837 u124 124),Z2441,Z2441⟩,⟨Z3616,Z7179,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7258,(R u65 Z22 65)⟩,⟨Z869,(R Z4722 u124 124),Z869,Z869⟩,⟨(R u36 Z1771 36),Z5364,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2489,(R Z5872 u124 124),Z2489,Z2489⟩⟩,⟨⟨Z287,Z4053,Z7627,Z287⟩,⟨(R (R Z1022 u88 88) u92 92),Z5050,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z1965,Z5466,Z1965,Z1965⟩,⟨Z2699,Z6334,Z2699,Z2699⟩⟩,⟨⟨(R Z461 u12 12),Z4278,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1291 28),Z5158,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5605,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6713,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,(R Z4463 u124 124),Z653,Z653⟩,⟨Z1569,Z5263,Z1569,Z1569⟩,⟨(R Z2321 u61 61),Z5758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,Z6910,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7306 u119 119),(R u1 Z38 1)⟩,⟨(R Z912 u114 114),Z4926,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1823 36),Z5383,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6022,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4116 u124 124),(R Z7724 u88 88),(R u7 Z315 7)⟩,⟨Z1082,Z5077,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5492 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6418,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z485,Z4316,Z485,Z485⟩,⟨Z1378,Z5184,Z1378,Z1378⟩,⟨Z2202,(R Z5623 u124 124),Z2202,Z2202⟩,⟨Z3211,(R Z6807 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z702 u94 94),Z4562,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1600 u79 79),Z5285,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2386 126),Z5791,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z7018,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3822,Z7461,Z87⟩,⟨Z961,(R Z4960 u114 114),Z961,Z961⟩,⟨(R u36 Z1839 36),(R Z5405 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2637,Z6094,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z337 7),Z4171,Z7799,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5095,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z5514,Z2058,Z2058⟩,⟨Z2897,(R Z6518 u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z576 76),(R Z4363 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1399 28),Z5208,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2232,(R Z5652 u124 124),Z2232,Z2232⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨Z774,(R Z4614 u124 124),Z774,Z774⟩,⟨Z1659,(R Z5310 u124 124),Z1659,Z1659⟩,⟨Z2423,(R Z5816 u124 124),Z2423,Z2423⟩,⟨Z3585,(R Z7106 u119 119),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,Z7562,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,Z5022,Z982,Z982⟩,⟨(R u117 Z1911 117),Z5432,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u36 Z2669 36),Z6214,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4232 u114 114),Z7830,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5122,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),(R Z5570 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2953 121),Z6638,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z605,Z4432,Z605,Z605⟩,⟨(R Z1473 u61 61),(R Z5233 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u36 Z2250 36),Z5735,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨Z811,Z4670,Z811,Z811⟩,⟨(R u36 Z1714 36),Z5329,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2451 u79 79),(R Z5842 u114 114),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3644,Z7193,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,Z7218,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4684 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5341,Z1729,Z1729⟩,⟨Z2461,Z5851,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7586 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z988 28),(R Z5034 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u54 Z1927 54),(R Z5437 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2675,Z6262,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z422 65),(R Z4248 u124 124),(R Z7851 u119 119),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5139,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5579 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6666,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4442,Z625,Z625⟩,⟨(R (R Z1496 u94 94) u125 125),Z5239,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2269,(R (R Z5741 u114 114) u124 124),Z2269,Z2269⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7264 u119 119),(R u65 Z27 65)⟩,⟨Z882,Z4905,Z882,Z882⟩,⟨Z1805,Z5370,Z1805,Z1805⟩,⟨(R Z2501 u128 128),Z5974,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z292,Z4078,Z7680,Z292⟩,⟨Z1051,Z5060,Z1051,Z1051⟩,⟨(R Z1976 u118 118),Z5474,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6366,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z472,(R Z4291 u114 114),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),Z5164,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2177,Z5610,Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6746,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4531 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1579,(R Z5271 u114 114),Z1579,Z1579⟩,⟨Z2334,(R Z5772 u124 124),Z2334,Z2334⟩,⟨Z3473,Z6934,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7378,(R u1 Z44 1)⟩,⟨Z917,(R Z4935 u124 124),Z917,Z917⟩,⟨(R u36 Z1828 36),Z5389,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2584 u58 58),Z6042,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4131,(R Z7730 u88 88),(R u71 Z321 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5082 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2018 71),(R Z5498 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2842,Z6442,Z2842,Z2842⟩⟩,⟨⟨(R Z515 u12 12),Z4330,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,Z5194,Z1386,Z1386⟩,⟨Z2213,Z5635,Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),Z6815,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4572,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5292 u114 114),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z5799,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,Z7045,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,Z7481,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨Z1893,Z5411,Z1893,Z1893⟩,⟨Z2649,Z6142,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),(R Z4184 u124 124),Z7810,(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5102,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z5534,Z2072,Z2072⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6574,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),Z4386,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1409 28),Z5214,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2237,Z5718,Z2237,Z2237⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z795 76),Z4631,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1689 65),Z5316,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z5825 u114 114),Z2429,Z2429⟩,⟨Z3595,Z7153,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7223,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4688 u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z5345,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5856 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z261,Z3885,Z7600,Z261⟩,⟨Z1000,(R Z5040 u124 124),Z1000,Z1000⟩,⟨Z1937,Z5442,Z1937,Z1937⟩,⟨(R u36 Z2680 36),Z6298,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u65 Z430 65),Z4258,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5146 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z5586 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6686 u119 119),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z644,(R Z4447 u114 114),Z644,Z644⟩,⟨Z1553,Z5244,Z1553,Z1553⟩,⟨(R (R Z2289 u100 100) u124 124),Z5746,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7287,(R u65 Z31 65)⟩,⟨Z891,Z4912,Z891,Z891⟩,⟨(R Z1815 u100 100),Z5375,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2506 u128 128),Z5994,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z296,Z4094,(R Z7705 u88 88),Z296⟩,⟨(R u117 Z1058 117),Z5065,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1986 7),(R Z5479 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6382,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4296,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1343 28),(R Z5172 u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2187,(R Z5615 u124 124),Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,(R Z4545 u124 124),Z680,Z680⟩,⟨Z1584,Z5277,Z1584,Z1584⟩,⟨(R Z2345 u125 125),(R Z5778 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,Z6957,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,Z7393,(R u65 Z65 65)⟩,⟨Z943,Z4943,Z943,Z943⟩,⟨(R u36 Z1832 36),(R Z5395 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2620,Z6066,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z4146,Z7774,(R u71 Z328 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5087,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2038,(R Z5506 u124 124),Z2038,Z2038⟩,⟨Z2850,Z6466,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z522 76),(R Z4346 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),Z5199,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2220,(R Z5640 u114 114),Z2220,Z2220⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6834 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4586,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1623 28),(R Z5298 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2404,(R (R Z5805 u114 114) u124 124),Z2404,Z2404⟩,⟨Z3564,Z7064,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,Z7493,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z4989 u124 124),Z973,Z973⟩,⟨Z1898,Z5418,Z1898,Z1898⟩,⟨(R Z2661 u119 119),Z6162,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4202,Z7815,(R u71 Z364 71)⟩,⟨Z1197,(R Z5113 u124 124),Z1197,Z1197⟩,⟨(R Z2079 u100 100),(R Z5540 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z6610,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4415 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,(R Z5220 u124 124),Z1447,Z1447⟩,⟨Z2241,Z5724,Z2241,Z2241⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩,⟨⟨Z799,(R Z4650 u114 114),Z799,Z799⟩,⟨(R u65 Z1698 65),Z5320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z5831,Z2435,Z2435⟩,⟨Z3610,Z7168,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7240 u88 88),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4704 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5350 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2482,(R Z5866 u124 124),Z2482,Z2482⟩⟩,⟨⟨Z269,Z3947,Z7608,Z269⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5046 u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1954,Z5461,Z1954,Z1954⟩,⟨Z2684,Z6322,Z2684,Z2684⟩⟩,⟨⟨Z450,Z4270,Z450,Z450⟩,⟨Z1282,(R Z5151 u114 114),Z1282,Z1282⟩,⟨Z2145,Z5601,Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z6702,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z650,Z4458,Z650,Z650⟩,⟨Z1563,Z5259,Z1563,Z1563⟩,⟨(R (R Z2318 u46 46) u61 61),Z5754,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7298,Z35⟩,⟨Z902,Z4921,Z902,Z902⟩,⟨(R u36 Z1820 36),(R Z5380 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2547 121),Z6010,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4104,(R Z7714 u88 88),(R u7 Z306 7)⟩,⟨Z1076,Z5072,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5486 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6398 u119 119),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4308 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1349 28),(R Z5180 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2196,(R Z5619 u114 114),Z2196,Z2196⟩,⟨(R (R Z3092 u58 58) u64 64),Z6788,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z693,Z4554,Z693,Z693⟩,⟨Z1592,Z5282,Z1592,Z1592⟩,⟨(R u126 Z2380 126),Z5787,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z7007,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,Z7454,(R u65 Z69 65)⟩,⟨Z950,Z4953,Z950,Z950⟩,⟨(R u36 Z1836 36),(R Z5401 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2632,Z6082,Z2632,Z2632⟩⟩,⟨⟨Z334,Z4162,Z7789,Z334⟩,⟨(R u7 Z1137 7),Z5092,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2047 36),Z5511,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2884,(R Z6506 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R Z545 u79 79),Z4351,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1395 28),Z5205,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2224,Z5646,Z2224,Z2224⟩,⟨Z3319,Z6849,Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4598 u114 114),Z758,Z758⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5304,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2413,Z5810,Z2413,Z2413⟩,⟨Z3581,Z7100,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3860,Z7537,(R u76 Z184 76)⟩,⟨(R u28 Z978 28),Z5009,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u117 Z1903 117),(R Z5425 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u119 119),Z6202,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z386 u88 88),Z4214,Z7827,(R Z386 u88 88)⟩,⟨Z1206,Z5119,Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R Z5557 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),(R Z6626 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4427,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5228,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,Z5731,Z2245,Z2245⟩,⟨Z3384,Z6879,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z803 76),(R Z4666 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1704 65),(R Z5325 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2444,(R Z5838 u114 114),Z2444,Z2444⟩,⟨Z3619,Z7181,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7259,(R u65 Z23 65)⟩,⟨Z873,(R Z4724 u124 124),Z873,Z873⟩,⟨(R u36 Z1773 36),Z5365,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2491,Z5954,Z2491,Z2491⟩⟩,⟨⟨Z288,Z4055,Z7628,Z288⟩,⟨Z1023,(R Z5054 u124 124),Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R Z5467 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6342,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R Z462 u12 12),Z4280,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5159 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2160 u58 58),(R Z5606 u124 124),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,(R Z4464 u124 124),Z654,Z654⟩,⟨Z1574,Z5265,Z1574,Z1574⟩,⟨Z2323,(R Z5759 u124 124),Z2323,Z2323⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7339,(R u1 Z39 1)⟩,⟨(R Z913 u114 114),Z4928,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1824 36),(R Z5384 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u54 Z2566 54),(R Z6026 u119 119),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4118,(R Z7725 u88 88),(R u7 Z316 7)⟩,⟨(R u54 Z1083 54),Z5078,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2007 71),Z5493,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6422,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z486,Z4318,Z486,Z486⟩,⟨Z1379,(R Z5185 u124 124),Z1379,Z1379⟩,⟨Z2204,Z5624,Z2204,Z2204⟩,⟨Z3228,Z6809,Z3228,Z3228⟩⟩,⟨⟨(R Z703 u94 94),Z4564,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1602 u79 79),(R Z5286 u114 114),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u126 Z2388 126),Z5793,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7463,Z88⟩,⟨Z964,Z4963,Z964,Z964⟩,⟨(R u36 Z1842 36),(R (R Z5406 u114 114) u124 124),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2638,(R Z6098 u119 119),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z339 7),Z4177,Z7801,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5096 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R Z5515 u114 114),Z2059,Z2059⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),(R Z6522 u88 88),(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4364 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1401 28),Z5209,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2233,(R Z5711 u114 114),Z2233,Z2233⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),(R Z4615 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z5817 u114 114),Z2425,Z2425⟩,⟨Z3586,Z7140,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7564,(R u7 (R u1 Z205 1) 7)⟩,⟨Z983,(R Z5023 u114 114),Z983,Z983⟩,⟨(R u117 Z1914 117),Z5433,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2670,Z6218,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z402 1),Z4235,Z7843,(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5124,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5571,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6642,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,Z4434,Z609,Z609⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨(R u36 Z2253 36),(R Z5736 u124 124),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R Z4674 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1723 36),Z5333,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2452 u79 79),Z5844,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3645,Z7194,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42462 ok42462)
