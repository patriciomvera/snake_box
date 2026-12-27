import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548503068) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 9150539922645040398388) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 1117009263874359380) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 8191264172823892541452) (lf 2007221) (lf 2007221))) (node (node (lf 918820095555379332) (lf 7896017203845363302440) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751733905) (lf 1008908577555562554) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526426882133) (lf 1035953267077333092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7969930297422576746566) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 1008898682622050344) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 15101264080) (lf 1130507970141470742) (lf 15101264080) (lf 15101264080)) (lf 3457381)) (node (node (lf 12819095703) (lf 1035922479141044268) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 8456585288) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177933) (lf 1130511271360757822) (lf 16175177933) (lf 16175177933)) (lf 7114276871))) (node (node (node (lf 872488965) (lf 954848890023739420) (lf 872488965) (lf 872488965)) (node (lf 102266125508770) (lf 98964502954036) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556881) (lf 8486529212276024311894) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264484952) (lf 7969876227838769135638) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 7822284270745919422504) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1035930177333149754) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 1130485978969063432) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 118757323341960) (lf 7084360466799689891884) (lf 118757323341960) (lf 118757323341960)) (node (lf 13356277955) (lf 1080969472141819968) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 1130514567479771162) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3441009)) (node (node (lf 15235063971) (lf 8855473077860397006892) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1035940071327088716) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 1130522267014070342) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 8486258964412544385052))) (node (node (node (lf 11074183301) (lf 8486511165991677591580) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1116991671688314932) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1035953265466703962) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 108858631045152) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 1035920280117641256) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 105561572573248) (lf 1564823) (lf 1564823)) (node (lf 696349) (lf 1130484879725854732) (lf 696349) (lf 696349)) (lf 3277119)) (node (node (lf 837756402579759250) (lf 864785691287486508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907840311491) (lf 1117009263874179144) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 16845176864) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 125905424130211) (lf 8412580087702768582708) (lf 125905424130211) (lf 125905424130211)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107217) (lf 138003608305758) (lf 132507192107217) (lf 132507192107217)) (lf 810733700873879580))) (node (node (node (lf 106507) (lf 6862963506918730334248) (lf 106507) (lf 106507)) (node (lf 62125695688749) (lf 102261695512634) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8855464099248444571744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 999892582744703018) (lf 3326221) (lf 3326221))) (node (node (lf 12147925139) (lf 8855392010868080934952) (lf 12147925139) (lf 12147925139)) (node (lf 105015911276699) (lf 963875879414054976) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 1130488178797658132) (lf 123160269275294) (lf 123160269275294)) (lf 3260753)) (node (node (lf 86321998758028) (lf 1080958476085690412) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 1035951066443415624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1130512369530224682) (lf 66528037642341) (lf 66528037642341)) (lf 1035926877187244043)) (node (node (lf 8412526037914533249156) (lf 98964502806580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 8412724220483030745172) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 972852293282758664) (lf 2007267) (lf 2007267)) (lf 864776896402423836)))) (node (node (node (node (lf 286739) (lf 8265060165114212745244) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 8412679166894570913844) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 1117009264277127252) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 738671705165398036) (lf 8121147479) (lf 8121147479))) (node (node (lf 139271) (lf 8486313014205142695976) (lf 139271) (lf 139271)) (node (lf 864788446778294416) (lf 1080966172667232314) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53332287332425) (lf 9150666049822886068324) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 1071965570348154950) (lf 3244321) (lf 3244321))) (node (node (lf 14429642899) (lf 8486529186987256873000) (lf 14429642899) (lf 14429642899)) (node (lf 4362477601) (lf 1008911878103760960) (lf 4362477601) (lf 4362477601)) (node (lf 6778806339) (lf 1130517865746268182) (lf 6778806339) (lf 6778806339)) (lf 3408231)) (node (node (lf 53330676293661) (lf 94566456442924) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 954875277229064268) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 1130522266477199422) (lf 15906480301) (lf 15906480301)) (lf 1080990361923141643))) (node (node (node (lf 1409392645) (lf 963856088204754972) (lf 1409392645) (lf 1409392645)) (node (lf 12483649698) (lf 8855446060660679245876) (lf 12483649698) (lf 12483649698)) (node (lf 1008921229322190992) (lf 9150621006130030886998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056379) (lf 7969930271034297679894) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 8412580081105698816040) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 9150666026733141884986) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1130496974085505032) (lf 6376087579) (lf 6376087579)) (lf 3375413)) (node (node (lf 32437539397651) (lf 810742496966901804) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 1008918473160097864) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 137999044902938) (lf 130307497435301) (lf 130307497435301)) (lf 3391859)) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8412724216084984234060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16108085454) (lf 1130517869235929162) (lf 16108085454) (lf 16108085454)) (lf 774704902646890524))) (node (node (node (lf 73735) (lf 1008892086894460956) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 1116991672091082804) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933397) (lf 125352782102618) (lf 5704933397) (lf 5704933397)) (node (lf 3350935) (lf 118754235842592) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 92367433039912) (lf 10403111059) (lf 10403111059)) (node (lf 8120705077) (lf 8412634137495366893632) (lf 8120705077) (lf 8120705077)) (node (lf 69825498701915) (lf 1130493675819008012) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 102265185853586) (lf 8265006130714777223212) (lf 102265185853586) (lf 102265185853586)) (node (lf 125907840311429) (lf 1026938369496236104) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 1130507971080994852) (lf 16040911047) (lf 16040911047)) (lf 3441023)) (node (node (lf 99517413531813) (lf 9150449850652492824628) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 8412679184486756958292) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124990128) (lf 738665112659066888) (lf 132507124990128) (lf 132507124990128)) (lf 810733701947621404))) (node (node (node (lf 1155085) (lf 774711500924616744) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 918836584605384762) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 8855473106447699329120) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 7969930285327948841008) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 8412679160297501147176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998013082) (lf 963875880487796800) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338137) (lf 1130500273425743892) (lf 6510338137) (lf 6510338137)) (lf 3359063)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250626) (lf 123153758814280) (lf 126457663250626) (lf 126457663250626)) (node (lf 66527500738601) (lf 1130525563669954602) (lf 66527500738601) (lf 66527500738601)) (lf 1008908577555300359)) (node (node (lf 1892521) (lf 8412634130898297126964) (lf 1892521) (lf 1892521)) (node (lf 6375989323) (lf 9150593983432754987092) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7231799293808627335180) (lf 2023635) (lf 2023635)) (lf 864776897476165660)))) (node (node (node (node (lf 1204357) (lf 8855355975473992138780) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 9150548929844295155764) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553310987325458780586000) (lf 117654858448982) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 8781343815899115896854) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 810740300359565352) (lf 1302673) (lf 1302673)) (node (lf 1080969475564830864) (lf 9150593969139103825978) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709622509781) (lf 126452293779558) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195179) (lf 972891875701358672) (lf 3195179) (lf 3195179))) (node (node (lf 14429708439) (lf 8855473075661373751336) (lf 14429708439) (lf 14429708439)) (node (lf 1581246) (lf 9150611986836148224064) (lf 1581246) (lf 1581246)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729796874249) (lf 954875278302806092) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 1130512371275055172) (lf 69826572574827) (lf 69826572574827)) (lf 6641584557038233780252))) (node (node (node (lf 4630814725) (lf 1008892084881145884) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1026919678201331764) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1080981566769725526) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 7305703371390492999706) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456909) (lf 9150449844055423057960) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 963875879145504832) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 1130512367248523272) (lf 794715) (lf 794715)) (lf 3178809)) (node (node (lf 50031738707987) (lf 9150395803058917769260) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 112158642372680) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 138000520839200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375481)) (node (node (lf 29140078370853) (lf 837768493851426868) (lf 29140078370853) (lf 29140078370853)) (node (lf 13826097355) (lf 9150593979034708475980) (lf 13826097355) (lf 13826097355)) (node (lf 62129856913457) (lf 1130534361910591562) (lf 62129856913457) (lf 62129856913457)) (lf 774704903854850076))) (node (node (node (lf 40134926016521) (lf 1035913683316555804) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693858444) (lf 864793389076840506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 126452293746778) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 882795693897973796) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 8412634124301227360296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171531867521064) (lf 954868680159297600) (lf 171531867521064) (lf 171531867521064)) (node (lf 69825364418639) (lf 1130512367516958732) (lf 69825364418639) (lf 69825364418639)) (lf 3260743)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 117656200593480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1130517866685792292) (lf 57731273498697) (lf 57731273498697)) (lf 1008892084880637963)) (node (node (lf 125906229469349) (lf 963869282075738164) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323533) (lf 963886876946251860) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 7969876220142187741192) (lf 974947) (lf 974947)) (lf 7822257242551085383708))) (node (node (node (lf 95118293082253) (lf 8855211866882985787432) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494582086001678942224) (lf 918836587021303866) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1117015860944126048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 891820485338775620) (lf 3195157) (lf 3195157))) (node (node (lf 12147925125) (lf 1008898681950912552) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705583) (lf 1008911876090445888) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1130517865612050452) (lf 6510288977) (lf 6510288977)) (lf 3211615)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1117018059967332424) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1130511270421233712) (lf 62129453998121) (lf 62129453998121)) (lf 1116998268757737479)) (node (node (lf 3288670245) (lf 9150503893848021368884) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 8855464092651374805076) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 6051225687487578062860) (lf 2056371) (lf 2056371)) (lf 954848888547246108)))) (node (node (node (node (lf 1597587) (lf 954848888949997596) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1035926877187555380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 8486511197877514797142) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 7969786155846221561878) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 8264979106917989695528) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 1026922978078392378) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 131949851967594) (lf 15101272279) (lf 15101272279)) (lf 3391789)) (node (node (lf 14563844233) (lf 92367433318440) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 1080969471202246720) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3285391)) (node (node (lf 3422904355) (lf 8855464070661142249516) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 963882476483821644) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324327) (lf 134703328591940) (lf 69826438324327) (lf 69826438324327)) (lf 7822176177757792567324))) (node (node (node (lf 13221568645) (lf 1080949679992815644) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 1035926877456089140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430150867) (lf 123152416637018) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 972885277557686304) (lf 3162371) (lf 3162371))) (node (node (lf 14027202705) (lf 963862685005971496) (lf 14027202705) (lf 14027202705)) (node (lf 134152566636692) (lf 1035933474257174592) (lf 134152566636692) (lf 134152566636692)) (node (lf 794709) (lf 1130525561388253192) (lf 794709) (lf 794709)) (lf 3309881)) (node (node (lf 85232590957989897410068490) (lf 837764094731173932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 1026937269984591944) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 138002265882656) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 55528894275589) (lf 7822284277342989189172) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138928) (lf 1130525566756962392) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 7084360458003596869660))) (node (node (node (lf 9740205152083120300038) (lf 1116978477548781596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 1117024657037197402) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 8781623046772594769956) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122309) (lf 954855486019764264) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629418) (lf 954868681233039424) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 134699570495500) (lf 123710025162959) (lf 123710025162959)) (lf 3244363)) (node (node (lf 86322065875085) (lf 94564040376364) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 131948912263240) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 1130534359360454692) (lf 62129454243881) (lf 62129454243881)) (lf 92366090600455)) (node (node (lf 125906229436549) (lf 1035926877187407924) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 116555346821204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987)) (lf 837755301054070812))) (node (node (node (lf 112710479093893) (lf 7084360464600666636328) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833321) (lf 963872580879171642) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798001593970114710) (lf 1117015861346893920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 972885278631592004) (lf 3277079) (lf 3277079))) (node (node (lf 117110136348821) (lf 1116985074618417192) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405471) (lf 1080969471202115648) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958062288) (lf 137998775877654) (lf 123709958062288) (lf 123709958062288)) (lf 3514795)) (node (node (lf 6375858207) (lf 9150548925446248644652) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1117019159478976584) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098538) (lf 1130522265537675312) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008923970718318603)) (node (node (lf 57727112224777) (lf 8412670159695316156468) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 8855473099850629562452) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 7305703363693911605260) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026906483658915868))))) (node (node (node (node (node (lf 155653) (lf 7822338307344378200092) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 954862085505450036) (lf 11879653541) (lf 11879653541)) (node (lf 16040714439) (lf 116556689129556) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 936825695286984716) (lf 2023543) (lf 2023543))) (node (node (lf 918828891648401540) (lf 810740297943646248) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607913) (lf 1026922976333479994) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348809) (lf 1080989262411546724) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 936857581124190278) (lf 3277083) (lf 3277083))) (node (node (lf 1252047977422446598) (lf 8855446054063609479208) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 4362592305) (lf 1008911876761583680) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1130511268676403222) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 14966579351) (lf 94565114265644) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 1117024657037197384) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 1130512370872401982) (lf 16175177901) (lf 16175177901)) (lf 1035951066443415563))) (node (node (node (lf 1409359877) (lf 8855392004271011168284) (lf 1409359877) (lf 1409359877)) (node (lf 11544125602) (lf 8412724202890844700724) (lf 11544125602) (lf 11544125602)) (node (lf 132505178579089) (lf 8855464093750886432854) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712122612) (lf 7453376400973216923670) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214731785) (lf 7896071247040891846696) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 1080966172667363386) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 1130488177992351752) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 14496743560) (lf 810742495758942252) (lf 14496743560) (lf 14496743560)) (node (lf 13624713411) (lf 1116998269160849472) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 1130517866014703642) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457393)) (node (node (lf 1400995) (lf 9150620983040286703660) (lf 1400995) (lf 1400995)) (node (lf 58829979607107) (lf 1080976068271882316) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 1130525565549002822) (lf 132507192058063) (lf 132507192058063)) (lf 8855193845887406506012))) (node (node (node (lf 13221666949) (lf 1008892085552283676) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 98964503085108) (lf 97318390243469) (lf 97318390243469)) (node (lf 963886882651390098) (lf 125351439925338) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3285391) (lf 1071965570347876384) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 92366090862632) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 7822338327135587500096) (lf 2023615) (lf 2023615)) (node (lf 630813) (lf 1130485979237498892) (lf 630813) (lf 630813)) (lf 3309887)) (node (node (lf 86871888846994) (lf 7822284272944942678060) (lf 86871888846994) (lf 86871888846994)) (node (lf 125908377182403) (lf 116556688949320) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 138004682096672) (lf 16040911075) (lf 16040911075)) (lf 3359103)) (node (node (lf 99517413499043) (lf 8486367063997741006900) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996941) (lf 1080976069211586636) (lf 5167996941) (lf 5167996941)) (node (lf 132507191877809) (lf 1130534363252768862) (lf 132507191877809) (lf 132507191877809)) (lf 8264952078723155656732))) (node (node (node (lf 221195) (lf 7084324435803647606824) (lf 221195) (lf 221195)) (node (lf 62125695688745) (lf 1116994970222919738) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 9150612004428334268512) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7969876242132420296752) (lf 3162383) (lf 3162383))) (node (node (lf 14295408787) (lf 9150539916047970631720) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 8265105220901695832128) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926440472734) (lf 137998641659924) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342673)) (node (node (lf 10537304204) (lf 1116987273641525292) (lf 10537304204) (lf 10537304204)) (node (lf 127008023044291) (lf 123152416637000) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 1130514568553513002) (lf 62129454227529) (lf 62129454227529)) (lf 864793387331960839)) (node (node (lf 8412526040113556504708) (lf 7822338320538517733428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 8486511196778003169364) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1071931485487693832) (lf 2007219) (lf 2007219)) (lf 8265006121918684200988)))) (node (node (node (node (lf 548883) (lf 8412634117704157593628) (lf 548883) (lf 548883)) (node (lf 96768365985928) (lf 8486466143189543338036) (lf 96768365985928) (lf 96768365985928)) (node (lf 62127843418185) (lf 1008923970718351446) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 936830093333495828) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 810740299017388072) (lf 253969) (lf 253969)) (node (lf 1080969475564863656) (lf 1116994970223067194) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769429) (lf 1080989263351119972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 8191291228506517274698) (lf 3277089) (lf 3277089))) (node (node (lf 1302679) (lf 8855464068462118993960) (lf 1302679) (lf 1302679)) (node (lf 1441187619047604256) (lf 8486529200181396406336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806307) (lf 1130525562327777302) (lf 6778806307) (lf 6778806307)) (lf 3424615)) (node (node (lf 10625612834976808796176) (lf 8412724198492798189612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 8265096220299510841420) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994217999302828) (lf 1130525565012131902) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117019159478976523))) (node (node (node (lf 2483134469) (lf 8265105201110486532124) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9150593965840568942644) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 1035945570495938646) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056429) (lf 972859989864153110) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 8486367057400671240232) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 1080966173606936634) (lf 3557187621) (lf 3557187621)) (node (lf 6107521051) (lf 1130500272620437512) (lf 6107521051) (lf 6107521051)) (lf 3391797)) (node (node (lf 50029725442067) (lf 8264952087519248678956) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 1035940071326974024) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424627)) (node (node (lf 15235113123) (lf 94566456573996) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8486511192379956658252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 1130522267282505802) (lf 131957436235982) (lf 131957436235982)) (lf 7527046286976412385308))) (node (node (node (lf 188423) (lf 8486529180390187106332) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 864793387868880954) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704818709) (lf 126450951569498) (lf 5704818709) (lf 5704818709)) (node (lf 3449251) (lf 1071975465952673824) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 7822338313941447966760) (lf 14161207443) (lf 14161207443)) (node (lf 8120606761) (lf 8486421113790339317824) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701911) (lf 1130496974353940492) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1035945568885194824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1130511269615927332) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473791)) (node (node (lf 95119098552453) (lf 864790092957876276) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713566560397) (lf 963886875604074580) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919390896) (lf 765686710423339016) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9150395794262824747036))) (node (node (node (lf 80999653353768227677749252) (lf 8264916056523206393896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 8486421110491804434490) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631495) (lf 9150621011627589025888) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 8191327243009885143088) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 963862686348263464) (lf 10537312389) (lf 10537312389)) (node (lf 1126002723126591642) (lf 8855401031261475225664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 1130507970007253012) (lf 6510338129) (lf 6510338129)) (lf 3424599)) (node (node (lf 4228128799) (lf 954857685043019820) (lf 4228128799) (lf 4228128799)) (node (lf 126458200121538) (lf 1035953265466703944) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731139051561) (lf 138000118644778) (lf 57731139051561) (lf 57731139051561)) (lf 102261695397895)) (node (node (lf 1892515) (lf 8486421107193269551156) (lf 1892515) (lf 1892515)) (node (lf 7449731147) (lf 1008922873220038740) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7305586270103599759372) (lf 2023603) (lf 2023603)) (lf 8855301932278463594524)))) (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 963869284760207412) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 1117010363385856086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 891795194289324054) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 7084387486198430908456) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 1008908579568877626) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 9150666050922397696102) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 999913473465630800) (lf 3244331) (lf 3244331))) (node (node (lf 10134659209) (lf 9150620980841263448104) (lf 10134659209) (lf 10134659209)) (node (lf 12953567408) (lf 1026926276613275712) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 137999044313114) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 10625756967207516209168) (lf 1008900882987483180) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57730333745161) (lf 8855392030659290234956) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929871) (lf 1130517868833275972) (lf 62129856929871) (lf 62129856929871)) (lf 7084306414808068325404))) (node (node (node (lf 9463472261) (lf 1026906483659063324) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8855464075059188760628) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1117010363788755030) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 7969786158045244817434) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 864783495888109608) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 105559156654144) (lf 134152566751396) (lf 134152566751396)) (node (lf 745557) (lf 1130514566271811592) (lf 745557) (lf 745557)) (lf 3211577)) (node (node (lf 85231410240267290920763402) (lf 810742499382820908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 963886874261880904) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 138001460477984) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408249)) (node (node (lf 55528357437477) (lf 9150422829054728552500) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691871426) (lf 1008918475173527628) (lf 13691871426) (lf 13691871426)) (node (lf 62129856716849) (lf 1130525566220091472) (lf 62129856716849) (lf 62129856716849)) (lf 8264916049926136627228))) (node (node (node (lf 9740061023700435124228) (lf 8855473069064303984668) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 8265006138411358617658) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 131948912394330) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 8781541981979301953572) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 8486421100596199784488) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 1130514566540247052) (lf 69825364418591) (lf 69825364418591)) (lf 3342663)) (node (node (lf 1946378261) (lf 864785694911365164) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276495052932) (lf 123151745499208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 1130525563267301412) (lf 57731273498665) (lf 57731273498665)) (lf 1035913683047514123)) (node (node (lf 125905424130181) (lf 98962086887476) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062963875027697860) (lf 1008922871206723668) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974899) (lf 882780300735184904) (lf 974899) (lf 974899)) (lf 837755298638151708))) (node (node (node (lf 112710479126669) (lf 9150359772062875484200) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 954865381624414266) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 123153758896224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7969930296323065118788) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 1026913080728829992) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 1026926274868363328) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 1130525562193559572) (lf 53332287299617) (lf 53332287299617)) (lf 3277151)) (node (node (lf 6375596059) (lf 954857687458938924) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 125352782102600) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130512369932877872) (lf 66527500509225) (lf 66527500509225)) (lf 126450682888203)) (node (node (lf 57727649128485) (lf 7896161325630509187124) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 738667307118886924) (lf 1859795) (lf 1859795)) (lf 963856087936204828)))) (node (node (node (node (lf 1597603) (lf 8265096193911231774748) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 98963160776756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178595533) (lf 8855446079352376918102) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023639) (lf 7305793441184017317910) (lf 2023639) (lf 2023639))) (node (node (lf 1140957193) (lf 837761896781660200) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1035930175990972474) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 136347898544234) (lf 16711885015) (lf 16711885015)) (lf 3440941)) (node (node (lf 10067542152) (lf 9150666016837537234984) (lf 10067542152) (lf 10067542152)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 1351843) (lf 9150611975841031946284) (lf 1351843) (lf 1351843)) (node (lf 58829174317131) (lf 8855401037858544992332) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324303) (lf 1130534361507938372) (lf 69826438324303) (lf 69826438324303)) (lf 756690505345335324))) (node (node (node (lf 10000375941) (lf 1116978477548650524) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 8855473082258443518004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1080987063388209242) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 999906875724562464) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 92365017120808) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 105560230395968) (lf 1564851) (lf 1564851)) (node (lf 794701) (lf 134699302060040) (lf 794701) (lf 794701)) (lf 3359035)) (node (node (lf 87421711769747) (lf 837764095804915756) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734143692805) (lf 1035944469373550664) (lf 46734143692805) (lf 46734143692805)) (node (lf 13208400242012188368994) (lf 138002668584992) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3506553)) (node (node (lf 88253503491431971867082756) (lf 7896071253637961613364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436448843) (lf 8855473095452583051340) (lf 5436448843) (lf 5436448843)) (node (lf 1657386792661942320) (lf 134704670769240) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 810733699665920028))) (node (node (node (lf 11342520453) (lf 85770363551772) (lf 11342520453) (lf 11342520453)) (node (lf 7449468971) (lf 864793391492759610) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 131949851967578) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 999889284209819684) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 8265096200508301541416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 8855392024062220468288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 137998105378828) (lf 123710025162911) (lf 123710025162911)) (lf 3260747)) (node (node (lf 86321998758028) (lf 1026915279751938092) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 136347495645256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1130500274902138922) (lf 66527500755017) (lf 66527500755017)) (lf 864785690750451719)) (node (node (lf 6641602578041397330052) (lf 98963160629300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027648652) (lf 1080980466318393428) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666396739890462770) (lf 909801898499457032) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864776895194464284))) (node (node (node (lf 112711552835717) (lf 810740296735686696) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 8265105217603160948794) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1035953265735155812) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7674755370644922777670) (lf 3326231) (lf 3326231))) (node (node (lf 7822230220957683957892) (lf 92367433187368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575583) (lf 1116998268757950528) (lf 12953575583) (lf 12953575583)) (node (lf 15101313240) (lf 1130493676490096662) (lf 15101313240) (lf 15101313240)) (lf 3375461)) (node (node (lf 10671579287) (lf 963864886713696300) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 126452293746760) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 1130525564072607792) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035945568885194763)) (node (node (lf 3288670217) (lf 8486457135990288580660) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 882782499758440460) (lf 2040053) (lf 2040053)) (lf 1035913683047874588))))) (node (node (node (node (node (lf 286725) (lf 7896125283639350624284) (lf 286725) (lf 286725)) (node (lf 11342749833) (lf 963869282344288308) (lf 11342749833) (lf 11342749833)) (node (lf 16040845519) (lf 9150666041026793046100) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 972854492306014220) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828892453732493) (lf 8264952085320225423400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030800529) (lf 1035930175722438714) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769431) (lf 1117018059967381604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 8191327255104513048646) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044682629126) (lf 9150593959243499175976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592289) (lf 8855446067257749012544) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 14966841503) (lf 1080958476085837868) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 131949851967560) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 1130514569895690302) (lf 15906676941) (lf 15906676941)) (lf 1035953265466703883))) (node (node (node (lf 2483101701) (lf 9150539909450900865052) (lf 2483101701) (lf 2483101701)) (node (lf 12483657899) (lf 8486511179185817124916) (lf 12483657899) (lf 12483657899)) (node (lf 132506252353681) (lf 9150611998930776129622) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708437720) (lf 7969885235038023893014) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288473609) (lf 864783493472190504) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1116994970223198266) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570708) (lf 137997836353544) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244337)) (node (node (lf 14496727176) (lf 7822230229749414133804) (lf 14496727176) (lf 14496727176)) (node (lf 14161584323) (lf 954875276826345544) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1130522264061280282) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 1466531) (lf 1035922480751755308) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 1117004865827717196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085478) (lf 138001997692998) (lf 16108085478) (lf 16108085478)) (lf 9150341751067296202780))) (node (node (node (lf 13221798021) (lf 8855446047466539712540) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 9150666023434607001652) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1080989262411497562) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 111057654333472) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1080956277062434856) (lf 12013707411) (lf 12013707411)) (node (lf 135252682358934) (lf 918839883140268096) (lf 135252682358934) (lf 135252682358934)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 102265185861787) (lf 7896071249239915102252) (lf 102265185861787) (lf 102265185861787)) (node (lf 125908377247941) (lf 117653784674376) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 1130496975964553252) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 125905692565667) (lf 864790091615698996) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 963886874530332756) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 134706147213416) (lf 132507057660081) (lf 132507057660081)) (lf 8412526031313100505116))) (node (node (node (lf 352267) (lf 774711499716657192) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 102263037689914) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 1026943868799320160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7969885249331675054128) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 954855488435683368) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 8412679173491640680512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609909481630) (lf 1130493676355878932) (lf 122609909481630) (lf 122609909481630)) (lf 3391829)) (node (node (lf 1302559) (lf 7822338316140471222316) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 1080987063388209224) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 1130517867088445482) (lf 62129454227497) (lf 62129454227497)) (lf 918836583665713159)) (node (node (lf 8412526040113757855876) (lf 918833286070501428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449747535) (lf 1008922871877861460) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439)) (lf 8412580074508629049372)))) (node (node (node (node (lf 548899) (lf 8486421093999130017820) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 963869283418030132) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1026938369496268886) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 999880488116797460) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 8855247895680004816936) (lf 647185) (lf 647185)) (node (lf 1080961228892078224) (lf 102263037837370) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426865737) (lf 1117018060370149476) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 999910174930747466) (lf 3178789) (lf 3178789))) (node (node (lf 1761431) (lf 9150611973642008690728) (lf 1761431) (lf 1761431)) (node (lf 12953567408) (lf 1026926275271098432) (lf 12953567408) (lf 12953567408)) (node (lf 7181492323) (lf 134700241584150) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 1008900881645305900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333810761) (lf 8412670172889455689804) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 138001460822078) (lf 1957999) (lf 1957999)) (lf 126452293746699))) (node (node (node (lf 4630618117) (lf 8855401011470265925660) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1008905281033994292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 1117010363385987158) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16779215084) (lf 738675003700281370) (lf 16779215084) (lf 16779215084))) (node (node (lf 5436219409) (lf 864783494545932328) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 918839882200711232) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 1130507969201946632) (lf 52232909905995) (lf 52232909905995)) (lf 3424565)) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 1080976068271767624) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 137999715434528) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506547)) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1008918473831350348) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 1130525565817438282) (lf 16040902862) (lf 16040902862)) (lf 7822194192156302082076))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 7527136375461634375738) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 1080990361923141722) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 7969759141945038684196) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 918826689000734760) (lf 12013756563) (lf 12013756563)) (node (lf 8120705065) (lf 9150503900445091135552) (lf 8120705065) (lf 8120705065)) (node (lf 69825498701903) (lf 1130500272888872972) (lf 69825498701903) (lf 69825498701903)) (lf 3211591)) (node (node (lf 18143888236565) (lf 8486367059599694495788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 117654858416200) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243941) (lf 1130512369127571492) (lf 62129454243941) (lf 62129454243941)) (lf 3506559)) (node (node (lf 125905692598437) (lf 918833285130944564) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323589) (lf 8855401042256591503444) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507124760752) (lf 7305793433487435923464) (lf 132507124760752) (lf 132507124760752)) (lf 837755297430192156))) (node (node (node (lf 81000833945388945089052676) (lf 8412490009113151242280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446953) (lf 918836585679126586) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 12147990677) (lf 8855401018067335692328) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 9150548936441364922432) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1130512368053829652) (lf 53332690018385) (lf 53332690018385)) (lf 3473751)) (node (node (lf 6375612447) (lf 8265096202707324796972) (lf 6375612447) (lf 6375612447)) (node (lf 126458200178887) (lf 125351439925320) (lf 126458200178887) (lf 126458200178887)) (node (lf 66528037642313) (lf 1130534359763107882) (lf 66528037642313) (lf 66528037642313)) (lf 1035933474257109003)) (node (node (lf 15436415138) (lf 918833287144243252) (lf 15436415138) (lf 15436415138)) (node (lf 6375989319) (lf 8486529211176512684116) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7453160222693544607756) (lf 2056419) (lf 2056419)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 918820094346887196) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 1008905279020679220) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298487312) (lf 117656200626262) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040055) (lf 82470351667222) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 837761894499958824) (lf 1695903) (lf 1695903)) (node (lf 3959840787) (lf 1026922976736215098) (lf 3959840787) (lf 3959840787)) (node (lf 14564384981) (lf 1117019159881777254) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 999917871512141912) (lf 3260715) (lf 3260715))) (node (node (lf 14563860629) (lf 1080956277062713384) (lf 14563860629) (lf 14563860629)) (node (lf 1581232) (lf 1035933474525855808) (lf 1581232) (lf 1581232)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 1335331) (lf 8486529189186280128556) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485877768) (lf 9150539935839179931724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574823) (lf 1130522266879852612) (lf 69826572574823) (lf 69826572574823)) (lf 756690504137375772))) (node (node (node (lf 10000343173) (lf 1035913683048022044) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 9150611980239078457396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1026943867054456922) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 90166933094432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 918826688061177896) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751380) (lf 1008911876090298432) (lf 134152566751380) (lf 134152566751380)) (node (lf 745549) (lf 1130517864806744072) (lf 745549) (lf 745549)) (lf 3227961)) (node (node (lf 85232590831888008332066826) (lf 7084387488397454164012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 116554273030216) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 138001863180320) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 55528894308389) (lf 864790089333997620) (lf 55528894308389) (lf 55528894308389)) (node (lf 13826089154) (lf 8486529206778466173004) (lf 13826089154) (lf 13826089154)) (node (lf 62129454063665) (lf 138002668781648) (lf 62129454063665) (lf 62129454063665)) (lf 774704904928591900))) (node (node (node (lf 9740205138888510980100) (lf 1035913684658733084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 864793390150582330) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 136347495776346) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 7969903257133114802212) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 9150503887250951602216) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576115755) (lf 8412670166292385923136) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 1130517865075179532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490121)) (node (node (lf 18143888187405) (lf 918828887084433452) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 126450683035720) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642343) (lf 134701181108260) (lf 66528037642343) (lf 66528037642343)) (lf 774711497837576199)) (node (node (lf 125906229502117) (lf 1008905279020531764) (lf 125906229502117) (lf 125906229502117)) (node (lf 936861435992506508) (lf 1026937269984641108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 7674737322161552801800) (lf 811091) (lf 811091)) (lf 8264979100320919928860))) (node (node (node (lf 112711552868493) (lf 774711503340535848) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491159056) (lf 9150539925943575281722) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076770979996205891734) (lf 9150666047623862812768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 936856481612562500) (lf 3211543) (lf 3211543))) (node (node (lf 14295670933) (lf 1035920280117788712) (lf 14295670933) (lf 14295670933)) (node (lf 96114251527134608856825886) (lf 1035933474257322048) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738332016672) (lf 1130534358286712852) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3318163)) (node (node (lf 4228112407) (lf 963864884297777196) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 126450951569480) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130514568956166192) (lf 61030076604459) (lf 61030076604459)) (lf 1035940071326973963)) (node (node (lf 2751766537) (lf 954862083089530932) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 1026937271729553492) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 76972793528332) (lf 1859763) (lf 1859763)) (lf 85767947354140)))) (node (node (node (node (lf 106663500726404) (lf 8412670146501176623132) (lf 106663500726404) (lf 106663500726404)) (node (lf 90068884532267569981440010) (lf 1080962874132348980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 9150593984532266614870) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 7453367393773962166294) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 864783492264230952) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8855473085556978401338) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 1117024657439916144) (lf 136904298930389) (lf 136904298930389)) (lf 3457325)) (node (node (lf 118757323341960) (lf 1080956278002286632) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 105561572851776) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 1130511268944838682) (lf 55531981545509) (lf 55531981545509)) (lf 3375473)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 9150548943038434689100) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324271) (lf 1130514570432561222) (lf 69826438324271) (lf 69826438324271)) (lf 8264898035527627112476))) (node (node (node (lf 11074117765) (lf 85770363420700) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 9150620987438333214772) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1117015860944044122) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 936857579513495584) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1008898681950765096) (lf 1812111379) (lf 1812111379)) (node (lf 12819259543) (lf 1080969471201968192) (lf 12819259543) (lf 12819259543)) (node (lf 794653) (lf 137997836943368) (lf 794653) (lf 794653)) (lf 3391803)) (node (node (lf 102815008792731) (lf 9150422824656682041388) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 116555346772040) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238713586335814) (lf 138003608223776) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 864790090541957172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488242360368) (lf 138003205652568) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 7527082315773431414812))) (node (node (node (lf 11342585993) (lf 1080949680932519964) (lf 11342585993) (lf 11342585993)) (node (lf 7449600047) (lf 102260621770810) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721043) (lf 136347898544218) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195149) (lf 1071946878650482724) (lf 3195149) (lf 3195149))) (node (node (lf 10182981059645553156100) (lf 8412670153098246389800) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1414164371814563866) (lf 9150539929242110165056) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269340878) (lf 1130534357749841932) (lf 123160269340878) (lf 123160269340878)) (lf 3178833)) (node (node (lf 10537353364) (lf 1035922479140896812) (lf 10537353364) (lf 10537353364)) (node (lf 98531217785703672605851654) (lf 8456454216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1130507971483648042) (lf 66527500754985) (lf 66527500754985)) (lf 94564040146951)) (node (node (lf 8412526040113757855906) (lf 1080962874132201524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 1117009263874228308) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7969930263337716285448) (lf 2023669) (lf 2023669)) (lf 7527136358968959959068))) (node (node (node (lf 112711552966797) (lf 7527082322370501181480) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 9150548933142830039098) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 8855473108646722584676) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 8191264204709729747014) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 8412724196293774934056) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 105561572720704) (lf 12819325087) (lf 12819325087)) (node (lf 15101313232) (lf 1130496975025029142) (lf 15101313232) (lf 15101313232)) (lf 3391845)) (node (node (lf 12819095707) (lf 1008900880974168108) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 131948912394312) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630361895557480490) (lf 138000521297968) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126450683035655)) (node (node (lf 7046832169) (lf 954862084163272756) (lf 7046832169) (lf 7046832169)) (node (lf 14966972619) (lf 1035944470984310868) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 8781532961585907662860) (lf 2007269) (lf 2007269)) (lf 85769021095964))))) (node (node (node (node (node (lf 548869) (lf 918820091930968092) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 8265105214304626065460) (lf 11879653513) (lf 11879653513)) (node (lf 1712209) (lf 1080980467258097748) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828892453707908) (lf 8412526037910170271784) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607889) (lf 102261695660090) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 125352782151780) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 972886378143219782) (lf 3211553) (lf 3211553))) (node (node (lf 1237139) (lf 1008898683964227624) (lf 1237139) (lf 1237139)) (node (lf 35738356162593) (lf 9150593972437638709312) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 999903581552459926) (lf 1116987273641672748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 136347898544200) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 1130517868430622782) (lf 15906676909) (lf 15906676909)) (lf 126450951569419))) (node (node (node (lf 4630585349) (lf 954848891365916700) (lf 4630585349) (lf 4630585349)) (node (lf 102266125508770) (lf 1008905279691817012) (lf 102266125508770) (lf 102266125508770)) (node (lf 1080987069898670284) (lf 1026938371241181270) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712106200) (lf 7674755344256643710998) (lf 16712106200) (lf 16712106200))) (node (node (lf 5435957257) (lf 8265006128515753967656) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 102263037968442) (lf 12550824083) (lf 12550824083)) (node (lf 6376087627) (lf 1130493675550572552) (lf 6376087627) (lf 6376087627)) (lf 3309873)) (node (node (lf 1269787) (lf 7896017206044386557996) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 112156226453576) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 1130525562596212762) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359091)) (node (node (lf 1859747) (lf 1080958476085968940) (lf 1859747) (lf 1859747)) (node (lf 99740291179273090748661770) (lf 112158642487372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 1130534361642156102) (lf 131957436235982) (lf 131957436235982)) (lf 7084324429206577840156))) (node (node (node (lf 7231862348606289805445) (lf 9150593952646429409308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 1080962875072053300) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933445) (lf 1117018059967332442) (lf 5704933445) (lf 5704933445)) (node (lf 3318163) (lf 972891874627551264) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1116985074618269736) (lf 14161191059) (lf 14161191059)) (node (lf 4362510377) (lf 8265060184905422045248) (lf 4362510377) (lf 4362510377)) (node (lf 53332690034775) (lf 137998104789004) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 102265051635858) (lf 864785692495446060) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747289221) (lf 1008923970718318664) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1130500274499485732) (lf 16577847527) (lf 16577847527)) (lf 3408255)) (node (node (lf 125906229436579) (lf 8855301945472603127860) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124990160) (lf 138004682096744) (lf 132507124990160) (lf 132507124990160)) (lf 8486313007608072929308))) (node (node (node (lf 614411) (lf 7895981175048344272936) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 7822338323837052616762) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 1035951066711900256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 7969903263730184568880) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 8265105207707556298792) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 8486466149786613104704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1130496974890811412) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 2214846491) (lf 918828889097732140) (lf 2214846491) (lf 2214846491)) (node (lf 117661570228418) (lf 1117015860944044104) (lf 117661570228418) (lf 117661570228418)) (node (lf 66527500738633) (lf 1130522265135022122) (lf 66527500738633) (lf 66527500738633)) (lf 102260621656071)) (node (node (lf 1384611) (lf 8265060178308352278580) (lf 1384611) (lf 1384611)) (node (lf 5302214727) (lf 8855446078252865290324) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 675616912067182604) (lf 2023651) (lf 2023651)) (lf 8486367050803601473564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820093004709916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 8855401024664405458996) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192777) (lf 1035945568885227606) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 1071938082557460500) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 9150395800859894513704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 8855446063959214129210) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769417) (lf 1117019159479009382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 8191327260602071187536) (lf 3162411) (lf 3162411))) (node (node (lf 14429642899) (lf 1026913082473742376) (lf 14429642899) (lf 14429642899)) (node (lf 12953567408) (lf 8855464081656258527296) (lf 12953567408) (lf 12953567408)) (node (lf 15504023779) (lf 137998776467478) (lf 15504023779) (lf 15504023779)) (lf 3506535)) (node (node (lf 10625756967207516225564) (lf 8855446056262632734764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852041) (lf 8486457149184428113996) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1130534361105285182) (lf 62129856929895) (lf 62129856929895)) (lf 6346436651858344083484))) (node (node (node (lf 2483200005) (lf 9150548916650155622428) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 8486529193584326639668) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 9150666042126304673878) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826438225983) (lf 1071941381091754010) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9731940489) (lf 8855301938875533361192) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 954868679756546112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 50031738740763) (lf 8486313016404165951532) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1117004865827602504) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 138000118136864) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 55528894275619) (lf 1116987274044571692) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 8855446073854818779212) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 138002266128458) (lf 1974385) (lf 1974385)) (lf 7895981168451274506268))) (node (node (node (lf 1122313) (lf 9150611967044938924060) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 7896071256936496496698) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 1117019159478976602) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 792723701350400036) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 8265060171711282511912) (lf 14161240211) (lf 14161240211)) (node (lf 171528109326376) (lf 7896161332227578953792) (lf 171528109326376) (lf 171528109326376)) (node (lf 69825364451415) (lf 1130507969470382092) (lf 69825364451415) (lf 69825364451415)) (lf 3227975)) (node (node (lf 18143888236557) (lf 864785693569187884) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 1117010363385823304) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 1130514568150859812) (lf 66527500755045) (lf 66527500755045)) (lf 1008892084880637959)) (node (node (lf 99517145063557) (lf 954862082686779444) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506990543024) (lf 7674728314962298044424) (lf 132506990543024) (lf 132506990543024)) (lf 7527109337371195686940))) (node (node (node (lf 81000834017446539126980612) (lf 774711501998358568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 9150503897146556252218) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 1080987063388291168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 7969885260326791331908) (lf 3178773) (lf 3178773))) (node (node (lf 14295474325) (lf 963862687690440744) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956091) (lf 963875881829974080) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 1130514567077117972) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442498) (lf 1080989262411497544) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 1130507971886301232) (lf 66528037642281) (lf 66528037642281)) (lf 1080969471201902599)) (node (node (lf 1384489) (lf 8855355988668131672116) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 1026937270387376212) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 7674521151578461880332) (lf 2056403) (lf 2056403)) (lf 918820090991411228)))) (node (node (node (node (lf 1335443) (lf 7896161312436369653788) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1026919677798596660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 8412724221582542372950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 1071939182068498454) (lf 16577781975) (lf 16577781975))) (node (node (lf 13825720464) (lf 837761895707918376) (lf 13825720464) (lf 13825720464)) (node (lf 1482931) (lf 9150611983537613340730) (lf 1482931) (lf 1482931)) (node (lf 136904298930391) (lf 1117024657037197418) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375405) (lf 1071978764487688286) (lf 3375405) (lf 3375405))) (node (node (lf 14563860617) (lf 1116985074618548264) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 8855473088855513284672) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 2885984291) (lf 1026915280154820652) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 954875279644983372) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 1130525565414785092) (lf 69826572574799) (lf 69826572574799)) (lf 7527028272577902870556))) (node (node (node (lf 11074084997) (lf 85769021243420) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 1026919679543509044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 1035951066443415642) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 891809487940616224) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940553) (lf 954855485617012776) (lf 14026940553) (lf 14026940553)) (node (lf 1098977826827436180) (lf 1026926274868215872) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745501) (lf 1130522262853320712) (lf 745501) (lf 745501)) (lf 3277113)) (node (node (lf 85232590957989897477251082) (lf 837764093523214380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 1008922871206674504) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 138001997414432) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 55528894341157) (lf 7527136372163099492404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8855464088253328293964) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 1130534362313244752) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 774704906270769180))) (node (node (node (lf 79791760605864921497911300) (lf 1080949679992946716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 8855301948771138011194) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 8456585306) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 936838889426518052) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 7896161319033439420456) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8486457142587358347328) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130525561656688652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211)) (node (node (lf 1946329101) (lf 954857684640268332) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 7114276936) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 137999715991588) (lf 62129454243913) (lf 62129454243913)) (lf 1035920280117379083)) (node (node (lf 125905692565637) (lf 1026919677798449204) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027697804) (lf 1035944469373599828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 7969885227341442498568) (lf 811059) (lf 811059)) (lf 837755299711893532))) (node (node (node (lf 95118293049477) (lf 6862999535715749363752) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766697) (lf 954865384040333370) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061472918) (lf 1080987064327864416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 8191327254005001420868) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 92366091010088) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575611) (lf 105560230543424) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179345) (lf 1130488178931875862) (lf 123710025179345) (lf 123710025179345)) (lf 3490145)) (node (node (lf 6375596055) (lf 8265105209906579554348) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1080990361923141704) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 1130517867491098672) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035944469373550603)) (node (node (lf 7046766629) (lf 8265096207105371308084) (lf 7046766629) (lf 7046766629)) (node (lf 14966989007) (lf 1035944469642133588) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 738667311682322444) (lf 1728691) (lf 1728691)) (lf 1008892084880998428)))) (node (node (node (node (lf 1089541) (lf 8486457122796149047324) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1116991671688183860) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 1008923972731666518) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121032793) (lf 7674728322658879438870) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288473613) (lf 7527136365566029725736) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 9150620990736868098106) (lf 1532083) (lf 1532083)) (node (lf 15101272277) (lf 1130480481410842632) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 14496743572) (lf 1116985075021316136) (lf 14496743572) (lf 14496743572)) (node (lf 5570650179) (lf 9150666030031676768320) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1130512368456482842) (lf 57731139018789) (lf 57731139018789)) (lf 3408241)) (node (node (lf 12013838499) (lf 1035922479409578028) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1008918473160212556) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332567638062) (lf 1130517868967493702) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 8412471988117571960860))) (node (node (node (lf 13221601413) (lf 8412724189696705167388) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1080962874132480052) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 123153758814298) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 972886377069330464) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 1026913080728682536) (lf 1812127763) (lf 1812127763)) (node (lf 1466519) (lf 1116998268757803072) (lf 1466519) (lf 1466519)) (node (lf 696397) (lf 1130534357481406472) (lf 696397) (lf 696397)) (lf 3473723)) (node (node (lf 102814874558611) (lf 837764097147093036) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 1080980466318344264) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012188368966) (lf 16442523680) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3219847)) (node (node (lf 99517145063587) (lf 8265006135112823734324) (lf 99517145063587) (lf 99517145063587)) (node (lf 5167996997) (lf 1035940072937799756) (lf 5167996997) (lf 5167996997)) (node (lf 1657386792259289136) (lf 1130534362850115672) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 7822230220953321111580))) (node (node (node (lf 92368641532036) (lf 6641602578033813061672) (lf 92368641532036) (lf 92368641532036)) (node (lf 1450033) (lf 1026922976333332538) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 891806191687614506) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 954855487093506088) (lf 10537312403) (lf 10537312403)) (node (lf 1414162721943142426) (lf 954868682575216704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269340830) (lf 1130485979774369812) (lf 123160269340830) (lf 123160269340830)) (lf 3244369)) (node (node (lf 10537353356) (lf 94565114118188) (lf 10537353356) (lf 10537353356)) (node (lf 98531217821735768226848774) (lf 1026943867054456904) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273269289) (lf 1130511270018580522) (lf 57731273269289) (lf 57731273269289)) (lf 1035922479140667403)) (node (node (lf 8412490009117514285188) (lf 1116991671688036404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465227) (lf 116556688998484) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 936823496263729160) (lf 2056437) (lf 2056437)) (lf 7822284264148849655836))) (node (node (node (lf 774704907479523460) (lf 7822230227550390878248) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030833297) (lf 963872583295090746) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603593) (lf 9150621013826612281444) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 909835983359918150) (lf 3195163) (lf 3195163))) (node (node (lf 1252017190627065862) (lf 8486511172588747358248) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105565935583390) (lf 8412724209487914467392) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062288) (lf 1130500273559961622) (lf 123709958062288) (lf 123709958062288)) (lf 3424613)) (node (node (lf 14966579355) (lf 1026915279752085548) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 136347495776328) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 1130534360165761072) (lf 16175177957) (lf 16175177957)) (lf 126450683035659)) (node (node (lf 57727649128457) (lf 8855392017465150701620) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 1080980466318524500) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 7674737324360576057356) (lf 2007253) (lf 2007253)) (lf 1080949679992668188))))))
set_option maxRecDepth 524288 in
private def p31600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1433f8677031a04d426381008eab05f44ad464f8ce61cf432841f78e7e19c20d7c1af03de219432781dd1ab207dc6e3464f835e07bc43285f10bbe0acc15a804103cb066c0ef41af8c5206bc0f2864f05fd07963ae81e51e4235b42f785e5012206140c0817d1b86344469580bf1e2636c472389668c9f06bc3aa88650c9e07a44c08315050626142a68dc692cf369c23c846312e91ebe3a28726835f06bc3aa88650c9e177c0f489a51b8e153c76141af858206ba1cec3c9076106be3d78629035e0bfa110c0bb017e26620d7c30112ee370c68887af0eaa0794432864f0c52079c1108d6d1e4e34ac05f81b9035e0c5c1ce8ecf1b6106be33a863f0c7a19cc31d865b017e019402581af003e003c0cb8d59008200f41028cf519ba32fc04d815100d506e602580fe835f0c0402586730cea18ec31f86b10c7a259c0f182cf037235640d7800e92cf0c0415482ce8373078c16781b91ab10e76695862907460c741ce893b1b4e259c09684011dbe1ed2793c04b0c5217c42ef8149002202ec0618cf5056a078c07f8d590ce60ab431d86b1059d25de688804b0f5e079443286290be2177c2678977095e34ac0a48f210022005c05d80c31ada33d408282b50ce6078c31d8d590d1a065c156802f037525de26484cf098a1ebc31485ef0bca36c4723847912ee12a4695814900320ed4436c3f309f91ebe2f785e5012202540c2818102fa370c6958d43099e13242578f111b62391c1d884790f5e25dc0af83c909f91d562f785e510ea21a41608755030a05f46e18d2b099e12bc4338db11c8e11e23aac6290eaa0bfa430cf0d074218dc2bb878f8e8e1c4e3a087128eab1e3c1608d110c521d540f288650be2177c180831510c2052400880170186077c67a82b51ab20ab442f48619a86052c695815f02ba02fc01d80b101fe025c041828d0ce6106c31d8db70d0a02ac0c5478f8c522184434878f028a21b2792c62905fd3c8e3148f1c9e4318a411241e59e3e350a0eec1dd0026079278fc1650c52059c0b48d2b1a223c7606481489e3709bc78cc08f0d423c5e39e86629e2b02b413786a10c76198c04783df07c23c2a789cd2b1a863c4478680630c5212bc4c18939042a1ec409a815f02ba19fc341803b010618fc32183b70cca1b6c1d2808f063602ac6cd83cf1b6d3c460a5814d029e33d466e8f0f807601fa786c3ed07d23c2e6d38e471b61219643285e50bbe188a391c19b03d9193632687229d4f131427e49a1816a258618a82fe92bf00e402f49578c0a18cc438cea70c41219631585ed0bbe14b42958f0b10e221944b085c7075e25644af8db1073e25541a284b312ad21964328dc690e3371c315855b0ada15cc78685c7134207a44384f0d808a18ac7868cbf1d663afc0f485c913413c360228dc70be2177c1c08da71d6a0c840f4819b03b6007407082b49e1717b42ef862b0a5a14ac0228dc712c63c3478588731d66080465f4f0b83d23c2a786c9631b8e18ac6db85c7072226b465f85b51d7e35fa785c9a31b8e18ac2ab89ad0b8e172475a82091b4e0e0465f4ee9802a006c0ed499d80723aca4ccc95b1a5525fe3a4864b8c961c2c29d496f83a238f24adc629029124b620084e490db04b4695464f85da26744b7899b0c0a18cc3a1864f0e6221b46df861f1b8d21b64ce860508f6188449681e910da15cc4ad496f9dd225fc4ca849d12dd26562f285df0c49252e31485ad012a0bfa496c99d05da265430589970b3218cc3a1864f0e6225fc2f885df0c4215742aa886d13323c244a582c9125a0ad407a896f896625ba784c62b05063c1e2e485cf1e0b0fe42d641a78c36043415082c4834b06940d385f89e0712847734edf9dbe025a780c5ff0c593bfe02e81229dfb181c2ad86209df7181431a46ab8e821aaa77cc0ed1deb180477a4ef78c1e0d642324ef5852e0ad2779c18505fd3bc60d0801c9ddf184c2fd849b0c493bb6077815c9dd717fc21c849501de1152774c98b096225fa773c5fb0c491cae39585da9dcb17ec30886228dd31d1437442e98c520b9c17482a504451ab639b86ac9dc70a1c04b4ee1802e006428c4edf80e6057a76ec5ed12bb178431648658aaa21940f4895c885f18c42db87430e8a1c72213c427012610ba432c56d0ade219276dc01100320d3a76cc2eb1daf06741114e4787f60ca41da4e3d8c020aca5dacbb51c7a15342b08bbc9c7b2f042a78bba976b2ee45db855517690e364658b950ad22e321bec37d1c7e0de4723437d871a0df471e4ddd9dae37741bc8dd69daf0ddc6ef837d1ba90bae31482ea86ef0e341bb8dd89dab1b4438c86789da70a6415941a1833e06842fc4ed187f60d9a767c3fd07693b362e38ecb880a025a764c5e70be611ca763c3df08293b1600c8325064e03ec15885f88c4f17ec3134ec38bca188c4d74ec18c522a9a75fc0b50412017a75ec35b08223aee36584778e7a1b72238c4770bd211c275cccb3095e32e275bc60103a214ca1d7c323075d3ad61fa84df86420da226ec4df012a1372759c0b700bd0ebe1e383f3075d3ac61fa83669d5f07640e3801c9d5b1ccc37ec7410df93aae2c4862c9d5317dc2f4817b02fa0b12753c7311d4b1d143a14ea3819e050a750c43b087a007274fc2690b7d3a7674e8485090e2ad274ecab1091e2b8a74dc269046d3a66205840f1761) (ReplayFast.packedGroup 6 0x347c7238d208d07331c6618cd70d063312797c04b014a07ec04786630cce18ec32086510cee014c794c00301fd191e323808e9e4f00dc02f4983800202244c18ccc8ceb02fc33a4f1f87e6025a4c1c25b00ca18a418a8d3105fe02741608165030a05f467f8d7b1a3222661f8814f0eb50226044803d035e000431581bd0cfa05940c2818102fa0c544c18899040a07a42e48f1f19f233fc68783091e4d3c7e79483f1062a1a340258f1f1a6234646ad8cab017e096c05186749e5b33940474f1f80961a3412b8f2d06123c7c48a822b0b6201fc6b5814b1d853cb60258d13194a02fc05286749e571cbc33b4f29862a35ec6e08d4b1e4f16c448acb211632166458b4899930606bc0cd803d03da245444c4f1f81520c2478d4f17861234da6a5c3091a79245618a862b0bda17942e4854b1c8e352c1848d2f1a8234e42d885751229352e45688b30b2222ba672c6770e5e199a4c1c1af007a07bc44c81ef00be230e0fd81fd197922663468d311a32356c67f8d7b04b6012c05f83f101fe19dc3208667011e028c02f8caa8c8f19ac13986470d4d22564328d2702ee33da432c16f02e6342a430c00706b91d762ba8d068d1b018c0328d16811318a4044896086370b3c07f86b10e7a19ca044c62b035e092c000809102ca06140c0817d0d1a019412d875d011207bc4c2831a8ebb351c67d8d151a5a354c05483f10eb6052c0a6807f00763392044c001035e1a3412d806502fa06040c28165012218ac12585ed0bbe02246988d1919fe35ec1f8826f195600cc041807f02961d6c0558d7707920f3c6ba85311ae215d42578c430a3e35f23adc04b10c909be02580250146014c04780ad9e2e1942044c001035e1a340cb817d030206140b280950c56092c1168089062a09ba044c089015202b431f8d3b073a34e2137c25b00ca09bc6898cf91a7a02fc02583f10c7e023c69c86671c8e190469b86770d1f118c082426f84b6019413786a10c76198c347821906121d6c4a9859b011d09be12d826e8d1b05f40c0818502ca356c68b8cfd1ad234bc12b80630d0702fc02583f1015219d604786438cce190433b80fe8c7f096c03283eb0aea260c10c86910c7e199404780a91a2612bc69e431b83e207d465541bd8c5202444b041bb9a96329c1ba8d4c835f18a401840018c5618a40d7875d0002092c018c1a3045100067938d431e3e1d746ac82c11a22012c44a80ff0ce618ec3288001040e32fc01280a300a500060d7822b00021d746ac823f1ada065c79382c11a22012c6a18f1f112a03fc339863b0d1a06ec33a863f0c7a01943218db7006206f40128eb3197d06f60de800f0a360c5c1d98db106360d446cd41bb803e00ec0dd82ad19e900c60cb8065079e0f246cd8db100620c6c0074643858234440258d431e3e225407f86770c82199c79381af000208fc6b680650c52101c055864306020bfc0c28dc309fa3c34277808f1202085444c46439a863c7c1608d110096225407f86730c761a1405588c31a56000417686830eba06bc11f8d6d1e4e21846cd803f0cf2190c36885f10bbe0acc0c8818b09ce13cc277814b029a36fc6e18cf508a2061427084dd08020ff407d83dd08b6369c6d88017063a07b429a8360918718a40be896705fe052c180818a912b02ec05f87551a5521862ef8d590c5617b41998531130a00c46a180ab1a22012c0328f1f0c5232fc02983870ca2230c44a88bb119222fc31d82150a0e198c430808e9e4f1d746ac80010d0607bc0fa8985197d1d763ae8165000206bc1208d6d00ca090c6bf8253030a370c78681811a22012c6a180a9011e199c320867702fa34ac789c0bf01fd3b7e0b780fe84df0c24137475d800206bc121867d8c522582000ccdd1a860274030867d1ada00040c2818102fa370c6888d2b02be053c05f804b1e1a3c7c3ae808f01fe19cc33a863b0c7e1a1433f818d026a04cc264821510b500060d78d4319ba08ac31482ff060200040a5814f12ce34aa000c09d1e3e01840c586850d0e18ec31f86730cba01ac00080030052008407f8cf5197e044c688467d99ba06bc75e8d43013a3c7c030822b0c5208f41148d59002e006c01587551a56053c035865b0c7619f476f82ff012a06140c083b51b8634446d880bf095e04d276fc7551ab206bc115830119ba00ac6a1809d1e3e0184695814f00d6197431f868703153af63158629049a1b6e128819d04511a0e0d7862901220bfc13d831484230edc72383cb0792369c6cd8db7009a0f8418c83710422370c1fe84e109ca139c22d8ebc84431cf4365421187c201340b9808f0cc6199c31d86410dba1b3c20884c706b506be0d78f211ada01946a18f1f044202440c2818102fa370c6888d2b1e1a3c4405f8211013a028c0558cdd197e36dc0198083076e0f241e78db11b3612bc18d8135074a1a0c38c86da842302fc02580650c521d74047820f04222a9c0998a870cfa132431d868503191d7605f804b0eb93b0e0328253061202a44cc49a18c522682110c2c10441269631482ff012e0c041ee89998316023c78b868492ef044c0ae42219a863c7c3148d1100960bfc1808315044203fc339863b0d0a25dc0c58099013a028c66e8cbf040e2616019805e92ef052c4b38d2b1e22053c0588cdc92cf18a40a24865817e023c3aec6630cca199c31d863f0c82)) (q (ReplayFast.packedGroup 6 0x3e1c4804653862222b211ac29305b5083e11a866f041d0b761da8d84856718a4114420f846a0acc1078d1b0c5206bc0f482dd127626ac177830f129d0b7668c8d1b0bbe1794315824b039a0c3c3118d2906062c347bf8b14846b0acc11a8f6d1a310ace107862905660b74329817d05fe09dc14181e9134e16947bb899e8ca7083c2ef85e50ca609dc14189a703d2188c694899f0aaa26a2329c20f056618a417f81851a4e060467b81651a26080c1038f65035e345465180011a2e1a341f8825b04dd0b7615985df0bda18ac31489ab04f209dc64c82ff02fa1aea159c2b30bbe17b4315866f1a360b7413c865305de326435dc20303d234a42968c910a9a321a329c66f05ba09dc13c81e90b4a245469542dd8cde346c15985df0bda18ac4d582ef129e0a0c4d3820303d234a4296899f0a9a265a159c629127609dc35d8a54841f18a41078ec105ba2a54159817d05fe0a0c0f48aa3153616947bb42b385ba083c2ef85f10bda18ac31482031a2a0acc296865313612a5616e820f0cde1aec1018f7c8d77177c2f885e50c52080c159862313620b2455242dd9ed619bc16e4653836e2a5216ec20f1ed618a468d8d19061e0c0c52a42358c5205f44b0420f8bbe17c431482dd0d761d1434b86531f0a3c3c0be82b505fe07a4784862902fa05140a581e905fe3da478786710bbe17b43158203040e0a0c14081630a5a169403480011f163de410781b718f61654641420f99f608d46968ca7009605a4032820f014626927c5ca43190e3e260db823a9f0b3e1462b84b3096e300c776885a9f0b08ac3298f211a2e083c3468f85045a08c468c8cc50162344c1608cf71e96012c1038ca301460094137805307ba194404b873d030a19cc69384d102053e1e30684cb0c693e163298d150c523e1417f81e904063c2678485a501113e160f482fb0406252c04446538ca63e0e3378d1a8d6336141f58d8e85bb0b74329c2ed0ca61ac41778f7d0406177c2f2830f03d22c543118d291636156c55d4f7f8a9e2c6a7bec5df0be217b42f2862b1a2a0acc0f486231a5214b47be8a311472153c5204f7d836e0c4458646b18d620bb41018d19061e0c0c58e46b18bbe17c42f6862b1a2a38f452181b70a5a321a329c67105da194a337c6710ca717c42f282c485bb177c2f885e505b60b7414a8293041e194c52182b5056619bc7878671058919be68d820519463df47b282030111194e329866f1ef21ac46514f33845a3452358cd131e6605940c08cf7009603fc339873d0d620b3c18482071a313cce31482ff1e47081c18a466f8456346c6568f23199e19c46808d3302d23dfc675804b01fe19cc39e866f1f0600bc1028d489e4708c41178d49041235ba329cf331a3634cc05186528ce305ec79146539f02012411580530ca61cfc3388f83199e08c41178d49040635ba7c1c6291efe33ac06d814b028a051c048801100fd3dfe3148f7e9f0318a40108023199e33ac7bfc0c302b2051a799c04900ca18a47bc8f7d05fe02540b28181030a33dc6938d13014603fc33986790e7a1c643288669011e0fb41f483e31e6634827bec04906020c5468980a3059e1ae437a865900a600941018d149ef318a40be8f7905fd3dee03481629ef33c3c2ef85f1062a0a0c15a81e9147e169451c8f778b2a00027b4c17d0c52097c0448f6905fd3dd61e780828e871d143a18efa90cf097c43380889ee3345c2ba8d20934302444d0486784be18a443389609d733ae46514d4b930e133c4bc49538b9e16a2433cf6d04be17942f78095030206142d683150a9211e44a98d4b1ee221d443484cf10cd3dce05f8f529ee307f41848d4092a7254c4318947128a133c0fe8dc09edf0fe404b4f6d84be3dae04483151ec93da60f48f090b493d9e0258d691ac21e9c0bb868e9ecb07a44a54f63809632a46b58d6107020162787c0c30ea9338e0488f0e9983338c7b18cc1029a33127b1c155029e3382671cce31a2605446634f618b4a16b42d783dd0c8d3d7e69c81691a0d3d2e7a58cf702ce33e2664c1651a5e059c0b48d171e4633f2119c2331992332a799cf3307913d766b18e471ac13d6e010806c9eb303fc67e4233846608bc6a24f578d123d5639786549ea7012c672c08f19ca04127a8c7450d753d3e19183da8793391c1d88cd10792367a7a6c0a9014a329248acb15122a165458e4f4b82d205bc6894cc9845a332232ec73f0cb93c6678c82709e933a9437d4f478a461ebe2ed87af0df53d1601e807e9e6b100479a4f438cc61cf432d4f41806601fa79fc6291542164454d4161806600d40b0439d87e60e72324c3eb07de3672320c6d3011e1924336463b811e198c333863b0c821944367886190c2015a79ec08f06ba199c79dc72f0d9d3ce618e846306c13cde00b82289e6b11b42724f338042014a4c1c3eb07de22666ba8e471ae51a0e2ba831d095e0eaa31fce471b4502260448ebd1e42000431f868319951e9e05d80bf0eaa345a341cd5b013e018412b8629062a34bc17f82c102ca06140be8cfd1ad2226468b463f8002022475e862900ca096c4c1831505fe0b040b2818502fa057c341822f1e660fc404f822f0c7e33e467b83090f4d3cce69e8d271a961e9e0a787a68c7f012c12d8065011e199c320867701fe18fc05f8d268c7f012c07f8103001202fc231863f1e63) (ReplayFast.packedGroup 6 0x1cf439786630d4a023c7cf8f9d07ce333c1ce8d848cb3024402480591f46014c1c08d91003e3dd46684273812a16b42a487a90b5e06bc0278d691ad606140c181ff1fb2357467e8f9d1f763d8a138c62b0b9e02542d685490f5216bc7d581af0d1a05940248659049a0e741388d691ad635846b1818503fe0f9c7ec8f1884e318ac2e781af0cb209341ce80950b5a15243d485af1f561a340b2804904a61a8c0c2827104e60c1c68f8d2107ce191a351c0950b5a15247d581af0d1a05940248fd31b4636b41f38f1884e7094c31585cf035e1964126839d012a16b42a485af1f561a340b280490c520c4c138830705ae191c1398a5114aa1a9435183a10e5e1cfc6d78d9d0caa1a440ff8381042e001402b4659812a16b42d781af1f5618a443383131fb209c418381e910c607fc69488611ad509c604a85ad0a9201246c68d8303fe0e0413886a700b21bd432c4861860e0b5c49a47a9835e3eac04a862b10c20f8c1f883e907da3cc47868f5d0b5a15242e78d9d1b4a0e741d783c902be09346c8814f045e0e2c3d448618b5e3eac0d7868d02ca012443080891fb207ec7ea48619f5606bc346816500923f4c4308fd51fb33ebc12a8d5c9ed7023c78c86630e7a1a847ce8d5d045a3522430c5ef012a16b42a485e5098a060423c8fd3035e3dac18a886104a633f46b084630612228a430cfab035e1a340b28049011e198c333873d0e5e19443678f2f10c13f5e0d78d6b04a63f5604786630e7a1a8418482749fa7013c4614fd189de0e4420b4f3187d20fb47984fcf814a029c69885c31a753f361bd84169f970b5c540463f8c7e36b27cccf991b2d3f1e3148fc71a653f262ba8a869f8f34e416b8575095e2a1a7c8c3eb07de3e427e2c1851a651ca63a087290bb53f0e11582169f831cbc33b8f129f7f00940294fbd85ae0bca7ddcf550d493d6e05f80630d0204ca31ccfab1a3602fc03180a302ca025402480550ca21cf431c8673001e040418b845b076a361418e83671b05118607e8fab030e3d6c6c384611b020dd41c48d831b1211a427b84dc9eb70dec1c78fbd1b0611a46c444619f56346c05f806301fa061c0518165012a02440248461020219cc39e865b0d0a3eec0c684e708520edc1e78f5b199d3eee048814d029e33ac667803b079e0202230c09508b6137427b8d8908c23eec6c14fbd812a0dec1c38d831b023eee19083668d031a0433f872f0e7e19dc34381011f7306347dbc45b09ce13727dac02503ea014a7d9c5350b593ec62d68d7e8fd31fa468c47798bca17bc032806100ce34bc6658d631eba391c1ce846308f213f46b284ef0ef13ebe12c82531add3eb6277846314f53eae0be866e9f5302541f383eb1b46370c7d3c5490b593e962ba8dac9f470124013838b00a93e8612e8d6c9f3f06bc31585af0b9215246b08d731a6e360c12c80a51f3b0c1c13a41bb812a01240278d4f1c8e0ed46a683170646118c0dd835a9f3715246a681f91b493e661ba835c9f2f14d40f64861812a01242d685490a6a3414687838110c13e5627784169f270fc47864f919a72391c69b4f8f8e321b027c6c30104560a227c5cf131e561a027c2cf851a55089e0ce82269f0b0b5c6b64f83876a35d27bfc66d06be1b4e36286d29efb18a411f82249ef33d0c0474477811e105c23b86629eef356c16b8d6e9edb02c414442278c5208f41134f6980823d960cd81da9e8b0b5c0994ec18092026c7604f0981220a22760c06b00aa33867aa865e99bf0b5c10b4c998c52083a648c065042d31ee2d185ed0bca18ac63d4c878c520a2404880b1028a256e4ad80c302c531ee2a583f50b8d2c3606b8aa5809e2a6e33885f10bca046c78782c48d7b1d0435e4a958092028c0b4818b01fe126e7958688841f05f417f40d781ae346410781fd1a51035e06b8ce1041e07bc24d89b1806a02d402f449b8936328a4d5c45b09ba349a24dc49b1a5123ae0108025198a1fa668a86258162090c144449b8402083a06bc0d3041e23ac16382cb0c4a057424d831516361fa425080d715b1126e069820f11d60b2c312815d055a34544d5849b0946137469389011982216c41b84c9108526ae0ae88591982240605882431e89189606985df0bca17bc22a86251802035c0ae885891d7034c2f885df056a17bc4758a411202115469289fd091a276a480c20f11d6290416689c51486286c480847b0c0a0c444ed82ed0ae621c477d49018992133c5138499141923ae50d8a430bbe1794312849b0946283426e84cf1a4d226e2ef85f105691d661bd80ad811e02b402a473585da0c4235dc5c30b51194e2588a2686371cdc39a42db8cd6023a14acd1b0ce23402107c629041e226c48c829505da0bbc32942958c52083c44d85df0be23e0c14a8d131e1e1aec15a874711161d0414986bd05b50a567c1820f052a18a444d85df0be21aec3a387410d7a0c6c06982b5046a222a18dc31b041e23dc48c87590ce2043467088eb022a133c2588d271202265e272894f87ee14023acccf71e1e337a3a6c6ef0df21d32372c7410dc90a567c18629052a0c0417f831b841e23dc48c817d030a253c693429582d2083c35d87470e821af4314820f11361d6416d829505260c6a35dc8f712321aec48b8efb098a253e26484cf120223ac49dc49909f51aee48c85df0bca189424d84a311d6))) (q (q (ReplayFast.packedGroup 6 0x34bc0a68ce69f7f24046a2802500a93eee1bd80549f630edc2084fa3832e3f0a7d0c04902013e6617685f10bca042c1624f97809207bc1018fbf1aad0656024808f0cd21c6436086670e5e1b3c332873f0d22198c39e8651004e0dd418c835d00ae14d40f781ed032a085c7c6cf8d05e5297e0248013003e297a7c1c4631a0d3dfe0d78fab1ec72c347aacf711a553cc66698cdd095e3c562ba83aa9e1b3eac0d78d1702ca01240c18ec39e2633f2590c2591f412c76333872f0d9e198c39e8651062e006c024802706ea015c1ae81ef1f2d297e02b81ef03d924d668e802706ea015231dc2dd06ae06bc7d5816500920fbc1f683e10c9234ac6b680011b8636dc1ce8d8f0306337416b8d431a22053c7ad42dd84e206bc7d58165012a01242ef85ed0c5618a42d485c305ba0fb41f383e11b6635946918db51b5206140c1838107620ed469d8d871a120c8c16b852b1b260f6c7ad8a5f0296147c4808d5085bb09c404a85a90b8616bc2d685351f5606bc346816500920b7431d8d6b1b6a09641bd808f0f52199c209872f076e1b3c1d8835d063a36ba31dc2dd012a16b429a8fab035e01241c0863b126a0d7418b831d076a34e249ac68d02ca1b3c3978667011e196612c8d2e8c77012404a8165035e3eac34685ad0a6a0b741c087a90b5216bc49a863b082e139c32c86cf0da21cbc38c86670cf2023c12c8d171ad2060c26e8cfd14ff116c49bc0bf02011966024835f06ba116c18e84dd0cb118ee49a838105ba09c404a85a90b8616b429a8fab035e1a340b280491b663594691818305ae0964684863b03f23d6c6a8814b029e240466a4935809202540b281af1f561a342d6853505ba0e043d482710b52170c2d78f951aca0964100863a8f531b7c371872f0d8a1b3c336835d011e0c5c18e8259076a358a327c68d1a2e348c12c847789de11da16ec271012a16a42e185ad0a6a0d5c7d581af0d1a05942f286290bde0b745868d1b1a2e34a46918181030a0e0468984fd08f233dc693820109de118c31d821514f50b7613880950b52170c2d6853502ca0b746c68db5030206141bd8d0f0f52370216ec2dd0c7234cc1c081650092060467c8201017e118c02c864f020118e67e28d3c85bb0e0413880950b52170c2d785ad0a6a059402482dd098a06141398d87017e18e41ae86cb0da21cf438c86dd0cf2105c7db81008c73001c006863885bb0e0404a85ad0a6a012416e820100b2194439e86cb06ba0c7432c42dd870209c404a85a90b8616bc2d6853502ca012416e8181126a1ea605f87a885bb02546c384ef082e1b7c39786cf06ba0c5c18e82dc926b09c404a85a90b8616bc0248d0909de080420b80591eaa1b7a3d4c049126909c67d58165012a01241388d190f5235bc0c08185011233fc6bd85ad1f4e02fc29a8d7d1ae60e041f6893588c6040476a835e8f5306bc1388d5b1f56346404a862b0c520b5c3d489831afe16a47d385cf1afa35cc1c083e71aea0e74698815f199a1f360a787cc8f5306bc1388d5b1f56346416b80950c521ea46b98e471aea3e9c6bf89158aea12ac54348c384b20b5c005800d02720e8c10e47a99f5606bc34682711ab609640b28049011e199c39786cf012a35f41c087a906ba0c5c18e8f828f53025429a85371f611a9e231862f14fd1a8e0ff83810c7509c63538255012a1a8c2d4862b0b9e16b42a4853504e23eac0d7868d02ca18a46898d2f1a8234dc16b81ff070218ec1f38d39073a0934663822f126d18ee024863a8d4f1a8c04a85ad0a9214d41388fab035e1a340b280491f8a34bc6998d411a6e34f4129818107020fb467c808f08c63dfa351c271011234cc35381af01123f641388fab0d1a059402486291a863e4404786671a2634bc189872f05ae296c52a86cf0aea1a8a353c27101120c0c69946a39f22025402485991a72391c1da8d37062e0c8c1ae83751a69196604a80491b5a391c1da8da3062e0c8c7cc46479c8e36b22dac4631ea5164e0d78d5d1f561a3404a8049004a065c0078219062e15d416e4271861209c404a85a901120c4c32385b5035e3f647d5868d02ca012431586290cb2164c6958d6d1f0a21845288a55049a07ec78d8f15074236dc1ce8db08b273eac0d7868d02ca01242c946599f5606bc34681650092363c2c9c59303f63c6a2c9c5930b2e2c722dac0950b5216d46c785b11b1916d61338269012a16a40d78fab0c5216d452a88ad1f0a07a448a45b584d208ac04a85a9035e3eac0b28091009218a432c8a5114b616446958d6d1e2208bc66e8dc70b6a36dc761839d074236c232cc0950b523eac0d78f85042616c46b54647812a09c42d48089062606bc7d586290c8e0c245908af914ae2c641098d6d1a2e35743178131025a35a40c18a9519f9191e0d7809504e216a40448fd906263eac0b2804906121a3431486471642295c58c859b1f0a363a138c62b04e21722324c6491b4e0f9c6d842739b16060c68042718f523eac0d7868d02ca0254024862b0b5a15242e78271045609cc129822f0d4606146e08fd319ae19641ce86511b5a1cf47d486a58cc6023a351c04f118609c4139822f045618ac2e780950b5a15242d78fab035e1a340b280490d4619646d28fd719b60f9c1ce8dae8d4709c4139822f04a618ac2e780950b5a16bc7d581af0d1a059402486510caa) (ReplayFast.packedGroup 6 0x338c7d581af0d1a0594024808f0cce1cbc33b86650e7e1b5c095826f19f234e478a810108b633ca137ce4702963eac0d7868d02ca012404786670e5e19dc332873f0dae198c39e8651025609c40a78cfb1f42116c6798f1519a624041378d4e99e7025418b836699d7052c09482711f5606bc34681651a6e34140a78cd1120209bc6a64ce382963eac0d7868d02ca34bc67e814f199624041378d4484e719a438c86f30cca1cfc36b86910cfe1a340b28095012209cc09b81350016338c16b8d831b1e391c78a8d8499c719a438c86f30cca1cfc36b8d5d1eba34bc6b48d6d074a18bc1db84d709ce13bc2148d6484e70594048814b04e61a0c6718d831a66391c0a6814f1b0a33ac667857500760ea41db808099c718a416b82dd151a2a1c723862f1f491a0e6a18d8f1e220b5c11581390012085a139cd5d1a5e35a46b6862f09ae06241888afc825704a40b28095025606140c184b70eba09cc67186811c8e3e9c35882d719da1a4c3414ced9a220fac683469380923d6a340c183030a04a47d581af0d1a05940248d371a0a1a4c05f868099c706bc6b08fa70ca91d763ae825904b6360c7d38d8e8ebb06bc6ae8d611f4e2c82139c4b70256060c0c281291f5606bc3468165012a012404786650e7e19fc34886931c8e3e9c54c82730266002405f821d0eba3442139c12b096e2a64333872f0cee198c39e8685030a13140b2813105ae09ca54cc6670e5e19dc78646939a0a35846c180bf1e891a0e7c88d428cab3d741f58d6c8c7b052c09482711f5606bc3468095009216b42d48fa70b86369469b8d611b3e0e440a782dd19a21a4c480872f1f3618f217acb211fb90b760a58d37029a053c6768cd11202338c7d18d4c830f3eac0d7868d02ca012404786670e5e19dc761412b825209c47d581af0d1a059402482dd0c8e0bd40c3863b0002096c04786670e5e19dc09581bb9e26342a095c12b035e04a416e8fab05ea061c31d800104b609c4323868d02ca12bc0dd8e471a721d6c68341bb82523eac0d7868d02ca34dc3ad8d0482573eac0d7868d04e204a4323816500920b7417a81870c76000412d808f0cca1cfc348814b025a04ac3418da2825704b40a58fab035e1a3413881290c8e059402482dd05ea061c31d800104b6023c333872f0cee1b3c332873f0d2212bc0958e471a72341c0a6814f19de334c4808ce3045606ea095c4af025604b40b280950c5234dc6828d9d1f42053c1e484c7099e101c27e8a928c7709c40948647012a01242d48fa70c76170c6d286df1b3e080439783910c7b195402c42f584e204a432381af05ba3eac3468165009206042c982d704b2023c31e86630cca1cf439f86dd0cfe1a4431d81330006002410b821d04560bd46d18dc31c8e3e9217acfab035e1a340b28049011e19ac37a871b0cd21c6436086630e7a194409482710122177c2f6862b0c5212bc785862f05ea0c04144828f03de080c7cb85af00ae14b42d085511531191e04a8b1d1f26368c7d48646963b16a47d385c31b460f8c6cf463d829606bc09482dd0302164c12c82d71f561a340b28049011e198c33286690e7a1cfc38c86dd0d221b0431d863d1b46370c341cd3d1c8e05340a78dad19e6335c2ba8ce30456086a31ec59304b20b5c2578f0b0c5e0bd41828d371c8e3f1a31dc12904e202542d48fa70b5e170c6d18d371b4a3f446cf45939b06362c72384af1b090b767ae84af1ad104a67d581af0d1a059402482dd0c7604a46958d171faa096c04741299f320b740d786290252164c543863d030a35746c78fdb0aea361231ec1290c52164c5438a8d0d060b741ab8fab0bda17940c380010b32152c542459382521a0c7cc81650092164c31e81851f8a3d6c680463d8d0618ec16e8fab035e1a340b28049030e000458e808f04b63ee405f8cfc8b271a0c31d82dd0256164c0c28fb90c7904a609486831f3218ec16e8fab035e1a340b280491a06343c0478fdf06ae17942f78479030e3ed40004d0f8d063eac0d7868d02ca012433186650e7a1cfc328867f026a000c05f80550702343a681c1290d063e6431d82dd1f5606bc3468165009204c4681808f1f723f7e0c28fdd9aba096c6c74fb9835e3eac0b280950092061c000825b19fa35a423184af1f42358c33c83b50e320c5c19186d106b60dd46af4d039f32059433186670e7a1cbc3428677163a13140c282739f8a09cc7dc8fa0963b199c397867702ca012478986830c76025468584af1a0e0ed458e83231a051a0e7cc863b05ba3eac0d7868d02ca012407e818104e635746c7825b011e199439f86d71fb61a0c6c24fdb9f5606bc346863b02ca01247cc82dd1b1e357412d808f012a3f5e1da8b1d06463602094c12d0252164c0c282dd0b2600040c08357035e17942f784790c7a3ed612d8cfd1ad2118c608859d182918f62c9818104e2052c7cc863b1f5606bc34681650092023c33186670e7a1cbc32886770c7a053c67d8fa108c6335c4808d5304df07d41374cfb8092330c4808fb519f518f60b280490c721a3c67c459382963e6431d82dd04e23eac0d7868d02ca01246ae8d8f1a66096c0a6814f011e33ac66786651202338c39f8d49045618f4348859283773eac0d7868d042e086c0cb8d591aa615d40dd4fd58c760b747d580951efe0ed458e83231a393f4e1db83b09f87)) (q (ReplayFast.packedGroup 6 0x1394270845b1f9e3f341ad4fcf86fe0dec6d584f71b513f3633f8063001612dc0994d0f955609647e684ab04e60fdc6d4837b00c605c4024808f0cce1cbc36786630e7a19447e78d0f19d53f3e024863c9f9b2aac12c806302e2012404786630e7a1b7413981291f9e36c420285a9188613842d78da909ce3f327e7caab04b2018c0b88049011e199c39786cf0cca1cfc348867f0cc61cf436e865105ae09cc09488c31f8e0dec6718fa106b614d41db839f077a116c52f821b09ca08ac0498405010633727e3c12900923f1427284e108b60d6c1b0837f0a6a16b46db84f71b7d3f161fb84051b6d3e86024837b06b63edc2084aab82e209cc03186291f420ff41da801b155608a47dac129072e3d741f783e11ada340c6b24aab87fa0ed400d8629045204a41fe84e109ce0ed4191831707620edc1cb80491eba357c55583750d961b3c39e872f0dba199c208808f1aca340c5904fa184e633b47d08fb50cab0fbc0d786549f733eac6ba4fb59f4209740b8827300c604a4024808f0cce1cbc3678677035e358c7d98d611e6a100453f8cfc9f6706bc18e8fb3155704a402484e509c2116c1ad837f06f62aaa7d9c1af07ee359467185371ad529fe53f84e49f6301240818cfe9f57100427284e1012e11a47d4c0b90a013e8e1fb84e49f4309cc6768f7e9f370fdc27b84e09eff06bc6b64ced82e2018c0948049080a138427381af1f4e16a46b08d970b5e33b46b586cb0d9e0e0439e872f0dba199c20b808f04aa061a6cbcd67035e35826b3c3e7025533ee31585a90d06173a676c129080a139422d804902560c747d983609557359427b8d66895311a4280427399f612a46768e471b463e6c139821d1b163dfc532cdc304b60fbc0318049011e199c3978677058206ea10ec27300c605c416b821c84e7026c0538272843b370c12d8e471b460fbc024808f0cc61cf432d821d1af629945518db3073a0fcc6c78cd6954718ac31484070b66172c5558599154529963518dc0843b391c6cb8dc31b460fbc12d8049011e198c39e86670e5e1b3c332873f0d221b740948f0d1b66087467585371b81087612d8317001a0ecc10e83b714ca16442094f9b895206bc6b44d979c8e368c1ba837b1b2e0ebc6d94f7f82ce34f26c7c22f1efd167e6c785b31f16167a7cccf131a113e2e024837b1f16163c7cc4f8b86f601247c54f99882e104c26383b706b60c5c1d94f918b1e2e027c5cceb06be0c5c2638fb107653dfe7e98d4c9eb73c3469d4f4586463c4605883da9e1b0fcc761c0b9012d363e024837b099e13241ad8411062e0edc1d94d4f8002363a532c62914c93536010806e9543028c69c45a18cd61bd438d8db104b63e4c16b862f07ea36746d88aa10b5e1684687c5371b5d2a863148aa70bda1794555858f0a962a82549cda90c5213f469c84ef152533ee09484a919da391c1ff83b1076a368c1db83170646365c1ba8cfb1b66340e1ff86938d2616a267dc3e1014e16a42d685af0a6a104c75d8cea99e702941f386a299db12a42558dac99c70f7c024831d19c533ae0248ce386f60d72669c6dd0825310e09483f90b52170c34180971aea358c176862b0c5202cc69c83131533334c12688f7845e2182349c69307611a0e3158629044a08a404b819d0d051e9e1f180a700920dec20b84c706bd1a9e1298f2e8d27108c04b41bd816206f2341c0b304a11a061ff83b4825706bc6b14129812a3eac09480a50136029c0958d19198a348c1ce86bb1efd191e22d81008c7316a47d38d730b86367a230cdc308c63442139ccd7073a36ca138c6290d4d09be66e839d1b6d061e6ad85c31ac904ae09480a70136029405181af0bbe17b42f2862b1a6234bc6638d3b073a34e40958d430aea061c1768639095e2d5c02888f704063504311852d18aa159c62141878252028c04d8cc7014e34ec1ce81af1a5e04ac6a185f10bca3f1c69e8183058904ae09480a3012a3f3c2d441299f560254094812b1a3e391c7d38f7e82cb0b5c09c412b825604a47d581af0d1a059404a80490c5209bc0c281830eba09cc0c386811c8e09c4230867f0e7e19940478ced0d620b5c5468a870d26166c6a14461826a04dc05f82d71a0109c604a8129030a1d747d581af0d1a059402486551532023a0c3c27304de060c0c2812b02523eac0d7868d02ca0254024818704e20b747238ced0d6202fc16b8f8b02710b766d38d370c920f940a783c884e3052c0c38273012a04a413781850eba060c09582711f5606bc34681650122012404786630cca1cf439f86510cfe1a4436b868305ba391c31d80bf02720b5c6998d8508c23c5431ec00700a918ee6808d0711863c5216ecd8305ae0b720c3c273012a04a413781850eba060c0d78655030d09ce04a812904de06143ae81af1f4e35843408d8305ae18f2137c12b02523eac0d7868d02ca0254024863b04de1d740c0800104b633f43d382731f1604d2139c1af04de18ec04a81290eba000412d8d2f030233f413881650092052c0a78ccb1202351401281f500a6194439e86731e2509be31d82710252191c0958fab035e1a340b28049011e199439f867f0dae09cc0c0800104de04d400580bf1a0a33f47238cf284df3eac0d7868d02ca012404786650e7e1b5c095827119c633ac723826f001602fc679cf151a0d09be6758e4704e2) (ReplayFast.packedGroup 6 0x1c6ae812b1ad609cc1de82010996332c7dcc8fb04f2020a32cc6591a653e866c582591ad13e5e3148a81187e30e410a82f11ab90846333872f0d9e199439f867f19c633ac1088d849ee718a40948f1105fd3cfe6a78f119dc616a26d0cd2f1b2313bc0c842dd87ba04a42708007024e19246cf839d075e13dc0af8d9105ba36841c487f49d77230c6cac1371b27130c1d24d0f8b221b7420b4aab8e7e1b5a553c13900060152551c57507760ea2535cf15074a35741de8f7d199d2586332873f0d2219fc0b880631e163dfc46186650e7e1b5c33f817107ba024c00380631e163dfc1d282d7076e0ee41de81371b3633740a58953807e0202254c2d714b90e9e20384fd000e18a46e18d431efe13bc7e5427380921994333873f0e5e19fc367835b042305c4003806300160c7409c82d70255001e0948273000e026405180a71a7604b61fb8096800f04a431484a912c212a40d78007025a08446c18d6f1c8e3e9c7ec86b1074d12a6535800704e604a409684e109ca013c4a982c1095213dc09144a98952367a4a9c25f025a001c5358639025229fc10886b112a519f6094867c94d7084409682730252139427080070cda353c1f281af080e116c0318a6b05822a74536c50108d23584682825b1ee529ae108812d04e604a427284e1000e19b46a783e512a71d741d3466d8bca17bc7d38d830582126423a43a7800e09cc094812d09ca116c10880630092360c79a8d01017e05bc672412f8c56254a003c273025204b4272845b09c208440318049074e04bc5358d4f01120fbc6b7866d1a66095c1bf8167011e198c333873d0e5e19443678055000e0d6a535c35704e604a427084e50422018c2f2862b0bde16a42d68a710a6a173c68184f7153a11d41608d6f1f5e36346798d84927f0c5c18e83b51b5119b66c384f71b1104be1d38273025204b427084e709ca116c108806300920f841bd81af0da2353c0448d5d1ade096c2d984170dbe1b8c39786c50d9e19b41af808f025e2a8a1d3c35704e604a409684e109ca084403180490bca17bc53f893f14d6353c3248a7104b62a7404783a71b0a29b46d443a78aea0e9a54ec12702ce3d2c1608d32874f0c7422d81290092198c33286670e7a1cfc39786510dae1b3c1d3835b06c20edc1c083750a6a3e5c0f680130036025c05c85011b2612441a74a71835e138427285e50bde35946ae8a6d89ee0b0423a4a6b8b52170c530c4990a0124fe0948273025a138453f81af09ce139422d821100c601241f0837b0da2353c49f8d851ac6096c69c82c102ce3dcc683493f8422012409682730252139422d84e109ce0dec3688d4f07c2018c314831d06b61b2c367873d0e5e1b743338411077a0e7c49f808f025e298249fc1af04b6332c05880968da30f842d485ad0b5e19e629a835f1d76105a098c5af0c522a9c2ca86d0825b08441398401025a360c2028d4f07ba018c0248d3702ce06bc1608d6102623412096c21104e60fdc0968d87080a353c1ee8063009234ec0b381af05823594684813184b619d2096c21104e610146a7867904b60ff41ee8063024e01240968d8505823d2c33a8d06825b04b41088273080a353c33c837b127d04b613983fd042204a4314812d026229ac6c282ff05820c0469c8a951a0d29ae1ee8063042209cc2028d4f0cf2096c024812f011e199c39786cf0cc61cf436e837b063a338c1ad845b09ba139c20b85951f2124fe314857514c11b463148f3f153919e613983fd07ba024c1088129009218a40d78d631aba0c7417f82c1060234bc6648cfd017e2a5407f814b029e3f0c3398679199600ec39e871901021b7436883b71f4109be5368a710b3229aa108c2730252084404c80a704de025c3e6c3f70802367a137c211013204a404b827307fa09ba1d0cd2f1efa331a1ccccd51efa3592137c211014e026c05282730c520fdc7e28da91aee33547be8d6505ae15d453080a7070236d2108c273025218ac3148aab041a0b5c1cc83971c8e0ff41d884e10742084453f8d7304de0f247ed8fdf00d208bc785859b049a24fa137c62b080e0f944a98f0a84230e84139812907320ff455582d704b218ac1f783e1042229fc6818952842309cc1fe83b5064604a41d88063024e18a46cd821104de0dd46a1815f0f990e86139812907320ff427084e709ca116c1da8323062e0ec41db8e47155609640b880630092023c33186670e7a1cbc32d86dd0d9e0e846c8802714fe35cc68783c9045e01ba687c387082129fe1da8323076218ac7868f11012d0e860248fa106b60dfc1ba8d9509ee364a1ccc17104e604a40248a7f07ba1394270845b09ce343c1cc8d9d1e6a341c05f81010ce61cf43428d3903220c1c7dc439984e62aac53f8d0f02520f7427082d70c520fac1ef8399074229b47ed8db70842025a7edc63904be3f6a7efc2ed0c5235cc69b83131fbb0c1c52a4fdb8c5616a47cfc41f0b9d343e1ab83e707c219246218da894ff2aac12c817104e6018c0948049011e199c39786771a1e12ac6ce8f35080229fc6834da5825213842738fa70b5216b47ea8d731b4a07fc7cf4fd182523f34272845b009224dc7e84fd584be18e47d385a90b5e105c1c88da49fa3369c79a8d109f9b10042028da69a1f2aac12c806302e2012404786670e5e1b3c332873f05ae09cc09484ab1a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x304410a8f52825701640d7800700c604a4024812b030e0bd404786650cce1cfc39786d70d9e0e9c0dd8165043a138453f8ceb1f9e0c746c88fc68377018c02481af00b204ac0c382f5011e001c094862903760ebe16b8a8d0c5e025c05c8db6830f097c02485a90b5a1aec0c385351b0e24fc6da825907023cf2095c059035e018c024812b032a0bd404783af1b0e0fdc6c543af8cca1cfc36b8059032a06bc00380631d7608741fb83fd1f8a36446d44195880a0fe46d9412b80b206bc00380630252012409582f5011e199439f86d7032a0e9e6ae8d871a9e3c346c88d84832b018c024808f0cca1cfc36b867f01260164003862903760b5c5468195027204dc3178d9b001636dc1d78d930b4106ee33487190de6199439f86d700b206bc003806302523dfc6b2862f1e1a135c6b1831d09760e92095c06307fe0fe46d48d871aca0c7412c82d7011e199439f867f0dae365202cca6b00b2101c0d78063025204ac17682c108ee0e9c336800103761394270845b14d906ee03180491ad206ec12d8f2c8cdb04a47d38da309ca19b42704477825604a402c800700c601241bd8673074e3dcc0008a6504b6138404784e70cc61cf45ab8d0f16b90e9e09581290c520b0417f830105da01640d789611e7d04ae02c806302520124095875d011e198c333873d0e5e1a8436e8677074e11dc3d48d8b1f56360a3d4c1af000e04a4314863d09ca3f4453f86d105ae2a1c2ba8fab1b391b4622d80491ac211b449b8cfc8c7b18a46d18d691b86391c16b8fc91b5911de7d38da51b450e9e031804900b204ac3ae808f0cca1cfc36b86630e7a1b740d7800708ee0e9c551447780b23e9c7ea84ef1a6d04ae02c81af000e018c094804906f604ac23b82f5011e199439f86d702ca35746a78d9114fe36120b2c6670e5e1b3c332873f0dae19fc0d7800700c604a4024821d09ca116c53f835b19d6002c0b2421d800e018c6e18d69043a36446d6447786f606bc25484771b1512a61bd812900921394270845b09ce1b4223bc0070c5212a46b4412b80b206bc0038063009204ac17a808f0cca1cfc36b83a71aba353c6c88fd71b090e9e33487190de613140d780070c523e341d3412b86f601640d7800700c601242d485af025634cc262820108ed04ae02c85ad0a6a16a42d781af06f6001c03180490c5204ac2548d2e82571ea47ca4059835e018c09480490c5204ac17682ff153a0c0416080590c7a00044b08fb904b6023c333872f0cee06ec2008da19e2634120ddc0490375258603180491b42096c04786630cce1cf439786850cee3c4c4b04da18092368467e8fc10d1118f602484050806368c6828d3709de3c4c24d819080b304ac094862905820bfc18082ed153a06bc003806300920dec02c80010c7a354c1fe867304b6023c33186650cce1cf439f872f0d0a1b5c3678677020a116c26e84e71b22064469c4d91863a3c52082c35b00160c740828d068ce704a431482c105fe0c041768a9d035e01246978cfd017e3c4c54a86730296053c39e8ccb0ca23efa6a9ca651ad118f61bd8357000e018c02485e50bde131431e847904b6023c33186670e7a1cbc34286cf1f42118c4b0cd9119f101661bd812b025218a416082ff06020bb454e8049080a258469e8d0b017e3c4c54a86730296053c39e8cd70ca2240402c81f51aa525862f7812b058217941ab840508f2101c27e82ed153a06bc0038063009218f44b0808f1986085462b8c3909963042661c629151a2a042658a7892c30ffc09582c105da2a7402486670e5e19dc4b08d07017e1a3a4b0c6670e5e1b3c332873f0dae198c39e865106f604ac094862905820bfc049800700c6012418e8ce306b60e9429a8463076e0ef42d28a5f198609f4041463d8bde17941ab8479080e13f46978cfd09de118c605412b8c7a04ac0b88f970802360a095c63d035e04ac17a800700c6012404786650e7e1b5c4b08aa39aba360c6a78e47154636124b0c1af02560bd40318049011e19a438c86f30c7a101c003862b0c5225847d98fb905ae2a1c54685910b8e2a227dccd69080235827d9c1af0c523e363178a8d09ae0b5c2778d2e8c7b18f4535c171153918f60d7812b05ea001c0318049011e18f4332873f0dae3e346c58d4f07fa361418e8a6a9f1b06bc09582f500c6012404786690e321b04332873f0d2219fc331873d0ca218f41bd8093000e3aec16b81390006002402b821703de3e3275dc1af1ad20ff4675c6670e5e1b3c0d78f7f1f66358a31ec12b00c63aec6a7863d0a6e363231ec049011e199c39786cf0cc61cf4328837b0c7a33aa7d0cc1106be166460a4ebb80c60124047837b000e18a425486690e321bcc0038f7f0c5e13ae27584d6825706bc0038063009210141ff84031f2e04ac6c18d611b3a0b5c12c808f0cca1cfc33f86910dae3aea7cbc17102e6362a095c405035e018c024812b011e3e8403180490256023c20281af000e1964100c40709de13f47cb412b86f60ffc20281af000e018c02486630cca084439e873f0a6a194436e867f0b4a297c2d78413082e04ac6c58d691b820b5c10081390006015a095c3b707fe084429a85a50cce1cbc367837b0126001c024812b1f8636146c6831d077a08041ad8ccf09963ee27e1c0070c5209cc16b84cb151904ae1db83ff042214d42d2837b0126) (ReplayFast.packedGroup 6 0x18c04983f707e60874798862f00fe33d40208d58842318a45468a870c56172c1088db683f70f941d580630092020402c81af1fb2023c331873d0d42001c6b68d5d1fb20c3c18181fb15ee2bf42c8827487cb000c1d580630092020402c81af1fb2023c332873f0d2219fc1f2846d1b0e0fe42d68fa70a6a360c3518d8c88db000c02c800700c604a416b8139026e002405e814b042e08ac117822d08da0fe468185ad012e310c29a80b319b63e9c6798cd088db33c466a8d51025e0104049807e87cb06bc6b283f90b5a3e9c29a8d610d4635aa1d7c0b300fd0eae0b881671a650206040810580b219f2040c00300b235dc03180491ade05c40408d7f04ba023c333872f0cee04146b983f51ade05c4003812908da35ec26b86831ab5041602c8d6f02e2018c02480811afe097404786650e7e1b5c0018d77000e04a40d78d5b020a135c1bf821d1f3635e2040c0591ade05c40018d7707f206bc31c8d5b020a0e046be400380b2101c00183dd07c20f941ef812f1e15000e02c866d0112101c02c862b0cda172c040800700c604a4024862907561b4c0d782f5075e05c404786670e5e19dc00185b30d4e2a2431e82d70da21392001c66d035e0bd40318049000e020420380590c56172c1d583af02e2023c332873f0dae1a4433f86630e7a1944093862900051b4e1d5840700b218ac33685cb0102001c0d782f5075e05c436943af9a9e360c6ae85b31c8e0eba369c0630092023c33487190de6199439f86d70d2219fc331873d0ca206bc20380590c5619b42e58081000e049c314875d080218f47d980039e1635b47c288c30da6000a3aec6291b4e35842d982d715111b4e544840b07491a9e2d9862f18b50eae20380590c5619b42e58007035e0eaa236c12909ca11b422d8fb08cdb0204203805900c6049c33686d3035e04bc16084050806225468286a71ac11b4e6b98403025d19b6040840700b2001c03180490cda06bc0978fd9080a0ffc2018f971b3a360c6b0808f0cca1cfc33f86910dae230c33dc3bb074919e629c86738e521c22336c0591ae616862018fa6810301643368089080e0164315866d0b9602041bd8007025201240d783ab0ce605c47cb8d4f09ca13842d985a108b6139c33c46738cda06bc17a800700b2101c31585cb075602041bd80630092023c33186650e7a1cfc36e86d70ce6353c6ae85b31b22104c7e98d848ce719b40d782f500c6012404786650e7e1a4433f86630e7a1b74328800700b2101c31585cb075602041bd81290ce60b5c00146739ada16cc62d84170c5e139c2708d688b4316cc2d0466d8102101c02c812e820b018c02480591f5e023c332873f0cfe198c39e8651041a001c7bb8aa68103101c02c80070c5606bc04080890b960eac08281711f2e353c6ae83fd0b660ebe6c2857518a504160038059035e020404484070c56172c1d582f506f6018c024808f0cc61994333873d0e7e1cbc32886dd0cfe1a44367810500060b5c6a785b3082e12ec2094003800e018c024862902722a24001800900ae099c10b43ab8c523ddc6bf8a87151a08462c88a88820b101c31585cb1aba356c6b685b318b6314c31785991ad2338c1fe8d62810310140408f9705822192040c3ff080a06bc1bd835700b2001c09480490bca18a42f7808105fe0c0416084790422041412982731822085453c410586f601640318049011e199c39786cf0cee041413983ab1e5e342a1d5c3ab1f0509ce6bd846319fd08461ab8d691ac633f418e8f6708c619ec369835a81030ffc202809306f601640038063009209cc7d7808f0cc61994108873d0e7e14d432886dd0cfe169452f85af082e104c1db83af1b5a362c1de82d719ae04dc0a58080875f199c39786cf06f6001c0248fc31b0a0c741d7835a84e70ffc20281af06f601640038063009235746b48d5b04aa09ca2d0cc5b18a6166462644d79ade0e9c6bf43ab80c6012404786670e5e1b3c332873f0dae198c39e86dd06f6001c18e8ce307560d6c29a845b0b4a3d842d78213082e139c6614273811e198c10882730e7a14d436e85a50b5e105c1d7c4cb16b90166094825f035e01641ee812b037618e41d78d4f07d63b0c0c343af9f26001c094863d1f560b720ddc12b07ba0d5c1f381871e1a1aec324418794fe36a2095c3dd07c20f941ef8f0b1f4e29fc6ce405994d601640d7825f00c604a4024812b075e0b040c38639000206ec12d808f0cce1cbc33b8ec30b4106ee09484d6830f018c02481870376096c04786670e5e19dc2d083f51b4116860248f98875f04ac02c81af04be001c03181290092059431c875d011e199c39786770b3a1ea41d784d68b3b3b0c6c343af8c520eba26bcec31ac905963e68165030e06ec23b83a70c7911de6c383f51b050e9e31482d70c5e2a320ddc1651b6e0fd46d341879aca0fd46b0416587f2100c6cf412b80b206bc003806302520d5c09582ed058205947b98001074e02fc0c38d5309ca29c422d825b1ea5059609582c100b206bc00380630092059400083a7030e354c1fb83fd1aca36a412d81ba830f0d5c2f285ef098a11e40c343a7825604a41608059035e001c03180491a1233f4786825b1a0e06ee0478d91155619920c3c063017e118c6088c150b3a3d4a0b2c35700c617942f7840507f2065427e84791aca342466180bf08c6)) (q (ReplayFast.packedGroup 6 0x2e006804919ce35940118fba800f000c202805107f2003420183dd0126012468c8d211a46347c12a80670016001c1db83b9077a14d468e8cc5007e020c11583031ec100960018b0d025201243148057004a346c14a8d4f02923e0400c80bd00ca096c2ba8d851c8e0ed46c183dd07e60ff40068d871b160dec0bb80ac817b0204012c057025218ac01281af020a02f40c3840707620ed47a28096820b18a4082418780063d8a012c02500ae06bc33780bc825733f454a8d2e817b000c58681291a4634ac7868f7080b3000c58681290c520fdc7e283fd1a4636a40a48575002e08a46b2402580ae000c02c80bd00a206bc590866f004902f60018b0d02523f347d583fd017a15d46ce4025814e0f740018b0d009218a468f8d2b1c8e3dc469082271efa08940338d15198a08ac0478025077a3d0c037405980ae19bc02c40ff82ea3444683808d8aea33f202cc0a707ba000c58680491a5609740d7868d1ee20ff40288d27011e18bc33186670cd21cf439787190dba1b3c3798f8b09d5015e00181290c52059400680571a36361c4b381490186086400182951a363e0402483dd07fe10142018d851b16360c18e818680af059400181290c52015c108805700b216a400181291f4e025c7718d1f050a09fc64340598b52059400683e106f612a40018051035e16bc00681290092025c771828504fe321c693864f1a25015e02c8165001a000c09485e50c5217bc1ee83ff080a100c028808d00ae348c0ca8da90ce205240338d0908f202ec2318c1514f20bc47a9408d80061014028840307ba05940068129009218a405e8d1f00ca09643388149011e341405d864280af000c202805107fe0f740b2800d025218a402b808d1a4236b403282590255015e3378067035e0dec001840500a20f740498165001a097c0248d1704b2002c003808f076e0ee41de85350cc6347466285a50e7a00fc041865104f209f469488eb0fd207e402b405982ca003400181290c52016468d8d8712ce0524061821900060a5468d8f81161a01241ee83ff080a100c6c28d8b03f6360a02cc165001a000c094862901fe0164108c1051a4501660b2800d01fe000c094862900b23e9c68f810592ce052404b80c3042d01660b2800d01fe16a42d785ad0a6a041412c8065000601241f0837b0952014404780590cc6199c39e872f0dba1b3c3d384131fa636b207fc003080a014420183ff07ba041412c806502ca04a40248629011e199c397867701fe087469181950ce205241088d0881ff000c09480490c52347c33881491a0a02ec07f421d800604a4024862900b234846d686710292341c108c0bb0d1d04ae33881491a0e02ec2da410582ca000c0948629020a06bc6b28d170256259c0a480c30422086604b82178162058a108c0031a2e19c467e8629025205240618ce700462c3402483ff080a100c0468d69017a07ee1d1818786f6118c02a835b044219420b2c3f90d75020600181290c52346c0408d5c820b026c0538398817b000c09486291a3e02046b0408d800604a43148d211ac6020679b814880b3000c586839f001501460ba81791a1619c4693400b80ce0dec0248007011e14d433185a50e7a16bc66940078092019c3208ce2800704a40018099014a029c00580071aee3dbc04440078016000c053809b014602340458099000e018c09480491eb634ec69c8cc71efa025c69783f507f234dc0008d910db21cbc33b82c11e2633e2005c003014a028c69880810252001c00180a50136029c02880590bda1794786800b1a9e16746c283f508ee15d46c6854b0a6e312a005c129000e000c052809b014e014402c8f0d0102026431482d7150e025c1fb800b074e3e92005c129000e000c052809b014e014402c80990c52025c1fa85df0bda1794315800b112e080c2968dc70a96188c5418a850a9e2a2a040c003014a028c69880030136028c1d040598c5235dc6c38db707320b5c1d38a871b6615d46d483fd030d0146094805107f2000c04c809680a3000c006c0a7014634ea005c003000e18a40288a5c800704140058059000e18a400680bd0102000c16b8a87151a166c1898d43026b0c1c5284003801602f47c980030d62353c6c58e4707de0b7205ec00d00160f7409480bd1f4e340c09a8d8307ce361209ac3dd0b5204a468180070c520b5c6218a870736025c2118a68817b016400583dd025d0036005800d0caa3dfa040c9831afd00360058059025200346ae80811eba0e5c1f48ced1ad102067da8d66801b0f7467d400b80b219f4040800300b2001c031812900920eac0d78fd9011e199439f867f0d221b5c1f281fb043a02f46c38d4f1b06391c6c285751e2a0ea4005800d076e04d410c814b045608bc66781378166021205ec1651fb20eac031862905ae2a1c09c81370422002405e80bf0296085c115822f045a0f241d7863b074e15d431e8f351b3908760fd83e500060eac0318049010201640d78fd9011e199439f86d70cc61cf432d8007043a361c6a78d911b0a0e741f98d8f199d08760fd83e500060eac0318049010201640d78fd9011e199c39786cf0cca1cfc36b86910cfe001c094862905ae2a1c5468139026e002c00480bd0296085c115822f045a084413a83af074e166410e836108b613921d7ccf519ba356402083ae84eb18a400382d7151a) (ReplayFast.packedGroup 6 0x2f2113c4050b5108963148a5114aa12bc2ba8dc28443053c25587e0843b18ac31486db044908660018629197e32a4652857505ae3f720ffc62b049a000c65481ff1955085e2ab842e842b18a45288a5b1b5a133c2648a4f1276294a108cd631aea18ac3148a9883ff000c3148ca511ee327a0fdc669011d07e604786690e321b047de41bb8c5618a4126815f03760b5c0fc81fb095e34f447b8cd683f718a45288939060e08bc66341f98c5234c46668d7b029e12bc3e941bb9ab6332c6978d69029e0c1c25787e0826b000c3148ca91956329475c82d7026906562708a6109c9061e27e8d5b1a5e35a46b28307095e13bc57841759b0e36143158ccf07ae057c1de814f101d04ae009805e8253257c6c040ff8c56171c6db8cdd1b8e0ef45da4025895e0e9c01240d78a02137205ec4fd000618a475c8cb9196a32942778a80815b0b5c48a40a7817204b2052c463173102367bc806e8103000c65683570b26017c01a803302c2330441b40259b8613f40128db680b33d5406b40258c520b5c1d38a8109de350a011cda9015634e2006cd87015634ca005c003194a02ac65a400786f23e52001c6290252001c00582ff06020b0400180231e9600341fe81048007001c094862905fe0c540128007025218a416082ff060206bc0828003001a10140004025800e0b047a5800a8007002c0018b0d199215d47af400d8c5204a40a480bb12ce052c338800b001a2a540bb8d3c801b33e40b68d0a8017001c094800d004a002c0444025800e003401281290c520b0417f8301035e02044b3814900b204140a580bb07fe04ac12d8000810304a40068007004a3c3431482c105fe06bc7238003161a012468f868d1a2e33dc69181bb06f60204047825b042a023469540818092198c333873d0e5e194433b8f2900a9009609480a3014e3d6c056400d800e000c58681290c5206bc17f8301058202040068aa1004a259c0a480ad029602ec0b2812b0aea0002040c007058206bc0408aa50c52001c09482ff00062c340c38d1704a6085468c8165011b3c446918d1319ee179431485ef080a100c693847909fa3eb468f4081800e04a431482ff01020c5402cc6290252052405d89670296001c16082ff060206bc02481050256024c1ee8065134a023c02c8cf88103001c16081af000634840c3868d19ee020468c8f2f07ba0f9c7d38d1e810304a4003862905fe0c04001804902ca344c69183df011e198c333873d0e5e1a1433b81910206139c27789aa804b028c0018d12804719f4003c003025201243148025000e346c6b782950ce205240568017003202ec0118d851c8e0ed41d98d8307ba0ffc1f983fd076e020411482f51a9e362c032817702ea023a011c003000e0a5468d86290252052405d8025015a2c3403381af1aba01442ba8d4f00ae008c0248059011d015e1ee83e71f4e360a011c1691a65001e01280030252001c0d780510016008c0b580bd0ce2344a011ce47072e000c09480490bca18ac31485ef00463c2c44c8d1f1eba0294338814900ca00641da83b307ba0fcc1fe83b7011e367c2e5863f08f2198c2d986a70c5e1cf461886dd098e1052011ce47025201242f286290bde023402b8967029202b400c80bb01860ed41d983dd07e60ff41db847901fe008c0ba808f00ca33f43bc8d6882eb012433186670e7a1cbc36e867702ea34243478db282eb0dec2d98412804701246b68cf51b6e0194011875881ff052c0018b0d1af633fc1398ce91ab635fc6bb862f04e2008c032837b04263b044bd807d1999015e00181290092346467b868d1a5602941f7808f0cc6199c335873d0e5e1bd436e86cf0e36015c1da8317064634741ba835b08b6118c2728d26811b000c02486711a321a3469580a507de023c33186670cd61cf439786f50ca21b74367871b00ae0ed4191893480af000c69583ef1a32029431583f307fa348c2e58d270b3e1a9a005c3ff0d2604ba003c003161a001c0d781870ce203fc00381af030e18a40948149018602ec01280ad0ce22c840058049009e015c6ce8d071ac6019402c808f07ba3e4c0468dac80b301243214057800e06bc0c386290252052406180bb004a02b43388003161a015c5908049009e019c02c808f07ba19241f483eb1b8602362728469023901660018b0d035e0124333872f0cee01642ba8f5880b3198c39e8651009233d4011805303fe371a005c007004a000c58681af030e19c4056805701fe061c31481290292030c59083570c9201240ba800b1ac633bc0328023011e198c39e865100aa0dec7e7805909c1002e3148129029202ec3388b2100062c340248067011a023c333872f0cee002c32384e480172c840248067011e198c39e86850ca2000c586862902520524061896702960fdc00585751a860c1c0c54175830e18a40948149017619c41ab864900062c34024817500ce023c333872f0cee02340ca857508c204020cac0490d1e35a2046c08d1a2105d60248d631a0e36b4032846319c9015e6ba8d5b0aea35fa003c025000604a4314800700ae04bc7d38d1f12ce052404b80c302e9015e0038025025218a402b89670292030c097809702eb02cc0b140bd82ea05ac67c40ad814602946984057800e00940018d191a42095403385ad0a6a34a4679816b1a25001e012866f000d01467d78fd91ab5))) (q (q (ReplayFast.packedGroup 6 0x8b44d3400d800e36140d78d5d0d1a00140048d4f0aea34cc6b783130c56172c6c385b306122c62004cd6f1a6602a40b38003195a06bc02885a100ae360c026831d011e199c39786cf00120fe42d485ad0b5e14d46c6835d06e6360401c8eb303de08147b5400980ae34cc0b38d6f015206bc02885a11b06013404786650e7e1b5c18e8d87025e10146c584af0cf5001e0028313035e000c3158629000e32cc6ba8d391ac6084418382d714b6295410a80091b6216442e48a56801300cc0d7862b0b42101409785a900463acc102824a800f001418981af0be2179431580070012003405b802505ae020401583f500be08142e4824b085602b405e8f40815b18ac1ec81e91d6900ae00281af00a20c4c0038009001a009416b80810c9200ac05b862b015a08141258f410bca17c405ec977058902b600382d701023aca046c10701a100ae16b8171035e1a342f685e51d6607bc102854b011a00ac315824d0c5235fc6a1823310c1009605b8171062606bc028868d0c56356c6b68d2f07d602a418380250066017c0f782050b9235ac2d8876f1ed50096697815f0442332a006c009000a0c4c0038171035e01442ef85ed0c56003401282d7010202b4102824b0a5a035c09480bd015e03fa094c3df07d636da07fc62b01063d041e9815d064203bc1a940bd835e00141898009004a0b5c315862907ae02f43b3876b073e1d9205ec1af000a0c4c00380ad040a177c2f2862303de002401282d702e2014434681e90179035e2ef862b0496179431181ef0d1a17b4324854b011a02f40578f4102ba17942f78977023211d406b40bd8bda177c315852d07ae03fc015c02b0aea04c2056c0050626001c0d78009004a0b5c040800d00be02440498194804b18ac2e58d5b1ada34bc6b283070b6612ac57c400d830e009416b8d7b1a7a0c1c1124009800a0c4c0038171035e014434685a100120fe405b85a90b5a16bc00682d7010207a4759402b805602b4698809f198d02b6054809d19990236314804d0ec63c5c6b94023816e17942f78f41010605744bb841f0232008a015c08f0cc61cf432d808d1a62351c666814f005608c4035408d84663c62040c62b0c5200d40198161007233041ec87d30fae0e7c3e7400d9ab634bc6cb8d611ad602a4026808f0cc61cf43508f9d03de07cc7938d44801300141898007035e18ac0978093080a06ec01980090b9e1692004c1e900bd001e0d780030c5232a46558ca5026a07fc16b8219060e10142d08a5514a204bc658839f149a32f41e78a4b06e632ba002c0030bda17940038005001232b41038081001236140d78d5d000a353c2ba8003195a02d41038d33130a05d2004c005000e000c2f685e5001232cc103800d010302342a581ed00263aca006c009000632cc002800c804711d426e4009800e001400482070046023405a8207010102361fb80b50c56017c00a803300723eac75883d909b610a2040c5ed0bca152c09581ec80470014004800d8c56171c05a820706220a42004c1af000618a465f80ad19510016003800302ca10142d085a90b5a16bc29a8005195a361402b8d87001a360c6c68207016a013418e837906ba1b2c39e86dd08260ee40944005800e10142d685350b5216bc2d08165035e1a340b880051ac636a40118d9d1b5e096402683e106f2023c33186670e7a1cbc36e86cf082e3edc1af400582e2001c20285ad0a6a16a42d785a102ca06bc3468081040e02d40fc8311051208ac12a8259026600140048d3b1a6e3504050831d06f2331c1ae86250d9a34b439f81970d22337a004c165016a081c4c28200800b0b5c12c822b03f205c42d7808f0cc6199439e873f0dba19fc348821b19be0024002819702720e7c0468189017a104c69b83791a8106266a8824319a904ce2d08405009601346828183012d02f616b825903f205c42d780bd011e198c332873d0e7e1b7433f86910436337c004813902660e7c0c48ec684ab07e40d78d2f1aca35ac6b080ab06f2013418e835d0d961cf436e84130772257c6af42018156027466a41f987ce0f7c6cf40bd84b205c40fc4081800632a40058cb5196232f412c83df009a0c741bc8f3c800f06bc34680031f2e001c6568d851aba34cc6c58207016a0fa425780bd1a9e0bd42ba87810102360c6c886d70e7e1994047809d130a333a05ecd8b07d2000c6568d33035e05942d08d87001a360c10084ef009a023c33487190de61354231845f1a02045c6c44007835e18a40038d391b5a358c16b80bd1b6218bc188830514b502f60018cb31b5a34e42f286290bde05942d084fd1b522a4c2778a81099e29ec237811708f1001e0d78007062202f469e8d6905ae0c1411240bd895e02f416b83a7044a0c146a140bd9ada34bc317830515f9001e7cb81af0d1a177c2f2862902ca02f405a85a104aa0974138820706220a24148822b0b5e188c1398007015634bc69e82d7095e2a2c52882cd112d09ce3148d3b1b66359425782d7060a2942003c08f0cce1cbc36786650e7e1a4433f86630e7a1b742ef85e50c4618a40038d3d1ad237046d182d711860de41828a5906ba15744494007895e09cc6978d61000e35aa139c2d719be002409c427184b219646b48d65095e080212ec3dd07ce2c7212ac4fd0c5201346b08da31b3e34dc16b84ef0ed102f60018ca905ae) (ReplayFast.packedGroup 6 0x3d40cb452d8c2a0622275c0c302810b6e2c8863280c301843bf82db09621e0a16dc59d0f161dfc24e866281d3140427d8315014e0c42030c59d0f163b9c3b980610bd217940f984eb0eed018629980610ebe16242ce878b0bf6265431640618a6614b42cd80430666034c1a2833f0f0a19ac3b080e9003a0a6c0308697052a0b6a030c06100ca08e40d68e3c8cd7018403281b704721a6c356835b055e175c29245338a661dd21aac57f0b9d0d361a6801506a919a638b82e71d35199e05980828ccb00fc1e5862f86460d3a308c5e7044917162fa81fe8a5b17142cd44eb897e1dd4296858109d616143c487870e2a1e14283835b0ac60ce429045df8c263b9a2e2c2190bd21674773878a8b3b17142ef87770b3a11ec10c84390ee6121c3bd45df8c5e16762ce87850c221ccc3c686050bbd18462ce87850e260b6a296c77f096614b22cec5c50b3a1ccc29987750cca1c4c308852e8ccb19943bf83450cc518463c6806700ca15fc30887888ccb17bc0dd859a8cc712cc3bb465b8532065a31fc345037516763c686050b3a1e0c3b9848f0c4215b42b987890eae15fc31f84bb09721dd41a287768cb3043432ac61b08f1192614b86388c8b186c16246418506172231fc63f0f0d1676320878d0c0a1dcc32286210ada15cc3c487570afe1dcc32287750b3a1922328c6550449167624f859c8c9317143248655044a194410a46558bfa17b431646518bfa019c022834f064636ac316464f8be6089410a8045064a0d3a324c21903f217cc21d843d06960894323c1c1003919162e2847b091a121c3bb877b0c8710e410c46418b8a190423d8773091a1ddc1a281f88c831e3430286210ee616142e2856d0ae61e243ab841f0b9e0a0c3b682c90ec207440ca463f842206b410a850300ce018403281cd0ebe08e42be863d852a1a5a2e2c5c50efd177e2ef86208c770d140ff42db85b61e1a2e2c4b70966171231cc61b021a0b12317c48d0ee517162e287768c47180431646118f0e15ee2c8857a8bbf159c3b945db8c36043424a84728b8b03bc3a945b58a2600722d9c283062916c60e4846c8b4317f402c459f8a26144400e459d897e1dda2cdc77709661dfa2c9c42509f914de077821880af015c35f4533896a1dfa298c27d062914be2fe862c8a5b3c043bb452b84fa172a16fc29305bd13ae2c287870f0a0b6e033806505b50e861fb8425012d0b6e283857c820300440ed40db8ce614ea04fc18b01b601aa037c3b11e9e0ed2025c04b08c60e8476a8100804b0b6c01282f2805b027c1e0802d00dd135e2c483d8834317e40d0801d0a22078a255c0a1005a0f1403744a989520f8c1f68e7a89533a2c1f08e7c86570cb419585f889370e9c1a7447787ea0da2237c43903e511b614b8e3c88c317143164459848e18b222bc2f9012d029e0c280a688ab0614765445380c6012c33a44178b0218b220ac045069d0fbe0c08f6e87d7063403680db8cba1a1a017c02f055a036a1f2c3a706a50b6614982d887930c842348366875f006c1a843198bf618b216ec31906b9095616e8254875702bc02f43a981663dd21d3c327064a17e2124c2490c590e9634a8f8f05e505ce0b9875a8747010c76243a187d23ce21cfc0611d810dde0308d4c80a70e3c1bb40498092014a02ac04900a901be030806e86bb01341ae406b80c201aa1afc04d06bd040602581008207012c081439d80ce0e92036c06100d90e6e39b872a87331cdc38543618e6e1baa1adc7370dfd0d5e3a08698860f1cbc35a42f58e7a1a92178c6c90d8d0b9e364869e85cb1be437b42dd8df21bba16bc6f90dcd0ae637c86d4856f1c9438642b58e4a1c02119c74504650a563a2871084eb1d1438342738d8a1b8a138c6f50d71097638c86b684b31c6434542558e5a176a119c7270bb5003e322800e846302fc0258ede844b17f429642218c020ada10dc62905cd08662ff8454842b17f429542118bfa14ca100c5fd0a5d07fe2fe853083f317fc22c41f38bfe114a0ddc5ff08ad065e30082b4832b180415c41898bf6188a0c3c62905c905d63088ee682e31804769416586523b42001c003197d05860018cb88273000c65b4135800632ca099c003196104c60018cae8257000c6554129800632a208bc003194d03fe0018ca481af000c65040bd8006327a056c0031945023e0018cac8103000c65e40598b0a18b202bc7250d39014624d818a805716241e940258dea1b0a011c4cb12e900163378004801b00dc75f4005835e001469080590b42347c1f3831d001a34642d08d1f009a346c0d78d1704b2000c651868d1a2605ac0548307004607bc1028f331e35008e0d7868d1a36344c0b585a11a3e013468b82591a3202a404786670e5e1b3c331873d0d0a0c1c1898003194617c42f28023033607b416285350322045c1ae836109063492011cd19035e345c3158d15049608b443181f31a5100360028d21035e01642d08d1f063a0f9c68d8d1704b21a340b28d231a520de4689804d02d602ac04786630cce1cf439786dd0d9e0d7429a85a50b5a16bc2028f951a4d002649489870592251a003c0ed113500160d7868d000618ac0028007195a36146b78d5d0012353c2ba800d016e008c02f8035006e00cc0b0824b046633043da40239a9e06bc6ae8d6f000632b431582050b9236346a4824b0b62)) (q (ReplayFast.packedGroup 6 0x13044044b0d904a130c5ca4b039586130c3ef4ae58592278a565c54f0e0d229e16588a6951b0b2454644578592115a564c1cd04952a9e3048aee8faf0b243eb48d5858e2352552c2c91595227e165889e95470b3443e493587e624d2550c2ed061d2a761648ac8953312042468b4c952b18a414f869495270ffc2d64a8d858e241249bc2c70f49023e314827d0496093449b8249076a178c00c82eb030e05f40a14051815a023c07f80bd00a2035a544c3f308592a1e04983b4921315cc2ad8908950b17fc3854a838ac2159c4ee47918f222c6a540c4cb181929fe2b0856316fd1c5638a835b0ded29ee24689e094f30b3443f48a585962292459c2c9059622ca538c01503c129b61648afc94d70b245794a69887e0072532c2c916250be617c807d07fe0ed4191873d0846025c09e815e8a5f18a429742f980fa09f42958937078e108c17c813d012d297e1648ad094bb101c27e41ab835606741124985930a27d252dc48b091a2da252bc48b091a2d8a48cc2cb123129562aa870694a70b2458b4a51891612345b24a4f8ada1882526c5950aaa255a525c2c502f603240a149ab85922b5a4d3c5610b7126962588a1e93330b2458749958c1616543184985896227da4c1c47b0c4d25ee5ff859517ed25de2c8859916ed25d62c8859918d1259e2c8859917f12586242848f16650e3e22085f880a70e3c029493f899e306249cc441021e195248bc04506a51e4616382c9122d115e166879085c70b2456c407584fa24dc1da832305c601d417cc6290c5a0f6c2f1842308ae086a03ac27d126e18a403a80970c5a0be42f1821a85c70b8c1894937883624d61ff85ca925b163c5fe492986b214e248ac5910ac21d7a47bc6ef0c421824509476f8ede2df2475c0fd08cd230e23d8ee6915b16444ab489b88fe2dfa44cc2c915c9224e4498b12912f0b24574489585923222449c2c9191921c6166888c90cb165435a486198e20b2458147e985922bfa3ebc2cb11591f3e2b186f88f9b017c08d47b584fa0c3a3d4c489091611f45a747a7863618823bac4890916277a337c54d0cdd00a604e80288727182c1c946bb892a1aea025c17700951d16203877487130e043a2437f86fe0e22380c5ff0e011a9e2a786a6873f00841cf43778a9a19ca032c09b06ed018e0318065035e345a0a3c629028e00640a28095076a05f400241b982fe06e21d5c03307551e3601e81e285bf018c03282de879310041e4478b84be0c4a369c1b50da51e2612f83148f0f183431847858e3e16e23c1c4050f030614270477f808203ea3bdc4b3098212fc40347798c1e18243068c948ae3158c2b847778ac6155c2b68c7e8eeb0dec1c547738ede3e445bd476f8b2a16445ba47578c32143c2a545598ab215542b788c08ab3231c2ac8b78871f0e3c6ee4053871e377c0298de0871f1d5c1c7476d8ae22dc42b788be8ae315c42b6890c8ed70cf419c88b48ed315342b1856116f11a965b886a516d51d9e6fd8dd300930084024446b88d624b23b2c527017f0f042dc4051817e053c04e80508ec717e41d387618a2e00723afc60510e218c2035c3211d61012604d806b009106e6067814880a305a4182805103710a461448583052119be28286730b2a19ba0d2c1a503d91d7601f807e87d700541b3402980520faa04fc09d013d0e2e3ae838707163a0a3aece6d072239c21f5c15507d51d6e10a85f303751d161bc87448eb3143c10a43938b2a14e21c4c3891cde0e4c738438987120e2c743437f86ea0e041bf8e788eaf0dfc1bd83811d211aee30d86ba8ea705a40c8438f8ea60e3c1c88e868ea73a041c98e828e8b0dcc6e747438a1e08923a0c5f30bce11d22ecc5050a41174e2ec85d308c918fe21c863e8e7f1814318473d8b1201f41ed431d863a0e7239bc1b70a4d1cbe2bf82148e5b10cc77b423d847a0a222e2c5c51c79095630782551ded1cae04985ac8e4f05ac18289988e4b10fc19885f88347068c111471b8c023aaa38cc15f02c6030c0a447178592283a388c7330e1b1bf4290470b8c5218b2383c6070c411c0621c861b0bf11bfe21d83508df30ce437bc5070a411bd619b85670a411bce2d280008ddf1814310403b82be057401d80828c5f089410a80450c5d1bae2c7850d0aed1b9e01f80868c7b0c3c12f85b88bbf161c31643c186b61c821dec63d046d09c61388def077237a2138c3bd0782387a007c271001d125e24b85de8dc73a9431946dd8b1a18ca36dc5f51c791abe15a86ae8db3124432146d79c12053c6f246d58a0e148a369c5650a451b4610985788d9f008402446cb832a1b26006831487370e6c3a446c7834607b2362c57f0c591b0e0cd820303d91b0601f80828d7f23744658337116d1aee086843903e611cc23a840109bd06a60d481ab0bf11ae62fc81ab05d51ade35b84ed09e638ea35bce7709de38e235ac60b0c651ac6201836c8d4f159c2b08b768d4b15542ad854f16dd1a8e3a187308d43141c292469f8b721a76326873880d733840354699808a007234ac5150d2718642fc4691812616a2347c27b0b1201d4126468d88020db2345c5790d070bb410681868cff0bdc14f81868cfb01f40b1467b885613f233bc4a30c4d19d605385008ce71414291466f8a7619b613a86fa8cd714147a34663894613ea2cec0ed032d166e2b486208a67) (q (ReplayFast.packedGroup 6 0x2e2e5c584bb09622e225c5cb8b096a2f4a349c5fd0a1e1a4a59bcb2509762cda6b5c1d3042135a628981c103fd22f616588bc9acb2fac2478b42978f2f1c5694ca78962236a3bac77513be28ac2448a008eeb35943ba8ca69acb275424689f6978f123c5574961897212cc57848a185920b2c45047a9978e1ea44b08d649acf12c45ed4bc7978e35a46b34bc7978e2fa42438b369ad312042468b469acf2d9c23f8c1c9acb2f3c2418b40990703bc2508c830431358e24289d09ac3287c2428a049abf14342c785789a2f345c14cc2991abb03e40cb4d5b9ab628842638a129a2f33d468b8d489ab7132c2648a049ab312c44e94d499a92279a6a9c0b1051935466a8856d0ade21ea6a8c88d0ae627726a6c56d13b132e651f856d13b5272e65c89ca9a9312ec25889e49a8f12ec56642a5854a007409fc13f1a410a9e2588986854b0a94153801c9a8b103c74f46c58bfa1b1239fc5910e7d350e7758c129a8314342cc868b0d6934f630285950aaa10ba69dc0ef02c50f0e2658ae0877f0f0c1df8dfc9a2f345c67a8d3a8f0f133c3c34d3b9a5634e630a8f029a2f328468b4d378b221ccc39887131d4a15ec253873e9a2f33d468b4d33899e1cfa698c5950aaa16da174c18505d134be2c283450421068e14f81a29a5b16442bb85d10c65341e134869b1ef608ea672cce5097212f44104ce597ca13044214bd997b2339267ac5fd19e92f6625c84b117b133966728be4963318a400e82a50ec5117e1ac839284eb14141bb86fb056a3a9413a8739132a0e4c22f8a54901f203c58c4d0385ee0c42641c5e91e052df619183b296db2df42b0856d16d92df6641856716f933d62c2870a8ca7194c50d4837897a20da3e4c7c9098627b2407c4bd0976203a58ccbad0986210a27cc6291a0d01d603a84f91a022c62540c4c9150121ae0db81b510d513e603a8cf5196e13e267accf51a0634ae69584b509622ec2695cc3d09762e922ebc5d7055d068e0d181868a2f186428b85f89a53311c2588c629a4f133c2648c1c9a4b346461e84b7108d346625884bd1075279e4f384b5142933d668183b100ea33d403a8d191a060ecc19783231a360be2691c4b11431220616688809a43088c1754d1f942e12c45114d1d9a3a1f0c25b8a149a3b12c425e87c09a3301d468c8d0107660c8c1978d1b1a39345668a84b109762e9a68ecd0107620ecc00c809502862c7268dc0ef0375346668183b100ea33d46818d178592344a68acbb3096a30fa689cd13158e12d45784d13896212ec5624d119566159c24785231a1f3ab43104869836e21a2685c0ef0eb534263f084b10fc5341e14f87009a0b159c55a4d0380ea34062ff86ad8b021c2a292c6ad06b60abc5ba852499ff127c0744cfd8a26070411247598afe1d6267dc0f3003933d61f984f9893e13e25bac33301a606ea590ca2b097a1f2a405c80b102612ec423480b898612f45d8452b8a5612ec25e880a90db21b456384c30fc521b625d84bd0fb914ae5d484c3107d0cc61988bb309862122198c4bb097a205217cc2f913ce130c3e142f9897612f43de42e385c627f203ac86d00ea0be45ec8c8709622f9217cc86d00ea0ecc198832f05f201d4436852b13fa0ecc00d822316e914ae436807507660cc419783b107fe0fcc4fe85830a562b6416482f985f2300203accf50b022c8403a4cf997ae12d45c74cf78afe171a67ac07516330ecc197833105f11e3e25a8b9685f317ec314829f0c2a17e2047c57f16320eca03ac78f19ea32842c082f900ea023a17cc58105f133d63c783b107660fcc1ff801b19ea088c33f4cf58b0614aa40dccf5096212dc40d4cf597a612f440c4cf395a212c45694cdf896a2b0a3c7ccdf0f1d2cce25a8b948f1f21b4599839719e62b4456f8add15a613243c78ad710da0b2c0f488a099e70b24678cbdd09622fa2677c27904a12cce66f8b3299db27d44f1c4b513c52cce43689848f1f2ccc3c78ccc99d712cc62a4ce98866304a673c5830e1514be2bf852e99c706dc0da886299931304671486d99921604673886d0761339e6648581198920de258883699cb12cc25c8c3899c712cc25c883099932c846648cdf89fa32de1f98cb699bb12cc25f8ba699a712cc6694cdb8646245a666c5990c1618c2664cccd1942332266bc4b3188d33562b389d299a712fc4f24ccd8982332413e8935076212cc25c82f9106133266648ccd19a312e42598c3c999f2bec16388f8999b12e425982c915e1332e25f8ba4999312cc25c8a14998f0b344414cc5896612fc25c8b9e998712cc25c8c3e998312cc62e4cbf85922c2265ec4b3144132e61668890996f107c1d84cb5859222a22eec5dd0bc2152a4b2c4c312c932ce25f8812996312fc4074caf841a19fa43ac1b510e91eae26087aa8ba70dcc2e94cad8a1a166449445b5842208941a485b499570a0c1874ca9897a27da653c48f139d329625c8846994712e43e14ca1834619fa64fc61b021a11ca643c41f09f9316e771831498a7107c2e34c438ace1be2608c4c317192ed626189e296ff12fc4054b7b897e1f725bac2c90cfe2b625b1c03d010d1f9616487e4969b0b244a44b338a1a16642bb46dd8dba171a590c5fb0e152c7614f82f704352c66198832304292c5e1a781fe96272c4c58b88030976206a58bc4bd09862e2a589c4bf0972) (ReplayFast.packedGroup 6 0x18142c886ef1b6a16e41168d36867b0cf429240bf853e02fa494ca1f096628023e7c4bf13f91b762598a1a8437163c49440bf843602fc36e8a26817f086c36e8ca1017d1d964d681b7148902fe5a68ceb169a0d8431480bf083e16043118075096601a44c38a1f036e2d6c19c86a10e0a0b9c11d825f0b9d02fe5a68de5169a02fc392ccaf09662d3462e8a1f18b206dc134859116b60ce43b240bf9bca02fc2038caf0966317462c8b5b04d216443e783c10b7502fe65784b30c36180409f862918ba31642c880bf11f2065c71e8ed91c3e056439283a707a932be2598afa969b0d844b88c0918022b745ee8b4d083e32bc6024b4d86c22d342804caf928e2d025a6c49906c1251e2b182690b2215ec2dc478f8966251a36ec49706c10ef62bd85b6817f06cc05f421b843614b45134319863212cc3c7431999ba2f7a10dc3610632086c20f858109fa0ba427283fd07ae0d8420f858109fa0ba40398ecc85d304f4174421b8d2e086c33183bd0dba133c259860d180a164431887470e2632bc6cf43bd930e31642c8859d143e06dc33f82f7041a0c4c6cf825f07791e2630684670c61086e10d869799d6300210dc3610c52198c3c485810c4601d431485810c46107c039869704361b762598bce84371a5c30684b300d225c410d8a008d2f01a44c38c13143e183410dc21b027a3b3427e42399b3a08ea10dc1b704360bac176820d04721a5c75286dc8f13198c3c484b30cd32bec4c38c1318b209a430685911df2287c0db8d970c660bb40c3820d0cd2367a3c4cbcf12e22b74602860d17ba133c68081ad036e38f450046639982302203ac581083e0f5c03a83fd00dd0c661b08319027a198a345c7890b7115ee2c8868b094e15ea4f3cd910da9198e33184a307a3139420c850086330d84314831902be0f444f34b3381261392513ca2709662cca513cccb17b9279e25185008a4b0ce45974435886a10dc5e744218842106404b4361853e345c1b0852d0a4a318c4f38a230592340c57f49e79aba0d842928d171b622f82292cca1053e14941b08d170962279c5798d5d0592347a4f3c3611a2e366a292c3610a5a345c6944361853e32844f385250a5a21845138eeb06c2279c2928b4d06c2279c65f8525036e0b2474e86051a0a36d265fc36113ce149465f4361944e3bac1b04d118c2e17e43b0c5150ec10d86292852d144e30f44f38991036e307463c8d270c1a0d8423d80ef03f20ccc35086fb1d4a39b21b0c52d0a4a30f44f38c1d086e264463c8d270c1a06dc5b38e6d0e8e1d2437e83610daa38ec3504d018b2209a46cb8630944f340c6d989e70a4a0b246d749e78a4a39bc4f38d5d144d279e7378d110a4a39c473e8e6f0a4a39c46888dc11dd6285450384cf122a28a468089e69cfb3bac71c4e7b8a2e0072738cd5d1cdf16742928d7e9c73281c24389d49b8337042928d5d145937be19f81ba9b8314945f54d118a4a14b46888a2a9ac301141a88d438036077a233c74d08cd34466ae8db28a4b12c429247638c2e1d8a66ac2c9128929b610687131b3d297e0d98dc08ba73bac506459b99aa1bbc39986fd1886274a292cca10b363bac292859d14be36522cdc59d0a5a00242cd81b70ba6149430282c915ee141c6884a5f8972297a2e9c59b14da14922cdc5250b3a14b42e98d610b36281262ac6950a2e0a922cdc6050b361d246f78f868b370c6c2cd8acb110607a450c45d38b3a2882292c4b11b6614b4292845b1a85149671c8db30a5a167450f898718aa304c0db8507099618340778e6d0e8e1d2429286fd06c21a8436a833303f22d6c23d85d29cdb37bc31a45258e8e1d2429287289c770dcc2324e398a5a317270fc1bf039e00726fec2c913c137ee1648a209bdf0bb40d14ddd8592280a6d9cdb31bb937a62c083da9bcb12cc4c34ddd8a5a33c23f4c7e91445373e16489f89b8f12e45f94dc3924a0b244a147158e2a367a6e0c5691b6936de16489249b6b188475686d49b6714b46684875836e21d26d8c4b31869330e16388fc8dc71b8c38e40bf8aca09b405f86d48d53141c21982330df61aa4350844b055d2fae6618bea827f005c09f4d978a0e1d1c3a586fd06ae1c4c32686a1047615dc6cb85ba92db25f4259896c9b5f2bc42598ad298db01e40b1497592ea31b463b452588621492434c1b510d136b625c8c029b5712e45014da98b2a39626d3c6311b4b3d2436a487590ea24ca3b2c5630ec9365e0348333072e365a6d1c4b1097225aa011c4c9004536862588988878713241e14d9f8a0e15e235cc6290d7234826cec2e70e09359e25c8d669b3712e46cd4d95897236526cdc4b117a92f5e2588bd69b2f101c1ea4d95896227d26c9c4b1137936461ad8d069b1f06dc2a886729b1b0e9c1a84d8b88e611d420084e09b13085402281da9b0f02542144d85887e3aba6c1c43f0bf10fce1f983b09b030e5c19983d29aff27dc2598a149afb2f6c134896a9af712c425c8bde9af3182c5a54d7784d216e25d9cbeb097e2eca696c4bf175d31b62c78c6c9a2f345c67a8b8a8d171c7c38e87131d4a18c431b85d10d1515ee38f871d0e263a942bd86831a592ec65d884b909762e525d8cbe9097e2ec26bacd310d3a29526b9c739056e14ea6b7c50f040135b62bf8742998b15fc1084b8b998a2e2a4c2ccd313092f4e009801b069d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6863038c2a827f2724522826d111d03f66ee8ade80eb340c03a847b06c22a1403a847b01fa068409f81a30532174c1648ae9090e2aea0d1c07508f604fc07e829f1aba189c1ad413f80ea11ec07e81a1027e0a640d1822d052a121c1648926852b0b24491422d928a121c4a0413f8a0e01d423d80fd03420a7c09f862712f2258c25389af135a18342b184cf0b220ef431883830e1a1d1a0d0c5ff053e06841b041a3853e068c11682c9141e121c4ee422d8592278c2bd8a05090e274a0d1c7890346181411681b70daa1bec7528295054a2af42438aea854b164434182da845b26ec24389b483472b042438aee827f0d8403a847b01fa17fc14f813f034310e430d846b0d7104fe0d1807508f603f414f813f1532129c6508c9d185e06dc26780ef043207e421d8333068e0a9435086fb1d4a33340f58c92827f04fc0d180fd053e09a454c84a7194206dc0d089470b222d3c6cb878683432e1c2b180ef13cd04fe03a847b027e189c58f413f80ea03f411681a306c211ec2ff829f027e18a42c886970db210e430d862701ee2b2c55f89870342158c2d28e5c8d2f01d4116859103460a7c54c84a715962afc57685630c1a133c6d3422d88f6189c59141a3853203f603a80fd034608b477c8697091a0b244ed4697891a2aea0d1c6970c3603f40d18ceb118601d20d1c61b00ea11ec7738c0081fb01d439280fd03463be430e84b30011068e77c8dc281fb0a7c0d18ef910de123407e82c90d3e15ec4e9469f859229ea07ec4b301f9068e77c869f0346260e5368ada83470a7c5e2856113722b7c0db86050daa1bec0d18ea505da0b6a392c6970c3601d423d87251306379430d88c293073b9c4b84725930601d477c86970c360a7c461872496330ce45c1498380ea1a5c30d847b053e3b9c5a6469780ea3be44c18a990d2e0b8c24088970db9260e03a8ef9053e260c58c8dc3090233544934b19963212cc2408a0505922b8258cc69f163229b45e2c57b1bb92c6628389b915be2b6c56781b70c0a15842c884cf0a463d24318469f8d3e2b424c1c075053e2c644c184a7096625c258cca991df20a7c58c84b3094d15ee13485910af6269a58cc4a71812280456e8c05179e06dc30684cf1a012a664c18074950b107c2804a5f87ae01bc1d68ece8ba7276c24385d293c727842438eeb1425267e6fe8ac090df12343c7c4b316b11c463a386fd0ded146654c8b3d090e2f2a1e8caaf090e2b3a174c2e9091a12045a242e9978a121c59a40fd95a2123455940758c5201d42ff80fd0c5a0ba42c589e306c218a4280846106290ba665f862906c217fc316850109f60f3417481f308720f4207ec07501fa17dc4f1853681fb278c03a80fd0a3217fc1b086ad0c521b6421c861b01ee36340f946f58a0e1bd207ec78f01fa01d44f1871114be190c0fc833315061ccc37e86f70a42149c39b8505036a267c0f4886e95071bbc31082c9154d297e077807488d704f423549698c0a1824618478f81fa1c4416487888e23278c07e878f00ea25a438089690a0e03bc32181f913520ccc2b0871111ed26a650e84b513dd25a64b489c501de08640fc843b068e0b3415281e7111525a6541850701de190c0fc88f706661c423c4c5670ac22af21cbc20d072d03f603a8eeb01fa278c28c470193da15f625a8a1a8a330d8427d850105d206a620e84e481fb278c3c780750bfe0d843148cc1053e04fc07e86d90872186c38080f703e61ae41d38b190a3204f40d085a5035211ac1d9857d1352290464b8c9b191e06dc6d4457d94be25a42be446b8842140207ec0fd00ea162c54240fd99821e3c4f1807501fa0d6e4d48a41192e2c6c0db80ef03f2341c53f833306b61cda07ec0751982278c1b080ef043207e40ae8163086210ec1a383cf027a01cc15284ff098a11ac0f580fd03ce017a07ec11d00a603f45c38b4f12ee1e221e8c3d109f533064f18626997f127c1b04c558c1630a22beca1f096a27c21cbc3970af9261e3148c5492d325a40db84b5130d32864e48a451262277c50f894714911e463c88a4095ef06dc0da8872959727240db895094bf393472a85751cb1278e1b0849f00e925a64b481b713e121fe190836a8aef141c2bb478f853201d2334c5511925166e2b385690ac22312253c66918b901d6681807485fb22b429280bf85da1e2a03ac29f017e01d41168ef9197e12cc57b422d95b23be4650407580ea12cc11680bf00ea16746fd82c90b3508b603a878f017e01d42ce84b3137a2bf40db8605094e36d203ac22d017e16746608db7017e1a7c03a82c913c501d605f82c906c201d4039841f0b0202fc501860514be21fc6658acb13f6171c0d185a305fa025a665c7330e621c4c7528d4103d227ea660c59d15be26e44a18605036e36d42b38aae8d3f0b244fa44a78ace2aca116c0bf0b3a08b4253869f059212cc50e469f94da129e56d84b30d3d08b605f859d045a129c65f8cc10592332a341c6831b3d332e2b08933115a0c0c2924cc18592158413485251979129e65084a71bb908b634f84b315b208b44a14cbf89660b2450d4ca1859227f2536c2c913fd24565ed84b51725129e2b086ef0e72193439987130a0e24542c885b90aee129c6be469f95fa2bdc57c85910ac2255c37782ed0e6629b40c345258b221a7c377422d95a22b6c56f857b0ac2) (ReplayFast.packedGroup 6 0x23c356857f19fa0d0400e80df0192118448fc4a5023d14be57a84b116011186003808f0d5a15fc67e8341003a033406484610a5e083c32246ad8afe0d246b5452f8afe17f41418edd0c5a173c10a83cf15d1118604785fd0d59023e003808f0afe33f42978b371396127c38640af815e020a047c5fd0afe001c297846119fa2cdc4e5808f003a039c48f4461850611824e5c51106860852297c00703d217f42bf80070a5e30bc591808f13951d8e3b18ac5097e2b424e5c20313952c8e1418b22985f08441128511069d14be2bf80070bfa35ac01f852e80a7014c033446b88d6129259bc57f069635aa591c64108c2173c543c41d0b59296e2fa85e70589039630280e48a8f151c2fc446b821a046a230c1730b9e0244059895a80cf2cdc25c84bf1651001e00380671a7506ae21e8148819f144c0e28224800f001c033857f03561d643a181d7038a296c1a080cf045209342bf874303ae07143ac8341019e17f42308acb08d631ec1da40cf8c520a7c34980cf0039296e0d580070afe1d0c0eb875900ce17f41a7864f152a2ba431641ab94b6019c003857f0356093c0e281ec835706ac1144a5b99ea019c2bf85fd0a5f14bc52d446187ae2ba423049479a4e251c61e4a5b8c5a058c0af895b01be2c5c04a83b1000921f62898a5a90cf186c6c141a181be02320adc779034103e6114824e800f001c0ad80f91de9056e003815b068a346c1a285f30e5d056e00380670afe17f40ad85fd0afe019c591800710ce0a646a384bb11a9219e129829902b71c2c077849f09f6056c0dc821884a7094c16682c9097621f2129c4bb113d001e1298007091315fc3a18759073f01140f581da84a7001c59180670afe17f4129847b09121c2c433869f0a0213ec20f8425073e30bc55f847f15d90e7e08684db02460e7c02f4867914212342cec59d059a2a1a2cec9b505962272129cb2300ce1674129857f083e0f5c1ed834110ce0ed2129c5fd0afe1c2c591825317d71a7c6178bea84a70ef44508253097e227a617c4bf11ab23544f84beb897e2b324dbc4071d4d227e44f89b68b3b2c8c14c8beb0b3930ae6678a1e8da3143436848a5914a26f25f5cb231797228c14c4ab1852e1a5249ac213046d0f461e88481091a2ac23b1c4b319bd08be21c8762825704ac11780bc90cf219c49a4bb3868610ec0dd4a5b8afe296a453c8a717652f1e2f98658978b12e44724b4d928612e44a4495b8c5a256c0af4b338122361a144ca6d05110e7e00880eb073d219e0498288845f3c84433822f02512c8e033857f0bfa18b40af81631e1e0c420cfc5f5033e362258bc17d0291040600b810095d3057c0b1875501863c3c021800515970c8c00e4ac18766144419181fe94f30b2c45b4a5b8026006c58b406780ce001e2bf85fd000e18b2254c3e90951019e2bf80670ca106f617d8d8a80cf019c2fe857f0c5a00f452d808f000a06f4298808294b700f403e8f648eab006c00b81490eaa0254491c3b500091ae62fb81968ccb127c0fc45c58be607fa1f7c5fd071e3612124c091166503963bc8c5480cf0fbc033857f0492171401e80e48493019c2bf82110492019c2bf803d03b6144c10a459d89721a7a1b4c40106d10fbe00d8249002a15fc033851103fe076c2ce85f10c45092603387590afe17f403e82490c5a17b40ff83b304860fba21ac3731bad10a621a8ce917b9092603e80670eb215fc2fe851103fe090c316824907df296c14ec0890009094e16486b9059a222c2cc8888849324d41d841738b9e10a42e44067807e0eac2bf85fd053a1d0c0b98071038a09240338c7b0686007404b80e7124505ce1d48a7880cf199401f857f029617f403e80710482090c124834f1db6173c2e48135000a04a43aa812b0642019c1f78455015a3d34129813301ae058407f83e702e50396757829b01c92a6630c89e30bf129e67b685ce90ef29e456e46b98d7221dc1778956951b0b1c4634a87859221ea53cc4b9160d228e25c88a0910322044dd82cb114522864508a79137129ee6bd8bea94db024417f48c39366084c52040e581ca065a14ec8c31eda0a721c7c61b071d1b6e42f82c910c50f2e36d8224853b230c536832307962a1c360429b85360a7400e4a6d918615fc2fe8a5b0752172a4f1c2a113c5296e4a5862c875300fc1d449e7820e0472214c3f90851278e151801c939718b42e4894b929600124c3c1590249230e03e8b7d118522061648880928f132c60948c38afe17f446180ef123f247c31649238276057248fc00519320572461c03f00fa0d3c00d81ec90ef0b24166887691670eac0ae82a582361e24085814885330a9414c48a7897212ec5cb47898192046a3c3c0050c590ef61de88b3123e0b1c59147758c36110415185f88e4b10dc2678ef68e1b3a8400e80e70431174e3ba82c90ba51ae616682c91112156c43d44898ba61dd416487750ba6129c15282c70912231a2bdc57b14b63592350c10d193e11c421f83688d3f129c56e469780fa0f5a341c6590949174e2e98abf15ba122458345d3978e12342458ab48af72e1c604848918f1129e47182c71401031606280c70bf111ae1518693019f033c063815a877b272c524439f8292056a1c1cde1073e38121adc2cb115d0a9654688a7160d0a665158885059a26fa116c2ef10c9068e04b80710e31)) (q (ReplayFast.packedGroup 6 0xf841b882dc8b4f0b0408d45478a86151a221c095012210b21f5c09501220fac02f41039daa040a1afc46306bd032e15f85f9074e032c75084428807100c2d34a73840e0c3252ac18509c926f605a80968d330e9c34c49b9833608140f645bb87fa16ea038c07102c5224e4498a36873b14141ce498b93c61912088c11108e7186c239497f8bfa18040cd81e092df32d444340fb808603ea18dc3b906350bae1918352830f0bac0be8186828312e425e8798819b03340a0487990f2338c45449538c1a35e2495c37b06e2374a48fc35306460f5a442c3851d0121ae26084c3171d1fae2d487568daf03d477a45eb8bd617d42a5438b87020e2a2e6c6d71c0d05466f98e2d02a23822148c5ad0b9106362e682910b8d053e0a7818c8b6b16142da47b98b0a0852084c0e30212125409046d38f721fac3698792908f2b4c25e87de9087343c37b44d58ace135241bcca510491f4e25e84b910391f463e984b709661f423e9c7d3098229ca278c83d097a30fa274c4e909e210ba3eacd09097a12dc57847c381de19f23d7c513038a18ea3c2c837108612dc61c47518bfa247a3a7c4b318251cfe25c8a008e6b1ef425f87be80cb3384032470f897a2fa2378c6f113711c264dc84b9137d1bc625989bc82a7054c11a46eb941e103c4e846b5910a288c0d9892a8d5b21ac4c581b111f91a2e3d78520804b00944244641939e0b24557463d879e254a036c65d00d918c601981248c27043408f461189662d6a2edc3ab02490b6e6d282da810f163c04386ea8b770cbc1da4597818a00721d7c013075d15e60e685618b0e089223ec34503e50e3e1c7801c8437155c10d44678872186c0868474815f10cc3068f87099611f42334033806602ba2a0c92306460012276c4390bb51356621848d1a1d134636c8491008607ca266c5870d5912b620f83d288270fd41b643fb830613921f4c56b19110f7e00883de87c70b0418643df80320d421e0c0b506290dbe01b81e103b6161c10a432987f60ca41b743bf83ba07941ddc2970082065a1d2c57f0c810e762a7853c87372fd424f8c64872b165c2668630864f0434091431b87be104a0f1c04503c50c3e14d801d01c2065a179c57f03a233f475b822504420c9c02180e100390b4e1cd8634846f1804558404f8b2a19cc0cc86fd05da1c7c31e40258f3a1f8c027802505a616cc42288410b2a0c5412f82770f660bcc4048585107e210c2a682370f090bce4218841062a097c2ca82f30e6a1ad2179c7470e961c4c32686eb077616ea16ac0f503290b4e0f4879c846f1bf438986d51b3e06dc10987c302e21f52043c3b90b6d00960f487e3072a21040d685af0b2a0094176819910ca20fc3a3858703a616142948713108616944048087077e1baa012c5950fc60c3c12f82770f6614b442380250aaa1f5411b82131085013e3f1804f0f3a09d6101831484c3158419c848d0a4e3ab452741fb8b2a0ddc1e089a6804b1f8c16981ad05ee19fc14f820d195621140f488410b2a155431c882b02f220fc012823682f3155413a40258aaa16543a8874f039a1ecc130826b03f634c416a8a4d0ebe05e41f1802484c73a840f941fb8ea21d3c390871d06363a9452a8865132a11ec262817916460bcc4158f8f09a207ea11bc1ad0b721c7c37e835706ee20fc0e682370f65013e3f1879d009e211c131883f0b6621142b083a504be09dc23687c30f6621141f4871f073a16e21f4c1b70dfa1b5442143a5862a1f8a1cac5b310890b5624387f685730bec18642638f3a013c423860504c621141ce861119fa089410885030bea143c288896f108216943e185551cba0ab47078043003a030416282ed0a761ad4105c2b70e95013e027883f0c220622027cee51082182c28283e9108a0a0c2e783a50312189c10584070e1e184c23d804f0fee0ae441582d506b20e521f4cee5108215342ca83e904be09dc2dc87b30e3e1bf41bb81b708da1f0a1f4cee510820fa43a58aa110c90fa62ca854d0a0a0ad415b864d0a420e4c2db83710fed0e967728841050617240c4858d0c2615043fb835910550e762c88842863f074423642d58aa2159c4208ee5108d098e1418d6d1e0d06664328f4906ed036e28685910c0a036c2dc864b0e41036e30285910a1a25fc16d873f02f21a2c166826704c614ec38483990e261c8437585791a620fa4276819901b6117418f84ad09aa1bc455583bb0739066616a8199074a3242345c50d0b2218146b9862087631644302831105da0b6c3a5864d0d15062e0228aca825b02dc0c2812c80ab028c0c58f5700a90dd61ba8e7480df0ec42c08cb700dd2f1e77a81e08cdf182c33744a9898a12a226bc07d09ad206e664881a8c77161431d40cf8b0e033a3aac6290ea9295e13d8096923f161c38546ad839a1d0a351c043069d11de24f821888c3127c27d44358b5a171a09dca57167a123c5f2408f8d461bba003c007011e04ec20f857f0b9e171c27e84050b5a080c3a1437f86fe374421a8de08837043c23a836908e50e3e4f1838e8277023c2bf813b068a342a09dc57f000e118410a85110bea17cc67e808f0d5a007406f808d01be15fc10a813b0192247c28885e70be61d642bf8c2f07a6106c23b84e1178d30be7238ecf08f12c8e0868c9f0bee1912230c007011e1ab42bf8cfd0682007406f815d000e) (ReplayFast.packedGroup 6 0x28619783ba805b00b405080ab1bcd00b613984110dbe1b8479d825906ba053c70d8deb005a388a1b7c03703c2143c1b7432f865e08da138c2710ed637b41e28e2684e7197c3308f3b04e60d742088e2509e6384a587c77b09862e4a566c63b0f95235646a8acc829f399471b8e311bf213cc0a74b0d8902122c4734b058c32066c3ab854b03c22ba628a83ba916315d43c84873923621cc13488b08003000400240fb8efe03ec0ff4aa38976130c0124a9d953a2af22e5c4250b952a765c18a5d85922772521ca431c2e059c7084a4382de05a4717484792ea31ba170c847102212f45d740cd82fa0b840664a41945a133c5034a3f8992131c5a84997932e3b220b6c16d02ee38522cbc0350b2d24ce0d981b5126528e626184bf0fe1286e0db8198941b2c342608cb2818f17e40cb80c70d3127f605c842c926f323c64a47ed883e173c1eb80b10ebb0f5c3ae83d28c7724dc3f6443788fa17cc31d4255890610dc263825493db12dc5a949e98872190c24a84670bea0c840f949db839a09e4662835501660942088c4db022127162b48573156d22a645485671139265e1b487408d9f3b6c07d409b81361b3a423c4bb098621123f1c847098212e43f1494f953a27a249dc90d16220b1c51a489f913e24ae1648aa2921331ac6388ccd18f123ae1648b04912b2c3c44a8a3291172adc4eb82c916e1119621b84cf08c921d62c085c69063130c41847cf8c12181460a4789928e31722fac0e319f5053e0b3814e87db182c67040c9854603221afc3ed06bd0de61bc892a873b181c1ce43e78c522ba203ac51b00e90c761f3831c8bc317842fa43ef89ce0fba11fc23f1aa5185e30b8c9e88071524201412b9d7a04aa256c5810959119e24a846682b718740ad44d18872134231ec17b1e3902ce059863c845f17fc117478781861e2228bc2a910e9056e302815a85430a8428b46dd8ace242236ccb4516ba132c5a9406b82ca01ac1eb465380823bc20a7c09d029d17d62f385f50bda32922f4c25f080e16fa2bec2810629137e0f686c30a26089222dc43111d617a202ec05d0ca506a628782270a95017602e8a410352125c50641a9948601745208ee508b6276c2be81a9147e169451c868d0b2a155c1ac8e8880bb017436e89fc80bb127c2be805d0246060c19389970af9017636c80f3093e0174759850080bb1f3c36c8113093e15f426281a900ba32e426f8a730a021e1c21544df93b6290c4e2888b090e283430d843908ea07a426f81f29117023c1828e488f9f127c4a7857c8db3127c521857d098a06a451f86d903f208640928a0d064a10f401c801d03d628e4618859519d61d7a3e4c0ef024914de24f85368e170dc467a457d8afa24ec506457d8afa27b438589c509fa0c443c3c2fb08411c2e52181a914ba19dc520870b099e286a385c2cd1116290c51f81e91a7a28e2380c5890e151bb60be8144835306a4380440586d63a1a0d4c1a9190d0fce2ff84168353101420f89ed0f9e17fc202841f19de06a40c283f30f0d06a637681a908091bb620284f7087214dc202841f0f91101667785c70dda290467784c50b1a1014280847b14861d7c21a8c9b03d2222a518c49f0a011bb624b8ee5141a189c24e89fd0866276c27b847b19de131451c860f06b23bdc37682b70b8e28e44ed84f719de163467a8cf1146133d628285510a7133c667b8405086933be2c0870099d7121c4ed4c9b8ae6276a564c58704ee2b224c9cda113251f5e0db86728d5f148c35782ae8f231e443eb888b059a2712647cc8f1926166464b4c8f8b2216546474c95992a32742c78c9a99d3185c23a43bb87760c3a670c50d0b3214ea66fc16d02d6023a157c293055d2c8e17684c51645337617b829f0c7132660868c991ec9335677a846d01e20792668c52d12f1175e0db86fd0d56175c2914ccb85de3e1a3b5c2711c391afe3b586bf11a1332619583669983005c00d8bd30b6a0d4a35fc6bf0ed60cd445f476b8ed61afa65fc2131abd32de0638a6888e3136427f83f508e132d607a82190bee10ec21e8e1f044132ae14b82371cf5050e0618142994b0cac1b54c89919215a45b94777859228b214dc6010536248c2fc46eb8dd6281a352c94718f119a635287770cd2159c2ad8c7c8cd31ddc644851b0eee19a2650c8370ace343a11cc2390a4532462cf8200987f160c0e58cee81930bdc58e80c9058923ee2c1827d0b9d0eee1dd846c8c070a5c078822087df181c3028c3f18a20fbc51082cb03d223ea1f7c6050c06182460a860718a20fbc086849903d207ac2368c91087e0d8c23a4c919932324264fc51506c6152a64cc041006e0482648c01d01c22f1a1f7c6050c0e31443048c150c06143c6488a21021a12641f7836308da30be0ec8c2e87df0a5c23a85ef07de11b2648c605059623ec302860703d2314262ac58904a1310e26087f4987b12fc5d04c0f981e132c61b45e98bd217dc16245df8bfa177a61cc3590a7d00061138000986328e42aa8a3e985f071c1874bf5887211f2321c4950c852e3e2c785570b6d2bc62c381fe956309dc18a48378ace149a3b4c18509c51c3e41b84c10e1d1a9e00e8ea11bdd1a5e6688cf0895f162434b40a5895e02921dfc19b0d86080c14683bf0eb2011477a81da8d4b1a94353876917052a860cd869887c312142458ace85bb))) (q (q (ReplayFast.packedGroup 6 0x129421f88a9059a0eec1d387831d0a39dc1b98795096e22ea0c6c1e90742029c097818d05b904be26e812e831b0a5c300861903d60eec28a832b0a9504be30e84a5087e1e0c6dc40a785ba0a5c3008619014e03d424f8477032a07e42f788c0814f029c1d082dd0612219c2d181e911523be41668297031a13dc14e8147025e065c124846d0232045422a862500a10a7645482cd0c020ee42a385bb0b2616043f6418d950a164a053c30910ce0b7414b8601074207a430c818d07d6152c0b28cc9053a18ac00280a70b8d0c2616e82970c021864433830901ea127c23b819503f22a142f7843d075e1a62184c1e905ba22a419f886703d2321c27e82cd069a17042e186bf0c4634d41848d708b27165c2b388d1097e237219fc2dd0742219c14b860103d222a430c84d1069a06342c983eb0a96262c19f43eb83d62ba219fccc907d604c210cc887043207cc19f85f4910f10ec75085f5068e07e20c6c093083a06323c1c8870b3615cc2b38a8111f9164e2c980968edb092c3b6824c887f25fc21f85690a932d242408b38887f22e424088b687430e8421f82dd052e26643c18638887f0b744cc81eb0a92196421f83ba9333185c16e81eb0775221e644857313310b760f488a9059a0b2416e8567110d2686075811a9333159c48743a1893213ec1d0886693170b3435f4819898612d440c44d18b02314a1d0c4db074111be268846e9153271445443a1874214024bfc5730ace123446e446f86a211ba329c653037524d62608ca2853f0a7c17b8a4b163923ae4758a288e2f1c5c575491b85020c32463c4c1096620ca433c8c710cd244e5858ef90ff1242e4cc8a32918f07a430e8174918310f455048bd89722fc244cc4b917d90b6625d84b91719015e49a805705b1221644c8a088fcb1f943e2487b94ca28da433c61d0cd1180e0e7860290031f4c260883e8ffb2c2c3fcc2c9145d1fd620f83c3095e336c39e46df8ffa130459e45f7939e12cc4e9447588ea1b7c3fa45978b2e17da3bfc77f10011eee4ea84bd0f751fde24f8cb48fe716047cf47f1892211ba2cdc6d90992133c5a345458b362ce2279c4f30a891fbe0ae863d023d1dfe2608b408bf317e43f8411d82c605741d5863d023918463088b408edb00f40f0476b81de058c0ae803305491d6e25e87f88ea712f44004745897a1f6a3a0c55d16d51b8614080968dbf12d43f7405580aa130c25e8b2880ab1fdc25d87ee804f05a40138054807f00fc0b146cd81de127c0b18501075207e235bc4b516a917a62f4873c8d6b12c45ad46ad9ab22752330cb61090a2d2a32fc17d02b906e629b80ef093e13ec0dc815c8cbb15a42a788c08bf3200424087f28bef28e459245cd94ba2af22cdc4c10ff1165e26084bf0fdd0f2e77c83ca85eb096c17a45718896175a2afca79139d154e45e89d4895312a4556454d8c020a5c66445458fe212dc59a454387962ada27fc5fb1d5513ce2598c428347068c36a44ef8b1201f412744ab859227620d1c1a30e0912a616489cc88eb130c25b8b26867b2d0419e8b7087970b244eb421b867e07ca027c54d009d064e286821a831f07542c383ca8117064c045818e88c73ab42ec4411886611321f4c5871e010f0e03e8c548773160c311437d8b1e16da1bcc5050a9a14821bac37506f231fc2b58b7886f3157c2a98b7086eb231c486855112250d7e1af8ddf06ea3a0a1b7c33719410d7e3a283791bb10c6e2c283450eb50c5e289819b04490b7643d82cd13690a8e35686b4829b05342e64155877a251c13882c9078505465b68c8514fe325a0a6c15102aa05346f842719ab6290450a420585f60c420d1c2e7126905d60ba859b0eda2dbc2b9890a82eb05d45c183e9123505d62b8876d0aca231a0a7cc7514a22f9a089c353069e040e2c28742818f12e45eb40a9986e12cc5f140a598ea12c462c40a196c212c45aa402d806e066c102897f00be024c4dc802d0a8a028419089e3003a0d9c08382731342262a050c61906de3bd414b8113029e0eec4d0832a805b066c01b820500be26e430c8535016e02640498091001a0eac4bf831b0a8604bc0ba81a305520a5c77c82730bf23a8c15182490d920ee432d83bb018e028408c831707aa02943488d210b5e08ac1af837d005a3a0471f8e251d0a13bc054402d89fe0b7425486d9020628fc714827100590b7674782dd1ced0df67158e8702063a521afc35f06fa10441b988848823388473986b701510ee601b805f14da053a1afce791d0e0dc474840a5814a3862151c35f0345096612c89b5113a0b2c55f425984b20b24546425993be0b3443d41a383360814006803700be02dc4dc831b03c20dbc294897f012604bc3164175806e066c102897f00be11ec4dc86190636150c00680b7012604bc0ba836f03fa078429481db0122068c1d38258834711ec14f89e30546047c4e581a30efd07f608680ca82eb11ec30c80b7052e09cc2fc817503f90d7e0898ef4863700dc1028b05137107f675087a902ef092427f410382ee118c081835e815302a4184875303fa1a2418382ce814b39947318e6b1cce39a471983b901490b7616e86cd1e76197436f84ab063638021e2c61b08ea1d042f785f704e50e3e16588e684db099413689ac86bb2c3c411432f9d4206ea139c867071d09662cb811e829f1864055c2970589) (ReplayFast.packedGroup 6 0x46a037c085000601ba059c3f507f21d5a037c50f084e16143dc8743068230bc21385850e86143c1cf87b88007000c042857f00de272c00880b3019e04da059c003016628c4037401180220d2c084823c81670214001806f016615fc4e58b3719fa04de75085f508ed044625b84c3174102ce001841f0c3a0214003813700de02cc1dd8111098622d42ae8b2a82231e542ae87fa8213272c2fe82150be617b42f3865281671074212857f139618643ac8d6d0a1e01144ce809701660d9c3ab81eb0b863a840ed818302560a6a059c43909220442037c61d010a001c2bf806f13b60214001861d000e01bc0f48515076901be30e8085000e000c0378109071a02142bf864f019e17f43ac850f05ba18bc54a822904fa0d54059824c84fb02143ac83210eae09fc2e1827d08aa13f213ec0050bbd04262bf85fd09a21fcc20f810904fa0ffc21a427d84fa252c20b41098fe609f420f84d10bfa1d646b685a30682105c084892280df18740428007000601bc144838c877715cc2ad87a10986234a1c6c5970ae6156c43587a085130214001861d000e1454037c5fd0eb235b4022806f00320d04192832106463ba43738a950eae32ac01685a3000a04ac1c6828880df35b4287857f05ba13443f987ed0b46240403743b58b2e1dec2ad8cf8874718745e5431b830a362a179c3e115c61204569404b80962a6214ac107005a07f609c80c5024105ce30d841a800702140fe861d000e01540018295010a07f40b9861d000e0bcc2ad831b07430b2417c431b8fce12f458042f3852e0bca16ec57f0e5e105411241738afe0a0c2be8172852b021430e8007000607f402a85730ab623d425a88d2847b0844112834b0b3d07f6042857f0c3a001c0a3881a833f0a544a0417f862e07b20a3c9cb068a0c6c10a85130be904d624a8bf4819714444cb408d93c6007413984410097051c06840038c3a0214003857f0eb235b4001804b00a3011428780511396278c0f58183003a3a842fa814701190146022850f0c3217f45e9834f094a1ea40168139074607f4090404b810a1d646b6804506821864287800303d6007430e83450f52129401681390bfa031406581208007186404287591ada01142bf810d0006272c21c849509da278c6c581850c71000e086861d010a000c02587591ada0114003857f0bfa0d3c3278363152a00b467486831de61924367811a80071d646b680450682278c2fe850f0c320b7402581e90c72000c02881098afe18a41da82ff06aa0f5c1218f0880071d646b680450682278c31c81e9078e26741e78423021204d409585c3047a07ac00183bb116204a2084c50f0c3217f4028c7751541012e3ac8d6d008a143c29a857f00a204240bf89cb03d600b40c1801d09ba2df463d8541026a02ec0b08367058204cc02580d682ff04243ac8d6d008a15fc2fe81e90c9e3b6c25287a9005a04e43498cab05761ed40cf41098eb235b41a284a50f5200b409c86c480a3001c1d087591ada01142bf81eb005a01444e58109003901466b686190eb20114016810d0a1e0b742bf85fd069e193c1b1865907e60d5447d8c5b050e24041df82fb02fe01441d143f3966613821d0c6190a1e0b743ac8d6d008a0d044f18639071b0bec62d414d979212cc60640858a9e0fcc1d0814d071a02143fb85330c3a1fe42ad888a8acf17fc077849f037207e42808ce70752058a2a7c085071a05341d083f30ace153c3fb84ab89562ae22a6c4bf1019151616489fa87e70fcc2a2854d1df215a22a6c545010a0e341f989128a8b0fcc2a6855b0a8915a62ad838d0a85153604283f3109613045f645339616156c55b43f38ace02142a7853307e63be44ec45338ace02142a78b3b09821fea28ac4d10b022a4c3f643f38ace02141c6854f05922ae21e5cee10ee90e861f985330a2a0e842ad83f307960e842ad83f30eb514ce1d0855b16bd14561d0855b07e60e3455b43a187e602141c683a10dae1ff21d0c3f3010a0e8221fc2c914150fce042854f0ace2d842b3854f010a0e3455c82c913b23be425e87fa87d72f5425b881c8773004404143a19132317a1c6c8670b66053219fc4bf17c10c2651182cb11f90a7647482cb1411053604280a78dba197436e8741117d021643380a7010a0534212841d040a025a0a6c08510ce029c14e814d10ce1864053808503d2187418482fb067e152c16085f306e6316c1fb868286e7047c09180351d650cfe1fa8c5a829b219c0538085029a0a762e18314829b029c18482fb10ce316c0f480850612186404983f50a9607ac16085f30a2a17d4071408590ce029c0f488fb06120bdc17d808518b6024c2d185c70b020b040a6803b162e004406187cc829b187414e40859462029c102808481c7046c4af81ba810b17fc43380a703d218641848c5b0b4631ec1f9808501e6038c3b081eb0a960aec19585f4810b316c36b808502c605741d58787162d021604988fb010a23ec0ee8145029a12ec25884bd100d0c2618880a685bb168c1b2854a854712e425f88ce853b1dec40c838c831b21a4441414d854605343ce8569107d060e2ff8ea1153104be48782cb146d02ae46b848511b5029e16e82970a66029c16e83a10c32219c0c685a3025e1da42718183015504be0f483a1014e04bc16e8297031a180443386190b4615340f58ef90c3a)) (q (ReplayFast.packedGroup 6 0x2f42201cdad18e50ffe27884b1096e21221fcc4b1097a20ca1f9c0f50d7211da1f3c2ef11590f866cd8be0879f300c260885a85470a8c46d84bb11950f2651284b913f50f1e25b8b88877f12c440443a7874e21ac2a643bb8e6a13045da435d86ba32c4410435d8982130c5c8427f84fe0d721dac48b0902281a0bdc903090a23b2060c1250182048a0acc17b02b2046a1d9c077187d087610e83b2867f303c264893e85b30b6419f8ba88767304440e43a790d6207a1cfc85509822ff20bec43f15cd0336066817d09d6065a1c6cb0909722b7a1c5c38b104e12fc40a438b8982130c5cb4389960613045bd421d89822dfa0edc21d0982076a13ec7d310022f820a0c27d0282236a1c2c4b5097630da192c58313b50c6e4aa84b512b1092612484fc862f0e2c1c48dcd070a375216ec4950872086c2fa86428537127c5424295898212cc41c4289893203a213fc4c1097e204213ec4c109721e72131c487091a2f2211ec2cb13ad08de01981628353368c4b6417386821ee2042c03d0082058a033c93519521efa029c44102e500461a1827e8007014c0088003010a0c7c0f481a90aaa3532029c0530ada15540338011010a08dc1a281e9165615b42aa86b6846f0214008806700a615542b6814703d22cac25d823d16c2074c0e0849f04c5051e2c2814681a307a435d40c994e6046a025c43d0095014e00182370552019c04280d10ab603241a28b2d00a6000c2ad806719fe12ec5b240c9800608dc15480670022021411e81d303823a8468d80c900a5034611b800300ce021406882a900a60d145dd8cff097631a2068c003046e019c0088085047a074c0e08ea11a36294c064c0c90b0a33fc17040c9847a07040e98ea1139608544f1804b0bea179c08380c901a21bb452d423d840217cc28885130bea06ea033c067047a15b42aa82371675019e11e82370aaa15b4033423d800608dc11e827d0ab6000c3c7427d800612cc626423d97f2156c59f423783d200420d4ca3b0ab62772055c0ab17ce12ec5c940ab897234b2037c3210789019e2598b5480a7187454e855b0155012e0e986468023000c03780850096019c36b849f0022161c02985291ed207e2008c9cb00220c5c09b411383d627a2084c4b3097e2e8a033c0671df204242b684f28213019c77c81090ae613ca084c0671df2000c3d184c111c1019e03385730ade000c4ee82cb00cd02ce188867509f5019e001806f0166021403385871dd2000c6a8804b03520c5414680930172298408940678166021428782150212033c033802d0006354404285fd046e06a42d38310846f354436781a90c5a0c5412183e680cf187c02280850682186400e850f0096000c2fe829509320d0430c80670226106427e41098a1e08540228108843b232c261879883b712fc3cb40b3810a143c2b0804b0006354405981db03530b240d441db862a0c4414680b50b4d06a611e856d115d02ce3a185851ade186435183210eae06a434884fd016619ea087c499064d012e001804b00dd0246048828c820b0b2c51d410181720a32055ca531475023648184b911c101be037861d0ab223142ae8b7680df15cc2b6855b1221014658680aa80970214287804b0b0e033c2b0821500a2272c1a2827f005a0ecc00282c10bea046a028c61d00a212943d4804b010a143c2b0802d0272177a028c04b010a143c2b081d70b0e08540678619000617f4028843913960d1454c801d021e0ecc002806f063611ca037c5fd0a1e15840eb8587139610e454c8215068a0ecc00280cf003a043c4f1861908a2019c04680d10caa197c1b281050b520222028c61f021a012c042850f0ac2075c06786190bfa01441e2836302010146086804b010a143c2b08587042a01bc30c800300a217bc2f8864500ce19641b28e4708060224121836307ae0872033c3c903510146042850f009615840eb8587042a033c2fe8775003a0d0402840538a1e08946b7862b06960d0c0f5818280a3000c029806680970214025862b0b0a01440ed81c703b23be461782371d422c4a0edc051010a000c025858503d63da40ed803d02c601542b682e0847b22742b78abc80a715cc2b682a311c10146042804b0b0a01bc30e8d6f047a024c4af805104fa0d0c19084a500a509f6042804b0c5635bc02881eb04fe08f4049895f04f909fe287834b030509f604285850d4618742528124847b02146b7800300a2044c19087ea80a302146b78619000601441928321045f06a432c411386ce1faa028c085009635bc315850f0bfa1dd4028811313c608ba028c0851ade00e41a5804b021a02142c289a11625012e042850f0c32000c2fe8743042a01140258093051a3c9c18b81db052e3be461783a700fe0c8c0958004809702143a1850f042a0114001861d009608f40288ef9021108f610e85a90c2d087602289e3069e18e43c084ec809702143a1850f042a011430c85fd0c3a0d141a0804b0f5212940f58101852a0072025c0850e86143c10a80450682278c2fe810d043a04042208ef901c2012a10ec0850a1e08543a1804506820c5c00e414f891e053a084c31703b501be042850f000618740378587042a2674287856103ae161c10a80cf016617f4221842713fa10b41e783450682278c00e861902121c0417f89230c72031425289e68213041c347821d018a) (q (ReplayFast.packedGroup 6 0xbbc5268c4b096e21421b5c5951aed0d4e2f484c106a50a5614a83ee8447088c26084b712d5088e3d684b30f61061e39585ca828734840a18223030d0d7e199837886a712cc41e4335973a12fc5e742eb883e0f6c175875c86631ac420985c68647065c27d4213952e084c4cd430f95120f62170cc0509663162167c5050a7219b429141e5858612e4423897503ca100a161c2c312ce25ea049c0930b550b0e603892d18050aa623f8bf284bb09741548bf2857b18e45ee84b710490ac629b85ba85530cd419c8bb884bb0cdc19c8b94832b3a640ca4227896e12f45cf42098c5e2fca0f2c59518cd077e40984b71749066613f83a703320e2a0ecc9370de507562d2808904120202087c9470d4a1e242638c328183203c170880b0a4a0cc201ac0c10069028e20784f4806b028c0e3810f0069074624887f1064211ba0e7c5250715072647184b91209071e36b881a82cf059c0b480ad0ce2035a0cbc3f70855062e049828c81db213c25b8c46806b00d4365818a806b03b401a419597062cbc2068b66831700d4051c0ed014500d636b80348223044431041519a9626ba027c3910c2d01160218352806b011402786c90069013e2368045014616cc02740a3832e0c42027c311009e0b04091404f808a0c54188853101c2013c14382b10082180436181e505860bec2bf875903161fb424d8c7b012d013e29684a4806b065401a85b307810116060846d008a06b40e880a302a207a4027416d8a3230b444d8c0082a3215c2608bfe809f013c26085ee808b0114051815102da33920a8c46d008a189c05181d502a2020438d835c831f0dac18b404588da063c02281c70392028c188819701c211cc1ae41c99a860d4a0e3c18f014607541a681c702a2020438d41c7831e07541a681890bca13fa0c7c0a30c02063c18a8311032e0ac40e3828d012602e436f800301020c5c1b686191991071e15e818f8146189425180a319c9045673c8de106fe0e1c2098e9082231ce415b81108147028c060c6c908d9028e23681df01460454060416d86be0c52060c1d10182048c001808103b2071c160830d031e1b0a08ac0a303aa077c30e84a5062a074414680b90491028e19180a30246080c1f140cd90de1532051c323039206fc0e781df03d207bc00180810c3a0c0415484a509ce0c541888901032e3b5c070811502da0d340c5887f0c460f3427e82270aea340c16780cd060e0974344865701460dec1c88a4282db15f40f481ef0c3a12941888197022a000c040830105520bec2d2816d061e0e020b6c16d059d0c3e1ea830f075a025a0b6c25d0cae0c1c34484e709ee3c7c329816d01450d7e7d4828c8647077c18881970082079415ec31500060af20efc1df08d9028e051857484eb238c26087a483bf0d7c0ef83110d92065c07084731419063e0c7861906460a34348875683bf09d40ef40a38136028c6fa41df8d920c54188819700820d7c0ba82bd03be0a3400d809301720d4c1b383170efd0af604082bc87830f0402f4323852e1804195801c8317062c19181c706a5162e2cd86d9147e2da215ec2450c4508c611880d6832f065c15e811a87231dcc321435f8cee206a051c0a303210c5e18b835e8703162c3114045808601140ca437b81360dec1c883811bfd0dee323837b1c0515d66ed8dcb0aea378a329ce971cc215d474646479d1239fc2ba8e5e8c8b1614780464392ee2e1231cc4c1096620ea317c4c1109d10262048bc0809f2fdc5f7804f1805189642c84c11801185e3b78b808bdf213442d804f10a1053e528814f167d0fbe5ed84b7104504260848914822311d41f786170222187c2f78cad096e205230fcb99096e20120bbc6c10cce05da1c2c385174212c45d54617896a130c41e8829195a20d2088c111101917e625d84b5106117be5d38b27195a2e821e3c819078e200a2f4c827096e2f7a2a0c9650f5910b62a084c308590fbe30483ef096e12d4402455d8aba2b1425b87dc8b87170c3e084b30f7d170e26084b713e917063cd84b30f3116ee3ef84b715a115de37e87130dee36042bb451581de14521f5c8c707d516d642084b7186d16a63ce84b711e1168e34a87611531164e303860915cd0c0e18185b88ae701d43f744d789ae12fc25c8bac8a6f130429b4511866614422b7c61d000d15b656d84b315f115a625f8337155d157626184b50fc1156e2ad8ac309762b4a2adc4b9097e2b1a1f0c3e11b3636c22accc35096e20fa2aac555091a121c4f9455593a212044e7454f8c3a205c24385f88a9b2f342438b3e8a93123c2438c188a831ef425a87c0876b0ed44f9848513ed098e13185488a6f12cc3f045358f5e221c23e453386e61402239c1731d5e11ca28ac16300ee19f429b849f0dfe07e2288c1ad09d513ce41584b71815039e07b80e70b3d12be39e8acb095d13c6671887903662482275c5e9078513862bf87ed09a205cc34044d7972212ec5f2437d881e0df2264c40f17510efe1df88068917163c3858b8e8197143c0654375893e1f22053c0a706e91196306846488e705cc2da4451883e37a20b9c51102e50ace31582b3049d110e0098cc081b7157406d41938c1e064a1cbc4ef072e135a216c4b713c9109625c8ad888470ce419b8a66883701e4023414f8c3a053a20ac41516a212045a144198762146220ac487091a) (ReplayFast.packedGroup 6 0x10aa00cc01900a502760888722812b10ec10d40059c8e00142008781030a1394234862901663bca044cf25012a18a40f485ad0112081c1018117010217b43158225000606bc09485e503120bb46a7893704f2077c28f843501fe3bcc0b083f104b6083c056818101ae05bc04e80bd075204c20aac155053105de287817e82df05bc229411d913e2352084c2470187057c0b180c3162d02ae199832e807312f43e2401188da02ac01c8201099a05dc0088109076203bc24f811c8023143c57886290021080601c80ab08da18740bb81e9113e12ec14c86cd076105de055803903d211b42034039877200e410080ab02ee03bc19582fe840311b4055803907721b3409dcd1305923522084c61d04a60a6201cc109007202ac23683cb04de12441004109815611b41f4813b081a0c64084438199a60b243b1410988da02ac1a180030156188439c864d08da042218cc10d09323bfc238842b0a0104ee01c85fd0402179c09d4039863202ac23685fd079600e4137431997160ee4055846d000617f430e800700720d0c31087390c9a04261fa8109063216541c0406f935627ea01ccbd309320434193811f007201bc351440d8ade0ee2203c8a1097e24ac3b143e98ab60b244c2410989360424181876285ff161c1f48ac1000a197c17f432b8ea20d820bbceeb01de127c0fc834b02c605dc2c3832a807f03ac01f43f58ada0b244d443e791560b2c4e143a1874221b21dfce9d0592026a1dcc0ab08da0ec62ae82c908590e262e281f2854b12541524227844e0efa1adc35b138d0da644b805c86871824303843f0b2509be30e85d2834f0e2416483ba8243043424c8120834b0b2c49041979142120444040e78be6039c0dd413b8be617b40d240db834e07b2055c0ab08f6187418a80db000e065c09d858704ee09ec108895f08e61d441a583430e1a005c137413b815611ec18a80db0c3a001c0cb8003039e18740a7813b076215ea0cbc501032e13ea1aec20702450a9621c84ed08ce0da411ac34303e5036e05580db046a0f9c10284c8846b036c18a84ff08d5036e58980ab062a11b400182350a32105406d828305490c8e191850081b702ac2368235082a146400180db1ada0a961d880cc81b7036c43e81ec846b124423c86cf0401073e07786311a7503060608485091e2d42060c47716d102ae06083150156073c2c3827704f61d44108895f046909be2068560846b03bc1528eec839f03040e78235015503de07b8162846b0d843b5401183d600420e7c0c101561874003835d0629049e1dc8718815702ac2c386508157049c0f4861d0182001c18a825f000602ac18a80c10c3a0406003810109fa062c27b831105f61392093c61d0182001c18a825f08da000c0e7828101560c4468182fb012e00ec093823509b213f41fa8939162d08d618882ed1a061874003815b0c421ccc39c86bd0c9a0c640478957098a0b0c27e84bf080e09bc2df823513dd02ae05584d70a4a229a0e7c4a303d9030623a83151ada097c001861d0182073c23a831509ff35b41aec4611462065e05c8196839f11d46b6831504be000c1ae81cf04fd13de0868479093226c40914475862a050c235825f00061874060846d062a050c235828305f111ae2308a3101720fdc215857f0506137a092c46b02490a8e23a82a286db076c16583ba85f30be4165836c89eb11847d18a30899310e424a861b021a362a251c013002e2f4c648449d85ee08a224dc109063229341c04491821a126406543e387c6046a23cc4990c250f9e2fc83e688ef121c60f447585962612239c47b064e1ea2237c6c70cfd10362c385130b3e01dc07c4403897a28921fcc0b512be017c24f80f303f10fbe27d8a5506190f9e30f848708e90f562628ef6879b32b442b409b9c72123c6b1406580ca026a1e5c3d10592155206dc3a70716076c13f80db06b909b61368872878f04441d6c33d05620b340df426d84da2c7c13683ac81e30384078801c809337840248e048783236425c88f0875b099c4a8439d859a1f521c3c8fd097a1e7a1bdc4b10f350db62d484b10976233219ec5c1096e130446c432d920a12f43d2432b88ee17cc112431f87f21562175c49d0c4d0446296811084bb183c12e42e988420f5a088cef902210b6e07a82bc8223044415e811107e63492167cbb90976318a142c40b099109761ac82ce84432ee4261884e8427097419e41df842632120dfc1df098612d441d41878aa231aa0b8ccd717e504462d8831f0221050e3bd83c6822307a477c837b0dae050c08885811df2180c0b8807f05d60a140c3407f80fe02c40c341719df2206a095c3590739044636b8ef9022211b45b181bf0c0219240868203005a04ac08d83cb02e1044677c800302222c4a0b8c61b052e00d430086030c9204347798273196e00741968478822304441748597091a12dc2a7411182b604441ae41438dae07a414b8ef9044205c432d81bf0285088630185a506da11ec14b80350c020b6c30d8649021a0884536828f03ce0f1400e808906550b6e01a800306da3be41f5815b08da06b41e88519082a033416d82ef0fa1088614b80e1070e08821c8c61d0f510e1e083802d02410db636b8ef906d90e0667c84b318790dfe282853a86db0db41bdc65b02e206fc14b814286db07a401a80030fa20ac414a835307ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1460328085008a000c30e851b00e2014425282a3008f162402340718bfe1f0c69d80ef00e201dc0f58ea1065e0eac07183df01020afc2d14037810a011403280430c3a146c06d8127006e0104092412783d6078206dc5ff1a7603bc7768077048609045e38755057219fc0d582a0810b01940338045010a04f423d80430a62000c0bc81ae810b019417c404580ca010c0228085024e036c17b82a3020b01f40614085808a01940428105024f01140328066810b187402284a50f52019411580030a36052448b8067029602140068243022a0e0a082c2a30d8e13ba042c3150085011635d85ff00ca010c00180451a760eac04084590629011603280430a62000c0ad808504be011409386210e721cc415b86e9020a14140fd82cb13ba283c5238725143907ee47688c502f70d6429e4105820a2442093c09b059605ea022c15b008a188439c864d134e049c2ca858f06cd049e10782cb04a501160ad847b01360304022859503f614144d382ab0e3e1ca437e8431024d0216042806500a61624363824a810b17fc0018085048a0034040862c810b146c032814900860ae410387c306263bb404282f706a206ac68d420780ca0be42c4851b0336081a129c7a1097a23fa103c6c70ed905e63c282fd07fd0466086861b003229a46c540b785ee030a032cab10085011e6de8dbb0c5901162a486608087000c28d804700ca046408680b70932167408988a1091a0ce46dd8e79023e0114021801b06c60f1208cc06511021824023861d016e167408c8153072622820a9c49f027b07ac10c41198b3a121c304861d0a36047425f836f114206b428a8052816f019430e82991146019430e829904a61f0c079406583d2011e0328047021a12642998065008e043424c80899dfe11c435084db012d011e032861d0686011c04480b70ace22841c9859c816f02240e5888100ca011c2c180030b3a0cc424383591d0e127c18c408980ca011c13c80498b06173c20e8290808f0d0c03280030a36011c02488810396167428a84871142188419c846280930194023814b068608ac001851b03de14541e580b70b1201f433e80eb02be037c19587330e721bf415b864d011206b41e1812b02a6012408c876708862b2c174813d01f101260f7814b040e012205bc065008e146c28a83cb00060d7c19587330dfa17641da84bf00dd011e1a180650006011c440859d090e188439986fd02f2072c2828359016e08cc26088a08467127c04a840483970f9c16482cd111105e602981ad0771011e1d880470631054e28e833901fa01bc0a98982825717344cf84ab0b2a0dfa044c08701120ce441b408981fa260c1bb854502f1021e2e683770955011e04381cb008d021e032849f012a079c09b40658c3a021c0958eeb179607bc043812b1dd6043430d822b000608cc1db807d04de0bcc16280891d5636ec66c811900ca32ea179c5f10bc63aaa119c08702563bac5c5412b810e1aec17f40ab892a00b41934087810e0e8c055861d010e0a64440848500060d0c31087310dd23a941de8f8709960bb422d8d1b0666210c3c840ab810e02aa05bc4570da502ae1ce81d0810f0d0c001861d010e0bcc05580b704f204ac1e181ad1b6a0174164842510c104ae04382f30006187428d84a5069a0d7c73c40b78156021c001832307d102ae17f80878686000c07980ef010e0ecc1df86210e661bf409586f703ce02aa043c0ef0686000c1df86210e661ce439886fd0e260adc326812b0a0e1b5437b81ad06660e5c05b84ab0b9a021c25440b786660cdc28e81bb086208cc155805d016e27ba1dcc6210e661bf4339836f076904ae00183bf06561ce415b836900ba0b2458a812b1575011e02d8046876b2a944f543a995b20b3446f439389aa1e421bdc4bf02390dc66da8790838f18143048aef059a23ba0a0cef9038d019e0a082cb00cd0d9e48c805c86bf0d9c19c833715ca0d7a1b3c367059215a45564367939a12fc4e7435f86720cdc561407181de01c2195ca8311ed03ce3ea82c91a39011e03d80f3068e011a191c34305e6188439987390dfa193419183c9065619cc2ec84b9035a0ccc2758a2886471ccc37e873105920c8c25c8b0115c614143398433055608ca191c7390c9a1ccc37e8ad706462b6a195c9ff13f60c8e33985110bb105e656b8179159d0c662e182c905610bfe3f182c900cd0bce17982c90769046608c867c84b736546bf424786ce3ac420084fc81d703ac636405180a20b2c1da4149803629c2093c35f03e5009e69f8d991976009c686403b8076049c0a4421b8b860b2c19e420f88061f1a101cd93137d076e2c6857683a316a425e837a835f06bc25884b7108906be61d84bd107106160c284b1096e1eca0c2c97d097a1ec20c0c3af03c5014e2368053076105be0e8846682c32ae44da87d7033d054e69883710725035e282864a80a7035c029846d05f104c647f82cb1449035e0f7805306022a8c113405399fe014c09882cb03b502f627b831480a700442d980d700a608742d980d700a604c45588d0300060c4417680bd08f60c541408322817b02f41c5827f0b2e06dc30286ef04c23284399833708461af42eb81531005014e5188461093e0fdc02983fb024504c623683ba822f141422f40d789323c8c19340bd8a8212fc3d540b789161bd44f54053816e) (ReplayFast.packedGroup 6 0x280c509889113c20ce430489331941046e165851711922394477833902790206011808108f6046c09582cb04b504ae1e084b10966236a08dc0ef0bb634ea040c023004e000c08d80810dde1ccc0d4825b0dfa0b2c39b85d70782112c65340818236008c04082cb178a241a08dc023004e01a203cc23f061901a6077815d1a760eac08d83610c79008e01580270006008c03c831501d20c442be8d0304be11ec17682fb0e3200ec034842109fa131404780c9018226242598972818306dc06040c9997a280a060c23b04721a6c2e887a680f3008c015807908f60e4430d810d03ce0c9c08f805b14e632dc0de407980f21814011802704b606a400181b71b6a2f6203cca7b0047009c015803f08f6008a01fc1cf0432005e00b8112804716cc67f80c10c0a03bc7758003025600fc0a08113002e041c19780c906660bb4421808f0046263201fcd3b1dd6005402d8079007e0c6c21381e9031d04ae67f80c100061bbc39983571a7603bc775812b0282044c083843d019203841768271011d050669d876b01060bdc48d412b80d2016c03c83e31a92097c7c440c181de3bac68a80eb0226005c19783331326030409584b1145a307c5b481b7027b1824650412b8f9e28845ae81b71941044e07780eb03ce1a9a070c6fd0bae2dd439b402b804e146c015811119a900ae070802b008a228408984b31149044e070802b008a228416482cd0966220a071c1a510c5038601580e10113043424c81e9011103860158045013b038c042c96119e502066d58a2c808b044c35d402b8056011477c82b1008a00ac77c81110109011636b802b808a00ac44081970006009c45086090c421ccc37e8081013a149c19c859c8103009c0018609059a188439986fd1142167419c84b3031a20da020c2c900de03f4492836b130500ae0708045005604ac378802700060f2c19587330dca1bf40208081067215c40cf40818102000c1e58027128606dc6da8ad880830104293412b80060f2c1958733059204f42fb800307960cac39c864d0e661bf4095413d8b02107c26881db00b904ae1648027000604ac37c805c82570b244c180fd124a35dc093c59100b903860228027000607a41e583430c421ccc37e80e302c21c2437e80e106721cdc5a640e38592096a070c06f1b1e250a040c605154d01060208520808b0114015829b0101011607088810c12011401580270006167424380e302a608cc1ac81ca81c7188439c864d0c3a0a6404387d481c300ac04080db893e02ce0f38218810303cc022c027000618740228567077e02044408609016602741b840b38ace187414c82c9059a12c44414081808a159c1df8027000607a41a186210e661bf405980810ce614ba040c3bf0686188439c82b70e661bf430e81610102270c4dd850502f502060db894d0a0a0202059c2c90ace0efc1a186210e621ba405982c90ace0efc1998d1b08621ab407084b1140e036c51240e1940a286406dc2711ded02ce31087330dfa17646918a24808b03bc0138003008a02cc1ba83ab02c502ce440859d090e182431087390c9a146c30e81dd0532021c04e84dd02aa396a04ec51b09e1021e16482cd111a351442f40458056009c03283bf004e00ac0328044810306dc155894d128a252412a800880cb03bc24f8572808b009c0018081008a148c33985d10c421ce432681e9010e010c2974045800601140f483330a3a0d0c68d862108621ccc39c87310e520adc32686e90556080c013800300ca0d0c138812b1dee010a032c0650e2d02060138003056a1bf439c871f0c42182438b806515c612c4570406585921bac74f8926808b009c00181e90686188439987390dfa19342ec84ab008625340db89c280870b24512892f1a8a28ea015c02b008a3be4021404580560112020c5d5008101163b18381059233b2020c2c9036e0ab422689428057009c28d802b093e010408882d501ea35840fc40418056009c28d803700a6127c0c081f303f210ec0cd85f4806f03bc11b837480571b5c09d4027806e009c23686010006011402080350055010620b87f3001a0202015c02700063bd423681c3005602cc0888ef9008206b404e8064816704440e340659b6a0ea4259806516ad027608883d1010b0b3419e406584c2130442b4045804e00d40138ef90082010e30e83c6808300dc1f98026806f0504013402b81c2010414b8601013a32dc688802d0101009e02180030a36009c55883151a060c4417d80370c320114032831504f60c442c48cff14ae108427e840108aa0ff452f85eb0a961774015807b0bda0f92022c043004e2ac418882fb062a340c28d8149048a090c67f80310e320db201bc043004e2ac418882fb062a340c001851b006e0114032c0530a2a0424028c34d0e320eac040862d1b32355465d81f50d7d0116021802715620c4417d82ed062a000c05984f714ae108423d815b09fa188426283fd0e66023c01586fd06661bdc1b340378086009c18882fb05da0c546818ab10a62146c0d68149048a090c67f80310e320662018c421122e0f6a013c043010a00dc0288cdd004e00c4277402780860214028831519ba009c0848310804f010c298804500a2109c28d80851dd60d34032803700060c4418a8cdd021a052c18082fb14ae0d9401881eb049e01dc1d58081062e0aec4ae802704e5)) (q (ReplayFast.packedGroup 6 0x269203cc02f0a5a003c01ec299004600f2017c02f0a5a003c01181430d2e01de2988068805f01e40178077004614b4515873f145603bc25d867d13e101de2968023005e2c8201ec4b1199d00be296802f001e0a640118157001e14b4017829900f2050c07784bb0cfa0472017c0790286024c69d8eed0f8601dc0178ea1007a0562017c0ef0a5a003c011851b03760ebc0178427178e382c1568e5682b33aa40d5415790ee12e425340798126008c296800f00f2223c49881b3148a28ac133851b03ba29245908eeb01de34ec508815d09960eac72d8e4f02b2062c27140798a5a008c28d800f03ba2bdc03c828b04da393a03cc00f02ae19fc17b816100f234ea0b0c46f0c320a7a0abc00f028603bc4598d3a8287008c2968d24822f15ac4ef4105820a2e2a06bc5650c16165406b87210b7207c43374085810a0b1c12d40e1861e109a06cc24d04a2067424e40d598f212e460440b9862215f417d803a80eb1c7c3a38082802f164431985630e21003e05c800f051216cc00b80b9001e07a46818ab10cee008c0f7830105a20c1c34486b31556044403a851b0cd20c0427384c1096612fc04580d5040a108427e868d1c820c7472283fd0dc20c5206ac51b0426036203ac51b0cd230245fd8c051682165403a40bb956215f401d407597f628044b88143179d003e01180170172003c06a81e90172005c04480230cee01d4259851b0cd2198c62782e116b6304c08b8afa80eb146c3348add18122fec6028b41022e2f3a007c023002e02e433b800f144e01d415e400f801e02ec05c80170046035613c86770a36035451340d9897e0cd45de89f114de10cc3bc80e081ab1fd415e40bb83d202e433b81110046035405d8abf13be298c5c38b7917060a4c3058505045a1d1c37e8729088e0de205dc1e901aa008c05c8677002e0ce425982e10cc6313c57d8a8b017608b206ac0b90cee146c334801700462b746048bfb180a29d43058595045a035c3a4400f817219dc00b8111004624a401180170172003c0f480d90cee022406a8157157e298c5c38b4f16f2254c14982ef0866141416984bf098a321c59741578aa2044e2598c4e81ab03545318b87169e2de44b18953052610cc0db866a81ab044406a8a7d18663344614829301ca06dc282866b08921aba06ac33908661de406a89a3127a038628282930d15036633b8c0917f62d044b88a750aa2182c0db82930cd6022421440d589660382007c0b90cee0444011800f1392277c5228931149226cc177856303d228f42ca860b02a9003e01180b90cee146c00b811103de07a433480d501b202242738663001e2a7c5318a59022e29f2007c0e502ae003c5768979022630a20abcabf16f2258c089c2ef0b2a0552007c43305260ce423f868b097e14242858505001e268a06cc51b0cd2044c64e8c930eca2aa4282860b05261abc224868a81ab2b746048bfb180a25c453a82ef143500a60db82930d51003e3068433036e1cdc37d87030e0a3a947a882d705e20b9c16f844d01b2035400782ef04d218d4185823b09a600a2007c2d10ee2003a0aac6e31aed050e0db825c80d701f40358e86812714b40494117822e04b615b839902371d2c390808282272c6460240f7855a104206ec43307a901ae0b2806b07b1020e2ca808281773d241bc40b98a5a005c049c0230d2d020e181886480cb024c147404f8216048a00bc01701b6008c00b804f0cee146c28a81be809f005c06d8023002e19dc0df8065006d00f610f867e8067013c31b85b9170900be0ca8c7508122e0a00bc023002e34e4692401f8bf2089a00bc0170f86046a00bc1110a3634ec00f802f002e1e32017c0ef003e02e401181ef06020b4435981f70b66320c775814b0a3613740878113017607a43348e5b005e383200fc0b91a76007c01e8140803f02e40778d3b0066008c0f7830105a21acc0fb85b319063bac0a584450a360f8c1408083003e137408781e90cd2396c70682ad01b902e605c8023025a12c407b412d9a7207a40c38b6681ef34e45ad855103d2313a070ca8b143e304c6278293036e183c33540b9804602e469c82a7132102e6011811b01720384088851b03ce1e3407b8ea081c30444077851b0376079c0f140b980ea050c05c81e71d4102e677581e9025a043c08880ef03760ccc05c80e10e8e24242588a8b18ba2bec6658c12828703bc02d8347083504b625080b28173292402e8a3d118602e208dc023190634aa015c6f700b9009e04b8160804b28646ba8a1c804700ac01a8023004e009410d8a3108c2011424f83f707f60dca013c02b004a009c23d84fb0a020fdc08d8327025a29ca060c47b01d1009e0158025004e008c09e800302aa1bbc39982230b861bf42eb81b70e6e1b54225814302c6097c06081571041058e001831305720bb421081619d4e023a0aac02b004600941a9813d94621184022849f07ee046e1f784e502160d72012c023004a02060e882cb1a390096012802310350096022802b004602040f78301023613cc012848713d9046e25e84b1090a20a205cc5990e29020601380230102347400186ef0e661bf40c281b70ce602e40f485b4817312f425881e9106902061ff80238056009c0018023010233fc18a80e9062213dc23d82ed05f6025c27e84c5011e046a04bc0b9012e1074146411b8236) (ReplayFast.packedGroup 6 0x1dc1c382cb00710186068809d0a5a01840558007018e0bfc29680d100c202ac063809d01a7001c0a383a080c3027400780d309620182069c5b301a3027400f80d101a6023625c808d059627fa069c01f01a201a40d740d183d2007c04e80d10006123c4b486210e621ba425d80d30132359a069cbbb17362f0c3928ba281a3000c24789690c421cc4374800f191631f461187251889031e14183a51e0a0d52055c1e90911027604e852d003e31d40078c63000e3492052c60d199a082c656409d801e14b400f80a51a32001c6944023815635b4152401f803e008c16581ef010201a412d4023803e14b434b81ef0a5a01a4692401f818e034c00f802303d21aec04e40238046034c00f81e90a5a03440f380a994f6206c5c580eb015202fc23d847302320bec53940bf80061bbc34e80be81a3034400f4043801e01141f0401f801e008c069801f0fd20efc001832b012a042c0f487390c9a16bc1a180e700862c02085c7770719039e3988ea50e72193415b80830b2a30e45714095812a04ea00fc02301a607a4296801f0f52035452787390c9a29ec05480bf8006165452680bf0b71007e07381e901a6008c0858201003e074c0a0410b81aa161402583451a5e11ec6b481d3149e3a8439c8d1b056e13cc2da81930f09039e0698023001e305c0f4800f18ca18242438a4f0e621ba462f80d78e4a30d2069c0230a5a035c07381e918f22c1c4c88c6b0aae16546bb871d1d4a034a06bc52d01ae039e0f486bb0d2d035e011852d03d231ac60e83590a5a003c63181e918d60c0463c859505a20c1c34480d708f61ea4025803f1015035e0f4830101ae1294387814b011638fc3588e4a81af349469580ef01d616141a28d69065d035630486071831034e63c810f132a07a463540238046031e095806903a1028e0078045012102662c283451ad234bc0e9832f02e617d204ac585068a35a469781d31d42346c07940919b9e2b52030ca6b1a3d00a64278eeb17e500960078d2880470244207852d03d212c401189a5091e28842d78024804712ec25c81e90a5a008c0308029012a2ff409a8bbe812b123c0018efd0e720254326837c805301842478003081e056c31087390c9a16dc04a858f0051025603084b118ad01862478003097a12c420786ef1aea1ce432685b70b7e095c03080c7026a0e12030c605091e1bbc3988ea5072a1cec1728061067e26043be808f014609ac39340238962317425881e90046313c20785570b2a16dc38f86ab097612c434b8d19174a18fc1a280e70b0a034c0ff84f9035a0abc54540238962103c072810f0046313a049c6ef0e721934526859505da1e2c2de404b812a10dc025847c812307a4048800f0d76366a048c52d001e07a420780911842309c612848f1ae902462d786690962103c3bc8c49099610bc2ca8c40810b27e41638ad4807b0214095402f9446330c57f402b801e0f82014c4b118a1008e2ca8216804316144ad401784fa003e0078ef90a5a008c16d8ef5001f14b401180211492003c014851b005e00f428a8a01002e02444ef8a010672223c2b58a45027e024c38f86fd0055024e09385b8802f0084011852d13be00bc28d8029007a14545008339001e292418a83110a6213dc1768a451422183400b805c807b008c29680210f960264049852d0046003c0148021007a1f2c14d8072812714b4011800f0052008452487cb111e291406b8a3d098627c40a98098807b1f2c67f8098805f008c296800f0042223c014851b03ba24c40d9803d01262724132802f0ace24a2049c0230a5a003c44789310366277c2b583151a06097c4d981a300b900f6011852d001e008444789310366146c0ee80290f9600f44e48265098627c4017829b013100be145802e807b008c29680210f96003c014851b012600f404cc4c11401024e2968021004600a4007888f126206cc28d81dd00f2291413384c3005e27c427b842104920a3201ec29b02de00f2048c37b00db160c2b3807d083e03ac48f8450804300a4010800f0a5a0244011806d0ace024a036c023001e14b401080910a3600a4036851501271a7c2598cce8123008c007852d004218ec25b8cce80e7130c08e406d95ee146c0ee828b04da00ba018c4c10d3d00be0ba8e4e804300a4296800f0046146c68180210a6233fc18a831105f600c40ba806d005e090c38c406d836a238c25988f8806300a4010831105f614b4011800f062a33fc298851b02ea01b40178149120209140188a0c805f35546ab8eab005d01b60da8274804300a4681830109ce14b400780230a36077457b8091062a0c4410281b9012e13f4010828708aa21d401d4021829605d40c5828d1c6a00bc4de809900e6022c1db8dc91bee1a1c010806c812300a400780bd001e008c2968029007a0af203cc091057100f624f8a3106e6042c27a402f84260d3472840298a5a003c011802f0052045c4474029801e14b401e8d0302ae008c296802f001e00a47758143039215ac0ae40298a5a00bc007851b0126008c007852d005e055c0ac856b00f201dc06a80230a5a05744c88a91183a2fa4306802918e1057625c8b4080f314b4007807882b3008c007852d00f201dc0e44157805e008c007852d02860cb42b58752828724142b58b66812714c40ba40798a3605d2017c02f0a5a01e400782990046))) (q (q (ReplayFast.packedGroup 6 0x2400f8021004e010c0f48033008b12cc1e5800306561cc475287390c9a011416480c9143a020c50c404595fa2be457a8ae100562aca021c05b006d009e01080150012007c013805303a60704020c1a70077127c09b8ea10469009e01080150012007c013831880670f2c001832b0e7219344c1804101fa2b5c557802b159d009e24f804a8043009c0104031897e0242013c009002a009c007809109660182015c609090e293c39c82b700060d642ca853e804f1b3400f4021801e002400a87e50042130c4a74021801e002400a87e50042008e26080908043036c00f4015803e008c05e8027004200540118009003e1874003836d009e0c5200ac01f004e008405580090c3a001c0158c870afe01fc00a83491d9e12b2010c0270bfa008c00f8009000601e401880e9062a0c4423d818b05da26f41468097016213f44ad8021098a08040478ee90a520114123831680630024011801f19fe086a013c023003e0024001800f025e03a418a8311040a11ec17680268047007c14485b30046340c004800303d200c4188857d040a00ec2fe858500b23b740ea82248063007c0048cff000600c4019841508320332019c1e902b633fc00186210e623a941c583a7006609fa018c01f0182007c0f4800919fe340c0184033812626dc4ca403182b6000c31087330e2600c41e7839f006613043ec885d197e1eda019c97314ee32fc603403182b6000c31087390c9a0adc0b1825f0062130401987ff10a60f3441640338b7214942ca885080630b0c2dc8294804716cc007801f027a340c011821d040a02ea011c1e9001e002400f813d04c6000c273815b0c421ce4398864d1d4a1ba407483150622081412f82ed084213f40a684c51df600cc1cd872d1901002601880430012007c33b8023006e2faa011c009003e19dc02180230062015c02dc0ef068a199202bc69f096630aa02ac58502fd00c60048043003e008c33b8acd00e62b340a380308087008c004801f00aa010c0808314809f28c424f83f9009e025a015cc87083e15fc22883d706823b3a011c01f0012008c0078055146a266c48681b11a062a5c64281df062a0c4412f82ed00ad008e0078677127500260f480088033124400c805a8013007c015852d0012079c24c89e90032008c513405b93d2043424c85fd01f6048402d801d078a0c8410a402383ce1264193805b02150026015800900d2007c296800709c22832004c1e900d200ac011852d05c214b4004806582262fea004c52d00121d3c5e740098a5a289c2968611001214b42c2809501321de41ac85570cc609a42ca8155060a390c0328e36813332bc56e40098a5a258c4b8847f06b226bc004815108ca1d344ca40958652104c43f83d280d3007c175802b093e012c01b81be805700ac02a800f02e1019e25f8bb88057007c366800f0056082402ac677003d00ae00f800f05d6127c42780b309862ee2011c01f00460a0c01580ab074a2a1c1aa4023805614b40f480430046289c188852d0bfa076402c40239a060c4429680228087007c2968cff057900ae00f800f0cee04f40b84023817224dc3798644803f007c01580230086154a022c8c905962782021c023003e00ac25c855f005601a4040403f847a22fa015c03f0056008c00f800f16be275416480c7156900fe021802b0046007c2968b6513aa0b2455a81e9007e079c35d80a8807f07a45b08b6516d2011423d87a9009600fc02a40458b2a000c2c5875e808700ac00f800f16bd00ae0158043003e14b402280070f75011601182c90a5a00ac02180c7003e001c3a24043808600ac011801f0972025432040438086007c0f4804509721aec5a14045808607a4011801f0972011435d8b3e808b12e435d80451675010e0158023003e010a022c6050006165427480be8087010c25c8b4309760264598404383d212c40508b4500061214265875f0b2a2d62015c023003e003c4eb82c9156e16cc007801f00462dcc0018b6f09722ce40228b49090a132c3af859503d22daa011c01f0a5a2d9c00f852d0d69007e296800f003e0274015804301460c24003809b0046019a04dc09d0056010c04d801f01a2028a04dc487071e026a068c00f061202ac098800f061202ac06a80030c421cc437480d1059628b450387251429034600783090156035400186210e621ba447389070e4a23c2051c903059628a2021c0430a5a007c04e802b11d6003c3f4800705fe010c296809d001e00ac3f4801f01a623aa021c0a30086031e05580c68087010c015800f013a319400181e9182e317c24386ef0e621ba406b40a38056027400f81e918d2263c00180a319ba1aec547814f0e0e1ccc3898c6f108e1b42051cc7703d231a40018c1b090e1c1c39886e90e4a30ea043c35b059221c201cc0e3059a1b6a015c09d010e00e401580a30a5a001c040809c8147003c02284b9011b237416589f8810f00e404e848f0006007c05186ef0e721934046808706b5023604e801f007200ac03c84c90119028e48e82cb148d00e601c80a30a5a001c06880f30139042e0b9801c81a300e405181e9018d028e0f4802b003e1aec6b340398056027401c84b90145018657982c9142d00e62d9802b003e003c02288bc80570274068802b0a5a001c0308080805700ac0078061013a00e4073c96f059a0b2c4e0403981a2) (ReplayFast.packedGroup 6 0xf200cc019001200442c385fd0042000c014850f004612943d480270e86085432781d7069e0c8401687570272048c15f8546804f001c2c3807d005603ac013805f016a0364189402780fa04e401380b70625009e075807d0a1e18642c3827b03d600cc07084ae80470044014850f004200242fe8003004e03bc69d8eed17660eac4c38a9b1532060c227802280530044004800300510066004802119060c446818104802300440108003001e0064777800f1dd612e400a401f988e285c16588f280370a7461240118006003c008802100060024007801b005e005425c801e805f003c2fd820505b2162403e895a8037006c0108003001234e403b817500e1006e001800f00360046073802f127634e425c8010803700840a58003001208ac00783010a5a005c053803f003612943d480151c92010408a8e7907560cec702809f19be05a40b58c25015e318a020c0470699006e007800300120084296803f0a621f0c69d8041084e0eac00d83af031d00fe01f8b708083000c0f6403b896200c201cc8a10d3d00c60188c2a806717f41a0801d020e031408f402b8a1e18642c385fd020e07f401687428053033c0f640218042206a009c5870026075c03d80f8804f161c0eb834b04210096188831505f6295a011c5870a2607140ff4021800634e40408d24803f0c24631401986123bbc6314017825e323200ac08d17e5004604288dc800700240018279002207a40244003803e0024008801700060024008801f002a005e24c810d019615e200ac011002a052c00f8497001e335c01440158022002400f8019002e000e0018015003e004424b800f121612640f481e70ffa27a4019887b111616542468a4d16461d7a00bc01f0022002400b8019899a161c24c81e70031005e00f8011092e003c076401595620022008c009004200540e68011002e01f40f38026802f0084004801f002a005c26682a505fd005e564861b03ce0a7c1144015801e007c00a8eeb002e0b6200ac015002f007c0f382dd00421874004800f002e009401187e8804b01f413b8cdd01860c4a00bc01f03ce0b7400b40218012007c01084cd1dde0a945d881e7039a009403e80278566177a012ceef099a0a943874023897200ca010c00f00420b3c00f800f0c4e124c16c4021803e3bbc0078c631b8e079c16e401f8012007c13c80210046073419283c30021008e004801f0042000c296800f004a008c449888b090e160c13c86ef0e623a940308d330b1a1722012c01f0a620022010c01f0a5a00240128021003e14b4004800f004e2ee425f84c317e6159c42740278a5a003c03680ec8043008400f80090a5a00960038324804314b4012401f8012007c0e684cd156200840018011068634bc1e586210e720adc0158039004e0da41f6817c8073002400f84cd004207340088d2f156201144c1402b8012007c0e68021002234bc55884cd008a03f2013c0091562007c26680210686000c0e680111a5e0f2c31087311d4a1ce432682b7004e01140374027800600e42ca8083098216e4015825f07861f6a010c009004219dc00f803b004e0b8201dc00900422ac433b801f099a073401d8041169e0cd46168bcf18522bb46198557098201d4417871309de08346af40418cee198c33b8c8f0b4a19dc2c3861100ca03942ab8359008207fc43f80431ca605b423f850d014a280422e82ab0cf1010607285030bc214e472982b70732046c020404381ca0ccc43f855706b2394c02080750dca010c0968cac8087017407b8c008083272458d8add05561434219867880770024010801f004f161c0e6849f07120d2c0f3803a804314b40108009003e009c0e68011176100e6320819305c5009e2968021094a1ea4004801f099a16940f28dbf0b4100862968009003e073469780111a55007e0048021156219dc013801f001e00cc03384bf129d009e0108009003e19dc5588515001e009c00782208043007c007802105b100ce0488bf28043007c007802118c212ec5db4021803e00242138d39001e2ac44458021050a07a4011888b0cd2010c1ac8e830d1a3a4c2638038803f002400f8677156207a4019403784c60aa2019c00f1126225402185950046222c33480090b1200cc31485a51b8a18b2019c00f00562c440198a96803f002400f80370a5a010425281e9001e008c010888b09061624334806b06b2010e3fe8c7e80831f0c004403980c2311a01bc07d04ee0c4c33e815f05ee037c58b40338b2a155c306822d0e920e6461c4023910a3092010c7e918c5007e007831e802b003c2954009801e007c00480150042126401180e71932004408180548047007c0448021802a002400f80210066008c01b8567080d00de00a800900460ec2019c009002a008401c808711021824001861d003e09642438a4f0e721934011889f081612fc2df8e9f1142099c01b84c30f25008e00a80090042003c073801f0046010c45084b3006322941648cc6804700540048021001e039c0a3821a8043007c010801500121874011857f000e33f4270820103a60102011c021002a002400f800f0a86008c4a780330ace00c2019c00f00120054013c94f09861f92011c009002a003c010801f03d21ff420f8885090e000c19587310dd2008c2b384fd01ba0242011c00f002a0084004801f0fca0a6c0114021802a)) (q (ReplayFast.packedGroup 3 0x1d0c10a800d0d9e169a000c587004a0f7418882fb062a09ec68185310602139c00984210bbe017c27e806301fe002c1fe80050002297c0b38191026608fc342804d05ea04a200ac58709be0c52008c00f000600240038677002e340c67f80bd00360c4418a803f006e00442c48109043900462988175001e005418882fb05da004438c807d04860142008c011099e007a008c08f0c5d001e01180110042001c0148019002200242c3800302ee0084011856103ae00b40678eeb0c3617f4092801d196e0d8c117401d93c600741398441034200b454d40239dde00660018023003200ec14c40238c2a3b9c00c80030942) (q (ReplayFast.packedGroup 2 0x1c33b80030002001401c84b30061001600780070cee000c00080050012127c29a8031096a0472002c0e71275000600480110b0e001c2fe831105f6340c18084e7000600040a587190c5a0eac07f8a9b011602b434482c11e5608c2000c0090022161c003831105f6340c18a8cff0006051400a850f0002) (ReplayFast.packedGroup 1 0x1430c8001000e000c00481eb01e23be407a8111031205cc1d640098002001c0078ef901ea0faa003cef50001001600081110e4611b2001c0350003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31600 : (runProg 6 (evenMask 217) (s31600,get4 s31600 0) p31600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h69 h76 h80 h83 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u19 := (R u83 Z917 83)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s31600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5000 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z990 28),Z5380,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2021 71),(R Z5784 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7024,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z295 u69 69),Z5079,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1225,(R Z5559 u109 109),Z1225,Z1225⟩,⟨Z2245,(R Z5856 u127 127),Z2245,Z2245⟩,⟨Z3445,Z7823,Z3445,Z3445⟩⟩,⟨⟨(R Z515 u12 12),(R Z5174 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6200,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R u71 Z748 71),(R Z5287 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1828,Z1828⟩,⟨(R u126 Z2812 126),Z6572,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5017 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1071 u87 87) u117 117),(R (R Z5396 u109 109) u127 127),(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z2071,Z5802,Z2071,Z2071⟩,⟨(R (R Z3092 u58 58) u64 64),Z7268,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z5117,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5580 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u76 Z2284 76),Z5964,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5195,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1689 65),(R Z5651 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6272,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u65 Z847 65),Z5304,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5727 u109 109),Z1885,Z1885⟩,⟨Z2850,Z6640,Z2850,Z2850⟩,Z4916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5037,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5413 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5823 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R (R Z7472 u80 80) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z5133 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R u83 Z1384 83) 91),(R (R Z5597 u100 100) u127 127),(R u91 (R u83 Z1384 83) 91),(R u91 (R u83 Z1384 83) 91)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6032,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3610⟩,⟨⟨(R Z646 u69 69),(R Z5235 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1744,(R Z5670 u100 100),Z1744,Z1744⟩,⟨(R Z2639 u19 19),(R (R Z6344 u80 80) u116 116),(R Z2639 u19 19),(R Z2639 u19 19)⟩,Z3875⟩,⟨⟨Z894,Z5346,Z894,Z894⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨Z2907,(R Z6704 u116 116),Z2907,Z2907⟩,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5059,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1186,(R (R Z5528 u100 100) u117 117),Z1186,Z1186⟩,⟨Z2198,Z5840,Z2198,Z2198⟩,⟨Z3380,(R Z7685 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z469 76),Z5154,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1485,(R Z5617 u109 109),Z1485,Z1485⟩,⟨(R (R Z2451 u109 109) u127 127),Z6108,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3692⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5255 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1791,(R Z5688 u100 100),Z1791,Z1791⟩,⟨Z2677,Z6468,Z2677,Z2677⟩,Z4295⟩,⟨⟨Z914,(R (R Z5362 u100 100) u127 127),Z914,Z914⟩,⟨(R u7 Z1984 7),Z5768,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z6879 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4983 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z5384,Z1008,Z1008⟩,⟨Z2041,(R Z5788 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R Z7068 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z303 7),Z5083,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1229 u87 87),(R Z5563 u109 109),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2253,Z5860,Z2253,Z2253⟩,⟨Z3471,(R Z7832 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z523 76),Z5178,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1623 28),(R Z5637 u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u57 Z2515 57),Z6216,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3786⟩,⟨⟨Z774,(R (R Z5291 u109 109) u127 127),Z774,Z774⟩,⟨Z1833,(R Z5709 u109 109),Z1833,Z1833⟩,⟨(R u126 Z2818 126),Z6588,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4699⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5021 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5400,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2078 u100 100),Z5809,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7283,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z5121,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5584,Z1288,Z1288⟩,⟨(R u46 Z2299 46),Z5984,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3563⟩,⟨⟨Z605,(R Z5200 u109 109),Z605,Z605⟩,⟨(R u65 Z1698 65),(R Z5656 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,(R Z6288 u116 116),Z2605,Z2605⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5732,Z1895,Z1895⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6656,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5417 u127 127),Z1121,Z1121⟩,⟨(R u46 Z2143 46),(R (R Z5827 u109 109) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3328,(R (R Z7484 u80 80) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5137 u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1407 28),Z5602,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2404,Z6048,Z2404,Z2404⟩,Z3620⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5240,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1757,(R Z5674 u100 100),Z1757,Z1757⟩,⟨(R u83 Z2658 83),Z6368,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3883⟩,⟨⟨Z901,Z5350,Z901,Z901⟩,⟨Z1954,Z5755,Z1954,Z1954⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6804 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5065 u109 109),Z247,Z247⟩,⟨Z1197,(R Z5534 u109 109),Z1197,Z1197⟩,⟨Z2220,Z5844,Z2220,Z2220⟩,⟨Z3386,Z7723,Z3386,Z3386⟩⟩,⟨⟨Z476,Z5159,Z476,Z476⟩,⟨(R Z1497 u94 94),(R Z5621 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 Z2455 46),Z6128,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3716⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5692 u100 100) u127 127),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2681,Z6484,Z2681,Z2681⟩,Z4393⟩,⟨⟨(R u91 (R u83 Z952 83) 91),Z5367,(R u91 (R u83 Z952 83) 91),(R u91 (R u83 Z952 83) 91)⟩,⟨(R u7 Z1992 7),Z5772,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6909,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5388,Z1027,Z1027⟩,⟨Z2052,(R (R Z5792 u109 109) u117 117),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z7187,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5087 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1233 u87 87),Z5570,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2269,(R (R Z5865 u117 117) u127 127),Z2269,Z2269⟩,⟨Z3519,(R Z7844 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u91 Z538 91),Z5184,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5641,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨(R Z783 u12 12),Z5296,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1837,(R Z5713 u117 117),Z1837,Z1837⟩,⟨Z2827,Z6604,Z2827,Z2827⟩,Z4905⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5029 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5404 u117 117),Z1082,Z1082⟩,⟨Z2083,(R Z5815 u127 127),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z7346,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z5125,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R Z5589 u100 100),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6004,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3581⟩,⟨⟨Z618,Z5206,Z618,Z618⟩,⟨(R u65 Z1704 65),(R (R Z5662 u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R Z6308 u80 80),Z2611,Z2611⟩,Z3858⟩,⟨⟨Z875,(R Z5336 u117 117),Z875,Z875⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5736,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2885,Z6672,Z2885,Z2885⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z160,(R Z5047 u117 117),Z160,Z160⟩,⟨(R Z1128 u94 94),(R Z5513 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,(R (R Z5831 u109 109) u127 127),Z2177,Z2177⟩,⟨Z3351,(R Z7544 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z436,Z5142,Z436,Z436⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5609 u109 109),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2418,Z6076,Z2418,Z2418⟩,Z3647⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨(R Z1761 u100 100),(R (R Z5679 u100 100) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2669,Z6384,Z2669,Z2669⟩,Z4095⟩,⟨⟨Z905,(R Z5354 u100 100),Z905,Z905⟩,⟨Z1966,(R Z5760 u127 127),Z1966,Z1966⟩,⟨(R u57 Z2939 57),Z6859,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4969⟩⟩,⟨⟨⟨Z287,Z5070,Z287,Z287⟩,⟨Z1205,(R Z5541 u127 127),Z1205,Z1205⟩,⟨Z2237,(R Z5848 u117 117),Z2237,Z2237⟩,⟨Z3413,(R Z7801 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z480 76),(R Z5165 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1568,(R Z5625 u109 109),Z1568,Z1568⟩,⟨(R u46 Z2465 46),Z6152,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3752⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5696 u100 100),Z1819,Z1819⟩,⟨Z2685,Z6504,Z2685,Z2685⟩,Z4461⟩,⟨⟨(R u28 Z981 28),Z5371,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1997 7),Z5776,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6918,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5013 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5392 u109 109),Z1046,Z1046⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7244,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z334,Z5108,Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z5576 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2275 76),(R (R Z5870 u117 117) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3528⟩,⟨⟨(R u76 Z587 76),(R (R Z5189 u117 117) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),(R Z5647 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3823⟩,⟨⟨(R u1 Z828 1),Z5300,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,(R Z5717 u109 109),Z1873,Z1873⟩,⟨Z2836,(R Z6622 u116 116),Z2836,Z2836⟩,Z4911⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5033 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5408 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,(R Z7464 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z370 71),(R Z5129 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5593 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6020,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3586⟩,⟨⟨Z625,(R Z5227 u109 109),Z625,Z625⟩,⟨Z1726,(R Z5666 u100 100),Z1726,Z1726⟩,⟨Z2634,(R Z6328 u80 80),Z2634,Z2634⟩,Z3862⟩,⟨⟨Z884,Z5342,Z884,Z884⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R (R Z2900 u54 54) u64 64),Z6692,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4939⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5052 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),(R Z5835 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,Z7563,Z3357,Z3357⟩⟩,⟨⟨Z460,(R Z5149 u109 109),Z460,Z460⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5613 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,(R Z6094 u116 116),Z2432,Z2432⟩,Z3665⟩,⟨⟨Z683,(R (R Z5250 u100 100) u109 109),Z683,Z683⟩,⟨Z1773,(R (R Z5684 u100 100) u109 109),Z1773,Z1773⟩,⟨Z2673,Z6400,Z2673,Z2673⟩,(R Z4173 u117 117)⟩,⟨⟨Z910,(R Z5358 u100 100),Z910,Z910⟩,⟨(R Z1975 u110 110),(R (R Z5764 u109 109) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z291,Z5075,Z291,Z291⟩,⟨Z1221,(R Z5551 u109 109),Z1221,Z1221⟩,⟨Z2241,(R Z5852 u127 127),Z2241,Z2241⟩,⟨Z3427,(R Z7813 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z485,(R Z5170 u109 109),Z485,Z485⟩,⟨Z1582,(R Z5629 u109 109),Z1582,Z1582⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6176 u80 80),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3763⟩,⟨⟨(R u7 Z725 7),Z5283,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z5700 u100 100),Z1824,Z1824⟩,⟨(R (R Z2741 u54 54) u61 61),Z6520,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4595⟩,⟨⟨Z986,Z5376,Z986,Z986⟩,⟨(R u71 Z2013 71),Z5780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6985,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4996 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z997 83),(R Z5381 u127 127),(R u83 Z997 83),(R u83 Z997 83)⟩,⟨(R u71 Z2022 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7029 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u69 69),(R Z5080 u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1226,(R Z5560 u109 109),Z1226,Z1226⟩,⟨Z2247,(R Z5857 u117 117),Z2247,Z2247⟩,⟨Z3446,(R Z7825 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5175,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1611 28),(R Z5634 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2507,Z6204,Z2507,Z2507⟩,Z3782⟩,⟨⟨(R u71 Z749 71),(R (R Z5288 u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z5705 u100 100),Z1829,Z1829⟩,⟨(R u126 Z2813 126),Z6576,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4655⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5397,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2072,Z5804,Z2072,Z2072⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7272,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z5118,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5581 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u76 Z2287 76),Z5968,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5196 u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5652 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6276,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u83 (R u65 Z849 65) 83),Z5305,(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1888,(R Z5729 u109 109),Z1888,Z1888⟩,⟨Z2857,Z6644,Z2857,Z2857⟩,Z4918⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5038 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5414 u117 117) u127 127),Z1114,Z1114⟩,⟨(R Z2131 u109 109),(R (R Z5824 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3324,(R Z7473 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5134 u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u83 Z1385 83) 91),Z5598,(R u91 (R u83 Z1385 83) 91),(R u91 (R u83 Z1385 83) 91)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6036,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3611⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5237,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1746,(R (R Z5671 u100 100) u127 127),Z1746,Z1746⟩,⟨(R u83 Z2652 83),(R Z6348 u80 80),(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3880⟩,⟨⟨Z895,Z5347,Z895,Z895⟩,⟨(R u46 Z1933 46),(R Z5751 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2914,Z6708,Z2914,Z2914⟩,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1189,(R Z5530 u100 100),Z1189,Z1189⟩,⟨Z2207,Z5841,Z2207,Z2207⟩,⟨Z3382,Z7708,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z470 76),Z5155,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1487,Z5618,Z1487,Z1487⟩,⟨(R Z2452 u127 127),(R Z6112 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3696⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5256 u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1805,(R (R Z5689 u100 100) u117 117),Z1805,Z1805⟩,⟨Z2678,Z6472,Z2678,Z2678⟩,Z4369⟩,⟨⟨Z915,Z5363,Z915,Z915⟩,⟨(R u7 Z1986 7),Z5769,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6883 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5006,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5385,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2042,(R Z5789 u109 109),Z2042,Z2042⟩,⟨(R u57 Z3029 57),(R Z7165 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5084 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1230 u87 87),(R Z5564 u109 109),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2254,(R Z5861 u127 127),Z2254,Z2254⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5180,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5638,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6224,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3787⟩,⟨⟨(R Z779 u12 12),Z5292,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R Z2821 u117 117),Z6592,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4703⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5401,Z1076,Z1076⟩,⟨(R Z2079 u100 100),(R Z5810 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3197 126),(R Z7288 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),Z5122,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1290 28),(R Z5585 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u46 Z2304 46),Z5988,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3564⟩,⟨⟨Z606,Z5201,Z606,Z606⟩,⟨(R u65 Z1700 65),(R Z5658 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6292,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R (R Z5309 u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5733,Z1897,Z1897⟩,⟨(R (R Z2876 u87 87) u127 127),Z6660,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5509 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 Z2154 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3333,(R Z7485 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z5138,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1409 28),Z5603,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2407,Z6056,Z2407,Z2407⟩,Z3642⟩,⟨⟨Z652,Z5241,Z652,Z652⟩,⟨Z1758,(R Z5675 u100 100),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6372,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3884⟩,⟨⟨Z902,(R Z5351 u127 127),Z902,Z902⟩,⟨Z1957,(R Z5757 u117 117),Z1957,Z1957⟩,⟨(R Z2928 u128 128),(R Z6827 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4950⟩⟩,⟨⟨⟨Z268,Z5066,Z268,Z268⟩,⟨Z1198,Z5537,Z1198,Z1198⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨Z3388,Z7727,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z477 76),(R Z5161 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1498 u94 94),Z5622,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2456 46),Z6136,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3719⟩,⟨⟨(R u7 Z713 7),(R Z5269 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5693 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2682,(R Z6488 u116 116),Z2682,Z2682⟩,(R Z4405 u117 117)⟩,⟨⟨(R u91 (R u83 Z958 83) 91),Z5368,(R u91 (R u83 Z958 83) 91),(R u91 (R u83 Z958 83) 91)⟩,⟨(R u7 Z1993 7),(R Z5773 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6910,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5389 u127 127),Z1032,Z1032⟩,⟨Z2053,(R Z5794 u109 109),Z2053,Z2053⟩,⟨(R u121 Z3047 121),(R Z7195 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5102,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5571 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,Z5866,Z2271,Z2271⟩,⟨Z3521,(R Z7846 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z574 76),Z5185,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5642 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6236 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨(R Z784 u12 12),(R Z5297 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1838,Z5714,Z1838,Z1838⟩,⟨Z2828,Z6612,Z2828,Z2828⟩,Z4908⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5030 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5405,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5816 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7349,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5126 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5590 u100 100) u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6008,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3582⟩,⟨⟨Z620,(R Z5207 u127 127),Z620,Z620⟩,⟨Z1712,(R Z5663 u100 100),Z1712,Z1712⟩,⟨(R Z2612 u116 116),(R Z6316 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3859⟩,⟨⟨Z877,Z5338,Z877,Z877⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5737 u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2888,Z6680,Z2888,Z2888⟩,Z4930⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5048,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),Z5514,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),(R (R Z5832 u109 109) u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3352,Z7551,Z3352,Z3352⟩⟩,⟨⟨Z440,Z5143,Z440,Z440⟩,⟨Z1447,Z5610,Z1447,Z1447⟩,⟨Z2420,Z6080,Z2420,Z2420⟩,Z3651⟩,⟨⟨(R u46 Z659 46),(R Z5246 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1762 u100 100),(R (R Z5680 u100 100) u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2670,Z6392,Z2670,Z2670⟩,Z4103⟩,⟨⟨Z906,(R (R Z5355 u100 100) u109 109),Z906,Z906⟩,⟨(R Z1971 u110 110),(R Z5761 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2941 57),(R Z6861 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨Z288,Z5071,Z288,Z288⟩,⟨Z1206,(R Z5543 u109 109),Z1206,Z1206⟩,⟨Z2238,(R (R Z5849 u117 117) u127 127),Z2238,Z2238⟩,⟨Z3422,Z7808,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z481 76),(R Z5166 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1574 u27 27),(R Z5626 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2472,Z6160,Z2472,Z2472⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z5276 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R (R Z5697 u100 100) u127 127),Z1821,Z1821⟩,⟨Z2686,Z6508,Z2686,Z2686⟩,(R Z4495 u100 100)⟩,⟨⟨Z983,Z5373,Z983,Z983⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6932 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5014,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R (R Z5393 u109 109) u117 117),Z1047,Z1047⟩,⟨Z2059,Z5799,Z2059,Z2059⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7265,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5111 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5577 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2278 76),(R (R Z5871 u117 117) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3530⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5190,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,Z3824⟩,⟨⟨(R u83 (R u65 Z840 65) 83),Z5301,(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨Z1874,Z5722,Z1874,Z1874⟩,⟨Z2839,Z6628,Z2839,Z2839⟩,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5034 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5409,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5820 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7465 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R Z5130 u100 100) u109 109),Z387,Z387⟩,⟨(R u91 (R u83 Z1378 83) 91),(R (R Z5594 u100 100) u117 117),(R u91 (R u83 Z1378 83) 91),(R u91 (R u83 Z1378 83) 91)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6022 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3589⟩,⟨⟨Z626,(R Z5231 u117 117),Z626,Z626⟩,⟨Z1727,(R Z5667 u100 100),Z1727,Z1727⟩,⟨(R Z2635 u19 19),(R Z6332 u80 80),(R Z2635 u19 19),(R Z2635 u19 19)⟩,Z3863⟩,⟨⟨Z885,Z5343,Z885,Z885⟩,⟨(R u46 Z1926 46),Z5744,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6694 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5053 u117 117) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1145 7),(R Z5520 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R Z5836 u109 109) u127 127),Z2189,Z2189⟩,⟨Z3372,(R Z7564 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z461 u12 12),Z5150,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5614,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,(R Z6096 u116 116),Z2434,Z2434⟩,Z3666⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5252 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1787,(R (R Z5685 u100 100) u109 109),Z1787,Z1787⟩,⟨Z2674,Z6452,Z2674,Z2674⟩,Z4201⟩,⟨⟨Z911,(R (R Z5359 u100 100) u117 117),Z911,Z911⟩,⟨(R Z1976 u110 110),(R Z5765 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6872 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4979 u100 100)⟩⟩,⟨⟨⟨Z292,(R Z5076 u100 100),Z292,Z292⟩,⟨Z1222,Z5552,Z1222,Z1222⟩,⟨Z2242,(R Z5853 u117 117),Z2242,Z2242⟩,⟨Z3430,Z7818,Z3430,Z3430⟩⟩,⟨⟨Z491,(R (R Z5171 u109 109) u127 127),Z491,Z491⟩,⟨(R u91 Z1585 91),(R Z5630 u109 109),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6180,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),(R Z5284 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5701 u100 100) u127 127),Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z6524,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4603⟩,⟨⟨(R u28 Z987 28),Z5377,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7014 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4997 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5003,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z999 83),(R Z5382 u109 109),(R u83 Z999 83),(R u83 Z999 83)⟩,⟨(R u71 Z2023 71),Z5786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z7032 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z297 u69 69),Z5081,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1227,(R Z5561 u109 109),Z1227,Z1227⟩,⟨Z2248,(R Z5858 u117 117),Z2248,Z2248⟩,⟨Z3469,Z7827,Z3469,Z3469⟩⟩,⟨⟨(R Z519 u27 27),Z5176,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1612 28),Z5635,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u71 Z751 71),(R Z5289 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,(R (R Z5706 u100 100) u127 127),Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z6580,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5019,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5398,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2076,Z5805,Z2076,Z2076⟩,⟨(R (R Z3120 u92 92) u128 128),Z7274,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5119 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5582 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u100 100),(R Z5972 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3547⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5198,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5653 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6280,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u83 (R u65 Z851 65) 83),(R Z5306 u127 127),(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨Z1893,(R Z5730 u109 109),Z1893,Z1893⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6648 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4919⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5039,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,Z5415,Z1115,Z1115⟩,⟨Z2136,(R Z5825 u109 109),Z2136,Z2136⟩,⟨Z3325,(R (R Z7477 u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z5135 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5600 u109 109),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5238,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1755,(R (R Z5672 u100 100) u109 109),Z1755,Z1755⟩,⟨(R u83 Z2655 83),Z6356,(R u83 Z2655 83),(R u83 Z2655 83)⟩,Z3881⟩,⟨⟨Z897,(R Z5348 u117 117),Z897,Z897⟩,⟨Z1937,(R Z5753 u109 109),Z1937,Z1937⟩,⟨Z2920,(R Z6710 u116 116),Z2920,Z2920⟩,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5061 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R Z5531 u100 100) u127 127),Z1193,Z1193⟩,⟨Z2210,(R Z5842 u127 127),Z2210,Z2210⟩,⟨Z3384,Z7714,Z3384,Z3384⟩⟩,⟨⟨Z472,(R Z5156 u127 127),Z472,Z472⟩,⟨(R Z1495 u94 94),Z5619,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6116,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3708⟩,⟨⟨Z705,Z5258,Z705,Z705⟩,⟨Z1808,(R Z5690 u100 100),Z1808,Z1808⟩,⟨Z2679,Z6476,Z2679,Z2679⟩,Z4377⟩,⟨⟨Z916,(R Z5365 u109 109),Z916,Z916⟩,⟨(R u7 Z1987 7),(R Z5770 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5007,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5386 u117 117),Z1023,Z1023⟩,⟨Z2044,(R Z5790 u109 109),Z2044,Z2044⟩,⟨(R u57 Z3030 57),(R Z7170 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),Z5085,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1231 u87 87),(R (R Z5565 u109 109) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2256,(R Z5862 u127 127),Z2256,Z2256⟩,⟨Z3488,(R Z7840 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z5181,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5639 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u57 Z2518 57),(R Z6226 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R Z780 u12 12),(R Z5294 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1835,Z5711,Z1835,Z1835⟩,⟨Z2825,(R Z6596 u116 116),Z2825,Z2825⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5026,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5402 u127 127),Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R Z5812 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7293 u80 80),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5123 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1302 28),(R Z5587 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2306,Z5996,Z2306,Z2306⟩,Z3566⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5660 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),(R Z6296 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3840⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z1898,(R Z5734 u117 117),Z1898,Z1898⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6664,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5510,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2160 u58 58),(R Z5829 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,Z7508,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z5140 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1412 28),Z5606,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2409,Z6060,Z2409,Z2409⟩,Z3644⟩,⟨⟨Z653,Z5242,Z653,Z653⟩,⟨(R Z1759 u100 100),(R (R Z5676 u100 100) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2667,Z6376,Z2667,Z2667⟩,Z3885⟩,⟨⟨Z903,(R Z5352 u100 100),Z903,Z903⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨(R (R Z2929 u116 116) u128 128),Z6856,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4967 u100 100)⟩⟩,⟨⟨⟨Z269,Z5067,Z269,Z269⟩,⟨Z1200,(R Z5538 u117 117),Z1200,Z1200⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z478 76),Z5162,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨Z2459,Z6144,Z2459,Z2459⟩,Z3721⟩,⟨⟨(R u7 Z714 7),Z5270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5694 u100 100) u117 117),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2683,Z6492,Z2683,Z2683⟩,Z4451⟩,⟨⟨(R (R u83 (R Z966 u67 67) 83) u87 87),(R Z5369 u117 117),(R (R u83 (R Z966 u67 67) 83) u87 87),(R (R u83 (R Z966 u67 67) 83) u87 87)⟩,⟨(R u7 Z1995 7),Z5774,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6911,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R Z5390 u109 109),Z1038,Z1038⟩,⟨Z2054,(R (R Z5795 u109 109) u127 127),Z2054,Z2054⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7200 u80 80) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5103 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R Z5573 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2272 76),(R Z5868 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3522,(R Z7849 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z576 76),(R Z5187 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5643 u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨Z811,Z5298,Z811,Z811⟩,⟨Z1843,Z5715,Z1843,Z1843⟩,⟨Z2830,Z6616,Z2830,Z2830⟩,(R Z4909 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5031 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),Z5406,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5817 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7409 u80 80) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5127 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5591 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6012,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3583⟩,⟨⟨Z621,Z5222,Z621,Z621⟩,⟨Z1723,(R (R Z5664 u100 100) u109 109),Z1723,Z1723⟩,⟨Z2613,(R Z6320 u80 80),Z2613,Z2613⟩,Z3860⟩,⟨⟨Z879,(R Z5340 u100 100),Z879,Z879⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5738,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2897,(R Z6684 u116 116),Z2897,Z2897⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5050 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5517 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),(R (R Z5833 u109 109) u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,Z7553,Z3353,Z3353⟩⟩,⟨⟨Z450,Z5146,Z450,Z450⟩,⟨Z1458,Z5611,Z1458,Z1458⟩,⟨Z2423,Z6084,Z2423,Z2423⟩,Z3658⟩,⟨⟨Z663,(R Z5247 u100 100),Z663,Z663⟩,⟨(R Z1764 u100 100),(R (R Z5682 u100 100) u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2671,(R Z6394 u116 116),Z2671,Z2671⟩,Z4121⟩,⟨⟨Z908,(R Z5356 u100 100),Z908,Z908⟩,⟨(R Z1972 u110 110),(R Z5762 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),Z6864,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4972⟩⟩,⟨⟨⟨Z289,(R Z5072 u127 127),Z289,Z289⟩,⟨Z1207,Z5549,Z1207,Z1207⟩,⟨Z2239,Z5850,Z2239,Z2239⟩,⟨Z3424,(R Z7810 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z482 76),(R Z5167 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1577,(R Z5627 u109 109),Z1577,Z1577⟩,⟨(R Z2479 u64 64),Z6168,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5277 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R (R Z5698 u100 100) u117 117),Z1822,Z1822⟩,⟨Z2735,Z6512,Z2735,Z2735⟩,Z4535⟩,⟨⟨(R u28 Z984 28),(R Z5374 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2010 71),(R Z5778 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R (R Z6944 u80 80) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4994 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5015,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1049,(R Z5394 u109 109),Z1049,Z1049⟩,⟨Z2064,Z5800,Z2064,Z2064⟩,⟨Z3071,Z7266,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R Z5115 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5578,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,(R Z5872 u127 127),Z2280,Z2280⟩,Z3531⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5191 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5649 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6264,Z2570,Z2570⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z5723,Z1876,Z1876⟩,⟨Z2840,Z6632,Z2840,Z2840⟩,Z4914⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5035 u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5410,Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5821 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7469 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z5131 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1379 91),(R Z5595 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6024 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3591⟩,⟨⟨Z628,Z5233,Z628,Z628⟩,⟨Z1729,(R (R Z5668 u100 100) u117 117),Z1729,Z1729⟩,⟨(R Z2637 u19 19),(R Z6340 u80 80),(R Z2637 u19 19),(R Z2637 u19 19)⟩,Z3866⟩,⟨⟨Z887,(R Z5344 u109 109),Z887,Z887⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R Z2903 u64 64),(R Z6696 u116 116),(R Z2903 u64 64),(R Z2903 u64 64)⟩,Z4941⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5055 u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1149 7),(R (R Z5524 u100 100) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2190,(R (R Z5837 u109 109) u127 127),Z2190,Z2190⟩,⟨Z3373,(R Z7566 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z466 u12 12),Z5151,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5615,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6100,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5253 u100 100),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1788,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1788,Z1788⟩,⟨Z2675,Z6460,Z2675,Z2675⟩,(R Z4221 u109 109)⟩,⟨⟨Z912,(R Z5360 u100 100),Z912,Z912⟩,⟨Z1977,(R Z5766 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6874,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4980⟩⟩,⟨⟨⟨Z293,Z5077,Z293,Z293⟩,⟨Z1223,Z5557,Z1223,Z1223⟩,⟨Z2243,Z5854,Z2243,Z2243⟩,⟨Z3441,Z7820,Z3441,Z3441⟩⟩,⟨⟨Z493,Z5172,Z493,Z493⟩,⟨(R u91 Z1591 91),(R (R Z5631 u109 109) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6188,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z5285 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,(R (R Z5702 u100 100) u117 117),Z1826,Z1826⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6528 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4629 u109 109)⟩,⟨⟨(R u28 Z988 28),(R Z5378 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2018 71),(R Z5782 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7015,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4998 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5004 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z1002 83),Z5383,(R u83 Z1002 83),(R u83 Z1002 83)⟩,⟨Z2030,(R Z5787 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u69 69),Z5082,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1228,(R (R Z5562 u109 109) u117 117),Z1228,Z1228⟩,⟨Z2250,(R (R Z5859 u117 117) u127 127),Z2250,Z2250⟩,⟨Z3470,(R Z7828 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5177 u127 127),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1614,Z5636,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨(R Z754 u80 80),(R Z5290 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1831,(R (R Z5707 u100 100) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5020 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5399 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2077 u100 100),(R Z5806 u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7278,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z5120,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5583 u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2297 46),Z5976,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3550⟩,⟨⟨Z599,Z5199,Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5655 u100 100) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6284,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u83 (R u65 Z853 65) 83),(R Z5307 u117 117),(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨Z1894,(R (R Z5731 u109 109) u127 127),Z1894,Z1894⟩,⟨(R (R Z2874 u87 87) u117 117),Z6652,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4924⟩⟩,⟨⟨⟨Z87,Z5040,Z87,Z87⟩,⟨Z1118,(R Z5416 u127 127),Z1118,Z1118⟩,⟨(R u46 Z2141 46),(R Z5826 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3326,(R Z7479 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z5136 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1405 28),Z5601,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2402,(R Z6044 u80 80),Z2402,Z2402⟩,Z3619⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5239 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1756,(R Z5673 u100 100),Z1756,Z1756⟩,⟨(R u83 Z2657 83),Z6360,(R u83 Z2657 83),(R u83 Z2657 83)⟩,Z3882⟩,⟨⟨Z899,Z5349,Z899,Z899⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6712 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5064,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,Z5532,Z1195,Z1195⟩,⟨Z2212,(R Z5843 u117 117),Z2212,Z2212⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩,⟨⟨Z473,Z5158,Z473,Z473⟩,⟨(R Z1496 u94 94),Z5620,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5264 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5691 u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2680,Z6480,Z2680,Z2680⟩,(R Z4389 u109 109)⟩,⟨⟨(R u91 (R u83 Z945 83) 91),Z5366,(R u91 (R u83 Z945 83) 91),(R u91 (R u83 Z945 83) 91)⟩,⟨(R u7 Z1990 7),Z5771,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z6902 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5008 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z5387,Z1025,Z1025⟩,⟨Z2047,(R Z5791 u109 109),Z2047,Z2047⟩,⟨(R u57 Z3032 57),(R Z7172 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),Z5086,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u87 87),Z5569,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2259,(R Z5864 u117 117),Z2259,Z2259⟩,⟨Z3517,Z7843,Z3517,Z3517⟩⟩,⟨⟨(R u91 Z535 91),(R Z5182 u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5640,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6228 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3791⟩,⟨⟨(R Z781 u12 12),Z5295,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1836,Z5712,Z1836,Z1836⟩,⟨Z2826,Z6600,Z2826,Z2826⟩,Z4904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5403,Z1079,Z1079⟩,⟨(R Z2082 u100 100),Z5814,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3231,(R Z7306 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z361 71),Z5124,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5588 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,Z3568⟩,⟨⟨Z615,Z5203,Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5661 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),(R Z6304 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3854⟩,⟨⟨Z873,(R Z5312 u127 127),Z873,Z873⟩,⟨(R (R Z1919 u69 69) u109 109),Z5735,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2878,(R Z6668 u116 116),Z2878,Z2878⟩,Z4928⟩⟩,⟨⟨⟨Z141,Z5045,Z141,Z141⟩,⟨(R Z1127 u94 94),Z5512,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z5830 u109 109),Z2164,Z2164⟩,⟨Z3341,(R Z7520 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z5141,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5608,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2413,Z6068,Z2413,Z2413⟩,Z3645⟩,⟨⟨Z654,(R Z5243 u117 117),Z654,Z654⟩,⟨(R Z1760 u100 100),(R Z5678 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,Z6380,Z2668,Z2668⟩,Z4093⟩,⟨⟨Z904,(R Z5353 u100 100),Z904,Z904⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨(R (R Z2930 u116 116) u128 128),Z6858,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4968⟩⟩,⟨⟨⟨Z270,(R Z5069 u117 117),Z270,Z270⟩,⟨Z1203,Z5540,Z1203,Z1203⟩,⟨Z2236,(R Z5847 u117 117),Z2236,Z2236⟩,⟨Z3412,Z7799,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z479 76),(R Z5164 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1557,(R Z5624 u127 127),Z1557,Z1557⟩,⟨Z2463,Z6148,Z2463,Z2463⟩,Z3722⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u67 67),(R Z5695 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2684,Z6500,Z2684,Z2684⟩,Z4457⟩,⟨⟨Z970,Z5370,Z970,Z970⟩,⟨(R u7 Z1996 7),(R Z5775 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6912,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5012,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5391 u109 109),Z1044,Z1044⟩,⟨Z2055,Z5796,Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R Z7201 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R Z5107 u109 109),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5575,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2274,(R Z5869 u117 117),Z2274,Z2274⟩,⟨Z3527,(R Z7852 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z581 76),(R Z5188 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,Z5644,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R u1 Z817 1),(R Z5299 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5716 u127 127),Z1871,Z1871⟩,⟨Z2833,Z6620,Z2833,Z2833⟩,Z4910⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5032 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5818 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7437 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5128 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u94 94),(R Z5592 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6016,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3585⟩,⟨⟨Z623,(R Z5223 u100 100),Z623,Z623⟩,⟨Z1724,(R Z5665 u100 100),Z1724,Z1724⟩,⟨Z2619,(R Z6324 u80 80),Z2619,Z2619⟩,Z3861⟩,⟨⟨Z882,Z5341,Z882,Z882⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨(R (R Z2899 u54 54) u64 64),Z6688,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5051 u117 117),Z164,Z164⟩,⟨(R u7 Z1139 7),Z5518,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,(R Z7559 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z459,Z5148,Z459,Z459⟩,⟨Z1461,Z5612,Z1461,Z1461⟩,⟨Z2425,Z6092,Z2425,Z2425⟩,Z3663⟩,⟨⟨(R u46 Z670 46),(R Z5248 u100 100),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1765,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1765,Z1765⟩,⟨Z2672,(R Z6396 u116 116),Z2672,Z2672⟩,Z4171⟩,⟨⟨Z909,(R Z5357 u100 100),Z909,Z909⟩,⟨(R Z1974 u110 110),(R Z5763 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z6865,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z290,Z5074,Z290,Z290⟩,⟨Z1219,(R Z5550 u127 127),Z1219,Z1219⟩,⟨Z2240,(R Z5851 u127 127),Z2240,Z2240⟩,⟨Z3425,Z7812,Z3425,Z3425⟩⟩,⟨⟨Z484,(R (R Z5168 u109 109) u117 117),Z484,Z484⟩,⟨(R u91 Z1580 91),(R (R Z5628 u109 109) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2485,Z6172,Z2485,Z2485⟩,Z3762⟩,⟨⟨(R u7 Z723 7),Z5278,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5699 u100 100),Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z6516,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4571⟩,⟨⟨(R u28 Z985 28),Z5375,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2012 71),(R Z5779 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6957 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5016,Z35,Z35⟩,⟨Z1054,(R Z5395 u109 109),Z1054,Z1054⟩,⟨Z2070,(R Z5801 u127 127),Z2070,Z2070⟩,⟨(R u28 Z3091 28),Z7267,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z337 7),Z5116,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5579,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u76 Z2281 76),Z5956,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3534⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5192 u127 127),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u1 Z1677 1),Z5650,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,Z6268,Z2576,Z2576⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R Z5303 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5725 u109 109),Z1879,Z1879⟩,⟨Z2849,Z6636,Z2849,Z2849⟩,Z4915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5412 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R Z7470 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z5132 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u83 Z1381 83) 91),(R Z5596 u100 100),(R u91 (R u83 Z1381 83) 91),(R u91 (R u83 Z1381 83) 91)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6028,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3594⟩,⟨⟨Z631,(R Z5234 u127 127),Z631,Z631⟩,⟨Z1743,(R Z5669 u100 100),Z1743,Z1743⟩,⟨(R Z2638 u19 19),(R (R Z6342 u80 80) u116 116),(R Z2638 u19 19),(R Z2638 u19 19)⟩,Z3868⟩,⟨⟨Z892,Z5345,Z892,Z892⟩,⟨(R u46 Z1929 46),(R Z5746 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6700,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4942⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5057,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1182,(R Z5526 u100 100),Z1182,Z1182⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨Z3375,(R Z7671 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z467 76),(R Z5153 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5616 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6104,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3691⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5254 u100 100) u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1790,(R Z5687 u100 100),Z1790,Z1790⟩,⟨Z2676,Z6464,Z2676,Z2676⟩,Z4235⟩,⟨⟨Z913,(R Z5361 u100 100),Z913,Z913⟩,⟨(R u7 Z1981 7),(R (R Z5767 u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R Z6876 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4981⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5078,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1224,(R Z5558 u127 127),Z1224,Z1224⟩,⟨Z2244,Z5855,Z2244,Z2244⟩,⟨Z3443,(R Z7821 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5173,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5632,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6192,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R Z5286 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R (R Z5703 u100 100) u117 117),Z1827,Z1827⟩,⟨(R u126 Z2809 126),Z6532,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4631 u109 109)⟩,⟨⟨Z989,Z5379,Z989,Z989⟩,⟨(R u71 Z2019 71),(R Z5783 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7017,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4999 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31600 ok31600)
