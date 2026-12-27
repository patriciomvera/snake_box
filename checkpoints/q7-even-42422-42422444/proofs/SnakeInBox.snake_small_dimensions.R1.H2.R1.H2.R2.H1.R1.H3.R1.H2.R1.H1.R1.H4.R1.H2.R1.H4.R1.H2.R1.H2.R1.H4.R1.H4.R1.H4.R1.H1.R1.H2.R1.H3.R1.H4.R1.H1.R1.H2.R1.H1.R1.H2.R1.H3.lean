import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40414 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 8781650066171335786528) (lf 90117)) (node (lf 2080595991) (lf 7896125281440327368728) (lf 2080595991) (lf 2080595991)) (node (lf 4228358193) (lf 8633913994989921583156) (lf 4228358193) (lf 4228358193)) (node (lf 778319) (lf 1130522264463933472) (lf 778319) (lf 778319))) (node (node (lf 42334217805837) (lf 3375457) (lf 8191327255104513048646) (lf 42334217805837)) (node (lf 1026919682631049378) (lf 8855247889082935050268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027382921) (lf 8634040096878999814198) (lf 14027382921) (lf 14027382921)) (node (lf 15504007335) (lf 6124994647185017716744) (lf 15504007335) (lf 15504007335))) (node (node (lf 3422773267) (lf 1116976279532273688) (lf 3422773267) (lf 3422773267)) (node (lf 1450159) (lf 1026919677798285352) (lf 1450159) (lf 1450159)) (node (lf 14966989007) (lf 8634040113371674230868) (lf 14966989007) (lf 14966989007)) (node (lf 17248952529) (lf 8781505939988143390732) (lf 17248952529) (lf 17248952529))) (node (node (lf 1677910025) (lf 1035951066443415563) (lf 1677910025) (lf 1677910025)) (node (lf 105015642841255) (lf 8486313016404165951532) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1130514566271811592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 7969849206241004863510) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335431) (lf 3309875) (lf 8781505954281794551846) (lf 1335431)) (node (lf 8191210140627843104918) (lf 8855401009271242670104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 1130517866820010022) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 918828892453707908) (lf 3359083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 819750800901554310) (lf 8855274910680699322396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7181279307) (lf 9150639002936354357302) (lf 7181279307) (lf 7181279307)) (node (lf 136355549855972) (lf 8191102041038283653128) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 86321931657363) (lf 125353386082344) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703081) (lf 1008908577555300392) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9150639019429028773972) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 6493974571253223391252) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394327) (lf 8633778871607937433624) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120623145) (lf 8265060173910305767468) (lf 8120623145) (lf 8120623145)) (node (lf 48934106603545) (lf 1130507969470382092) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640652350) (lf 6493974574551758274586) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8781587024572645507120) (lf 9463472261)) (node (lf 725166411895472272) (lf 9150666008041444212760) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311491) (lf 8634112153373526245428) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746396616225063072) (lf 1130512370872401982) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (node (lf 15772016813) (lf 9150548916650155622428) (lf 15772016813) (lf 15772016813)) (node (lf 44535388872717) (lf 9150611983537613340730) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301))) (node (node (lf 6641530511650192507012) (lf 1053941275965161479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 92484965266054652776169490) (lf 1035944469373550632) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 7231979442191768993812) (lf 958549) (lf 958549))) (node (node (lf 85231410240267290920763402) (lf 6641602569237720039448) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414163272303001626) (lf 8634040091381441675308) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14564384921) (lf 1130491477466808342) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 7969903251635556663322) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 3391829) (lf 7674737355146901635140) (lf 1122439)) (node (lf 1466531) (lf 7822194192156302082076) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 7896125297933001785398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603345245797105732) (lf 1130534361910591562) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 1351112876580175884) (lf 819749693805658152) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8707854109071898132620) (lf 9150548943038434689100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913796814) (lf 7305604284502109274124) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118209782161559) (lf 1053944574500093963) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 1053967664244621352) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530389) (lf 9150666053121420951658) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7674566193072293806102) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020865789331144716) (lf 8486313005409049673752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228341815) (lf 9150666019036560490540) (lf 4228341815) (lf 4228341815)) (node (lf 190221820510234) (lf 1130507970409906202) (lf 190221820510234) (lf 190221820510234)) (node (lf 3260687) (lf 8781505950983259668512) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 7969786163542802956324) (lf 155659)) (node (lf 6375596055) (lf 9150503878454858579992) (lf 6375596055) (lf 6375596055)) (node (lf 4228259873) (lf 8265060178308352278580) (lf 4228259873) (lf 4228259873)) (node (lf 123160269340878) (lf 1103478676735262756) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 8191327257303536304202) (lf 81000834017453136398098442)) (node (lf 1026919682631049348) (lf 7822239228152575868956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027366537) (lf 8486511180285328752694) (lf 14027366537) (lf 14027366537)) (node (lf 15503777959) (lf 8191029983444245594120) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 954848888546885643) (lf 14161191059) (lf 14161191059)) (node (lf 1433767) (lf 1116991671687872552) (lf 1433767) (lf 1433767)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 974965) (lf 8191291194421656813580) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 1117018060974129252) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 6863008545114027376684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 1130534357481406472) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 7453367393773962166294) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597603) (lf 3178809) (lf 8781623047872106397734) (lf 1597603)) (node (lf 53328528777241) (lf 8634085116382599184408) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 8634040095779488186420) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 1130507971886301232) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 26940786663461) (lf 9150503880653881835548) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 7896161328929044070458) (lf 129206509478091) (lf 129206509478091)) (node (lf 199018987479114) (lf 8781442887394336833544) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 117108525670547) (lf 131950455947304) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409680) (lf 1080966172666970152) (lf 97318457409680) (lf 97318457409680)) (node (lf 16174948559) (lf 8855446079352376918102) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 119307280490633) (lf 810731499300388888) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557105689) (lf 8855355984270085161004) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769429) (lf 1130525561656688652) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 8781370839695903424538) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7453367415764194721854) (lf 10000375941)) (node (lf 1008894837687255184) (lf 837755296490520604) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758931077) (lf 9150639001836842729524) (lf 13758931077) (lf 13758931077)) (node (lf 7181492323) (lf 1130522266477199422) (lf 7181492323) (lf 7181492323))) (node (node (lf 927837191354318982) (lf 3424633) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550791331) (lf 8855446047466539712540) (lf 12550791331) (lf 12550791331)) (node (lf 114912724082885) (lf 8855491099955487916090) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 5682272791614206427148) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957683957892) (lf 1080962874132037643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 1008923970718318632) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 8634112177562782056544) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 8781532965983954173972) (lf 2007253) (lf 2007253))) (node (node (lf 837756402579759250) (lf 7895981166252251250712) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 8486511174787770613804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622493337) (lf 855766400424722454) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227913) (lf 8781623041275036631066) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7969930296323065118788) (lf 1122313)) (node (lf 55528357437477) (lf 8633850931400998748188) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036163) (lf 8633995060882726027318) (lf 14430036163) (lf 14430036163)) (node (lf 15906676963) (lf 1130534363252768862) (lf 15906676963) (lf 15906676963))) (node (node (lf 10805715081) (lf 3441023) (lf 10805715081) (lf 10805715081)) (node (lf 11611185293) (lf 963864884028997672) (lf 11611185293) (lf 11611185293)) (node (lf 5436465227) (lf 8486529206778466173004) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 8191048000041778364428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6715326495144419672198) (lf 1008922873824018516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134152566751380) (lf 1080990361923141672) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002018649834406084) (lf 138002266234954) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 7010510428015306260502) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 6863008534118911098904) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8264961099116549947444) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1130517866014703642) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 8191291207615796346916) (lf 548883)) (node (lf 12819112095) (lf 8486457120597125791768) (lf 12819112095) (lf 12819112095)) (node (lf 1441185969645944864) (lf 8855355988668131672116) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1008928926440472734) (lf 1130514568150859812) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 95118293049477) (lf 3424613) (lf 8781650096957661364312) (lf 95118293049477)) (node (lf 56628540153895) (lf 8633895967397272535068) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777873) (lf 8486529194683838267446) (lf 1777873) (lf 1777873)) (node (lf 1892581) (lf 8191075019440519381000) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 1053928081825431563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 963870381587218472) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 8486529211176512684116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 8781650055176219508748) (lf 974931) (lf 974931))) (node (node (lf 2214797321) (lf 1117019159478976523) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974220062870) (lf 8412535047308448284716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 1130488178260787212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105581) (lf 7969885235038023893014) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 8191210149419573297200) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 8634103130781108699160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 8486511179185817124916) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1130517867491098672) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647215) (lf 3408241) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 8634031075386093895708) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532354) (lf 8634031091878768312378) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906726117) (lf 7453367386077380771848) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525703317) (lf 954862082686615563) (lf 117108525703317) (lf 117108525703317)) (node (lf 131953275027600) (lf 1026932871938015272) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353741) (lf 8855464093750886432854) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403))) (node (node (lf 972861642219094152) (lf 954846689523728408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 991257) (lf 8412670155297269645356) (lf 991257) (lf 991257)) (node (lf 123709622509781) (lf 1130491477332590612) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 7969786158045244817434) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 8781541996272953114686) (lf 13221666949)) (node (lf 6644097059) (lf 1026906483658653724) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 7896044233139708969014) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1130534361507938372) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 128654538801314) (lf 8855464061865049227292) (lf 128654538801314) (lf 128654538801314)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 7305586270103599759372) (lf 7449927759) (lf 7449927759))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 1080981565829988392) (lf 12550824099) (lf 12550824099)) (node (lf 963886882651390098) (lf 9150639026026098540640) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147495) (lf 8191327227616722354196) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265185853586) (lf 8633850929201975492632) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094124061) (lf 8634103141776224976940) (lf 4094124061) (lf 4094124061)) (node (lf 16711950553) (lf 1130517865746268182) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7010555469509138186272) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098951421958) (lf 3490135) (lf 8781623064364780814404) (lf 9740061028098951421958)) (node (lf 99517413499043) (lf 6862999529118679597084) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909063) (lf 8412670160794827784246) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 136348502523915) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693858444) (lf 1080958476085461032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 8634112166567665778764) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 7231844329804901122060) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7896026205551422750854) (lf 1053958868151468043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309043) (lf 1117024657037197352) (lf 4228309043) (lf 4228309043)) (node (lf 9003002018649834291348) (lf 1130485978969063432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 7010555464011580047382) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 8486322012608304431128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309487) (lf 8855256909476329340980) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 1130534358689366042) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7674755349754201849888) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8781442903887011250214) (lf 1204357)) (node (lf 14966579355) (lf 8265105198911463276568) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8412670159695316156468) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1130507971215212582) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 774704907479523460) (lf 3359079) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 88859811120685952419553286) (lf 7896044218846057807900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882010476680) (lf 8634112154473037873206) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712081637) (lf 7969732104954111623176) (lf 16712081637) (lf 16712081637))) (node (node (lf 46732801155093) (lf 112159246352424) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 1053942375476805672) (lf 3288703017) (lf 3288703017)) (node (lf 12396644407632502292496) (lf 8634112170965712289876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987))) (node (node (lf 88520954929301) (lf 6641530511643681980440) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623157) (lf 9150404810258172526636) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058959936815324) (lf 8781587010278994346006) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 88521223381137) (lf 8855473066865280729112) (lf 88521223381137) (lf 88521223381137)) (node (lf 13758931139) (lf 8486529193584326639668) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 1130525564072607792) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1433745) (lf 3506545) (lf 1433745) (lf 1433745)) (node (lf 2751766537) (lf 8412679153700431380508) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 9150548933142830039098) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7969930263337716285448) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 1026919680147488820) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 1117004865827602472) (lf 3959857203) (lf 3959857203)) (node (lf 15101206673) (lf 9150621006130030886998) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 8781388850795878055956) (lf 1728691) (lf 1728691))) (node (node (lf 2080612379) (lf 1035911484024356888) (lf 2080612379) (lf 2080612379)) (node (lf 34638710399003) (lf 9150539918246993887276) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272279) (lf 1130512368053829652) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 8781532969282489057306) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3244369) (lf 8781587032269226901566) (lf 73735)) (node (lf 15235063971) (lf 6641602571436743295004) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8633913996089433210934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 1130534361642156102) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8855491083462813499420) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8265105227498765598796) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 6125012663782550487052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834835) (lf 1080963975187660854) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187621) (lf 1053965465221333032) (lf 3557187621) (lf 3557187621)) (node (lf 12544308436063486623812) (lf 9150639028225121796196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974935) (lf 8191048005539336503318) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 7527082313574408159256) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 8855473077860397006892) (lf 4094074925) (lf 4094074925)) (node (lf 9150593986187843240088) (lf 1130491477735243802) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326221) (lf 8781442900588476366880) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106507) (lf 3473755) (lf 8781560015069509140550) (lf 106507)) (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 9150539923744552026166) (lf 14564253893) (lf 14564253893)) (node (lf 65428391780391) (lf 7010429355525432049672) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1543675923) (lf 954846692946640920) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 918833285130780712) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9150666036628746534988) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 8191093036038052151308) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910037) (lf 1035945571099918422) (lf 1677910037) (lf 1677910037)) (node (lf 3691307031) (lf 7822230229749414133804) (lf 3691307031) (lf 3691307031)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 8191147084731138834454) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1302559) (lf 8486340027006813945880) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 7896044232040197341236) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338135) (lf 1130507970812559392) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 8191291205416773091360) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 6494001601647080685604) (lf 155653)) (node (lf 4228112411) (lf 8265060162915189489688) (lf 4228112411) (lf 4228112411)) (node (lf 4228358177) (lf 8855274923874838855732) (lf 4228358177) (lf 4228358177)) (node (lf 778271) (lf 1130525562998865952) (lf 778271) (lf 778271))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 8781623065464292442182) (lf 80999653353768227677749252)) (node (lf 1026915284114751620) (lf 9150395794262824747036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 8855401025763917086774) (lf 1777863) (lf 1777863)) (node (lf 16040911047) (lf 7010438362724686807048) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 810733703893778460) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1035926877187244072) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8855401042256591503444) (lf 16040730831) (lf 16040730831)) (node (lf 17248952497) (lf 7674737324360576057356) (lf 17248952497) (lf 17248952497))) (node (node (lf 48929945346057) (lf 1053965465221333003) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 8633886968994110799916) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1130517864806744072) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 8191210135125922136086) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3375413) (lf 8191246172719034187814) (lf 1597575)) (node (lf 1318945) (lf 9150548914451132366872) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 1130522264866586662) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 3391851) (lf 139275) (lf 139275)) (node (lf 1035923583015338118) (lf 9150422815860589019164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181295691) (lf 9150666024534118629430) (lf 7181295691) (lf 7181295691)) (node (lf 61030076801099) (lf 7305703361494888349704) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190675) (lf 126452897726504) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 1026922976333217832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573325) (lf 9150666041026793046100) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 7010483405318030360596) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507017) (lf 8855139800492854706200) (lf 119307280507017) (lf 119307280507017)) (node (lf 434217) (lf 8412634126500250615852) (lf 434217) (lf 434217)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640521278) (lf 7010483408616565243930) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8191327243009885143088) (lf 10000343173)) (node (lf 1008894837821505688) (lf 774704900767809564) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125908377182403) (lf 8855473082258443518004) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1130514569895690302) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 12550774947) (lf 8412724189696705167388) (lf 12550774947) (lf 12550774947)) (node (lf 1495239061920104516) (lf 8634112156672061128762) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 1053941277911760948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 1053958868151468072) (lf 12282405043) (lf 12282405043)) (node (lf 696403) (lf 8634103170363527299168) (lf 696403) (lf 696403)) (node (lf 958517) (lf 7969849205141493235732) (lf 958517) (lf 958517))) (node (node (lf 102815008792731) (lf 6715389545532692463640) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325107) (lf 8855401020266358947884) (lf 12819325107) (lf 12819325107)) (node (lf 136903762043033) (lf 1130493676490096662) (lf 136903762043033) (lf 136903762043033)) (node (lf 3383707) (lf 7969930273233320935450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3424597) (lf 7969885260326791331908) (lf 1237127)) (node (lf 1859747) (lf 7895981168451274506268) (lf 1859747) (lf 1859747)) (node (lf 12027736550504854511622) (lf 8265060179407863906358) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603345245797105700) (lf 1130525566220091472) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 11068316686594672459788) (lf 837764092583575592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854107422429315212) (lf 8634085144969901506636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 7453178237092054122508) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 1116994971229945914) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025196665124454420) (lf 1080989262411497512) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 137998776573974) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7969714098252183502870) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478020867438799912972) (lf 8633886957998994522136) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341807) (lf 6863008549512073887796) (lf 4228341807) (lf 4228341807)) (node (lf 190221820444698) (lf 1130511268944838682) (lf 190221820444698) (lf 190221820444698)) (node (lf 3293455) (lf 7453367399271520305184) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 8191147092427720228900) (lf 286731)) (node (lf 6375858207) (lf 7896161310237346398232) (lf 6375858207) (lf 6375858207)) (node (lf 499761) (lf 8412634130898297126964) (lf 499761) (lf 499761)) (node (lf 1008928926440472734) (lf 1130500274499485732) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 95118293082253) (lf 3514795) (lf 8781623067663315697738) (lf 95118293082253)) (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 1777861) (lf 8634085132875273601078) (lf 1777861) (lf 1777861)) (node (lf 9076870067985174806694) (lf 7969687068957837836296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 963856091224653852) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 837769590141796392) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 8634085149367948017748) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 8781587004781436207116) (lf 958563) (lf 958563))) (node (node (lf 1677893641) (lf 1053968763756265483) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 7527091331768779194412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 1130484879725854732) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056429) (lf 7674728322658879438870) (lf 2056429) (lf 2056429)))) (node (node (node (lf 873787397950718084) (lf 3277113) (lf 8781650069469870669862) (lf 873787397950718084)) (node (lf 53328528777233) (lf 8855446045267516456984) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 8855401024664405458996) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 1130512369932877872) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647179) (lf 3162479) (lf 647179) (lf 647179)) (node (lf 2751782949) (lf 8265096193911231774748) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 8265096210403906191418) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018786078794) (lf 7231979435594699227144) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 117110136283283) (lf 136348502523944) (lf 117110136283283) (lf 117110136283283)) (node (lf 131953275027628) (lf 1116994970222805032) (lf 131953275027628) (lf 131953275027628)) (node (lf 15101206733) (lf 9150593984532266614870) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 8191075026037589147668) (lf 2023635) (lf 2023635))) (node (node (lf 720660063086346376) (lf 819738698689347608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120606761) (lf 9150503889449974857772) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332377) (lf 1130534357749841932) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248952545) (lf 7969741122048971030554) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8781532989073698357310) (lf 11074117765)) (node (lf 1335331) (lf 954848888546983964) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 9150666023434607001652) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 15772115119) (lf 9150593952646429409308) (lf 15772115119) (lf 15772115119)) (node (lf 121510062301387) (lf 9150639005135377612858) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960551) (lf 5903633720499123699724) (lf 7449960551) (lf 7449960551))) (node (node (lf 7822230220957885309060) (lf 1116991672695062580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550856883) (lf 1026938369496236072) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 8191246162823429537812) (lf 2007221) (lf 2007221))) (node (node (lf 86871888846994) (lf 8264916047727113371672) (lf 86871888846994) (lf 86871888846994)) (node (lf 499771) (lf 8634085127377715462188) (lf 499771) (lf 499771)) (node (lf 16711885013) (lf 1130507970141470742) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7010510433512864399392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 8191291225207982391364) (lf 79790579942186610048679940)) (node (lf 55528894308389) (lf 8855211860285916020764) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 8855355989767643299894) (lf 15503777987) (lf 15503777987)) (node (lf 15906676901) (lf 5682227753418909384712) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879456905) (lf 3473791) (lf 11879456905) (lf 11879456905)) (node (lf 15906218149) (lf 1008900880973791272) (lf 15906218149) (lf 15906218149)) (node (lf 5436465223) (lf 8634103159368411021388) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 8781343810401557757964) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 1008922871206674443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 1117019159478976552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 138003608412254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 7527091320773662916632) (lf 121506572230805) (lf 121506572230805)) (node (lf 516127) (lf 8412535051706494795828) (lf 516127) (lf 516127)) (node (lf 15101305037) (lf 1130522264061280282) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 8781532972581023940640) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 7010555472807673069606) (lf 548899)) (node (lf 14966595743) (lf 8634031073187070640152) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 9150503893848021368884) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1130525563267301412) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 112710479093893) (lf 3457381) (lf 112710479093893) (lf 112710479093893)) (node (lf 88858040197222780681601030) (lf 8855256896282189807644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335753) (lf 8634103147273783115830) (lf 14564335753) (lf 14564335753)) (node (lf 16712081639) (lf 6125057697579801018376) (lf 16712081639) (lf 16712081639))) (node (node (lf 1220629) (lf 1116978478555529244) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1008906378532012072) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8634103163766457532500) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899))) (node (node (lf 48930482233353) (lf 1117021358502264843) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 8486322023603420708908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1130491476795719692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105565) (lf 7674755344256643710998) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 8781505959779352690736) (lf 2483101701)) (node (lf 88521357631641) (lf 8855464059666025971736) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042021381) (lf 8634085131775761973300) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345441441) (lf 972874284387729456) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751782921) (lf 8855392004271011168284) (lf 2751782921) (lf 2751782921)) (node (lf 128656686547147) (lf 9150539925943575281722) (lf 128656686547147) (lf 128656686547147)) (node (lf 15906726093) (lf 7674728314962298044424) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190661) (lf 963869285364187188) (lf 99516071190661) (lf 99516071190661)) (node (lf 131953275011216) (lf 1035940071326973992) (lf 131953275011216) (lf 131953275011216)) (node (lf 123709085556881) (lf 9150611998930776129622) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 7305649324896429572116) (lf 2056371) (lf 2056371))) (node (node (lf 972865490711134344) (lf 963853888912687128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120508441) (lf 8486457131592242069548) (lf 8120508441) (lf 8120508441)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 7969849208440028119066) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 8781560010671462629438) (lf 13221798021)) (node (lf 11208532131) (lf 1053928081825529884) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8264979114614571089974) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 1130514570432561222) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 128655344124076) (lf 9150611967044938924060) (lf 128655344124076) (lf 128655344124076)) (node (lf 121509793849485) (lf 8634031101774372962380) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 7453160222693544607756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517438318590189256710) (lf 1035927978913873974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1117010363385823272) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8781650059574266019860) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 8855211858086892765208) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 8855464070661142249516) (lf 499765) (lf 499765)) (node (lf 15101272217) (lf 1130522263792844822) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 7305703374689027883040) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10268778629) (lf 3359067) (lf 8781650085962545086532) (lf 10268778629)) (node (lf 125905692565667) (lf 7527082315773431414812) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 8486457137089800208438) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365639) (lf 7969624018563054534664) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14027202705) (lf 83571943735320) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8855473095452583051340) (lf 6375989323) (lf 6375989323)) (node (lf 202317723467824) (lf 7453205258689818394636) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1253401) (lf 1080980466318344203) (lf 1253401) (lf 1253401)) (node (lf 3691405351) (lf 6715425585324827770924) (lf 3691405351) (lf 3691405351)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 8121147481) (lf 7305703369191469744150) (lf 8121147481) (lf 8121147481))) (node (node (lf 990879889489084556) (lf 8633895965198249279512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309471) (lf 9150404814656219037748) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 1130493677161185312) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7969903254934091546656) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 7231979452087373643814) (lf 1335429)) (node (lf 12819095703) (lf 8412679151501408124952) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8486457135990288580660) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1130511269750145062) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918820095555379332) (lf 3408231) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 88859811120685952352403462) (lf 8412553052910864777244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 6494001586253917896712) (lf 1974501) (lf 1974501))) (node (node (lf 46732801187861) (lf 116557292929064) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 1080963973643681832) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220432) (lf 8855473099850629562452) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13651122103079349665842) (lf 7010456383720266088468) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 450601) (lf 9150422824656682041388) (lf 450601) (lf 450601)) (node (lf 1777753) (lf 792710508083281932) (lf 1777753) (lf 1777753)) (node (lf 7986733119) (lf 8191327228716233981974) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8781541988576371720240) (lf 4630618117)) (node (lf 123705863938201) (lf 9150620972045170425880) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295802051) (lf 8634103146174271488052) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005191840) (lf 1071953476190060592) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 3288670217) (lf 8486466129995403804700) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 8634085135074296856634) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 8191291192222633558024) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670533) (lf 1026919677798285323) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 963886874261880872) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 8855491115348650704982) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056518695862450) (lf 8191102047635353419796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946378259) (lf 1053925882802274328) (lf 1946378259) (lf 1946378259)) (node (lf 1414164371881812018) (lf 8265105209906579554348) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 136904298930391) (lf 1130514567077117972) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3260753) (lf 8191327250706466537534) (lf 188423)) (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 1130517869235929162) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350181) (lf 9150638988642703196188) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 8412679180088710447180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058031) (lf 6493947545257412608012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879251) (lf 1116992772206690358) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187605) (lf 1080987063388209192) (lf 3557187605) (lf 3557187605)) (node (lf 12544308436063486623764) (lf 9150666049822886068324) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974903) (lf 8781343815899115896854) (lf 974903) (lf 974903))) (node (node (lf 18143888187405) (lf 7896017195049270280216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 9150620983040286703660) (lf 4094074909) (lf 4094074909)) (node (lf 6375956507) (lf 1130493676758532122) (lf 6375956507) (lf 6375956507)) (node (lf 3162383) (lf 7674701306558673305632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 221195) (lf 3490139) (lf 7969930297422576746566) (lf 221195)) (node (lf 125905692565637) (lf 8412526031313100505116) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 8265105215404137693238) (lf 1630405) (lf 1630405)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 963853892201398296) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 954862082686615592) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 7305703363693911605260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619768329) (lf 1035945568885194763) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680295) (lf 7896017206044386557996) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 1130500272620437512) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130777) (lf 8781442895090918227990) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846491) (lf 8633913979596758794264) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 8264979113515059462196) (lf 105015575691422) (lf 105015575691422)) (node (lf 794719) (lf 1130512368859136032) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 8781587015776552484896) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7674593222366639472676) (lf 286725)) (node (lf 6375596059) (lf 8412634115505134338072) (lf 6375596059) (lf 6375596059)) (node (lf 516145) (lf 9150422829054728552500) (lf 516145) (lf 516145)) (node (lf 123710025162959) (lf 1130534359092019232) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 8781650087062056714310) (lf 81000833945388945089052676)) (node (lf 1026919682161262724) (lf 6863008536317934354460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630345) (lf 9150548930943806783542) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 7305586267904576503816) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 837755296490422283) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1053941275965161512) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 8781541968785162420236) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972893719) (lf 1117015861950873696) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 8855247897879028072492) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1130522262853320712) (lf 122610110881943) (lf 122610110881943)) (node (lf 958525) (lf 8781505945485701529622) (lf 958525) (lf 958525)))) (node (node (node (lf 1335443) (lf 3424565) (lf 7969930279830390702118) (lf 1335443)) (node (lf 53328528793629) (lf 8412724187497681911832) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 8412679166894570913844) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 1130525563401519142) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 1035927981061849222) (lf 8265060165114212745244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181262915) (lf 8486421110491804434490) (lf 7181262915) (lf 7181262915)) (node (lf 1630363545429098570) (lf 7969786148149640167432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108257235091) (lf 126450682626059) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 1035930175722176552) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 8412724221582542372950) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219))) (node (node (lf 88520954912905) (lf 9150287705672744402968) (lf 88520954912905) (lf 88520954912905)) (node (lf 434201) (lf 8486421102795223040044) (lf 434201) (lf 434201)) (node (lf 53332287348761) (lf 1130514566540247052) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014103650366) (lf 7674566195271317061658) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8781623053369664536624) (lf 11074084997)) (node (lf 1008894837821505680) (lf 810733698323644444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295867589) (lf 9150620987438333214772) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 1130517868430622782) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (node (lf 15772000419) (lf 8486511165991677591580) (lf 15772000419) (lf 15772000419)) (node (lf 1495239061920104460) (lf 8855473085556978401338) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309074) (lf 1053941275965161483) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550840499) (lf 1080980466318344232) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 8855464099248444571744) (lf 712787) (lf 712787)) (node (lf 2040053) (lf 8191210134026410508308) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 7527046284777389129752) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325083) (lf 9150548925446248644652) (lf 12819325083) (lf 12819325083)) (node (lf 15101272277) (lf 1130494776001740822) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 8781587012478017601562) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3473749) (lf 8781541999571487998020) (lf 1368199)) (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8412634131997808754742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604253569890156580) (lf 1130534362313244752) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 11879686309) (lf 918828887084204072) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898083468) (lf 8855446073854818779212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913600174) (lf 7674539165976971395084) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118209782145171) (lf 1035940071326973963) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 1117018059967332392) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 138000521404464) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 8191075027137100775446) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397525) (lf 8855247886883911794712) (lf 88521223397525) (lf 88521223397525)) (node (lf 516155) (lf 7822239241346715402292) (lf 516155) (lf 516155)) (node (lf 190221015138330) (lf 1130512368456482842) (lf 190221015138330) (lf 190221015138330)) (node (lf 3326223) (lf 7674728328156437577760) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 7969849213937586257956) (lf 548875)) (node (lf 10805829787) (lf 8265096191712208519192) (lf 10805829787) (lf 10805829787)) (node (lf 499745) (lf 8486421107193269551156) (lf 499745) (lf 499745)) (node (lf 123160269340830) (lf 1130507971080994852) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 112710479126669) (lf 3375461) (lf 8781623070961850581072) (lf 112710479126669)) (node (lf 30239321546787) (lf 8412535038512355262492) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564237449) (lf 8855446061760190873654) (lf 14564237449) (lf 14564237449)) (node (lf 16175128805) (lf 7010483398720960593928) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161207443) (lf 1026906483658555403) (lf 14161207443) (lf 14161207443)) (node (lf 1958063) (lf 918834384642424872) (lf 1958063) (lf 1958063)) (node (lf 16040714439) (lf 8855446078252865290324) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 8191327223218675843084) (lf 958547) (lf 958547))) (node (node (lf 48929945329673) (lf 1080990361923141643) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 7896026213243641315372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976533143) (lf 1130485979237498892) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 7453376400973216923670) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1089541) (lf 3359035) (lf 7231979457584931782704) (lf 1089541)) (node (lf 6509830173) (lf 9150593950447406153752) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 9150548929844295155764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1130514568956166192) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 8412670146501176623132) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461699) (lf 8412670162993851039802) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234498250) (lf 7969849198544423469064) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 86321931657349) (lf 1035922479140667403) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080961229026328720) (lf 954875276826345512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948557) (lf 8486529212276024311894) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 8781370836397368541204) (lf 2023603) (lf 2023603))) (node (node (lf 7969714099905612644488) (lf 837753097467265048) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 335897) (lf 7896161321232462676012) (lf 335897) (lf 335897)) (node (lf 66526426865689) (lf 1130485979774369812) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303889133792) (lf 7305703371390492999706) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 7969885257028256448574) (lf 13221601413)) (node (lf 2617548835) (lf 963856087935942684) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 7527109351664846848054) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 1130534361105285182) (lf 15772459235) (lf 15772459235))) (node (node (lf 1140957193) (lf 3473785) (lf 1140957193) (lf 1140957193)) (node (lf 15772115107) (lf 8486529180390187106332) (lf 15772115107) (lf 15772115107)) (node (lf 114912724082829) (lf 9150666026733141884986) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960527) (lf 6493929530858903093260) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 954863185621057590) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1035945568885194792) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 9150621011627589025888) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7969930269934786052116) (lf 2023543) (lf 2023543))) (node (node (lf 102265185861787) (lf 8412490000317058220056) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124085) (lf 8855446056262632734764) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1130512368188047382) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 7969741125347505913888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3408215) (lf 8781587035567761784900) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101703) (lf 9150503894947532996662) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 7231754255613330292744) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 1026915279751708712) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855464088253328293964) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 6493974566855176880140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 1026937269984591883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134152566636692) (lf 1080992560946429992) (lf 134152566636692) (lf 134152566636692)) (node (lf 9002984002601856041108) (lf 1130480481410842632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 8191102048734865047574) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 7822239225953552613400) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 8486322028001467220020) (lf 4228341815) (lf 4228341815)) (node (lf 15101304989) (lf 999883787524096026) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8855392002071987912728) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7896161325630509187124) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811084653856798556166) (lf 9150404801462079504412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712265) (lf 8855464076158700388406) (lf 1712265) (lf 1712265)) (node (lf 1974503) (lf 6493992579054663139336) (lf 1974503) (lf 1974503))) (node (node (lf 29139004497941) (lf 98965106622504) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 1026920777309929512) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 8855464092651374805076) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 7010438369321756573716) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1117024658043895920) (lf 5972959257) (lf 5972959257)) (node (lf 450613) (lf 8633895976193365557292) (lf 450613) (lf 450613)) (node (lf 9076770979996205891734) (lf 1130493675819008012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007261) (lf 7969930271034297679894) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 123705863954589) (lf 9150611964845915668504) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868503918561476612) (lf 8855446060660679245876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345375905) (lf 1130522265537675312) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 3288670245) (lf 9150539909450900865052) (lf 3288670245) (lf 3288670245)) (node (lf 128656552321218) (lf 8486466146488078221370) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906726061) (lf 8191246156226359771144) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235077) (lf 1008905281637974068) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 1053954470104891432) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8634112172065223917654) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 972865490711117960) (lf 1008889885857480728) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11511308763640348606488) (lf 8634031084182186917932) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762043093) (lf 1130500273425743892) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 8191210137324945391642) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7969930293024530235454) (lf 7231862348606289805445)) (node (lf 1351843) (lf 1080949679992406044) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 8412553067204515938358) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1130517868967493702) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731785) (lf 3375485) (lf 2214731785) (lf 2214731785)) (node (lf 128655344107682) (lf 8634112140179386712092) (lf 128655344107682) (lf 128655344107682)) (node (lf 114912724033677) (lf 8855392030659290234956) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 7674521151578461880332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 1035927976698888203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 1026943867054456872) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 8855473108646722584676) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 7010456384819777716246) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 9150359763266782461976) (lf 18143888236565) (lf 18143888236565)) (node (lf 499757) (lf 9150611975841031946284) (lf 499757) (lf 499757)) (node (lf 136904298930329) (lf 1130525562327777302) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 7969786161343779700768) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10268844169) (lf 3391835) (lf 7674755370644922777670) (lf 10268844169)) (node (lf 125906229436579) (lf 7822230220953321111580) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 8634031089679745056822) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365607) (lf 5534689829625983565832) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7674638256168252833928) (lf 810731504870522904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 819754091852234792) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9150621000632472748108) (lf 7449731147) (lf 7449731147)) (node (lf 16175194321) (lf 7674566187574735667212) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768341) (lf 1117009264881107028) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309031) (lf 6862999537914772619308) (lf 4228309031) (lf 4228309031)) (node (lf 52232775721031) (lf 1130491476527284232) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 7674638250666331865110) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990878240020267148) (lf 8855256894083166552088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844192430) (lf 7527109350565335220276) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008927826794610844) (lf 1130494776672829472) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195163) (lf 8781559994178788212768) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 7969849215037097885734) (lf 1597573)) (node (lf 14966579351) (lf 8486466127796380549144) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1130512369261789222) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127005875298467) (lf 8486340029205837201436) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996995) (lf 9150620988537844842550) (lf 5167996995) (lf 5167996995)) (node (lf 2040037) (lf 7674593206973476683784) (lf 2040037) (lf 2040037))) (node (node (lf 46732801122309) (lf 117656804573224) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288702993) (lf 1116992771199516712) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298487312) (lf 9150621005030519259220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023669) (lf 6051252713483388846100) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507029) (lf 8412417942723020161048) (lf 119307280507029) (lf 119307280507029)) (node (lf 450585) (lf 7822338316140471222316) (lf 450585) (lf 450585)) (node (lf 53332287348821) (lf 1130500272888872972) (lf 53332287348821) (lf 53332287348821)) (node (lf 7449862207) (lf 8781623039076013375510) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7969903263730184568880) (lf 4630683653)) (node (lf 123705863938193) (lf 8855491081263790243864) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369543875) (lf 8855464075059188760628) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005126304) (lf 1130534360165761072) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 11745468579) (lf 8634040082585348653084) (lf 11745468579) (lf 11745468579)) (node (lf 44535388921869) (lf 9150593969139103825978) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 8191327221019652587528) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136348821) (lf 1035926879402246196) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 1008922871206674472) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 9150639020528540401750) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 991349) (lf 7010555462912068419604) (lf 991349) (lf 991349))) (node (node (lf 3959660571) (lf 1080947480969150488) (lf 3959660571) (lf 3959660571)) (node (lf 11584834534455804051482) (lf 8412679162496524402732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509721) (lf 1130534358286712852) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 7969885237237047148570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3342673) (lf 8781623061066245931070) (lf 319495)) (node (lf 12013854883) (lf 6862963500321660567580) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 9150422830154240180278) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 999910175803162698) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (node (lf 1351112876781576228) (lf 9150666010240467468316) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 8117504253868195217548) (lf 8634040108973627719756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411994831) (lf 7010456379322219577356) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615985504407) (lf 954865381221548043) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074917) (lf 1117015860944044072) (lf 4094074917) (lf 4094074917)) (node (lf 12544308434414017740820) (lf 9150639029324633423974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 7010483406417541988374) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799962132) (lf 8264952076524132401176) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 8855491092258906521644) (lf 4094009373) (lf 4094009373)) (node (lf 5570650139) (lf 1130494776270176282) (lf 5570650139) (lf 5570650139)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 614411) (lf 3539291) (lf 8191291226307494019142) (lf 614411)) (node (lf 125906229436549) (lf 8486313007608072929308) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277897) (lf 8412679167994082541622) (lf 13356277897) (lf 13356277897)) (node (lf 13208400242012121219142) (lf 8191020976244990836744) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812127763) (lf 1008889888475185176) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 963869282075574312) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8412679184486756958292) (lf 14027448523) (lf 14027448523)) (node (lf 16175177937) (lf 7969786150348663422988) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797335) (lf 1080981567373705302) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1130507969201946632) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018073) (lf 7231979443291280621590) (lf 17249018073) (lf 17249018073))) (node (node (lf 2214846487) (lf 9150422813661565763608) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 8412553066105004310580) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338135) (lf 1130514567882424352) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 8191327234213792120864) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 7969741127546529169444) (lf 548869)) (node (lf 4228112407) (lf 8855355973274968883224) (lf 4228112407) (lf 4228112407)) (node (lf 516129) (lf 7896125296833490157620) (lf 516129) (lf 516129)) (node (lf 123710025162911) (lf 1130494776941264932) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 8781587038866296668234) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 7527091322972686172188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712325) (lf 8412724203990356328502) (lf 1712325) (lf 1712325)) (node (lf 16577781927) (lf 7969669054559328321544) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 954848891969896476) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1080962874132037672) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 9445818464107209818288) (lf 7969930265536739541004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143619751945) (lf 1035953265466703883) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 9150395803058917769260) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 1130525561388253192) (lf 122609976631495) (lf 122609976631495)) (node (lf 25502318652) (lf 7305793441184017317910) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8191327237512327004198) (lf 1597587)) (node (lf 2214830105) (lf 8486511163792654336024) (lf 2214830105) (lf 2214830105)) (node (lf 15235342531) (lf 8486466143189543338036) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1130534359494672422) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 8633995063081749282874) (lf 113813212455107) (lf 113813212455107)) (node (lf 199018987479138) (lf 8191147077034557440008) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 99516339626131) (lf 128651921014824) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 1053944574500093992) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206735) (lf 8634085150467459645526) (lf 15101206735) (lf 15101206735)) (node (lf 2056439) (lf 7674566191972782178324) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394325) (lf 774702701744554008) (lf 119307817394325) (lf 119307817394325)) (node (lf 991285) (lf 8633995055385167888428) (lf 991285) (lf 991285)) (node (lf 66526426882073) (lf 1130517865075179532) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 8191075029336124031002) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8781650074967428808752) (lf 13221568645)) (node (lf 1008894837821472912) (lf 819740897712603164) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369609413) (lf 8855491096656953032756) (lf 15369609413) (lf 15369609413)) (node (lf 7181475939) (lf 972881980969123902) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (node (lf 15772115117) (lf 8634085118581622439964) (lf 15772115117) (lf 15772115117)) (node (lf 1495237412451287052) (lf 9150620990736868098106) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211051) (lf 8191020978444014092300) (lf 7584211051) (lf 7584211051))) (node (node (lf 7822230218758660702340) (lf 1080962874132037639) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 1117009263874179112) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 9150612004428334268512) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 8191237155624174780436) (lf 2007269) (lf 2007269))) (node (node (lf 102815008776339) (lf 7822194189957278826520) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824091) (lf 8412724198492798189612) (lf 12550824091) (lf 12550824091)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 8191327230915257237530) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3490133) (lf 7969903274725300846660) (lf 1630343)) (node (lf 29140078370853) (lf 8486276978811053899804) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165251) (lf 8486421108292781178934) (lf 13893165251) (lf 13893165251)) (node (lf 1603345245796859940) (lf 1071978764957499486) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 954857684640038952) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 7969687071156861091852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 963886877550231636) (lf 118209782210711) (lf 118209782210711)) (node (lf 134152566751396) (lf 1053968763756265512) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510330671253) (lf 138001997799494) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 8781370837496880168982) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 9150395792063801491480) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 1558297153620230170) (lf 1130514567479771162) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3227925) (lf 7969876233336327274528) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 8191210142822503530532) (lf 286739)) (node (lf 10805829783) (lf 8412670144302153367576) (lf 10805829783) (lf 10805829783)) (node (lf 401441) (lf 8633995059783214399540) (lf 401441) (lf 401441)) (node (lf 123160269275294) (lf 1130512369127571492) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 112711552868493) (lf 3391845) (lf 8781650092559614853200) (lf 112711552868493)) (node (lf 56628003282983) (lf 8486322014807327686684) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613961) (lf 9150593966940080570422) (lf 1613961) (lf 1613961)) (node (lf 16711999717) (lf 7969714090555602108424) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161240211) (lf 1035913683047514123) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 954863182198259752) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 8781623033578455236620) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 1117019160485757030) (lf 5972893717) (lf 5972893717)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 693631316280950796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 7674737329858134196246) (lf 2105589) (lf 2105589)))) (node (node (node (lf 872488965) (lf 3391803) (lf 7969849220534656024624) (lf 872488965)) (node (lf 6509830169) (lf 8486529178191163850776) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 936845487368699952) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (node (lf 3288670247) (lf 8486457122796149047324) (lf 3288670247) (lf 3288670247)) (node (lf 1053955576194228418) (lf 8486457139288823463994) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177963) (lf 8781505937789120135176) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339658901) (lf 819754097288069172) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 963882476215304232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 8634103164865969160278) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 7010501419716539875348) (lf 2056419) (lf 2056419))) (node (node (lf 972865490711134356) (lf 918817891967893528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 991273) (lf 8265096202707324796972) (lf 991273) (lf 991273)) (node (lf 66526963769369) (lf 1130488178797658132) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 7674638252865355120666) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 8191246185913173721150) (lf 11074183301)) (node (lf 3422871587) (lf 1008892084880736284) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 7822257256844736544822) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 1130512371275055172) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731789) (lf 3506553) (lf 2214731789) (lf 2214731789)) (node (lf 102266259734690) (lf 8634103132980131954716) (lf 102266259734690) (lf 102266259734690)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960495) (lf 7231799293808627335180) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 963870384875814966) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 1053959967663112232) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8855491120846208843872) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 8191291198819703324692) (lf 991351) (lf 991351))) (node (node (lf 102265051635858) (lf 8486276976612030644248) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094124077) (lf 9150593961442522431532) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026649) (lf 1130514567211335702) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178765) (lf 8191102054232423186464) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 8191327254005001420868) (lf 9740061023700435124228)) (node (lf 88253503491431971867082756) (lf 6715425576528734748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 7453115184498247565320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 1035922479140667432) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 7010483400919983849484) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026205551489900678) (lf 1035944469373550603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1117021358502264872) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028512710705334) (lf 8781397859094644441110) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506840682645) (lf 8412535036313332006936) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 8633895980591412068404) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1130525562596212762) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 8191147093527231856678) (lf 1106053)) (node (lf 12819095707) (lf 9150539907251877609496) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8265096207105371308084) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120682653817520134) (lf 7822257242551085383708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777801) (lf 9150611981338590085174) (lf 1777801) (lf 1777801)) (node (lf 2040039) (lf 7674584199774221926408) (lf 2040039) (lf 2040039))) (node (node (lf 46731190542357) (lf 100064618266664) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719401) (lf 1035927976698888232) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192781) (lf 9150611997831264501844) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7969669061156398088212) (lf 811059) (lf 811059))) (node (node (lf 5972893705) (lf 702645107438092312) (lf 5972893705) (lf 5972893705)) (node (lf 3691421721) (lf 8855256905078282829868) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061472918) (lf 747674511809495052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941725) (lf 8191291199919214952470) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 7969885249331675054128) (lf 1409392645)) (node (lf 123705863954585) (lf 8634112137980363456536) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940561512599404548) (lf 9150593965840568942644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005191888) (lf 999895882152001584) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 8265105201110486532124) (lf 26940786647049) (lf 26940786647049)) (node (lf 128656686538946) (lf 8634040099078023069754) (lf 128656686538946) (lf 128656686538946)) (node (lf 16175177957) (lf 7674755336560062316552) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136316053) (lf 1008905279020367883) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 1080976068271767592) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 1859763) (lf 8191093040436098662420) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1026904284635398168) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8855392013067104190508) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 1130507970007253012) (lf 119311441764505) (lf 119311441764505)) (node (lf 3252619) (lf 7305793443383040573466) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8191291221909447508030) (lf 1105927)) (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8486340043499488362550) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1130525565549002822) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473609) (lf 3391869) (lf 3288473609) (lf 3288473609)) (node (lf 128655344124066) (lf 8855473069064303984668) (lf 128655344124066) (lf 128655344124066)) (node (lf 130306155323533) (lf 9150539935839179931724) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090831) (lf 5903651734897633214476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 1080963973643681799) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074931) (lf 1035951066443415592) (lf 4094074931) (lf 4094074931)) (node (lf 48933972254741) (lf 9150621013826612281444) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 7674539171474529533974) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 6715425574329711493144) (lf 18143888236557) (lf 18143888236557)) (node (lf 499741) (lf 8634112148975479734316) (lf 499741) (lf 499741)) (node (lf 16711884953) (lf 1130534358420930582) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 8191147090228696973344) (lf 3293453) (lf 3293453)))) (node (node (node (lf 684626317392527492) (lf 3440987) (lf 7969903275824812474438) (lf 684626317392527492)) (node (lf 99517413499013) (lf 7896017197248293535772) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 8855392018564662329398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 5903624711100845686792) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1204243) (lf 819738704125280280) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 837768490630152232) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 9150639015030982262860) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 8781370831999322030092) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 1008923973335646294) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309015) (lf 7527082324569524437036) (lf 4228309015) (lf 4228309015)) (node (lf 52232775720983) (lf 1130493675550572552) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018103) (lf 7969786155846221561878) (lf 17249018103) (lf 17249018103))) (node (node (lf 990879889489035404) (lf 9150404799263056248856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015844192414) (lf 7822257255745224917044) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 1130500274231050272) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7969930276531855818784) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 8191210143922015158310) (lf 1204359)) (node (lf 14966841503) (lf 8634040080386325397528) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1130514568285077542) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828892453732493) (lf 3457383) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127005875364007) (lf 8633913981795782049820) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829040083011) (lf 8855491097756464660534) (lf 58829040083011) (lf 58829040083011)) (node (lf 2040049) (lf 7969741112153366380552) (lf 2040049) (lf 2040049))) (node (node (lf 83417800140907063963435012) (lf 123154362794024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 954865381221548072) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078771728) (lf 8855491114249139077204) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056437) (lf 6125039689778361270292) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929289) (lf 8486204919017992585240) (lf 88520954929289) (lf 88520954929289)) (node (lf 991287) (lf 7896125292435443646508) (lf 991287) (lf 991287)) (node (lf 66526426882133) (lf 855760902866583564) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652382) (lf 8781650060673777647638) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7969930285327948841008) (lf 4630814725)) (node (lf 123705863905425) (lf 9150638986443679940632) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397715736690848) (lf 1130511271360757822) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 12550791341) (lf 8855401011470265925660) (lf 12550791341) (lf 12550791341)) (node (lf 42336231399437) (lf 8855464078357723643962) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 8781623031379431981064) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283269) (lf 1035926877187244043) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 8781442893991406600212) (lf 958565) (lf 958565))) (node (node (lf 3959676955) (lf 1116976278524985368) (lf 3959676955) (lf 3959676955)) (node (lf 1414164371881811994) (lf 8486466138791496826924) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885015) (lf 1130488178931875862) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 8781541976481743814682) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 3375445) (lf 8781650082664010203198) (lf 581639)) (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 7822338321638029361206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (node (lf 1351112876781576204) (lf 810742494416699432) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8707800064226900869260) (lf 8855401037858544992332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411994799) (lf 7231817308207136849932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118208171548823) (lf 1035930175722176523) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074901) (lf 1035953265466703912) (lf 4094074901) (lf 4094074901)) (node (lf 12544308436063486509076) (lf 9150666050922397696102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020867438799962124) (lf 8412526029114077249560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 190221820510282) (lf 1130500273828397082) (lf 190221820510282) (lf 190221820510282)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3318163) (lf 8781587036667273412678) (lf 1155085)) (node (lf 810742502000967812) (lf 8633886960198017777692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 8486466144289054965814) (lf 1712327) (lf 1712327)) (node (lf 13208400242012121219110) (lf 5903633718300100444168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5570224147) (lf 1035911484024225803) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 1008905279020367912) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8486466160781729382484) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 7969849200743446724620) (lf 16175177905) (lf 16175177905))) (node (node (lf 48930482233367) (lf 1117010364392734806) (lf 48930482233367) (lf 48930482233367)) (node (lf 65425170161703) (lf 8412526040109193527340) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 1130512367248523272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 7305766419586253045782) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4228128799) (lf 7822338305145354944536) (lf 4228128799) (lf 4228128799)) (node (lf 516157) (lf 8486340042399976734772) (lf 516157) (lf 516157)) (node (lf 778327) (lf 1130517866417356832) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 8781623044573571514400) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p40414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c05947b781661f6c3ef87b10f6e1f1442491dda3ba01ba90ec0b3243711843ef92199186212290bc2e905a5485640a887f1099484e02e805f1c3948462838612a41f092c16b520d88321182905c50123f601748d18e2d0c2616342b992099c5619ec903c41908c9468e3c091a2a2db1e0c8b65205883215f423252038cf61182900c02505ad47fe18582d6a3fb473c6fb458d8b1a184a8fdc78109ea13e48fcce2d221a38aa144d1c9051147de6f2910d1bcd47d607e91e0a3e701ac0018150903f1f44469881ea3e308441fc51ef808601da8f0d1e1016547b646187eca3d7103c6fd51e98d8e26f28f3c7ed23cb230c3ef51e3881e37628f0c7e1220605428efc2bb1ae547760038460a3b7377c1008dc6a3b307b48c751d791a21fa28eac06b232302cc8c887c4a3a7373c2ed8dd4a37b0c3c3c187812379124e3c1878109260c3c8dec25b05ad46de10b83f8892746dc70a8e2705561e0c24981f922ef0c2c1fc4493892638f43c191bd043645b2249d1b71c2a389c12691c70f061e0439987310e4e0bd418582d7004200948d78df100f6474c8d580db01be035c7028e651b120844315849307fa03241c784ff22ee163c0b551d38f060c2c3c082d70042471c273918d0192087c73451ab85ea01743c180b30fbe1edc1fa881106de0a4a8d2d1a5101d45de02e8173033e375c8bb8379040246aa8e8c20102a146de8db82e90511473e0f391b0a39b067c03b51cb80c201da3fac8d30fe946de14491c9060a1e0c3c082d7004a00a48d78df107f2031410f84b7236e39a28e4c78b0f061e04178830b2381471e3c1917d816e45f28e2c2f12383095416b50dd89721e0488684d1099a39647288e6500be13ac20a91c11cd2141c30786130c2a15cc86e51c391a221128e0c4eb00be081405987db0fbe1ec43db8855109214642fc845ea37f08448dec78323770c141fc51b9892a36228dbc5db1cc146d63998727233d46ce18783f8a3631e0c0e651898e661c9c0318065071e46228d7c21722e146b60818168a357054414987ef115a204a8d4c15100d6469e3f491a591a21f128b6d16d07e90a263c187810511468e26684b2a2ef03dc07e9176a3431eec40a519f87f24676187838ea337239c451c8d91145466640a80b30f761f8a8cbc78323290a2618582d285030a0400d8288a32b042c0e85193816620748c8c8d10fb5463e0248098a31b1e0427b84f3231739648868e60a3131e0c05e80bf07f9461e05b80b907f94616032830f2307094c150518180ca0c3c12982a2a2ff23ac45ac6f10f831f0445a517d81720fe28bdc74f0f4242b68568774a2f30074014827ea2ef45c46f85175875e2b9a8b9c0e900ed45c63c181d0a2df142c309516d8e661c9c1c743f78f060fd61fb80c307e945ae3c1878106261ba406283f8a2d31d2422285ef0ad1097e3a485b50efd097612e825f0e75459e1148620a2cb05841c75163811a13928afc1bd03b945763a787a2910b04bc435c74b22b91efe44287bf22bd1f0e43587c3118a1dd28b0c3b11399457e4648774a2bb0d0c1b4513f8f0e188c89f88d6a2b71d9c89b515987462dfa8abc8e322ab1f0c46ac8d50f0d218e43187bf11b7236c3c35153a28218828a8c3210de1453e12b802aa29b012c14151478e8a151c2da9146a2971d6c3d15149825e450a8a3c13d0ad545160638610a2871d141a28368a283218489fc8d9110544f611c913b826207c287cc7490a8e16dc2f881310ad520963c390f9104944e63a48345026e0da289bc7450efd22fe45f871aa26b1ffc899c8cb10c521ce43988e50ff544c643d888b106944be42f912d91ca21ca895c87311ca2312894c8e510d5449e3c183c906a20b42892c8cb1049448e01280270cb944863b085a5029e160288fc30905a144762f786bd08a2136a88dc79f0dde446647188e5115d445e3ba91158c3e23244658884a2270f2412a911186160b42887c06101d601da2cbc4230b2d44362828423096d442e0cc8103028144260a080250509441e05b80bb0c1d44164259103915a1fba880c34506cd43fe060802aa1fb1cfc33390fb8f0e224487cc8cb11b5095e12b82590e7543de28384b6a1eb03a410790f3833e0902878c1090aa143be2f584e0a1db1ca439a85929e973d4478c85791e9543ae109860aa1d3009c20f842102920d9439d50e78bf6188a872c1030285438e2f584e4849302d405e82448487092405b8242a1c30cc486fc0c30489437622f851921b7211486cc8d110a9435e09182710055435618386e68b2f141425845918b2e1cac2c846358f121e34320460d8c6a18b43cc46098c1a0314304462b842618ac869c5010c1d43462a6854f0e721c8c1b390cf84fa09d401550cd8d821cc439190cb8be61e62864c4a1218f177c862c78710e6430e47288d4a183096c16750bf89421aa285ec8c7111f236444750bb85ba42e63c38819116e237285bc7310e461b0485ac5eb0f3142ce39c872b042a085c1c650b189421792857c5270a720322856c8c52157239447150a9821e072a853d0a71a1a167c69450a78b4616a468150a587aa2eda535c3d514d5428e2a4854b0055428613c8b06a13f0c7c379509d867e0f8484dc3cb07750a9e12d8309054d42662fc85450bbd425e1cf83af1626168c5885095873e0ebc58d5093863e0b723bac73d0ee9) (ReplayFast.packedGroup 6 0x4a6691380b2a1b302cc86c8518a4f302cc28f90d9a1b21f6a930c0d5019a37d493c8d98a4bb1e043c182e505a91b4e0bb86d29c034a6c70051e3809e094c13f51dfa4a61f4a8c1c0fd02a145ce2a285f90bc12b66032918293f706340c18dac91570c0416b47e38f021e0c95347d78fc61f5c05984ed09e613dc92d8dfc905f236441746d3830e37021fbc3f7232e2c9c39987270f060e341c7821723650fde1fb86d31bbe477c4558dd913f61b4c6ef92a51b5e1e343c4878b0f020184021807724ba02e407681f324c237a46f887070dda28f41138ad8915727ec9528daf115635cc030804322e527ee3698ddf254a36bc1fb89fb034a477a4fdc6d323c6377a455c3f70da60aec6ef46d3a54a36bc59387330e4e1b4c030804301d601dc0d4819b11560e32369cd730da64a6495689faa55f1ccc393838aa55b0eb41fb52a990ba20e43ec529980b22c9c1b78783237e0c146ec83f9255a03540fc821b043e36fc6f7817b00da1f1446887e90bfe05524fdd2a51b5e2c9c39987271bc227ec0ce838c93f71e043c189fa8da71b4c455cdeb0f1a1c9c3c487810f061cc48df83051bb20fe410d821f1b7e37bc2c9863b25311b4e6f58b270e661c9c6f088ab0716016418192ad25521b4c0cb806c915737ac3c687890f021e0c07980ef1bd23764320861d07ca32ea369c7c511a222ac181806506621bac38286f71bd237c417f84ef0da619c412d82a2a553032c06c92a906614ab601780331b224aae6ed80e505da0ca2954c7051bd14a961fb83a3254948ae07282ed24554a9608987330e3e0da495283f70f024aa41d78c48a5531e0438f87270f121dfc2e185d5185218242ff8deea54b044c38f873325520da495247bd8f7a2172954c3a307ed27ee1f289faa54f096c18482d69343268408a811915612686509811b13414a963c089e30316063c6b984971bd54a8e18182a0a5431e1c46388d911ad4a7e00c804103ee073a94dd29b1b82064c6b8529b830605fc6ba4e019ba638040bd8d84a53315dc30c8d26a3df02dc05e91eea52b106422f4b27a51a2c9a949c6fb0dc94a46361868aa3070c0c8c151b58f1a030c05b820d06520bb40fb519f91ce21d646c8874964f0fdc3c183f50e3e1c9c3c48781075e0e6c1d68ca113e61dfc2e185d5190218242ff8e4a87ef1c7c39987810f060fdc593820d03a204148cf8b19072a0da4582519fa52205343998727071a1e0c1fb8b27041a4a440a691b4964f1e043c18b2707ca0fdc8cf8de09193232c46452918f020fdc3c18b2707ca249c8cfc21122ed249e6f091971b950fde3c08783164e0f943c08783164e1e3438f873325220fdc6ec919724c6085c8d781cd1b8236c400c81f7124e4a541b488e7160a23641e68339105e0ef2493c781124e26ec92e81771ae90fde9488781253626ec8cf8783164e1c7c399929507ee239c46c882f10ea4a64089836925262c1294cc781253205845a7929d8a8a17fc2f0529ba33e4a443c0892702e606240c89299232e36bc6b98043238e01da94ccdbf24c636b294bc871111623b28cfc781233e05f44dd486191b221828cfd2910f060fd40a687330e4e467c3c0878d0f12085c10f92971bdd4a563c0878d0f124a545b7915d0bee4a5e2fd85ff16b22d3c2de863aa52b1e0438f87270f121dfc2e185d5169e4a145ac5291a52237e2949c3cd06720ef2948cde1232e1e043c18b270e661c9c1e5929123b20e3458c52918f02372c38f87330e4e1e2441b883f11de05f41c689bb1632452c1cf85ff16de2d3c2e1877ea51f37e42078e28a51b1e043c183e507d23162945c3a719954a2693d8de0a50f1e243c585310e0d4a163ac85fd0f454a0e72184f51c9949fe3c0878324fd4a0610b83fca4ff0b541698025018645c293ec03500dd49ee2028ddea4f308348e75197842a465a93ac78324e949de3c1802f006236846db9275820a07a40e7527386260fe28ecc33f07da0ef28aac0e323b120b68aa882ca4e3140c937c6f50dc9238e47288e322b9473607491cca4db1ccc3938783071e086c1fc526b800a01ba934c50f0c1d49860219260a49f13dc279924ea4cf0adc703526581c24892931c105235d362e93192651b1607546c8526583b6075c6d752639b6237640ec8d92a4c301843c080770176497e37486950dc91b4602e87e1102602cc368829aa4bb038403b51ab86161e0c3c082d7049646aa92dc7810966490425c802f010949664618810a4af05dc0a8525581ae03446b6525391861f2291ec05d056248f2928c78109ea13e4927ce1f221a3872926c05b0166479c0ab524b8ae615f43098e24a493037c059524791ca20b2922c0f10c6318c41235243818a0ff2920c781221a12cc6d184cd1ca948fe06d80d71ae948f6018806aa4771e0c399872704220e3c1fe52399c3e19ec729481f903e021a91bc8d30fa1464e8c98322a46b1e046ee8de70cf644346f250c38e361e1c86188baa467455c3d152318e7a455c8ae522fa1562232916ce550b1a398a915c04b013147968f288108b1b142c2c6522983f6075c0598085244f1f6c46887cea44b010404c52238f061e043638cc2a4431e0c66281bd15ad1ec601787bb00de0a543e280130f62211423051a389fa468a8eec4f509f2394a407c84f0f7b02cc3de87e48f77203c40a87b10f761f1442691dca43f)) (q (ReplayFast.packedGroup 6 0x7e406280590f1a1e243c0806d0f8a23443d787e9002a054c2098573096e18247218641082e106471f84791c811f260548de101fa01ec111814d044205ec06a81f9018a01643c087e100da1f1446887af0fd200540a984130ae612dc3048e430c2a1f223f0c0b7005a00bc01a8da10fc238fa3e4c0a91bc201ec06a81f900b201b43e287c911a2230c3d78805002a08c420b8e3f016e07540eb8db71b4201243f0c4d501351b460bd80d503f2074c3f08231100a230c3e486d08fc3088c054878306de0fd41be8de101fa0534110817b03f2016430a86090ae6054c3f488d10f8a1b463c68223015207cc3c1836f07ea05340bd80d500b201c415891b525710f8e2b986150c110c5e3c1829706de0fd41bb8e18852f05ec06a80a903f201641f182971bba01ec8c187e90fde234445687cf0f8a1f8436880b3062e381c01982b900d50c5e06a80b700b20c5c035802d005e36643eac2e901310c5e0548ddd00f6035405b80c3062e385c91583291b320b6401792748da337cc712821f1c3210249568e16852f02a40fc92bb0da2377c14b925d1bb50a5e0bd80d5015207e406280c300b21e04156824d001e47cc17e887f1be2205414b46d183f24aec3ea817b01aa01648c187e911a21f143688d9d1b6200bc156806aa57705ec06a82b105ea003a368c05902f607e48c187ef115a204c3f488d10f8a035406280c30f021b44007806b05fa00140199261052f0a5c95ac6710dd11b4606a80b701860164156833125561b4417e86f724c14aae06187810f06483a93ac1d701051b4603d81f9102603140618781053619c437486d124c3497470a4db181864ad21f1c3e30f1a088c05481f30fab01640bd81f90faa460c3f488d10f8a36c415682b101864ad48dac0c3256136c60bd80d503f2030c02c800f00d60bd401992b125691f560bd80d5015207e406187d5001e0bd49588dde8fab02a406182b1055a4aac6ef43e780b201b21f1c78d044602a40f981d302f603540a681f9018a01643c08ddd00f603f48c187e90fde1fb446888ad11861f143f087f703820f8c70f84b309a246d470d43e380f607e439987270bb6389410f83931c324a341f184a3016502a606280c30f021e0c10b8219041a02a46d883e70fc6498470c8e251bea48fc93f82d705b2009401481cf096e074c70f807d0812385c95f92b1115a36643ea808287cf36c410c821707ce0ddc72543e78152083410b81f9018a030c02c87810f061f8c9308e191bea37cc91f927f05ae0b640128029039e12dc0e98e1f00fa0f9c46987d101063664958924f8812385a1f3c7dd07ce02ca91fc02f0062366493a8db2a36b00d40364df38f02493a6d8d197042e372c1068dad880e37023ebc61b0a3d1b4e34286e88153083410c8217232e07e4061805901521b4c6e08dcb1baa035417d92bb0fae4af405987df118620448d482ad24ba370a3ebd197042e1b4c6e5820d1b8210246e346d3841a01a46d686d301aa48fc6fb46d39b5a030c36982b1055a4ad2369c0a9041a08648cb81f9018a01643c18df305f6003c369817b1b62380c93a81051b26073c03c81d32352205443f87d6a353030c3c087832591003e02c91f310fe2054149800f000a46a26d6c0a9041a08640fc80c300b21e043c18dad1be60bec96391b51c0605ec8f9887f102a4b269078292a3e701643e687f123e54b1e10680c301aa03349588d92a36b36b46f982fb015207e406280c300b21e048da88ad0fc2204c1498299001619c405986e9258b13ec8c651b59b5a37cc05492bf236947968f28298a36b083406280c30f021e7494d8e049be702a410b820d043207e402c878324ee37e472580d502f601ac3e287c911a2230c3f48805236936b610b82ad1b5a030c05b8331055a08646f952c38dee3812960cdfd221a37ea95fc8070fde07e402c878302f646d60a8815501ee17e40e781d3046137ce92e8e130dee1e7470a428da4ba37ca054c217051a0df405482b1055a38a46d6d25d1c190a361068217232e37046e5828d08124ae2146d1970432375495d82171b960bec1068dc101aa07e406180590f064af405987db11a21f3c8da8d8d005e0a343698dad020a073c0e98083093f0b6493f428da32e46d46c6802f0432375495d82171b960bec1068dc101aa07e402c80c3257a02cc3ee88d30f661f6c46887c50f9e06dc1fb80b70f0601ac146849f039e074c04182d90651127e8cb820d1b8203143c0802701ee041425b80151b5a373c24f81db010946d68cb82191baa4aec10b8dcb05f608346e080d503f2016406192bd01661f6c46887c524ea36b4018818700d60ab46e191b524554af603c92b11b194aee3c084f309ee373c8868dcc8153083410b80c300b21e043c1837d24ee37e406a817b00d61f143e388d111a61f6c3f487d1257602a417a8e2924fe4ac416b82d91b42009404181d3039d4aee10b820d1bf205ec06a82191c9607e402c8781257636dc07c81530afa39048868e4300fa13cc05952bb842e08346fc80d50432392c0fc80c500b21e0c93a81051b42073c03c81d3016613cc27684f724b6390a95cce2906fa371a8dad197236a370a95bc6f70dc54ad63c087832382382a92ec25524b9210e4618842909f20e442752b38dee0cc2958c7810f060b9c16952ad8f02139c9288e27254b0c1c94dc6f70dc9) (q (ReplayFast.packedGroup 6 0x4b1e2028e2ca35349bc2ed8e61258a081403d91a901ae033471692b11b494b0e730830b0f3a390a93ac6790cea430a8d4c0590f021e0c3f182d71c3e095417e91a8a4e30dd470f526fa3ee0c34937830d24e148362748059241949c69388e5f1cc602a43c1927524e213a406c807b0406386e02c87810f061f8c16b8e2504aa0bec70d8e12a4e30c3493852c181ae03346ce52bf81661f6c46892bd90aa146a94dc2b118a149c693885db23ee02a492752718f0249c494d526f8a061e0493752038f021e0c16b802124054ab62048dfca4071e2c3c0878305a60b5c064825524054a6e2ed820500f647dc72d84ed236949d61fc8e4aa4b7008c064524f8f060fe4721523b8d2a1ba2901c0e705e147de3c1878123b946d602c87810f06396c3f1830d01b246d28f9c5030f020c3493751dd8a1212dc014830d05ad46d616b8e1f04aa0bec8d4ce111c3702cc15680331c354636734857d1bad462e6d591a31cc91f963f280b2a1b31e7472f4e3f9bae13d46e747b591861ed26f9c7812315204e3c08e411c7e392a3f0c17702a51f5e05b80c306511ef61dc90c28f5f1ebc72582111c051ede2038df68df701643db40a98fc602a214bd1dd1cb213c4730428d9c9608746e540a98fc2086c107828d1bea386492787e1041e0a346fa80d50152377403d90d903f2016414b8e251be602cc3ed88d110aa03143c080c310261b9437586fb0fae3882146c8130fc2083c14b828d0f7a380c36884091c711ef686c80c501861e0440986e90ce21f8410780a903f201643c1918d0f7a376406a91a905ae00a412584b718a201f46f351a98f0213cc27b91f68f7b463486c80c501861e0440986e90ce21b943f0820f03f2016403d87bd255646a462884f309ee4b028d4c0d701b237dc37d8dfe8f7b035414688130da246a420487bca353031406187810dd213dc20491918d0638aa8c6c0c50f02030c40986e50d861f8410782b123221b4406a86f50f7a13b471847bd8152204c8cc807b0fc2083c36180c50f02030c372919121b207e402c87bd231946663688ddea3234b0c6fb518d818a1e0406188130dca1bac36886f50fae38c2146d0d9018a030c3c088130dd219c43f0820f04360a5c14681f900b2249c6fc92ab1c9601ec06a919118a20ac48c651918f0213cc27b8e43221a390286cc8130fc2086c86c82fb05ea46363688e28a1b3204c3f0821b1c320bdc3688e1690271f8410d88131c03380417e82ff1c31380671382fb1c99204e40987e1041e0a5c05481f9018601643c087831c02389c6f88e051cd2463403d80b30fb623443e282d704aa38540c883169c03204c14b8e011c4a02a46f7807b03f2031406180590f021e0c16b802904aa12dc7098e5f055a00cc27a90d89c031f8410d820f232202a47008de11bb210246ef519189f6204c0548e011bba02a40fc80c300b24ac492e8d911bb601e401782ad21b302cc70dc7db11a21f140374e0189f6204c0fc805900f602cc3ef88c310921f6c46887cf0fc2083c10d80c50f02380488684b3096e12e420990d9083a144c8d191911c3646646d181d724b5386e03d8e1b1b3200d40eb8084a3330164901519180b2464286cc0c50f021f8410d820f09f607e402c807b0166380425b8413221a1f7c461884921b246466fa92031bf543663f08781018a086c27d81f900b201ec0598e01096612e43ed88d110aa1e74722861b0a3138063ce8e0086f70dec86148138fc2083c14b80a901aa033406c8dd91c06364c6ff91a310251f8614680a91b7e0a5c6ea80c50f021e0c06182d7005212dc3f04c51a3320a523f0c5db1b9d1b4606280c30f024a6a14bc28d043a087c6e582131b590a3614b814d0152030c14687af0da2378491d8dd88f5f084c10f8df88da31b4415980c3029a0a5c14687af0da21ccc39387e107260de462848bd91b222f438d4c51a55603f40fc80590f023144149881510fe1fc40ab857d1c8238fe8868e018bb6390a628c0c501861e343c587810f060bd417e8e291c9a0b5c95886e50052368437d84b71c8a138472184bd16191f8614b814d018648ec3f088138bb637f23f0c0c501861e043c184788f5f392c91d8e02851b1b4414b814d01521ccc39383df07264a343d787c9051a1f841be82fb03f2031406180590f02204c43f8815053219c436586e91cd1204e02c87f10302460a3f7c3e516151f8615882ad1c724974709428d86fa0bec0a681f900b201a410987e11c02460c3f788ad102646a415882ad051a37da3f0c21301fa01ec0fc80b7018601643f08dfb18a237fc31386090ae6055c3f788ad102646a41588df71b631c141984c51842607e405b80c300b2036427580b3249a1f6c3ef857311a2230c3048855102218548d4851f05621bac1988df68fc3084c03d81f900b21e0488685831bfa182425184a10c2a189c6ff80d921b11f266f782131bb11ebe1be83e50bee053439387830e6217ec2ff8c5318a216e42c946d1852e02a406280c30f021e0c6ee8df5042638942ed8e1f08f312dc01482d6882f0fa4628431780b20ab4019806a852f05ec06a814d015207e405b80590f060a5c1b783f5062e0df46f0807b0da24aac3e48e45082e00b40178033006a36847068e3f013648ac26892b91c860ac417a84e900e3464403844178152378407e807b04460534110817b01aa) (ReplayFast.packedGroup 6 0x117c1f18518849f080c128807b0f021e0c127849b221a141c25984b7097200a420e849d0fc647dc16b82d506020b6437d8df31c3a38ac72784ef056200d4920881f10111bee27c84eb1ca2462c93e803523be021a24ec0a90a0e184c2b98781096e10742098023005244341ef80590f061f8c8fb82d71c020c0405987db0fbe234446187c5109249f424e8d671c39127602c845e849f080c12880a91ad63854127829709de13d4033858d1cb61f8c71f862b24a20df46fe92bb1c5a0c046ca424f8fc6093a1bfc0a900b249ba127ce1505fe01ec101805901661f7c46187ed04a202a40dd849d06fe093c729858d0a16485c6e7424f84a2080c17f807b00b202cc3ef88c30fda0dfc2ee824e86ff02a402c8e1d0b1a142c6e2861301fa15cc2c181530306388a127c2ff00b202cc3ef88c310221fb43ed88d1103a0f7c05487330e4e1e043c186fb017e031c30985731ace16342c183931c1e0ac471a82d505b20c8c200928d0d8a314414c824f06fa358c1bf4e358fbe230c40887db11a21f1402c824b04aa0a4c1be925b1b85383e02c92b91c6a371c0c181549acf1f7c46188110fb6234440e87c505fe02a402c87810f0638ac158880905b20b54012824b04aa0a4c707836f06fa0c5c6e6817302d1202617f832308121bb46fd862b1ca91bee054878d0f121e2c3c0878305a60b5c16c80210496095417886fb0a16184c30780c92406160c07186408df71f7c46188110fb6234440482ff00b2359c7158e0f056200cc137829505260cdc1e99274893b0bfc03d820300b202cc3ef88c3102221243ed88d10f8a02a43c0878308b60adc70f92391c5a0ac414a82990496004c002836f06fa0b5c232806b1b9e02fc2b986fa856f01ec02c80b30fbe230c42480a90832127470b82b7018e49be309857308bd0ade3ed88d10f8a01643c0878305ae09547038033056e01ba24ec41900b202cc3ef88c3109202a43c087830cf6483423285730c26031c28082d71c62092c94d41bb80f60164059825101521e043c1830124ba11fc16982d705b2008412581bb1b2a12747294d958f1a1e2428586130c1e03242c180f301de190224ec7dd11a61ecc3ed88d10f9e01ec02c8e0f1b4600cc24e41bb80f6016405987dd11a61ecc3ed88d10f9e36540198e111c3e366420c81ba9c23016433d82ad18a136563ee88d30f661f6c46887cf00f601647088d95083200bc0ddc1bb010538561288d6b07be02a439987271cc21f8c70a8297094616341c9928c9c2b1f8c71383df1c02080c03d80a900b202cc3ed87df11a2230c3e2884924de38f41588e151cb216342858dd7242f184c07e837d0ae6493270ac419015201643c0878308be01bc2b9802f0066184c6d58e15018e485a937c7df118620443ed88d10f8a1f8c71383df1c0202a402c87810f06498418082ad049a0c5c16b829302e60084012836f06fa05a46eb4d6b8fc6143c6648e1b1ad646d48f9d26f1ca613a48f98e54a4df13c427591f31cb5386e17b82fb1c2d35ae664850f040601ec02c878101661f7c4618849102235ac9378e1b252b0c3495a526f8a1e46d63c0830d0d061ba270dc0590f021e0c70e8e2b061a0b5c158824b052935ae054850f0c2615cc02c929523e646d2664c50f19871e04952481381fa0df492647bd8f121e2c3c087830a261bb438386cb19911bee0b9816e84a349bc4098e690f0209448868e5709f201ec3f18e2505fa19ec3de837b1c96080c37d47bd9026094406b92cb060238e237dc7e31c4a1e048868e570f7a1bec1588e388f7b0c0470d42519026094406b80cd1c7211fc6d446798d1619ec661447f86024ac2128c8131cbe0944725837b81521e0c8bb42518fc6204c712926f1cd213d403d820300b20bfc05985dd1ad64b3c71c82b106f61bb4731825108fe395a128c4f500f6080c17f80b30fbe230c40888490e5e1c9c22d84190cf61a2c62884650532488c12782510ec21ef21bdc2ff01661f7c46188111ad61e043c1919308020b6416a824b18a20a4c33c867506f54b3e3ee88d30f661f6c46887cf102601ec02c87810f060c0495882d305ae36a416c824b005e12769648083093a06ee0dd8014a59b0fe472252c58a5e0322961c4051c79496e019806ea44302ec19851a9a1ba46fc6ff51a381521e0c1fc8e18a1bb1e0427e80f324b612da409c7e324de437472692c5040a01ec8d182f306160c044098e191c5219ec06b82b10df5468e93790dd1c9a46a405487832596468c1fc8e00a3471e043c182d7005212d425c84b709fa095416982d90e4e4434397868b258a081403d80590f121e2c05987db11a21f3c42a92c925864ac404b87070bf6468c910851d1c4219ec72a51a38f021b1c3649223037a2b52726c4931c9943763f191a921ba031c1798301259a035c06c92c1234638c2966d26f0f0246a425b841d258a081403d805901661f6c46887c50f3a49f602c8e271c7a3944158927ca1bb46a496587e321b94b2e05487810f06032c06b80cd01b20b5c01080c909fa38c49588da6a1bb49bc1ef8e0123524b14102807b00b202cc3ed88d10f9e1e7486e52c9805e021a961cd991b46365433d82ad0df5437603d80a90f021e0c16982d705b200a412a84b51c2a12e486e8033010e36aa8d4d1a924de176c961437f81661f7c461881118a20a64128837f2185)))) (q (q (ReplayFast.packedGroup 6 0x1e0c70a8ddc9c6b001c05487810f06379c70ad20103a1203e00383f70942203a6eac207041637548cb8dee901f01f402c8781101e02cc33887db0dc6234437592bc901f016403e880f241937ee7268e690c5610247024df3a3f638f26b5c2d505b2464a6b3c78123f1358e71c857d1b8d329628785031cc5211630986270c1d202610182051c951ef60d082468da7479405946798f020c1c94945859cc61e7473240718f0201c21bfc37505350c9e02c80b30fb623443e2806f000a3142128c7810f060b4c127c327019106ee23f8d98837311fc6d040718ce24ada003c0a904a2093c00380cb01aa035c06c84af1ace0c148df8dff0a0235aa003c7e300e2001c12880a90bee06e41bf81bb0b0a18ac33c858d22d919e68f58e2a8b0b01ec05487811c4238c472a8809056244341008e5b09ea46aa0ddc37f04a202a40dd8585060a38521bfc1b90d86001c12787811c820dfc88692828373093c72681b9049e06ec00391b51c8101c63f180708c4f16e42ca40718a26001c12880a90376183c30a86130ae6093c3c4878b0f0601c472684ef06fe16143838ca50c4e163433c86ed0da608040df8dc505622ca2369c6ed09de01ec02c92788cf301ec0db8e1723b6371c07e83792499189e28987890f161c1c39787270f023874715868b05621bb45b6437f9c020dfa2c2c60f0c261e3439987270f121e0c18291bf07fa19042c2838e86ff001c12880a90376184c2b9824f00f60164720858d0b06372c72480fd0402060c15bc0b323ce054a038c00703761e04661807105e61ba4341919105ea3872038c24f0376330c003878103723904038910d09d2390a0dcc0a90f0649ca038c00704a202a40dd8613049e01ec02c8e191c8238a4158858d0b06372c7248201030601c2003c251015206ec30985730c1e093c03d805903720adc1bf86d31c9a46f427c8e290c4e12bc17c81fb032602cc3ed87df11a2230c3e2884900da001c22f437f856e06e422d81bb049e094403d80590e5e1c9c3c186791c9a1a2c27c837f194a212446187df016607ec0df8d670f7a18ac6fa867b05622c923dec72708b61cbc34587890f163884383867b194d19e60dd81b9056e1ef433c84f104a202a4307824f0f0221141898e451c8614ac259484581521e043c186e50dea4b323dec78105e61b9437a8e2105ea38c2313ce450c4e392233cc2b70372094405481bb0c2615cc03d80590cf202cc3ed87df11a2230c3e2884908be104c00384191c7e01bc71682b11c3d19e6127825103f60f8c18984af9c8a18ac6fc43e38f02497a15bc7e309d606e412880a90376183c30a86130ae6093c03d8059056e39346528679037e02cc1f184ae8cf31c9c22d872f0d161ef46fd42b780b20c3415b451f8f02211442688d110fe215440a851f052a1bac33886e083731f8c0dc42b789d61e0437286e90dd619c46f941b98376093c128807b015201646618e4d09f20adc71a837f1092230c3ef80b303f606e433c8dfd1bf20c148d446798c5646fc72241b9849e06ec6618e4d09f201ec05482b71c6a0164128837f1092230c3ef80b3037206fc0fd884511a21f3c0db878d0f021e0c6b1807f005e02142508679153e18ac0f9437f89f2116c05486130ae601641bf8413083238fc91c84629c7f1e0425b4e3585e60bf47008e211c2b03cc6b5d18901910dfe27c837e856f093c0dd8cc31c9a0adc70a80590376094405486130ae6183c30a824f08b6330c72682b7095e13e4393872f0d1601ec6b58dfa9c2b116c3c087832472383e25b8029115537ee27c92231be7118c86d851e895f13e422d87810fb61f7c46888c310aa212428c845f08c612e420984af24710ade127845b0376330c72684f90e4e1cbc34582510152183c30a86130ae601ec02c841908be211442488d1118621543ef851f056e35ae0df80b305e60bf48d142b78dd61b2465341bb849e094439787270f121e2c3c085010a16143c72682b71c8235ac0dd8e2b0e0e46f43768e1d0d160ac45b6cb690d962db20ddc7e304a2142c15b824f1c8246fc6fd81fb0a1e393428384e70376387215bc24f04a2143c726850b0a021cbc39387890f161e0415b8e451be638c438391bd1c421a2c33d82b116ce1b1c5b44df38fc60adc1288501049e39148df8dff03f6143c726850709ce06ec71043e38fbe230c42487db11a2215402c8419241a117c33d85731c2e1824376849c856f1f8c128850f0a021e243c583e30e0e093c72685070a16139c063872f0e4e1e043c1868b05a60b6415b81bf194e1ef633d87bd1c2d329e3c1922319890ade652807b00b20adc7168e1f05621bb48c94ca585f20bf470b43e38fc6093c128850f1c9a141c2858501018e02a439787270d160f8c927885708fe093c6d08df3237e07ec6c948578f1a1e2c03f84bd09c21e043c18ca70d9632921f1c25109ce01ec0df81bd10ae0f8c23f8df3849e09442878e4d0a0e139c0dd8d9890af093c128850f1c9a141c2738e1f03770bf40dd43e3805e106425e80850fa61f4446188d31092215c1f1424f84a2093c06a80d7019a03646b18d669ad714042858e549acf37dc3158e309ac7207c315847f1b25207e23f8da6902711fc6d5467988b61cbc39387810f0619e471046d38f021b4a404d22d1ba11bee101807b10251b4e18886d2893b185428f43e380b2) (q (ReplayFast.packedGroup 6 0xb4c16c925d23a603f42ed8e631cae384c6d483e3883200e425e80d3010e0f8600a837b8f6a1f4a193c005062e3602191c02500421ccc3938731071605a40b881a30b1d0c5e0028d791b0635dc6b682fb007212f406982b1a532021a149c2931bc233246ea4293999220220c6c3e91509061e1bb8dc482ef390c07bc5db1c9502be29b864081531254288406f800a35d406e8d8280db066c03b402da4e2176c1ba8e24800f0c1c959400586f6001c05487810f0600146f081d1004e00b472184b7018e207a016c005005a1f8c70c402d80fa001c00289271bc21e0c05481d1020a36dc0bb91b103a601b42c292771c5248f43e388d30fa200b410481fd1c9637e425791cf1b4212f4042402d80da00147148007124e37843c180a903a204146db81770b0a48f43e288d10fd21f6c17a807d01ee0164059815309ce13cc2b986131c9500163f1800480171bb428d40058f020014886806d000e02a402c800b014a02bc6ea85070c2638fc3138573082610748cb8de31bbe37946ee803505623294037400b80da386c3c08005221a126c00380a90f06002c6b38de51c3a035c8cb81d1056204143d8400b80da00143c080a90f06002c0e8802722da12da005ce1b23ee126c00380591be2377c6ee923509f2035c15883270f76002c14a40058fc60f841f1806d000e02a43c687890f161e0c700802d232e46c40e88105000a081c0ff8dd51b8e375c6e68dcf1b82142c309860f0c56473c2c1823b0e0e37442708d8d1ba61bb425e89fb140d001603683e307c238040168783015207440828585232e00143f08d66800b0f8c700806d07c200b40028df309e613d42748dfb1cc9001693f82d900fa1e0c05481d1020a03dc8d881d30b0a465c02c80b30fb61f7c46888c30f9e1f143f68dbd030e001491f8dc51b66020c0bb8d9900d60ba4933400580fa016405987df118620443ed88d1103a1f3c16c800707ee0ac419186c518a20a642508005049a0df40438dc305d236320c3c0591b8e36d47278e16805b001c0548df11bbe379c6f28ddd00fa13d401682071baa16346df402d8562035c00383f700b21e043c180b30fb61f7c46888c30f8a2074408802d1b7e0df436982930d8a092c6b5402d8562035c00380a90f021e0c016802502060b5416b8daf05b202e491e832302e6061c0c686ed1bb237ac3188de8805b019c003805907de0c5c0358ddb005a00d412a802b0836378a1f7c0a900ce01640b9816906de49ac14943e18fc6116c1f1806d1c020fbc8cb83e122da189a1f0c06d07c638041f78783015207440128727232e116c3988815108a0f8c700806d07de465c2c287830152074401280f7020a205422d829700b22b8c05987df11861fb423283e300da38041f7919715c61e0c05481d101ee161422d8297109a49fc16c83e095c71cc4393845b0b321cbc345807d1cc2373c72f92390afa25ea1f0c2b108b61c9c397868b00b236ac8c9867b24460f84369484d9c5a4ae46e38d6300fa493240ac7810f06031c16b43ef88b61c9c397868b052e001c3c4878b1be2379c6ee867b102a07fc6ea8dd90c561c1c1f78ca6902b19ec03e80071bbe0ac406b805906ea1b4a407c3e515c51ec66e687b11b711f8670f8dcf1b760ac43d8c37d02ee003a313c00701521c9c398820703fe37546e086130c1e18a42ca45858152035406b91fd258111966e28db324961f821f1c465061a0f8a232c06d01521e043c180c71c2a001c93d406d80da0c0440f406d8fc61194036858501521ec400380a91bca37c403383011b2a203a232c5850f021e0c70785850152384430985730c1e116c0368e010e4e1cc423291970c4d119622d8297000e01646f88ddd1bce19ec20c925d08ca376c426824d055a21fc40a82949c2301b42c280a91c6a1ec618087b09b571e0c05481d101ee465c0038dd51bae4634713837d249a03540668daa8f631e343c190da8b0b1f8c00387b11c22031c05487810f06161470a8de909fe3792708c0c7000e02a43c087830a0238546f4458580da1ec406380a91c2243742c24e11800e37540368e01018e02a43c087831c2a139c06380070f021e0c6f88ddd1bce01f492e847f05ae376c6c8824b019a38423d8c7e3000e1ec47288dd500da38048c44e51818e03040548d951ca1462606380a90f021e0c70a91889b7b01646eb8dbd1c9e389a8c4c0d909ce031c00380590f021e0c6f2910d1bce497423f82d300fa376c6c882d9016600cc25e9227010d1ec603687b122db1e0c063878101523852727c37d24ad36ae70291cf1b551ec63f180071be20bfc06c84e71bba19ec003805924ba11fc6ed8d91055a1ec271ac0071be2203e3ce8dee80db19e47278307000e02a43c68783101e37848d881d1003e041471a8007124e37843c180a903a204146db817724ee0fdc02c84e70a12143c2868e431c9601b472050dba362074400f81051c6b38d40644e4f800e02a406a80cd01b237fc6d391cf1bd1203e33c87e3101d38d607280ef03ed01b6252857d00da329622f91c30f8919e62818678903f001c05487810f0638546f0480f9986207c18380070a12143c2868e4f1ca238d46ea82fb101d207e06680d9103d203e03e84e7060e001c02c80b30fbe230c424880f1bd232940389197240a3742728c00701521e043c18e151bc9393e00380a90f02) (ReplayFast.packedGroup 6 0x1612054c02d062e00b401c84050f12386c101807b000a1e346bd8e171bee37cc71e85db1c720c9c054860f0c2616e4320837f09021c9c3988e2b0b2a19ec905921506f50dfe3c087830496093416a82e91c150dee02e837e81530174280850b1c6238ac05484190cf6486a193c05d040601ec6ce80cf01661f7c4618849051a031c30985730df6371c2c69208851b1e2c3c08783238a0b4a01cc02d051a00e4963428d8f020c3414640398f1600b43c0830d0f060b4c16b825505e200e407180210192143c0bbc40502ed00e60168317005a1e041868039051b031492f40398f161e04186878305a60b5c12a82f100420014146850f0192038401c4317a55a38b214bc48909c50a4e016828d82ee176c2048e02807300e46bd418789d249220bbc5db1c7102a627480b301be03746fb4039881235d2016c7810f0602a406181f9005a37846f38ddd00fa017417d81771be2497423f82d309ea376c6c882d90072061c15880cf0f3a1f220c3c0051ae612fc25e8de3091237a20bbc315233100b601680051afa12140bb402d82ee001401684851b0100b614b8e0102ee02a43c687330e4e00b41c9828d0426497423f81f3030e120403d80050f0235e46b88d891aea35dc6b6805d06fa13d401c81d7019e2a442509228830f1e0c05480c30f020b4c16c847f24ba0a5c0bb807b03f2061a146c29702ee02a40fc80c30f021e0c92e847f05a60b64146807b030f12140c3402d852e05dc054821d005a0a362408292805b02a410e820f0f1a1e2c957847f09c207cc016828c852f1b44054428d837206f42c141bb8ba619020dcc7810f0631642508c4c82ef01ec05481f9018a484c66182971c0205dc7218e191c9a390495584190cf606ec6e580fd037249747068039002a1ecc46987dd108e02cc90280cf0f5d06ee0a685db051905de39380a9018a330c397868b0e661e0c0bb8e1f1cc248e419380c519860c5c730417782ee02a40628cc30e4e1cbc345921300f6030c3c687330f021e0c1f183930772084c1f7925d08fe0b4c16b81f305b2092c23286271c3a37146fa81bb1c0e106407e81d70072033c00a837b0105189e002837d092a35c2232c00508ca12546bc4465892a11922c2c78318ae06f45474465800a35fc6b68d750cf6075c54743ef800a46e21dcc1770152031466183b887c705dc05480c5198608741dcc495052505de39380a9018a330c397868b0e661e0c0bb8e1f1cc248e418b83278726373c1be832387ca315a18bc21d21b105de05480c519863804393873302ee0e4c191821308fe1c9c397868b052e484c3c6878b09c207cc18b83271c4236646fa84bd10ae075c1f68a86864f1e2c3c684e10da618c42c243238e661c9c0bb839301520314661872f0d16484c061878d0f161e043c1847f05a60b5c27091d305b2092c1f183770c4d05de05480c51986380414b921300f6083c10e925d0bb6384c7318e0308fe05dc6d4431780f6399440992611c0a05de25e80d3007248a2054c005015235cc24287830f020c0416b8021000a02a46b980eb019205dc6f88ddd1bce378423f878d0e661cbc393878b0d16379433d8317072636fc1be858509c21e742808dee862f1c9c0bb872f0d1602a46f88ddd1bce37843c1878106020b5c010847f0f1a1ccc3c583ef08ca0e2c27083750c4d02a600280a91afa121405481b924ba383401c8e1900ba05dc9418e4d1c8601ec70087830f020c0416b824b1c82106433d83171b9603f410080150f66234c3ee88470166481406980cf095e392a18bce1902ee3934720867b0e4e1cbc34580051afa06e472187830f020c0416b8025004211fc3c687330f160c8c1c5846502d21384722819b033e12f40fa8d8b154d02a603d81770f061e0418082d700420b4c16c847f24ba080c0548317090a00140c38d80862f03cc27f80c8830f00146c484f51af2017418b40a9840601ec0bb8e010f061e0418082d7004211fc3c687330e5e1c9c3c582970d160c9c1c980a90bee119427081871ad2387c6e78e612472396c6d2837d1932315c63380d307721bec2a290c8830f1e2c3c6847f09c20c043c0878305a60b6416b87270e5e1a2c909824b07c6189c0c386d386fa37446c683ed10ad189e23f87810b0a18c40dd86271c4116163c085848c631e0433d8e551b46189e25e86cb18d1161664c84a118cd0f8e03d8dd71cca204c9308e5901fa0f8a054c7830f020c0416b802124ba11fc16982d902ee01ec101858501d602a40644585852e484c0028d81062e119414943278e4e05dc14b92130f061e0418082d7004a008416982d908fe49743c687330f160fbc23284e1064e03ac064838b02d205c40cd81a3033e18140fa8d8b0b060dd40dd8e231c4237d430e8aa5097a49c22c1c78307ca2a12232c0f307ef140406443ef82ee1e0c3c0830105ae0c8c149c0051b1209463ce8d8682ef1e0c3c0830105ae11fc002878d0e661c9c3c587310cf21384128850f0a1a05dc6f78de51bc2379c6b98ddd1bd2364419184bd072636fc2cc837d0afa31820bbc2510a1a143c149817684a31e0c3c0830105ae008412886e4852701ec14986790f020c043c182d305b20b5c23f925d242633248f9832706460fbc70f8dcf1ca6396c6d28e5f05f60df407e857d01a649321f7ccc9242601ec23f86790f061e0418082d70496))) (q (ReplayFast.packedGroup 6 0x20e63e288770bbd20de1a18366905703cc6d8482780c6086c0644821843a05a237cc307065e1ae437c8798903f00648e5481d8bde1e6240dc369050920662d9854722d1205e20a845e902b040c0b848138a021842380c3390775005688180148dfb1c0437e879890231b4c2ef480d84ae0a0a405c3130dcd202620a8460900f086c401c10302d11ebe3d7856890031acc3cc47fda1f6118a3f6d12d0bbd135607384d5013910860c5806a82eb038c04d81750489107e210841f0e751fa603591a7093d0e4607481a50086472a1c4c3890e5a0e42158c07905611f9e06792288fc3014487447df8266435a3eec04f22111f6e3c191128fa303bc870406f83fa01ba332c079259101ae02c806a88c71cfc33241c180f60702043c079010d118602f8460810701e4041445f80be117a14ac05f08c5017602e82948533017414c415780b6055a0a9c05b02a5055602d815482a3016c0a8408580f20212044c07901110d8e3a183628abf1d042af455d8e8215722adc7410ab515663a085588f9f0f5c53547c987aa424a333c73f0ccd198639f86608cc71cfc331403780c600da3e2c8cb117d1eee465889c8f73232c43747b79196224228ec8d90a391ed646c88168f6723643fe47b191861f9a3d7c83f10791e1e41f88368eff20fc413471f907e206a38dc83f10051bee44588888da7222c43d46d1911621c2356c88b10cd1a0e44588528cf3222c400466f916e229a318c8b7113d18ae45b88508c4f22dc44944af91ca12ba2eec8e51141163647288988b0b20e442e434190fe0d022c1c87f101915c6456882a8adf22b440344a391a6128a2b6c8d3108115ae469880a8ad323843c3451f91be1e1a28ec8d70f0d13ce46e878689af230438d44af91761c6a1a0c821068100563dc801489471ecc00a449f81fa016c8e8449d8be244f2244c0e10082472a240c065254511fe2f8914684bf1d9412f436b8e960daa150c06505410a9603282a48547019415143c98f060f2223bc7490ad505a6031816882df018c0b7417180c605c20b6c06302d905ae031816a88cb1d1c33743ef8e9215c21f1c7490ad90ee63a4856886ff1d242b7437b8f021ab21b4c74b06d10db63a5836c86cf1d2c1b34071893601c2193c74b22010a9e03282a6800b00146c342f7800a3612169c0051b010a6e0028d7a852f00146ba4251800a35c20ffc0051af906fe1078063033246b20dcc659005506a63d68798830f22dc40c417589ae183207bc6c109b502ce03384768153080403bc379001d01c6001878307ea000c182926c80db01148874037808601b2016c52d09b5000e001802d258e390a016c7e3006e386401b80031c520abc01681b7124e0de40028d7d015208348e787330e4e465c1c68b2700ee12845864037805a465c00180a9041a473c3998727071a02cc01b807700e102ce2028dc68153000c9478003080a1eda03bc78d0f160a5c270403780fa08348d881e503a6473c8cb80051af635c492a8d6d1ade0bdc02d8207006e127c04187d111a61f740c380b31b0613cc3158d8680df03e40ba815080071f8c0168783000608340e8802500731e043c188aa800700b400180051afa03dc07580611bf238640db8927232e1ccc39383930f1a1c7c3c487810f061cc403b847f06020b5c0129171039e08640fb8e4b035239243bf863b0b260de484b8619191d000e01691970e661c9c1c9806f01ee00e470080eb00c206dc593807702e649fc23f830105b20cc424a86eb000602a207bc0430f1a1e0c94f407186ee06e2001c07d000500e6183802d007201ba001c0f7037e128c2508dad040e02cc03887db0006234415888550a36369a0dfc05b00ba3712038c0b30fb61f7c46888c310aa1fb428d815106fa3882037d197000a1e043c18d791b0235d46b882fb03fe0df40378d8906020b5c012917104320942037c07d00ba00143c08783060e19e46c1806f09d202cc3ef88c3102201c4907829a80e30c1c038419f84a60a0a0bbc4710b2900b63f1802c81ef03dc6ff80d31b2503de06e80cf1b4d02a62038dfc807303ac959402d807200b49444039805a00143c4878b00f600e46be8e431c3238a402e82f5064e088c0bb8e4d250603dc109862b095e1c1c06f86ed037e061c3ed87df11a2230c42a87ed015205cc0cf8dcb06f2460a0dfce4d1c321cbc39382011b9616343458e410cf606fc65341778446386471482f500ba00146be806100f603dc10984af06f6383402282af02ee08048e68dca82ef143c109860f0c2a088c25780df09d200146be80e9030e1f6c3ef88d11186215442481770152464c28e823b05b212f4169437b8a1e184c2b9860f0c2a037c27482f500ba01ec12682a906f608046e5858d1c82106428f845e86f70aa412680df09d20bd402e8781252a3142193c039005a4a3a18bc30d0dd10b4e9128da082ef13a428787810dd61b9437080c30ce21a0c3098e410ae6481a054c0e9093a091a01cc039005a02a40bb92c3080a1e243c5862b0e0e1ccc39387831c2e0e2c1ba928d07ca0dea0dcc3e503710a4e2ee90c2851b142c3454177805a4b1c0168176815300b418b80a9018600b401c87810f060a4c2fb821d05a60a3419384051bed0dee3638c5a864f10243998727072617743c18e171aca38f495c8403251a43241f28c4d012e1b1c3658c5b0d2a) (q (ReplayFast.packedGroup 6 0x1de62f9809703ed1c761e587631176237439683690ece1d943a6871d0e4e1cac1ea83d707a62dd45388bf917c60fa447f8bfb0bfa4a1447388ed10c221d437d8a9717ea1e643bc847717ee32d6206896497eb17c42f98bf7196a2fd254bc6bb0d82300c54b8bf491ff1cb445d836907a60f5c53883d516ea1d8c46e874d0e3a1c9c2ea87a90bda08ec47f87990c8217dc35d851313f2300a65ac5410b3a156484c8ca58976187a45dc3d311752a764c085fd10be2646855879e91772a744c883cb1176044c3b387650e9a1c743938bf917c6300c1f486c907aa0f5c3d08b7514e2239c098886117ee26042a08bfb0aba1ea42f687990d821afc5fa843117f92a764c883cb02261d9c3b2871d0e4e1e9c1e98bf917c60fa41ea83d716ea29c435d81310f322fdc2f6892517f52a5e3648517223527e6364911a93231d9c396890f07960f5c542839b149126361eb8a9693170ddc7b549878c8a198a4c0c5410b3a156a4bdc6c90f4125be33f858d111924962a0892491770f2c45d49658b3a257e2fe928512ab1884496c6fb11d924962ce92850ab644cc47448ff8baa17b431d48bb8ec623fc3b188bb026e32ba46ec92d195e249446e85cf13f124b647f88bb8e5a0da445d8765196a15043b38c570226156c42f90ab125a24fe1f4914a925b1d942ff8cb4924b24945ff8899027a0f5c54e49258ece0e5c62b48bb8b361cb41eb8a9d121e27e445d8caf027a2372487c12f06d123fe1e98bfe91bb1cac23b88990be22ffc1ed8a9c917716b42d08cc70eca32d244fc5e90f31226639683688b8f17a41dc414b820a07220a2c14b00320512262c6c70f41053e4928991117622640a787a9113e26020a7c8bb0da61a0c33c814f121e01ec03e807903be088c2e3889f1302237432085130a5613144b2489f8cf224b22e3c8bb0cf201e40a7890f00f607842e3889f1301171e0a7890f124a26442e385d512de045c47f492d829e368246bc3df2509232e3d98882917f11141f748bb9132147c39f8dcd130d226646b814f9196053c45488bb1132263245dc14f1152232c6e689870e7e01f46b8898b0d6a22fc28f414f917626042f6814f00f601f403c86830da6222c4b78da922d20ee44b2842f098d232e6e68987117626042f6814f124a264403d807d0d3e2634465898b1ae2191c45288a90f6e1b4c330888b085e25bc6d483b8919724944c888bb130217b43d487450f021e6245dc8cb117625bc3a0807d00f6329c8968925132223541e983cb127e450c4af48cb917625bc3a0807d00f6329c8968113194a23542d588ff025e232a45dc07d00f6329c43e871b10f219bc315912d029e24944c887450be2255409e893f0e8637344c388d5117636e44c58781125a1e624aac07d00f20fbc2178445098e25920a7c59b124a264403d807d1b9e26042ea85bb0b8e23fc4bd896f0eb215042ff888b10ee1b4c3dc88ed0b021e8c0a6814f07be0f944aa895f0ece0d2c1c64dcf8b3624944c8807b00fa17ec65388751106188411785d711fd3736492869d1321372e3378d709b8f0c2c1fd4dc58d5e1e626e1c0e70a7937061dc872b226d36fe3308dbd8f6e22926ddc7a70f3136e649289910f52260444f83d3121e04f449f4db789e61f043794db58e6e11926d9c765226d36c62fd86209b5f17f494284070c4136b61ff87a09b57218444786610e2a15626d4c07b00fa14fc2a3897b0bcf17fc2f34da584f20daa192c0970649368e1a283689b43227c4874d9991aa17743544d9582c2364e3b685989b230d0c6bb4d8d8eda0e326c5c44b1b13151c1f14d8788960fba057c7ab015d36162798d838cde1aaa6c0c54708ed24961d789249aff231c6284d7d918e1dd26bdc5c5077135e622884649aef1db40b0838c9aeb09e41934d738b3618da496c07d00f21acc35886b512ca261c49684c707ba0f64218890f127e04f44b74d718d8e1aa26b7c55b0d5a233c3ba4d6d8f561e626b5c64d06f535a61f283be9acf0f7c1e44d658eda05842e085929ac7220c30f4cc98eda05842db859299871c6c2b44ca78bf6178a652c07b00fa222c2a18c6190ee3166899855a98a31d3c3ba4c4d86421bca593c13b06fd2b8e328864f00552a9e2d18774954b177446a4a6b8b52156c2ac8113085e0c960fb84e50446144c312424f864a093a4fdc71d0f3108f611e82350191249e098847691cb0c7c16f48e18236078246fc5c50c6d237603d807d0bd2222c4b748d9a48e1fea46bc3d7121d234e46a8339248e0f02468d2a10ee9232e1e9893e91870ce41e048c184aa0b4245fc3d5125922ee03e8892916f0f5427948ad827a0db2453c77511432324452489f80f601e41eb889d845a077a44cc07d0d6e1abc4c3898b1127191c3554891827a11da445c5430bc9222618583c5250121fe07180c889af19fc31884d690f7013404d420b896612dc20e90e2840f081c100887a840f081c7aa82091f69081e103820304163d6243dc20504063e0a438d237108d0fde10980f107ed21be329837a90cf034425f803b010d217606884bf00760ac242bc5ed03ed215677984c11fc5214e020809a90a3085408581c8909b1b04271463f8ba618e631f87930c712126082820d03ca0722422c28105060d1c1b4484181a600ec2608086907f16e431b41b98cb606e2212c427084a1cea41ec5eb09b5) (ReplayFast.packedGroup 6 0x19144c386c912dd1c8639487210e5e1cd412e8f1786060a8a73dc04d013125de73d81811e2d25a62d085a50b4e343a4b3c97712d2168c4b349778b52167c4bb520387a60cdc861405d8cf60172900c5f303ed47ee2f7837e83cf079c04d51f38a8615628eac861110618925fccbf90c49474e2f88d80a0471cd41bf467d8d9219f275bc6c907d237a2705c76d1c150b4e35d879880e301c41694e719d6e12fc738400990964864881921f0012054a80bc7350e5216527cfc74b21953e5e32584648fcf0be403d87e69e2719143304ebd8bde3602750c02f23a924863a7879e92371b0404b84e48f8f0f948ae457b817a02d40b98247123510de2bd87c7124210dc6dcc5d7073623ca490c57b1d4e175c8e947c78af602f405a801f002e05cc123891b0f8e3a9c2e581468f8f0e741d689168adb044c0d5c223035510de2eb88f6806b00d41f384370ada1f1a48dc06300c23c4a2bdc57b12333e5c6dc457b9f2e15ea47ec5410ab115ee75088fd00ce019403180611d7a3e6c81390810566144c0338061123e24742bd84990d3e1a7434b842f1252248449185170c8a24643308445112a398c48d4ea191fa144c033806300c23a8448f8f970b2224742ce891b09321a7c22289290a2e2462753c76723b53a8605f80b500ca01847cb8ea71d420aec7cf4ea7817e02d403082b3055e3a9c34f83309f3f1a7c19890169d6b0c844ac4ea3925e0a4449e497d80ce018c0308ebd1d1215e475a497987d2407a47ec8fd017e02f4033806500c601847cb859112f23af47448ea11d6a0de42bc91f3129d25e603188fd00ce3e5c2c880c1017e02d403291fb226e1e9c34b83310dce25e44be8ea312460acc15d90169d47019c0328f9f20463a8c36489289f3f0194031867b204e15e47b6497d80ce018c84890850af23e7a4bcc97912fa47f63ab89f8a3f723f47cb876300c6019c2c880c1017e019434f91fb0dce0acc81390231eda40ac2bc89790d9225f28fdc7630e9a1a7c49489f912453e5e06080bd0c1d39fe0c28e7e9e273aec78981891ceb05f473a4f1380c63aec0308e779cfe05e473b4ebb8322062c0c08f1291fb23f405e80c10b7e1844031806109223e5c0c08eba91fb175c47e51f99322220247ed1f911ee23f42cd83e9229623b437d861ea3f302fc05e806500c647ce1c4876723d70e3c1a583f8a3cf0b9419451e58d7e09e46da8366a3b701940318343071d474e8e983ad074a24528e9c8f5074623ca8e8c06523a20aec15c9002a3a301940308e9b056a3a4a754c2b31d513a8e0338061055e0acc75151cf8d320a1203bc18100ed473616b82fd86960f2202ec2fd00b947162f883b88f7b031405d87bca387107425851bf84ba0a828dcc099219602720abc20101fa055a8dac0e303ce02628d8c54d235b10ac39d51ab816a1074028802aa35306640b551a7875a0e9458451a38b7218dc6dc90aea33307cc42b810503a1465e43f820aa32714cc11e911aa32313cc33786a4a31b19bc43c518b853a0e2a8c4d1892316267408c8aaca317045408d8a0ea313277c53d81171831077e2f0887303bd460e3a88774a2e3151c8b6c76d0e75451e2e59168a27b191c330511b8bda18f2889c21117e944262fd91090e2a1c44352910fa3361e7a884c5fb0d9a4372880c76d0b1d36fe36386471b7e1a92874c34902560daa870c125048143762fd85dea1b71b1432486a4a1b310f4227802aa1af013405050938f6e22ca837c5cf226d3dbe7c283751edd135e14884d69fd3191439f90c29d9f3fa476a84bb1d9d3fa625e84bf1f153f8e7c18379203d3ed65fc862090c7218c4c04f598b7e36ca7aac5d1226d3c6e2dd8db2802b00540374ef38a561902777d0ab0f413b1638a836d02261572731c6ad0ab139862f984e09cbf173423b4e5b822607d272cc76902ed394e2f485b11b0107862b4871b03c1394632386629c9f12842ef4e4b8b5639162a1855a9c8712843554e41805e01aa71fc4f30f821bba71ec8b509e538d62e18db29c6313cc31386609c5b19bc3534e2b954a1a9a714d1570f41076e1e78e0083ab07540ed4e278a8617ec86441d583aa3c8c0ec8eee83b7076c7d14e238bf61782710cfb31fba075c77f4e1f8f8a23a270ec7c109e5386e2a18c5998b2236a70cc8630ab1385e39e88d083b73c6c0ed8edc83ab07540eb8ec49c2708b41f485fb1fbd3846184825b0545383e1818df49c1b013404e4e0b82c2151c1dc8e0788f61652702c6cb0a3a239c6f44e0191aa491c1dd426184c237ea6fec78f0f120d446fdc2630e7537e684c85a30bf237de43a88830c4137d612982a28c5318a430842ad855a09341374df382660db26f7cdef0c2e18747f44defa0de186c7f34deb842e0f140e44de98eae1e826f1c0ef042203226efc2130191376e18082e51bb309541674dd7804e2a5c85181429bab03a4471c0452395162e47188c4884f15342c584270e75374e234802a9b73018c6dc48918bda16c42a388909ba3191c2314dcf8f8223326e6d19f0bc136e603385909b53013c0a34da1840203f40e04083a3be020a5fcc6fb0a3d2fd618580c8856f016c15b4be380a600aa54bc6550ed61cea47fc0bb01721b9246ec4650d7a1afc05048bb842a042c0b846cd8da623b443c866f0d8e1a94199c70f0f3d0cae19980b90655180630086cd0f3d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c895888a9197009c00e814925a60f4c37b923b25ca21a608d8def045a232c4348ec31e4a3cac7968f231e3a034c01f805f09ee0bfc158535b804e00740a4841d085610a424d852d25de13943ca873b0e9a4d849ae8a7514f24d6c5415361983a30cc624935b911637bc895d12b0ee9227644e935a9e5337bc794529b89ca1e4c94d535fa25a22029add35b096d4d761eb935925121db46178e1317d54d661eb9289185e30fc9ac8c249b771d146dd535b85e20b0c34d9354a6b308b46fc5357875e2bfa9aac01d05094d4e95b92b4a6a314c4105489d896e009c0e5820d036e007420e842b093601fc17484cd09a623749a6863d26a241ac3d387fb87a61d0c94487fb1a0e227455647fb8ff6238493f463d8f5618f29a8c3d320d61e9c9a88ab11a16227644e8873194d4d4691d934f91c21fee3fd912d11154d3683587ab0f4e4bbc9a681df256e0f5c53d888b1b07191c6c1887883bf4d3495a928914f6077c617534d983a29fc9588c3303bf150c11685fb03bd4b7e96f8c2ea6971c941e451938616464c5fa534987462d8a9a3c3a316c14d169378c48a68748fc0d94d69983a30043a083cb105a35a293cd279074e4d061ca895aa67f0f4c3d7c7af08214cf63a1928319594cee5fb83cb25694ce61d18b429b7b36f435552f1a5e2499a99bd28919f94cd636390ac9b331b146cc47038e061e62999c3e519814cc612a8464a65f0e9c6604e0187ca3802996c6ad119e3142995c3e50e0147562ce811b045a47544c053298a56174431b5327953e380619c8e00a64b1a5c624532387a64c7a990c6c722f54c7e3a183a7263b4a248fb8d5a90c71d0c9448dcb2636218c08d91f715a14c6e94491f71a614c6602984e4a62f17f498ac75924654c4e1ca8ca0a6234b7490dc3a715a6486c699530da5ca0e9c986530f873e2a42986cadb243634f2985c3d715014c26614874f0b3e1dd2983c6a90d8e30f2982d28518514c0e337930191d61e8297fc3d725554bf661f92fb873e2faa97cc27b08c94bde3a091f6a5eb0e5464d52f3872a3202469c74311a632c2978c7c511494bbe39e874118414bb61d78b0691df30046b48c4707ca1e1c47792e925d71a4462052e98d9237a2973c3d31b974a242798dcb1a894b6e1e992daa5cb0e9c6a852e3985e29e461992e18e7e4b7e32383d71b094b6e96d92dd874e351a96dc74325114b669448d44a5af1124015499b8232046c4cd52d58d9242b2453c74f114d4b4e1d38d20a5a30f341ed8a9ea4fb15a427987870cde49f2967d28909e6372c61e52cd9142460a965d28925932cfc1d58d16a58f4adc961d28909e6372c68a52c19b7a198a95ec3a3167d1c0e38192bb8cda0bc21d0c3a115254ae61eb8a7aa56f0f4c1eb8a74a56b306460e92b38e7e4a22958c3d714fd21a608d8868a55f0f4c1eb8902a55b24e494489429197046c46552ab95060e7c5374999845e2662465c22d0c4a232c0ee52a5823608b479084051e454a8e0828148a5430e7c5f7529f87121dba94dc707061a1a343744a0b8b46282a434c55f10d21c6c94cc22d03b94a5622484e49e9b306453a8bf7183a1cfc32383d11b093ca67948f4d0c363d42949c69d0f594a3e60091d917dd4a361e688d2a513191c6c252838c8e4a061e98d84a4ff0e9c569523b874e2b6a0f0c74107b6046c0f051b9861a1b92835c707061a48ea6f7c59b20d6185c30e8def0aae3caa835d1b920d618647f2527d8d561c5c32383c117f935a66b48c00a4f716a42ce8c2ca4f3252c93bc39f125d49d628e8d7e94e30f5c1e58a70a4e30834122526f875e2c1292bcc0107a229fa903cc4b189247de5528d70a373155c7a786191e4d46662f69198a3531e0c8dc40a9856602a233ec7570cf901de1598076953b1d6454e51a78b6e382a8afc3d122bd44263639108a2e30ec48d34df18e9245c2156c0330559378e1828de28c53084c31445e78a8a179a6bdc5e91af5379e10c92069233394c48c491b8be6246a6f2c20f235101be02d806e8ccb03343324ddd80f61e0403e8de7221a37943f18ddd23ee37c4397872724ad49b63c181cf004e1e040e680c5096e085c001525f879a497a6b5c6b11ad5043e10c810e8e431a043904f1b8f523c6a935c2192151430618490c0a4cf192435552618e2a179292fc07b1185497628384b2a4b719246c252578cf61a2c0a752558a2e187a928c26d05c1239685c88e4a49f42e4170524d86960e2a925c26b0cc537063cb87911b8146963ac879ea34316cc1dc47f18e7e2352210c6c70de10a662e08590814f09a44c340a5804a0064142406b84a60a92018c37903020acc07c8031014e054405680a50532469403540a780620acc3f8910323421f2c14c80a70841492639c838ea4830d141e4523f82de20540da523d81ce027a91cc21f0c1d48d60278148931b0f2c4c6522d88623742914c3db07ba2e1a913c5e908ed48960758330a4470b943ed521b823624928b7cd1d086233d2041c02f0105161e2c3916ea42f424c378485381c2214a90ac0430206066c0a15213978e10c45d7520f84aa0a0a906c73b083e482e32b802aa15b1d3c856879ea41316a470b511f84b6447a041c0cd010601aa087c10f03a103560c880d500d5481e283860ea40b1acc32c84ab06f50b4e2f687ab05a51b8e10d83fa8dc31b8406386e292df) (q (ReplayFast.packedGroup 6 0x1a5c620407783f201dc10384cd09af1a7425b801d05860afc26b40f381e60cc226bc28510560bc2103c793096e1074272910d237212dc215849b057e0b0c214841d004e00740a4807f05d20b9c46e820687530fcc1c642078f521d143c1877d0eee163c39d833506960f0c103828f85421a2c1d484d6840f0a843458ec7051e0f4c10393391e23046c11692f3130244d40f14ec7a5c64d4c5828c4718520c842ce912a80ef07e43a2878309721e642f584d3099601da1d4c74325ce0f4c1d44481a5c64d4c3a092cf07ae120273ec3a5072a27ca1d4c74325124b0c8fb8d5515a217ec365811b1ea501de25b842b085200748dc82c3221a01dc34783a914a70a14178494187a647da431c7450f061cec1e4876707f50c5e6d985c323610ac61d1839516350a3e6a48b591a162b1c6a786c90642046c79f42078746294a03bce11096e009c00e8149083a10ac21491b90e8a0b0c15f8783221a126c16c869d050a0bc419880b701d6072c24c85bf0bae1dec0b5873b066a0d2c1e18207062e1d0c03b83d31b960a3c961407780ee0ac218bc4b7004e0cc405b81cb09360c5c26bd2e326a641ac26b4481a2122a021d4c7450f061d8c345873b06961202158cb5914520ea4619428f851e0ac479c8f2f0f3a3cda158c11b023244244d1428f86ba218a03bc28f134217ec7a78ec71e8a3cec73e8f1901a60bec03b428f988e30ec6208c1d12822c142fd86c920e64214815908f1e2210cc275828f01a60ac2955d10915654a9636386cb1a3546c621480270e8a1e0c3b2859923620d2c0b4529b8d8e1b2c621512ba08641143ce902e83f3126c0fc86f70bd61a7c895869b2596486e3a183d325120e9c8e7c3a316c944ae9a2869b25de4d4c952906b10d230fa835c6470d5622a4796c6d31e57150c86e48698a8643742d488689e4f1e0c1e183fb0e760e3c08685509bdf00ac1a988cb8a9e1cea37bc509094e149406280bb01821bdc17384e511961eac6dec48b0c6d232e37b82e709ca1e0c6dd82bf221a126c6de88cb1e4e111c3a1842f07a64a2496492dd06a637bc1e483df07f629e490d4def836e042c6f7859b0b3a16a42c88d329bdf150c6f7888a9e5342ac9424f278f063c7e6dd92ca9197091417384e50f0636ec15f844725de10bc9a98ec31e3e0fec53c88ca9e3f10bc9a98ec325de0d4c1e481b72152042c793936124f63c7a793ca790b324d749554f1fa6b22a0c434888a9d8730cc62485430b5243746f7d12f0ab136f617384e505864b5a4ccc6471b7a198237bc7831b760b0c886849b0e0e1eac12286f709ca0254015869b1331378e081838e95732bfc1d78c3694f3153c0b28d9293330d4c15f8a7907920f7c1fd89990e862ae408481031b264b2c1e9928926224b2255cc74307be4b2c1e9928925922ae4088854f26212ae60ac81650bb2462479492dc93334bbc9a98999022604240818d93268a4d849ac892514ed26669778f2d133204442a788cba6b2232a4ccd2ef02b20594793936126b2266253cc07f036e4a8c0efc1df0ff64b2a0efd2ef26a6077c1eb8a791506222c6f788698e9e44aa37bc4d125760bc4029828483f3126c25b80230856107437b81f905ca093c232869f15721d0c6f183f310d1378e3a182c3057e126c8e6886990d24b2a55cc49b1d8521a61e99289072a0e8c58a47ff8da6426226bc741160230e45f585430c921d5c36584d6862f126c9a98741096e009c00e8149083a008c6198f2d0a8617ec6f190dd239a1b4c5f788ed127d07e625b841d08561e0c0fc874708ca0ba415384cb25350a9e37e84e483f30b0c25b801d050a07e2110c39518e907e63c182c3096e007443486f70852008c15f910d09360bc403f84cd011e134c064934b03f2088c889820f0792473439685991e4e1d0c11083d325124b743a192891572345c6fc933684434b4c97287ff26c507e624d910d096e008c214842b083a009c00e81490dee1e0c161886905e2133426982bf011e03249a581f9097208841ef83c307e6209c18b87431e560f4c94492dd25921bac96f8f1f0d0e0a9a795d2e525a63cac9878ada9e57046c11685fb1e550c5e9778f2d20d61cec95292ef25560f5c9ac822d25121da418b8c390bf61b2c8004f2d983a29fc9588c331bde384e2fd822d1f69088616182bf239a088497e87431e5a0f4c9448e131a0e351c64383e907624c440af8a249c27473c5568e1318e13cb67968d0b1aa2322c1f483b1261a057c5144f2d9e5a31d47098ab0a5fb4bbc9b292fd25fe4a229b2ca7f1866384c5f7534b8f061eac31e879922264d2a55cc74307a64a243ff8ad31bf22ae23ffc3d30236078c3ff913313020e9c1ca8c84a6c72b6c6fc8abc9e4f4bbc7928f2726c34d6453c4f279e4a4d645418df914ed3c966198c491bf230a278fd27f023608b47958f251e423c7c79384ed00be0bd49adc0df257d4b7e2cc9310a5970e8c1d38b6ea54b4b7c53c506b8f1e41aa8e7d2a524fd3cb6952923a9d874bbc9a28ec3251230fc78ec3af16013b0e1eb88cb950622761d78a4490d336ec26991cf05e11bde25b8027083a10ac2148783221a126c16c81b7078e0f140e581f9041a227417382e526a2119434f935b0a5a1d0c23284b909ca1e5439d88cb0dee4adc96546f791961d343a18027003a05241e9928925ba37bc1e986f710d2) (ReplayFast.packedGroup 6 0x14c431e823b11a70ec44ef48d18a8617cc795887710ea44cc4418a6a9187126c3a08543255a0afc04b85f311b62354899912d11163cac0db8c3303ea07cc089823d0aba13f4217891a906b1e0c2f9849b1b76312419285310c7a20ce11d879b8762278a192cc490be630cc76185a91e56229c21788750226220c192422b8386032203bc0770456179e1e98a7087434b4492b422b80ee4774953910d093608ac3a185e70f36234441891f70e862acc5508543067229d456b864b0d1e1a2c56e8a550ed60e82418c74323ee1a7446981bd118620c44198835119219bc369888b0bca348c29f854518a2499c681859b1a362a463b4858e91a733341d58b2891a31d0c94491f71a2a2b444688cbe8f3701dc11591dd254e443424d88d31562150c3cd869d24751e6e54f83390e862b3c99383ed11aa2a4489685df0bfe1e6c55e90c30eda190c322868b15a9234e886849b11a516ee2dd89a18eca163a469c9a1037a230c41a86d31116234a4d0c7431962150c08d88db11aa44cc896855b0aba3cac2ef859b085e32ec2ff8cb70a5612642c890f50c71179e3a1849b0d36179c94489a1195a2ab40de88c3106619bc9338d110d264b224d0c69b0bce126c3a192890a86268454d833914ea2b34349927e94eb19243ab92f09343126c3a1928911a21a7c99748ef855619fa2f3c49b11de32c455881bd118620d433c86d30bce329c6808d0b0bd61eac298863d0c6e088c2de89a103b923be34f923b09364a2c468c1bd111644c4461470b8aba0f063568894845701dc24d822b17ee29d460e83bf837a0efc385870d0d5646342f243bf91aa36148969260845701dc7a6869b254e443424d8741077e481c11588d10782111c325846504aa0b5c186868b0ed647dc84a48d18e8208ac60081bd11dd0efe3a092a709360efc34c822b0d1e0f063a091f71886300c93381bd11521b4c44543bf980229fc46881bd10fa1e1c94783bf07821d9c1ef833507153d3624d8f4d0e82235489688d1251249f45fe81bd14f523466008a7f037a222a03bc49b11a201dc96392b69e5f3cbc60e52c787a64afe3c292b11f2e1a4453ec3d714f94aee1e98ac6844b47dc69041f98a9e00aa03bc22503f201dc1d392a4a55705842c852a58e86126c85091f7259549be39a87290b1d42861d18b709f2f1d5c3659267128e2a0633783df2601251e2a186490eae499c45288a90f8a1b4c19a887311151b3e79588790cde499c3488d5e844b07e403b849b25de08ac1128c1d0c0347dc60f422b950247dc53f4225893607e403b88d125de481c88684b924de08948fb854304560ebc8508c51118e2184451855924ce10bc7cb8c428457166c2cf85ad18564a944f24225a3ee30d44a3874f0b5217ec79586d310ea23b444189210c02188430f86cf044a08ac95f526f89364bbc9379206a54b164429584470c7e43d424c52a18d9245ea8dcc2152363042c0e5513587d22fba897c6911e7544ae84c912f1301443e28e8d85118e1c3c3ba50f3873e2fa2847c54d096d40ae2fc8fb4a0030d2c9894d5586964a82468c07703f2443424d88d114a7294c99192ef259e35c4363866f114623ac4588ac70e9e1e8420086f0958f0f5c5414a5394a635541ed931e94a74bbc52948d186ae234496983d3074e2b1a630c3fb07912b1e3a185eb15b6150c08d88db11aa44cc896855b0aba177c2cd842f0bfe34f4295859109ca18e424c820f011e43ca468d2ef26a64ac4624851d0e9e231c46893090b3616b41cf8aab8b22278c0b08bee8733142437243718b36163a1abc3710e860e641ab92c307b64aac55543578e862b1c6e583db15962b0c5648d710e9e191c2a188a506ae1f12563d109158e41ac5684ac78e860f6c08d88a726390e663a18ac71a16348455883db11aa49d4896859b0b46437468083990a7e440463a4ac78e8631846a88ac707b649d42cd859f0b5a349c51483990b2205846454c6198c221a456d4c618e860f6c7a948a79e56150c2d48c6086e34bbc8008f2f205630bc61b8c350c8e35c4363874f114e150c452866f0f8a166c2cf85ad11d6308c4ee87a10b220dc40b08be8a057442481548a78c8e229c355502ba0d630f2800cc49186621a460e4d558e864a0c5684a53a6164a2461e465d8e2a361203bc1f900ee030405d80c5094e13f4284865d0d3a1202439c1b7079112063d482450f260b0c15f910d0936294c272807f05ce0254015900109021d0c6aa92c7128241ac56883db023621ca800d02b0e860f4c8478d1f1a162ac42fd822d227e40043768fd6a11f0f4c3a18353210a2b1c2a188d503c244b40db85df079217fc1fd8a791a4d42161e990738e863d4a793c22d03c521ce1168f2b10e6078a529c4d114a539f63228e3094a711243bdc33114a5197603b84fd094e031405d874503f21e0c886849b0f3217ac26984cf0d3a19742408743258e120434b877b1aab1d0c973477b8e8625046aa465d8d2e40ac161865d0e8a0afc1988e1105e20a1402284990b7e1dec2eb8f27249a39f2815d2e325624d4c3a08f53a18a3caa7a7d2a51a361d5c93385fb221d3d164518f3f91621bba79dcc33188e307462085fb1e56467c79cc7570d921e7a797cc1f2212305a6aad06b1aaa3c66795918d24cd0aa64c386f1055219fa763cec7062a0bc4132898711b93b1e37886c911bb))) (q (ReplayFast.packedGroup 6 0x1b3e34e86ce95bb1a746664acf8e8225041e987412512372c98d8cbf07ca2492566cda9028e0bc400d88aa9543009401382d7018e12da54dc3a7153511e606180c508f12a6e55083d30e822a6c7008cca8c5f0f943174aa1893642148474a9f90ea358a192c49b064a2a7c5508acd1d8e32ea566c0970be6126c4548cb70da6030c06383011116466425b82f1036e08ec0138da903e92a8604b85f31ad206dc56e4a9f864a1d0424d8a9b180a0f2c9034a9b8be61ea499443258e82477495380970be6443424d8a9f0ee20c943a3912f0f5a1e64393872f0d16150c7618aa1153647da550c7410b5229ac3ba91830e1e2ffc1e58d84953f126c1928aa10d3a36f2192c74109360c949678acf19752a6e1e58bfa864b0c9434b8f3a88ab089403b845515360e9c8ee8a9f0d321a343818d21196634741f286cb1c992a7e3a1849b0d3e348468b8acd19652a6e24d933b0d323084468c3af15f5115603b822511a20e9c4688097153e11543a091dd254e443424d85431ae21a643468703153632f46008d4c95370f4c2fd8f2b1cae3894734887d0cf61e1c9958cc68e071d1c04b85f30e062a6a6b8c49b012e2a7c22a874111a20f4c944910d0d3e3e5c6a34c01867229d2566c3cd2511234604b8a9f09362b344689356959b025c54f84550936300456686990d1a30dc78c8c4498031d049448893159f0f2c4548f2d17f52b3634f8c3e953f17cc9a885310c7a031c062823b05ae006c01281d1028e07d222ac455074e126c34f83d3199635441f28f2b0c5f44c43804455812e17cc24d8c0107ca11541928c4926a22b7406380c51c2916ee01281d088ab477495385f3221a1e9c6dd90cd1c9a1a4c62084550bfe17ec61485bb1865115672b867b1c49089603b8601159a0e9c11243c78e862502115c62f044b2a7c3008743093608ac1e992c3078e0894691422b953e180416182bf0f0617cc011849b159e1d1c22a83c70f3208ac65b8d71074a2902567ca9f0c021d0c15f87830be6443424d8543196e35c4567923b07a64b6494485fb1e5621dc3698875226623b44418dad127e166c2d5859d192a28cc955931a959f1d0c9418d5a9557111c48d4a9fa4fa18be1d386008457025c11d8779045604b4090862f0056107448d422b8be607cc115863888ab17cc16182bf012e008c55543c78be61e0c3a3879905860afc04b80232476115448d84fd096e009c00e842908562b3c1e387770e75008e0118a9ea4fb18043a182c3057e1e0c2f9849b24fa348491d8d0b07a617ec28e88d511ce44b449f90dd194e31d438881b7239a0f7c3d1527d8e861e0c04b85f309364214847923b07a62354896888b036e07cc930c23b24af0e9451f523b8e8a1ea43cc508f8a861d0c04b85f3221a126c6a883d311b62354899912d1116177c0db85ff03ea349c08987650aba156c217859b1236163c27e908e9287250c31050f58a9a00aa566c0770c020b0c15f8441159a41ae1d385f30f0636ec3a1849b20d64a0c68b506b8f06126c65b88930be636ec886849b1f2e351c298863d047645c451a4f978a8617ec79588770da621d489988ed110624fc64b8dad0b56167451a8d331e9b058414c4acd80ee17cc3c18dbb0c024b4c354c5f3221a2b341d385430be61e0c6dd849b1aa217ec86e88770da621d489988ed110624fc65086a91b5b18842ad8943844620d608987788d53166c2d5859d147e4aac69e460185860afc24d8601106a110435489431e9a307c6d68c209e9b126c65b8ec78d5619246b8869118853b0e4688c349b7b312c8848c369b5b35c4363874f195b19bc4758dac9287025c2f9849b12862a84624844712362b74115c4fd0a6608aa354c4410be61e0c3a3879909361a3c3d48f2f1e7632dc94d86a89557115448d84fd096e009c00e8acf03864b1241ac2bf093620d45558cbb114632dc4588c19195a307a65dc6ab0c8e4c1a65bc543012e17cc24d88a5115244cc369888b036e07d4089855d085e246c27e84b70046009c00e8ace995b1b1c6df86ef085e2fde289891a95af1d6c1f487a095571e0c04b85f3221a126c61d8c1d15ae3124192874f15ba06dc445887711924c243ba83b1073e166c5554add906607ca56bcc1d0a86311c24d87450f321ea461990dd10ee21e43db87c11d8d2b3e0fa81f3028e03c455ec233019120d6300878505860afc3c185f3221a126c6dd8835157a306461086470d562294454866f0f6e1b4c4758acf182e14c448d8ad5885e44f2567c5fb194e457449f81b707be47345f24abd8be62af4566c5310f5636f448d4abd8be61e0c6dd80970936150c556874f11a230bc32386ab114a22a489987c50da60cd444585df036e17fc0fa81f30792308c08982110ab60ec41fd859b25562772556cc3f20d630da41ac8351839230e11c81468c030b0c15f87830be6126c46187470f3211045568acd0f524bbc55e8600959b3cbc55ec6910e8247dc7cb8c42955b17cc3c18747012e126c4a18aa1088e246c29185330c1a03240e181f295430c943478f3a888317cc3c187470f32025c3d58a9b0882115454fc0c1096d2a6e3a380970be60a9a192c325183929ae2f98a6a88ab17cc2208455096e00ac05d80c5038a07d40f98121048d29ae46388cf10c21bec53548c38f06025c2f9849b256a1d044619289259e36ec61f88d1185e) (q (ReplayFast.packedGroup 6 0x1b3a49dc429235924de9338bda8ef702ec3bd49318d262e92488c59f0b523492486c26d02291aa6014801d0d511c0e06380bb0e0524261cf8b72920b1a4c5c048e18c8e38c2453c4310cc1210e3db866090631edc91647fba5120e643498c3e8def2e0c1ee86f68ef71e9c0638703865210d237bc741170630ec607843101021b3e28f8683098d1aa6215841d04fe1192317c695183518061ca8c8e851f2ae41d3828e8abf078454144d7927e3282269c0e70135133e356855e899736ac6bf44c985860afc1a591cd07e6218a240c39518d911e61d18b3888830ebc57c43e787ce29f221ac4fd0a121c1a1f3c74f0d9632b493343a18d1a30321cccc3b24b630e21abc5fd22a62602192ca7314f610c44cc43178f060d2c54b428f87462d72115cb0907362fca103c3e9246107861d18a5683bf17ec91941a39c262a0a0a7c265022b191c051d0fb0cc501de1898706806b191c8c8400180ee01ec03c8001012e00d4051811508f22a8419281d1126225746c7928c822b01dc00080350456028e0518479154207446ee870281470b0c2204035800201dc24d803501460c944b6893112ba25c41e692b2814700d41158000806b000404b807700f601e401a91dd08f22a848bb81d11dba3bac3ce8ee8806b000403b82bf0c0241ac3548970800301dc24d80010146443401a869b029e0f4c4188114829f24c44a48a7125ed04563a1807b251a241201ac0770002028c03d8079093600d43a183d3251225b40f0890c814701ec03c83a1128a24444b8896111c2236492f4035927629c4959400180ee126c3c180010bd648ec08a80350a62028a08ac0010bd61e0c3a387990f56126c03b923b015604541d38356822b4bbc4988949257e47da055c07b00f22514488897115364d3a01ac0010bd61e0c91d8077093600d40518001004617ac37b934b011e082a01ac0010bd61e0c91d8077093600d4051ca530c5e251201ac001004617ac15f863d0dee08348cb40018f0601dc24d84b90156197c3a380010992132c27e84cd096e009c00e8149092a0a9c0ef8035029e135c45340358146003403d80791dbe3b04735803502320454484414f8e8e132c26484cd0f060a9c24d8206800302ac3a3910d057e01dc03d807909360a3c0d181df062e0e64775814f0f5a229c65f86c70001053e03c807b1dd63b84347814e862f068c05587470f06134c9498798829f01ec03c8317029d0d5e95d92a4862f384433d8ed8851f02ac03b849b0346077c34e88a7040f081c1e2828f0d22053a147c743128d081e4b9910912d5077e4a28937221225220d1c69b015702ac27e84cd0a5a135c1ab40aba21a0b0c15f807700f2126c0ef80ab06ae0e640d180b7017612dc1038027003a10a421583170292218c19a872d06960a84147868b13063cec54d89111e2225c20d1c0ab057e0d5c1cc874503be443403b807b00f2120465f84d300023b9477586ed06623b6a055c1df221a01dc37587fb0003028c0068001015601ec03c84b909a6133c7708ee51dd23b7c28d88592432494c421845f086a15d42be8ee71d92068c0a282431d823b5c30d899b126d068e051800100f601e40b981a307ce39aa317c3a71325077e16182bf0c5e1b3c0ef8357090229d4269877a89030afc1cc8023040e0314253848086af443424d835694eb443424d8cbf0e8a0d5a0efc62f254629d403b807b00f2126c3fd84cf0d3e077a3fdc78300ee01ec03c849b0dee36ec25b841d09ca0b9c9a687fb114f260c48889711326046c45346cf816e1b3a65fc7830f3132de66581bd15b532c605d84b6995708b41138a24995308b47fe47ff9952008c2f782c30ffe025c5938acd0923124448d4b27a1460ee423b841d025200aa566c41d0aca00ac0e281f48fff0b0c0118ca921461ffc2288d7b0ffe17bc566869b0e921e0c0d44add8e7a443a566c2c3004632a485185ef08a20ee43a487830efa1e623ffc2c3159a1ffa53bc5ff0bbd1ffe56e88190586126c65b8cb10b361ffc1d387ff0e8632ac3238d4715a634cc1e9822d20551ffe1e392e3164e4a2444983d711521ffc53b4add85862b74566c5c5159932ee3ac85ff24652b360118ca9214617bc1dc8477159a107425b802b017603148704add95ba17bc3a487830f321eb465bc2c3004632a485191469963008c65490a322d12b762f787490f061e643d58adc995732ac3a1928099570f1c5638d84995317bc00e8453012a300625b84fd09c92c9e1e3935914f52b763c185ef1b76126c5938adc97f703141fd4b278f0617bc78f4add986629fc11688191e491efe3df8620959f1b1c2ff90ac959b17bc1dc84c90c712a6e1e992b094eb083412286cf839602ec01384b68c5f006400e81cb018a12da22ac5ef08a62c9a1e3c73d0e7e30fa112c73d0e86252a03bd10d093601dc2f98097044a115423c8aa103a207d40f98223159a08ec0d381990b220c9431786cf0e860f1c54d8bfb159d0f1e53a83c715b92fee1e691f695bb348c686868f1e9d29d63a18a7525852b3e6558df919512a6e6818df91a1929d61e6933c8d9f126c797462f893630746588d0b07a634043179098864b443404b85f308f22a840e881f503e62b340cc81a70b2208ec1928a9b074e1d0404b85f308f22a840e881f50226126c56789410a861d0456e833914ea1b3c6a9868f1a95) (ReplayFast.packedGroup 6 0xe9c6b185ef0d72008c70a86a91c3614b47268e2521462c9c2cd84d09c4b17bc71244d1893621943a786470bde008c22a8e5709a22a0272bc49b2565393639e8b7f185e2fac2fd874f07aa2b361f4923295030f545c046db87aa2df2268c6db09a22b3236dc4550bde1ae4011910d093613941bf812903d200ac2158e4d0d861b6c3528a81224d393670c872d1c4f447c3454e1b8bde1ae4011834b0a5a38640e28e1b21463896049845309c9386e2f784550056107427281e906fd386688883c89c2b00041d38d63221a126c35487b125660dc25fdc0c717f5384e39e927486e31cf446a912d14f630bc2fd90dd21324bec116853f184a1db41b88fb49c0309ac5774df98bd21eac6eec7990d760b426e5c71921b936a685e87749acf1c643bd4d638bde1ae43a487ab197d34961a58df098c30a743454acd959a2c9a563c71521912ab62ff8d248d531ae422886a9154b12dc06386028ef744943db83630ef6118a52cc68d154a08824b6c3951731251e3b4873a8ef710bc089837e8443499c6a6403d87fe24da01ad15d036e359a000c9470d7200f401a8c1d12da00043bd84b7085210ac110496d807a00d44b68d2093371adc354496d806a00f41d38c1c928f00f401a84b5085610a460e83a71a4208864868220926f1b2c933919b1bd100d634f8034921b1d143c1834b0ece1cea301c60305a1047e2608ef8806b00d44a386b70f56047a45bc5fb10c500d6486803d116e0f4c4b68743093600d4365893692db0e9c45b4947807a251c45b496ba22a31424a3c49b074e343c2fd8863126f1a5468e490d807a4b2445bc03d184200f44684865a59a499a431d26723361e7241fcd51213234f2419ce6311291ec61eb83d514b11c0e2f99162894743cc61b423587b209b487e403d807a1aec35c81c081570a84345403d8d3e02ac01e84a3046a1eac3818c4915b6498488d4703846a1eac1d38a7f1066446a301c6512661131e9659344894700f424d84a325ca4214251cc4910d230ca1edc3a718750e863c190ca864b17ec808403d8d3e128c3d5803d023f0f6c3a387ab197e17ac25984b5086a10ac20e82e508c900f62518235007a047a11ac4fd0741047e3d581c10bd6047a0e0c4b3096a031c01482d0823f18f43818023096e082c00e80e3235246d404c8725079208d48c9403d807a126c90d403d894602ac00087ab093612cc27e83250bda18dc2cd803d187e304c07dc543098d00f62a183b718a2231c43088750ab615642ef888b01f600f430181c10fee1ec41d8811e8ff72df445b8c3089471a6c251479d8d961d5c3cf46f78a862e92276c4311b55131e218896b10ca1562251c4a30936131c27646cf86b6430a276c74109da2e1c61b83d51ea513b63a08869185e2df432383d51b0913261ea851e8947128c24d84c7874e42146b18d4689470004886849b096612d40638429155a1d044348c2f1812150c251859b0b3e16b461189dd053244043718695128e30c2251c4310ab22194337889281571a6c05543a18a6212ca055c1d307422a6c24d80ab098e1e0c26486cf0ef612dc2598029004e007414381490a5a1dec25b841d0852104c08d910d09361bdc9a3879d0e8209b446d8f351e663cc479b9125226613b402f843306c61c6419e833b0ab6128c2ba8847102d1e7608d8bcb22560e545e08b950b7e440237bc77b126e12ca367c11b0e82126c1d38bdf1ab21b3c2a188db1ea633dc8998d510ab61eac2f5899a8993074c54d874109361bdc2a188d5225a3cac2ef8c330bfe1eac2f58531107e30a2263c69b03a6000425a80270966031c062850907422a6c00e81490396107421584290936131c08d92cb10c613241e1934712da10c47a48f470f3a3d02315c72d18c1131e3a08c0f1876150c21888db11aa13cc899912d0c56157444581d9098d0f6e3548703096d0e863fd800107420f6c3a0849b158e243435484b70ef61c0c34687ab11aa44b42ee92671e563532486cac70ff600041d083db023624343d585eb0a6218dc2cd8d8f8e82386a49bc5eb1b7524361ed87411b1e23542ee890d093624da6c7c49b0d3e1d047a98d469aff038c04c4ac7874e0e823fdc4b3096a031c01482d1096a107421584b307420f6c24d83a70ff610d417284650d3e4acc8e747fb89361eac3d3869b07b64acc3a08cef1c4e4b6a1d0c3a103a61d0424d92e10ff64ae434c8ac68ff7126c3fd925b0d321a3462249938bd6264a1d0c3a109364b821d0c74109360e841eb88db11aa44cc896869b03a6150c79585df185e17fc2f585310f56309431b859b0b7a46242ad43a183a60e8434d92b8874312d42148741221a126c46a85dd07421a6c3a088d50bba150c86492670bfe30e4612876906e249d21d0cc0b24ce0e826b9c7b7130d35c629b863e9ad313cc46d8627224a0d8c38b86628d9f0f6c36744cf899e22526b1c3d3128933362fe879e99970e945094cc7874a283a656c76b071d2e963a08e18957330dc9428c2c95430f7c91948c3811a07cc46181f494eb1db40b0859294e3139403f81e2926f1a7c34a893694a70e8c576499b8a6235ca4ccc69f1891264e298863693071b2c62249738ed211c42c74971a23e4932367c0810d9d25b61ca8c6892d7189c89e49618e8625761ec890c9293012c05048b7a4ce19bc45b49458e824a22367c7410862)))) (q (q (ReplayFast.packedGroup 6 0x447201ec03d0a0e379c30780c3043e449a01ec355007931863a386bd0741195e1ef87fe83531d1c3c186bd0be606a201ec657007a126c3a183d3164f235489684f30cde437438a86aa958f17f42d190ac8caf00f4315865692832eec2a285ff0d9a177a331c5ff0f3d195e3a1849b0cae25045e646578936195c1ec874311aa44b488685f1072a2c9c563866318f629de2a28a768cc70f643a184f311aa42ac337849b0ffe0f7c3314b278e8613cc33787470f06126c3d687990d7a12d421483a704420c5c647465787b21d0c46a912d09e619bc3a392671a96192c32b83951919195e3c1834b0ed6195c39d8d290a7e29da56ec6c70eb21e82469c5cf11a5198e36386a50e1e1e82192c74311b613cc892818706c60b8403f8e5a807b0f4c24d803d064a2b748398743176a344c1ec826d0936236c46a85fb0f6e44b42ef87150cc52b761928d43074e35445e5826d07b21d0c46d87b7130e2b72192c325083a111c25a42fd87be0bf246bc3a514790d5e2ce83568a131b24378432f8a2e36da192c62b007a0c941d3874309360f4c19783d30e8623548558f531a421a3c28447ff8ece25c2284cacd1a310cbe7a98d1e864b44343a1849b1a162f2c2a183d90ffe236c46a8d27226644b444581b7064a0e9c6a887650b1e166c2e1855b023228a2192c7350e7210a43ed84b50d7a11920e0c78300560d44906411f8bfa459a01ec62b093644341d381c1065e12cc25a80bb09fa00a400e8429050e0274284811f007a0f4c3a188d71d8215146978bc1064a3372284c743179635441ec8508865f11142f783a703820cbc593837f0226126c8a3874317be35641ec826d11b62354892912d1b960d8a593c49b0a7e1d0c1e98ec0865f0e9c886874309362f2c6a883d9065e142601e87ff1a4d0cbe31583a71aa215242a384b71a4e031c05d85090bfe2f2c6a7832f063e411c3648add8d2e35220e0c1c108a2204620e84b4838320440e0499191aa1d5c36485fd13212b362fd8f3891af1d0c5ee8d6107b200f476085451a75204646b8810958f151c01e48d78bde235c1dc859b159a0f645634acd8b962f7a563c74311aa44b424d85fb21ba3ed43888aa5880e48ca4d0c7b910ed235e35e85491549204634e8d508fff151428f85ff10210c961368517064918ae00087490c5617a43d58d630ff60702315c0230ffe2664011862b0ffe30cc25a841d085610a4000883f8e7a126c3a7883f153617c41bf81310f3520fe2fd878311aa48cc896913521320d2c6f88c288fff18ac0118001074e1a7c3a184b50856126c1e988d5225a20fc32b9312823f2f7c6ac8cf704da08d42fd811f202118ae011800109361ae4315869b11ae30cc1e389a10ffe2e0a4d0c3d511aa44b484c88191851235e00080230c564b2a469c13107dd22de85588d68ff71aec65f46a9878a0e2a32bc7831a4918ae3a486b90bde18aa011c69f004518ae3d38cbe815709b41358aea807b16d44d0402380021d243c180230bd21eac6b184b3096a031c0148ddc8047008c25a842b085200a42598509018e00f488680010e92126c3158c370bf6218c622868d062e02ac61f8769185a360c84c462b80461d0c01e849b07a61a6c9598cef1a8e36142fd8ac686e31c5c1b141a387b229b2011c0010d721ffc01e8023186e17ec000849b170e0f544318c4503460dc429f90dd0da6147c34683c686e32e1c1ea8c370bf61d243c186a9078e1474473893f17e60d2c2688e1a834700045c383d50bf6443424d86a9078e068c28e88d50b36239c896893f2132177c5f98c2d0a7e4402011c02300021ae43ff402386e200043a186b9007a008c1e986570a9212dc2928e252146395c0008549096e142401e910d0c561a3463087fa8c5700f424d869b0c55195e1e987430bde126c32b86a90ff6191c28e88db11aa239c89686011b961dec1368b9910cb17ec49f47fb9a8e325c2fd875b1599195e1e987490f06126c1a58e1b0d521344959862b9a8e22dc6ab44d18ed6195c39d437186e2126c1e992b281cb0124072809886e3000435c87ff06e10f9e2ff85fb1a550dc60008743007a443424d86a907a6351c56985fb045a147446a8fb511ce44b42cd893f21ba426464b853f220234ca01ec4d1096a00a425980c700021d243c18df9074e134425a841d08520074014802300021d2424d8371007a17c4593837f0b3604c443286950ff50e661cf83b113ad00f632384b5085610a401380290966142406280c70e7a443424d81cb1b0a00f453e83170c5602aa1b8c3a709a212d420e8429003a00a4011800106e217c4593837f0b3604c4469874f09361a343ba88c71146499c3fd437180020e9c2688dfd096a107421584290966142427e910d09360e6434692b906e10e6639e849b07ce4ae41cc43e78d76126c23282e50e0e1e4c1dc859b07ce2b726fec4d103811fee1d889e089a3134416184d1005212dc2928001074e358c35c8e151cd6111424d8749074200a425b8509018a031c2f7873d221a13947348dfd0a7e1cac39a8e270ff62a04760d0c521b937f624d837f03d2449c6fe83fb0ed62a049444e6b805212dc063873d09361d3c34d8b7f185e0f542fd88d5246644b41ef8ca7036e449a734c49b10ca24dc2cd83df07de07a48934c618e6a1cac63044d180021ae43ff84d09cc70ebc57e44d18002) (q (ReplayFast.packedGroup 6 0x3c9434d906a9e4b1d0434e910909422eac1ea8f24a0d7150c3a08be120d633e288ec3ad13fd446e18d86f0a22b153439d5111836e388a887c5fb0a860d142d4905710ee23a4711915d221b06dc1ef9240a0af44cc82b50f3893610bc26d50e19a3a1a34691508f836e423a86dc74f07aa2a947da5057a0ae156a865c8a303d143161ea8dcaa14b42940d450bf868a423e3ed8326a10b44b42f05073845e3ed2835c3d52191415e08983689e830d547a0501190ee44cc8f94f978bfa3ce27a9c6c715ad3d3e4328c749b8f371c1e4499b803600944cd4f49999e37f46864f4799ca352c25092669e831a741104f3b916222bc45190ab19e5373e22384da9a931b1c3ad879e9a4b1474473879e854f35246e79182844300f41108d25054e304c61b92ef170e0f5427987c10d36312c28b909e9a4b0a9c110803d25de349479a85fb0d36120c79b86c711aa42ac4904f37953e2dda79acc1d0bf619a42d48f33a462101c7da4d258db630cc60488d50bba37f434d8c34994b04647254221854e0e9c11044d78a2e3c62110c3d31a4a329426b874304423c9628f86d31e4a23542ee81e90d2233d2110c8d50bba088226bc74311aa42ac6a885ab0b3a28fc69e85fb09ae3cc61a5876d1dbf447c8b24ca59a4a1d0c28f86ad0a86156c08986f7085e23542ee90ab0da632941108e23036e3b7c1a58f311e4b1284795422199ce12846fe82210d1a354a652c6f70a3e1bec6a88cf71ea617ec6524d25807a3c9232ec2551a49130e25084c30c2e19742ef4f318e8633dc6368b270eb617ec19b82930d461e7a76fcedf0fb63864232801b0f2e3cb2797c5430bc13cb60f881f501c60272792c7431a1e34845dc8cd707b206a278fc54321613c6636386ee9c47150c7114f1187a60f545c34ef9873e0ebc57a4ee9a21a163a773c31b05b90a9e63087ad088e0a9a76fc7370ca238624cdc1471d91180e1d189be854f17cc35e87470f060a9c37e809309b6266c3014edd80c2018c0d942c980420b240644e6980c601840d84001800200b2301c603017e0b24734403d889600f2706c5f10262127470681f49db7308c6048c33186e1b6c2a285ff0e7a43225bbc3d516ed3b5e1ea8b7a9d8717c42cd83ef02623b5c61b8c2d0b4a279a760c6490d8a1a9a3aac7550ea62f9a751c9e7073a2fca6dec345107f04f41b4403d8d3a17c451b803c8cd30f545c144839822311c76c81a989422c9a01ecec3026217c43348739077204f41a583510e6e00f40d4869b1b7a3b5c76d87470f061eb43cc873d027604a433584830d22314419588c71146147476c8a81159e20fc75191d0907f00ac216849b21b620fa567c3d515bd19a63a387830be21a6c3d687991d8604f40988129035200f43348acf07be0f240db81c3223e3b040b5873b0d224a7a76dc3b113b93b5e4ed89dd0b4e308a763d28518552b3e6de8acf0e7a276c76b4acf959e3b1c39e8c51118e231428e90ab260a4c8476cc3d517093b06761853f007a1a6c09e813103523b647638ec113b716bc2d189da9d8300f40d48ec3027a1a6c29f8ec09db3308c6048c33186a3b6425085ff0d993b6660490b118653b0e2f883ef14b20dfc39c853f0b3606a434d803d0e8e1e0c3d687991d9206dc7614ed7981230cc36d8dcb18693b2670a83c9042207c2763cc4b18922a7c6094ec38cd60dac760cec11b7b312460984a11b7906a634d81a8959f308c6198c37159e30d2760c73d18a2231c43a851d07aa2e0c8588b769cd738941e44e699c4a00ac72dc1c51c31395e8b98bc48c33186482b861d1fbd186630c86171fb5389e7ee90550c36416a712c35106a600aa70dc3a7072a0e944fb45e591aa44b48b985e5143e12845004e1583e207d407182469bf30e9c6eec39507462c72600cc0109c5349618082d099171b1c4904a9f89424422469c5f111a528de2a391a0928317e454f90988d6f016c8fa403d889600f20f4c6490d961a9a01ec3a7128200f41e986b70bf61d0c27988d50a3e19bc85586fb03d228dc593879d0942322c3638cf38f3e1c3c3534c8b99f21a3c6794a378e86147c37d88d5225a42ac46d87b90bf617c46458f391a4a145c89f861f0b3606541f78131147e1a3c51b4d2599ee1a3c6784c8b8bf617c46b08d631a7615148b99285036e0f7c3ff83c9193e1ce489083b90b9e28f20f4c5f10d7a447427185130c3e166c1dc83ef0e6a1ce40f487db1af11ade2fd87430be21e0c34686b71a4a0f4c46a90ab19162c9c3ce84a119e9322e3a188d5225a42ac2fd8d5d0eae24fc9198ca107be0d2c1e481b722e634f487c925694b317c409885cd07dd1ade35b8dba9283112c64583a714b200f42f88ddd1bf20f645e68bcf1742358c25089409bf31d0c2f88df90d8e13cc46a866f215637f46738d6319b217fc8d24dfd8d8e42fa6fccce51aa612846b188d51a5244b453b4ddd8e860f4c88e85131bba1b1c71f4ddd8be2354c6b1868f1a52352c2ff91570f39372e25091f69b0714fc1dc4c8b874e35442258bcb07b21d0c2f88d631a4e1d642ff88d5215624fc91986571915358e2a385b50771352636486ee94b300f469287830be21adc6dd8d4914b20e9c5e74a598f061adc6dd8a5909420e9c6734601874e180252cc3d90f061adc6dd8743074e29626a4c7830be21adc6dd92e49a4b17c43a387830dfa) (ReplayFast.packedGroup 6 0x235489680211032332c71181b7224e266c089834b1c9627ca665cccb183947de1ea84218e7e1474458831f084147d62f98021068a452423f85fb226a464420089d1236b08bc2d586211106218443a8e4b1c46044c0db8ec8880317ec39f86470d8e38ac79d86f108021e948cbc8e711461a9a8c8cbb50d8e3cec8a88ae6a26b1cfc1ea82878ad21c7c14350479a6209941b348e58d8e1bc447288b0a01f191c37882db25821582698c3d50e7e225e2b4871f0f91008601081b70f0617cc2b1803d112e17ec8078d310eb245cc36988ed127e1e8c32b8c94a01f225c01e8021036e17ec807849d0e121c342f086d311da24fc3cf87a30d8e3b1e1ef87ff1925225e01081b70f0617cc2b1873f112e452476385fb208e1b4c28f8ed987a63b62823d1731c461784681853f21493b1e8a4873f208e17ec7338bc116f61b1c1e991571d8d411e39f85f307aa17ec28e88d511ce44b48b98e230bc214fc38890a50f3e1b1c6804897804206dc3c185f30ac6225c2fd900f1786274c8b9822f0b4a37da807c5fb1cce2f043638ec711ce21d471185e1175a14fc8a34ec7927e1e9432b8b8c9ccf1d648b986d311da24fc942879f07be1b1c63ec7ff17292f9e8fc8620912f1cfc01081b70f0617cc2b18896954322dc3ff48e58f6a0a1a44bc3d50a3a2354473912d093a17ec49f91730bc2320c38886f995421ffa24ec3d511aa44b428e88e70bf624fc8b985e10e2248cc3cf83df0d8e1ffc6404287a2c61f22010c2870042452430487830be6158c3a2803d0bf612743a183d3112e2f445e986f91779225e01e87830be6158c14380210e8a18248a485fb093a1d0c1e988e5112e2f9c91983e9192523963c185f30ac61d0c1e985fb0e8a0d2c3b387ff22560f7c09881f500fe48cc47287591a612f9e3a185fb112e147491988e707d21e7c3638c94912f1d643ad8c7c8df31d643638d24893b17cc5bf8c25187a30ec1ea8759063e1b1c3cf88e70a3a1d0471b8e671832127437c428780421d14143834b0ece468489542878c1200845f3873f0be61e0c2b1828707be0f2419a83d307d213cc3378325172a2e5c1a8c6c70ac10c961368324850f18240108be70e7e00f41e98351050e48321a8c5fb24661d643ad8b8c850f2f9c2f991d1229209b444b8351050e17ec1e1900e912f0f4c2f98dc7046607cc03f889697cf1cfc8a487830be6158c3a285fb17ce0d2c3b387ff22560f7c4699207085e44f444690ab1d8e1b1c3d24be7a29217ec3c185f30ac62f9c1ef83c906a20b44180830d226a46441f4904697cf45245f385fb0e7e1e0c2f98563240e46441ea923297cf1d643ad8be6a3232dcc5c2893f0d8e239c897c8a30ac1429609885cf08ed008601087390e5a0d141a985f3224e42948975047a08e2fc2897c5f322d2051c00e8093089247d460050478d8e0c7c823512783e2449c70a50a58be6172c8cb90a5224f030c1089126804317cc01087db064e451c4cd4f19a606158250dc3a5072a0e8c4d545638d7236ea2b0c6470d4d008670c80250e56447c01080c51b8e05ac1c740218be63b2470c8029004a15442b0872b0ac604f41e483df00421d1401e878323220fcc34b912f23ee144c78c91b50e8617ec1e9931514353c6639f8f19240e0f4c906c8d51e524bca903d3050cd2455a78cc69f0c8e3c64353929b0d961b1c97a489784da0b8444b8e509e3322943db8e511e3209b413583a5134d3c6645188b10cde23ac78c8ec6a3ef47bc24c4dfb8f0637ec70c51f58f2244da8eec7572465225e38f8896a3a304b404981f491cb0f5447251cf84d226a28dacbeb073a277a8d6c4f31c5b191c71651a987a63ed28d2c2910cfd46862228a58a32f17cc8528e15048e49140a381ed0176007422484b709b9266e4cd8e18934326842c04a1b94360e7463e51938a424b128c6d18d0d4946462f984b717ea023429784dca31315741e0913ca2cf06dc8b948319062236a8b1c265064d454e3b090c2a2630f4c5bb512b8f063864012912aa25f1094059512b80521544130511d8e7e0452870c43123e60f0433350c58b261654285860ea14b07c40f98049028d41ce05d8610a0af15348674f4f875e2c327a3c39d16253c96086816c999f243c51f4c61818a14f25ced11d165900f634d8c610d3600f2110c31f07aa38f201ecb9d007a3c943b88221068a333c6858bcb0a860f5439e88db20ae16b46fec90f1451333e5ce8f250e7a00f46fe8baf199e43146864dfd973a3c943b88221068a3d1c4878543068a3d3c5d089cb0b5a415c4528dfc9e9f150c1a2873d1e9e415c2d690c514053d3e1ea88da9e8f1cf45e683d511aa17743488f46973b1a6c5ce8c6198c23c943b887ac9e8322cc3784cd38a9a11a42164b9d9e4a1dc4110803d173a1a6c39e85fb221e2ed46698d1f0a2e0f5428e913f11ce08bc7a7888514252e7634d803d1e4a1dc45ce822099ab0d144874b9da21e17ec39e8cd52212322c25088e720e62e7266ad0a519a93c967a08f2521c230cc6a8914914520eb45ac50e19e4a1a4434e8d5d17be17ec34d8b6f1ac20c6c364917f1e71432e5a183ad142541ce1ea851c9e4b3c94348869d179e3534365869b16ba354c18d86f1219622c2792cf2518c21a7434d87aca0d70f542d590729e4b00f42fd869d1e4a335c250910910c64382792c69d0bf6))) (q (ReplayFast.packedGroup 6 0xb762fb9232827716d46c0408592aa1e8a011c56123361e92010c03d00420b74011808502760c741f08c3b17a21d0c5b0826708570c6485d43e18bf6128454f81a910c61d0c61c869318790c762fd8ceb18161d0c28e88d511ce17743ce8ce919e61b1c3498cec827702148a4847f063a0f843a0813b0d3e34521f0c1a9116e28c218eca0519a2195c2fd822f0e823ed2042c3d517462f4454f869f17a5008e01e802105ba182418e80850bf60f8421587431876128454f8e5d004630f2215c51d0352239c697893f1d8e4a121f0ccdb18161d643a1923307be0fa43ff8c64810b00f401082dd063a18241a285fb07c202143a0842b107e344a215c70d0e8a1e0c250886321ba397436984b5085210ac476873b121a24fc3b18c90810b00f401082dd063a45242fd83e1010a129424e43e1a2920d1466d8a05045e16947da8741107e334218ec2dd007a0f4c18e833d87aa2dfa18ec03d05ba1e140109149010a0f545d18bd10bca273216ec0210e7e0c7419e83e1120a0b740d4869f0e7e147447385fb127e1d942418c9f0696447c8b288d685bb1cfc2b4871f1262303c5d382dd166924c62fd873f0a3a239c3ce899b12622ea24cdc69f0e7e2574608490587a61a7c24143e18e7e0f842fd8905035214742b488e70e3e24fc4cd8c29169e2f0416ec26d05b9266e39f88d5225a1474473928521320f7c14987ff0c8a327c3498c98920b17ec1e983d50cd2120c25088631209255e94284038806188216ec31905b90f8639f91310a3a239c2fd893f07c2191c5938293173e1cfc898851d11ce24fc1f0879d12ba266a149c8d5225a14744738759250a45cc4ab82929337120c3498c0c92af0f7c0db8945866a0f22472c73f0be2358c440c42f11c10cf618e873f0042452419e847f0bf622044728945094206a443183d5139e1a4c4e949458d3e28f2472c73f116e0f54472869f17b92396170869f176d22de11785fb03523ed42d590ca9103220434f8a0691031cfc11786571f6a0f5434f8ba88caf16ac5ce44338942251219ed1490e7e17ec219833d093a0f544e889d30942218c34989ce893b17ec28e81a911ce287c49f92850cae27ca19ec5fb045e12941ea85e51782151419e85a52242188424e8b948bcb08bc2fd84a110c617942d28df7213117965e18693177d129611785fb0a3a3ed4473859b0b4a24fc0d48d3b19021e9c8ad44338bf645242198a01138a1d642a283d50bca443491944338bf608bc2198b9f0a8a0cf42d291210c422e2c24ecaa1110110ce11783d5075a3ed42d28b2e880305ac0cf838e867b1d642fd886d0da221d44769173221a1e8a18ec73f00420c7419e85fb080210cc5d38b830a2e0f4c89f851d045e239c4e8893f1dbe2e52219c73f07aa15a438f91f907aa0c7c1978c0e867b1cfc2fd833d08022e0c5e083d30eb248cc1ef83e918f9100690683d31e6d0cf62fd873f063e0f5419e851d11ce24fc19783e199ba31a432b9284867b48341ec8f36863b1cfc0109149010a11fc2fd913523220cf45d389d10a2e10c411785ab063a439a19ec5fb0d8e442479d84a10de20c845724085a29200842fd833d07c22e9c5e089d10a2e021473343e18bf61b1c88484a1138a2e7c11785a50eb22f9a19ec345211e1272199c51717f10c768a091f285c316ac07d40858b4a187c0db8881116e4902010c03d0f0617cc2b18021010a0b845e985fb07aa0c7461e87430a3a239c49f8c95074a3b7c519431da29211fc5198d15045e1d0492242e1810a00f401082e1063a43e41998b7f17a22ec41e986c703810cce2fd83d5066630ec3a1851d11ce24fc76f8c9286670f5418f86c7038230643a18e3c863b0b84042803d063a30ec3a183d319950c7601e808505c20084363831d16fe0f4c0e0881917610c7601e86c707aa070440c8cc718310b86042803d0be600848a4847f02761d041708bd1146217ec83542e1a2920d142fd86c703820f548da89cc838317ec3a0851d1c56239c199413b9762344c18f88e4810b1e0c2f98563004212e4200921b0276021462383951dbe327a042d0f90bf61cfc0e08085170a0f4c28e88e7127e3b7c5cb40858bf61cfc0e983d5099214742b484f3164e1b4c473871f0c4e01f42528e23127e06dc76f8bf112ae09b41928dd105ba0b8419e833b08660c741f0808483831cfc60f895d176d04ee90d85f30f06158c01084010bf61cfc09d8c4717ba28f41ec822f1f6a16ac40c8d1e827717cc3c185630042100490d85fb086e1cfc09d81c113a62e1411785ab235107062a985fb0e7e0f54264851d0da6239c711893f036e266c19a834b064a2fc209dc7830be6158c09d8819176d04ee2fd873f0eca1e0c2f985630e8a0f5428e84f311ce189c3ce924d0a8e16d46b18d81025204ec217843f1ba207041368c42a49b307c1d28a14a43717cc3c18563004210042fd8345229211fc90d89d3236a2eda922c5ab1f69486e3c185f30ac6008423f9149068a100439f84c90da647d4903d08f1c4547d650a83ad1689100639f85f3004247d42fd920708022e0c1e9851d11aa239c896893f172a0d2c40c8bb51c4606dc76f899aa41b1cfc46a85dd06a1481e2fd91f50e7e00841ea851d0ad22354473871f0bba24fc1a88ccb1dbe2fbc8fcc26d0f913b7e3b2834b1dbd332e2fd85f30a3a239c49f88db2266) (q (ReplayFast.packedGroup 6 0x132436982932131158e04680210e7e31245c38bf3185a0f5426485f90a8a1b448649121182646844f342c9907e023488782c8890316cc6c04393a23e0e4a23ac42f14b10f863ed81e506d10b26046874f0e7a0b245da85fb07aa48cc46a83df07d244b49208c75036e45cc680876d12e10b260468761110a1cf416485af138e0f5490688d5142a17740f4869514210b263a787c484c70e7c58740018d7214b400084db0bee126c2ef411587be25c2046c03d0042045468b874117aa351c0468345187e0f640e0c51d11ce0d2c4328c96811b00f401081151a8e345c3a08d5917aa0f54264851d11aa1b4c47385dd03d2355c2fd81a9164e0704711893f19de1a8c14986c30d8e447c0db8c970be634cc6ad83c91c321dac1f986b90052098c345847508f60b240468c00822b00841f08bcf022a30dc13683d9223a35421f0c8d7022a008439f83e1170e2f7c2fd83d30c8e06a428e88d511b62c9c0e082931756239c89691330d861b2c5e285f3127e388c6528bdb0ed22e640db89d506960f2470c91d10db60fcc88f826311861a2c23a82c887c3008446b811507c20cd41a587ed0e7e0f5446a912d1c4606dc2a186470902430c2f9875b064a2fca1f0c0210e7e235c08a83d511b644cc46a912d0a3a239c1f08c49194a0e547118a3f194206dc1e48f3107be4a1469e43e18e7e008408a83d51116158c46b83d50e7e235489691110042235c08a86db1c32447c1f0488b8e7e06a2240c3d5086612021f0c6470e7e0f5446a85dd0d4e1b0c28e88e707920f7c131801b0be6230c1f083f3059217ec919874d0e260c9455c898308ea1a2a1f0c3c90e7e0f542b4871f1b8e08442a185fb03e60f8403f925117e5195e3b691648ac725746094115804204546a88bcf068a235c39f83d50ac6132427985f30da6189c19382650fb637440db842f1116126c6988d530d7200b2267c54d0caa251a170c431099e48b208ac8d700420454442894517be27542d5822f0bf60b843108bab110617cc43088751c96195c7114945868a1cfc26486d3240d24c62a68a96822b0d1446b8021022a2e642fd83e9127e241447381b710c21f6c1b58113025e392c4ea411580421cfc08a8ca107aa191c715920d0d96328c34a8c9c920b17ec711919f2295239636391971a91235e0108d0f11ae30845dc89611a41235e5dc83d50e7e17ec28e88e7127e31e44428a17075a2d1a418c831074e30ba418c345007a243c1d88a248fff0e7c1d38bea8fdb4c4c62444818902304a3e2d1630ded04561a2873f0f8a0f5408a47858e7e1e148d645618bba15823e2c39d199d1e16807912f11611d861cf83b1121e27b2386c3d51c2d1be639f88308def1dd485e8e508ac735445e7856319cd17962d6859f1431158e1ea8432893b44a4462418f878248b20a7c9a10bc103ee3f6888c8043008401e80fb029e0d2c0c78d07107e11fe61783a316a9063e34f818e829f03ec010803d029e321a210ceef115d063e010803d01f635146a186c7178e0c7c1ea87411c79053e07d8021007a053c8a4839d1449053e1ca8c2e81f7008407d814f18660e8c5ac414f81f600848a48a2917961cfc1ea814f19c62354896818f1a1611fc24e8d27036e4a720c7c73f07aa236c899854308621bdc0c7855c829f03ec01087830be6158c6a79135179503ee0a7842101f6008401e848311ca120c39f85e51742484c47045e58e7e120c46a85dd0bca10cc4ae8c088bcb1a7c7a4414f80420d1439f814f0d3e1792210c6f90042120c2108b7d0c8e1cfc279862724962baa210c6f900421e0c2f985630842258461a44218df2008424184208df31e0c2f985630e7e00842f286f911aa17740f4869717911be68a487830be6158c89a8a2b075a2d6a2f2c3d5179a1b1c5759163080104568b1811488030c8490b8e50863b1d642a285ff1b9a1e8a07dc02101f6120c18e84010ffe0f7c39f8cbb19b2372c34f8d288803008439f80fb09060c7420088d5072a44b46318c7b094229da200cbe918460fa465d431d804203ec2f9831d08021ffc1ef85e48db7009472d45e58be61e0c2b184830e7e235427990ab0c4e179465d8bbb04da374421788d30e1917966118add1869120e1e986da88031e0c2b186470e7e10045be8bbb09062e3a200c73f0801120e3ac854524050c763c185f30ac603ec323873f00420c743b08335069617943e28482863b00845be8baf17760f4c2ff831d0eb21be23b0c02101f61e0c2f985630e8a1d843b387ff22560f7c0db8784916f239c4478e508f0b0f5439f84c911aa1b4c85587850a8617842ff8c231a521f161368d308f0b33ec56e8d0c8ec31cfc3c1856308030f542f288d521561002386c3a514311006698826d1ea62fa207dc345107e10041a291490e7e008407d83d5029f053c1b340fb974203ec5d74401868a20fc3c185f30ac6008420090bf0e1a06dc5d78b8f17762f343638ad70a8617fc6e64401868a45243a2803d0ece1ffc1f9912b06ce0da40e2804f08011c3601085f30f06158c1ea83450e7e23548559047191a34a42ff893e8caf044c0db912681f72eec4e585a101f51796646839518690c765be8b8f17760f4c2a1831d11b512960499200893b17c41a29149027a3b22241cbe918461b6c60b854322a50f8628e88e70eb6452c86183df12890c7619b87610f89) (ReplayFast.packedGroup 6 0x2e56093802a971f0d1c1a4802a9707087c8d94abd869a2af226ac065017e230a026c04d09a92c9e10e81b295bb05640d64abd869e00aa188c31105452ae61d38e6293cf17ec4f34aa1874e0ebc57b4a3da1d20dac1a3802a94671db42a7834f0e7528c62fd8b12945317c4851802b025211da512c5ed1ad9287e0fb81f50466074250cc0971cc128560b08388941f04bc1b64a078e720e2a20bc3e5082d28162d48c4e940308ec31c49f3880a101c7ea49ed87ca426a4f3c5ff19f5276e2fd85ff14311aa63548405081e3f7a354d031080e3f5a301c6a922e2180a4ecd171075e26a24e8c9d107360e744df49d193ee0eb458e49c987620e7c1d789aa938b2d1c1d18c2093430fa41f28c5c9337286c57a839d1351260e2f6923a92db041c084873a92c302ec062824692bb08e455e49558be621324a2d0b303e5244657c83af182524261f292e891af38bc6db48c380c602f41fc8388911708f4064808b2331220630381670b3120fe1e58db684571ffc115483187362fc2115cddd04552086625832116111ffe1d38ef887c30f841b347f9911a42ac26247eda45e1e7a3cec79d0b3e16b450f47c58b4e2852105c20b21dd129e6918a410b4234fa105c20b094e43da3dcc7b90b3e16b44e447b9975a169c4e3479d9a02169c509477b97722f142d089d48e1b1654410858e8db70e4424c466987a619a2355c7571a711aa68b889e68d47126c3554601817202dc1fd456384da09ac579453384761902291c72d226d134632386a489970fcc5fa44c38862132a251c3b1142511562e980ae8867223c79f43dba682252a1ccd08511a90e4e3ac83250f3d0d063d485d11de50b2605d861283831ea42ea913683531d9c0a7c7a91ea904561f4915725d1023629581ba807b150c2a28d04804314cc29180c88003000401e808d004220c46a3408d807a0084000808d1ab20f6c6de803d004200040468d591a26443c1ed410184aa4532046c08d000200f408081c1011a000401e814f21f20b2439e81150b5e27344ef881907b206a450242c9907e053e0e0808d000200f40a782c90eda1cf408a85a90b5e2ec460c8a0f07b21d3c2fd816124660f7c1c941158e7a0e9c08a8b7e85930e9c726414f8592053c44283410b5216bc50743418e7a0452164d10f176107060468001007a07041d383410b4630920e0c83f05920234000803d03820e641d3834087331cf444285fb21b645821a0c73d16fe30942fe90da85930234000803d0ffe20fc01e8001011a1ffc01e8001011a053e1cf814e838324442d18cfc829f443c638410186960d143ff408d8002008401e8bd5020230fc1ec874303820004010803d17aa040461f83d90e8602343a489890f061b6c2fd81a90a3a13cc2688cef11ce19bc69981e9127e151c6ab8455192d04061a282c880030404000834b00421804000834b068a00842518101829e0e9c0a781010042400400042078262397a0a7c10100020d140108d55189104061a0810100020d2c010814f21f2386c87c834b068a0e620a7c4c3000204041a58345121200041a281010696053c2d48be50bf60f54103434182020e9c080800106960d144848433020200041a5834500420d0438644338866130e1d3810088670404000834b068a1cfc01086a90bf6436c4844101811a040487c80010696008470d8001011a040487c834b068a0084751410180420404000834b12da04041e9808d0be2191c00083350e721cfc136877b11b50406000834b068a158a000c0010202008497284330002040401084c30d4643e41d28a2c8ec31da439d87558caa482a016c6b9088a00b2351c0210202130c000835509061cfc695854507ce432467383a5234228b2268c5450a3e32ec36983df10e61782261c08d08670e9c000c4330202000426180210762277487c91a11db5115622a8317099313440154433907e000608080011866130c1d88dfc800304043518b7d182e1cfc2418543086647dc2648c09186a1b4c2f9888100011a8e35184c30202243c1d78b3d0b5a26d2351c4c30e9e0d9c13286f6806b17fc01a4683885e360a317c43f06fd130e0808021059230da192d2970b010b2641f808c8527044c3514101864a0402125c543006b231c4628875215600d42f0410185260b2439f81010b4616bc2d484c304963cd461490f913c5130e5bd8b7921f22702125c293020216bc2cd82c90e7e008412585f1068243e42a383b909920f5440c842f0d061b4c26189d88683168c39f89db1d863b5c8d0842f0992301c34186d30985092e14981010b520b2439f85fb07aa147490688e7183e1e74317410185260b2439f8101022a2e0a0a7c73f022b17ec86d410182020a4c164873f0bf6436c484876d022a48c48ae88ed0df61034310410185260b243aa836f0c8e1cfc2fd8f330e9e3b5c2a2810107be0f2488f81b7029e05341c441018a8a074c1db831d250a06dc47388e91c3222f43dc824b020216041a087f91b411d5614982c912121c363aa870c8d53168c93d8c14864b0e9c149c08d0526151c3a483250eda37ec88f86a8864b023414990f900420b2470d8ea2852702342f8802105921cfc14983d311b6235489685fb064a06dc72b85e104da14fc38a8d66864b1cfc28e88e707920f7c65d87a3178a1c4c19246a3885e0fba149c73f18922e1c616864707aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6e2a78594872f11c42c84393a5d248bc4c3437d8ba6280219dcf450d49089687b8ee8839313346e141478e7e46b208ec2cb057e000208cc20d0391002e06f800a81f30974152403184a60a82017c30901910056017801500ca018c1d38031073e0e3c4974031817e01941cf892f0696230a017c02f006225fc07c801f002e172c2eb814681f300c44bf802f0af6175c47d40318062005407c891f0bfa10da07cc94b01f20e5c4ad40f9817e02f4032806323d60e22018c031002a03e4032806307b635541a5838e81f3175c0174031823a247a017c0c1017a184448f806300c200bc0d8803101f2046408ec9011cce10da08cc5a512ed03e60318061036215ec47d403180c601840d8803111f616bc4bb403180c601840d8806700ca168c4bb8e6712fa42048138f9b1e963a9c018402f818202f4308891f003e005c08c8149028e03e42fe897d086e395c0318f9b00ca409c0b9806103660acc1bc81e503da3f1c78680cd005e1fa207cc9331d4610dc07c41199d4610dc08c8ea3086e030405e8611123e02d4031806112fa089419d89010262047219dc5a503023e6a112c3a712fa10dc48f80631296168c7cd8225120604c447a4225923e074c1248ca8823b09140d94119823a25fa07cc3a712fd005600a8765086e247c3b38e5d0bfa3bca00ac91f002a03e42d18119023b0e9c49941198232092448f801501f216bc2d4859b003e005c76e8141123223e208cc01501f21cac08c891f0b5e168c2cd8967124e23ea08cc91f002a03e42d785a90eda0e7c4a690f911ed03e64a5891f002a166c031806101f2092476f897f0b4a06cc48040f9802a1cac777859b123e395c2d289271201005677c8ec91db610dc4a583d3044a1d3400a8c7d12ea15042bf851d10d900567648edb1df20df40608573017a184421b891f016a019400a80f90b9a2404123822f1f9d03e677c8edb086e3b240608573017a184400a80f900ca018c4a5891f00c225d408c811d07be0e2208ec95f0ada249207cc0bf017a01944ad83fb12f1005677c8edb086e3b244a58225123e31f44ba93410a8223c43a6805706de1dac4c7845d0cf619dc3cf839311ce23b443088bd0df6260407c833b0c42047400a4c7d9d923b6c77c837d0b9a3b2476d843712960e94480437d818215cc05e8611086e247c39580b500ce01940318e5f2102409c7cd897506fa23b437d8dcb1226249c480824718f93be67648edb086e3bba76dcec9123e3b6c77787670eca3974779c39512653bbe4a5897f1dbf1db49a04edb8bfa247a764c3a71d92247c93b876d0bfa24ca764c06500c60e9c1cf892f07120f7c2c54ec789360dea493c5f1124d081e0de917281ff17c410340f981fe03e42ad4ec38a8215fa47ac18111e93a9e33d90ac9cbf1504033806500c601848138f9b21020df447388ed10c21bec2ac861f085e144c24c4119923e397c06080bd0c2225fc72b8975003e005c48081470bb204647a8437d8e9a1e8c3cf837d0cf6256c3b5898e9d4717ec48f4e678bfa23ea731c06700ca018c7c28f690cf63dfa72fc5fd12fd39762fe894e9cb70ddc1ba8f6c930b05240d8424b8bf6092a49ac06500c61cdc394838e923f24d448f49518ed6476a154c64511ce23a4475888f0f761f041544935875e0e8c1cd8985126a3a9c4a84e578ae6259c4ba859d1309393643582849c970f5c94c4e2f8bd64ca24b7c75712dd255604b8954868317ac1a04e2b8be24292016c5ef00591ec61e987b09af31af46bc43c78e860f1a6f2c1031bc9386e3b381c09baf00a46eb44df80b64782004c05b0011137626f879709b937f6022914e9bf71cfc28e4df786920da26eec4bb1fed37462e492269b9b0f5418f84109b9708b4310458b8b1631426dec5fb2295360e0b290169adb05941c74ba1957a2e826b3c159071d29d60b08a750e7236323fbc72b0e5a04420abcda10afa1fdc8f6815681c3038404e4d5589aa49e24f9c9f3205e103c7ee4d4987ca48ca6a2c83b0821350e3b685949a631cdc394838c9a5f0e2c0ae83f88d571d3c3554d278a86157268fc5f70c7527a61f289e89a27087c1fc41299c4a17c485181290055341e10681d099fb00ac0e28e6a99e7056c0884ced8696195a4ecc76d2229180e30183a713b12e8e13e8ba299d70794674d2410422371a23cc4791825338e8088f2a84ff09fc66dc2530cad2a5e1a18a9699b30cd41b446d98db20c043834cd187962dd249bc4a1126d28963c18a24999f110c2a4837e8e271c4c3d148cb8ed2232a2ddc5bb059d332e3078de7198f087c1e44ca5838a049c0fa4c8787d20f945c44c8187ca0ef263ec22f1ff931ee10a816a865345f4182832898eb095416a497792ee062c0bc8e8698d308540858168842f085c0e84c09883a00aa380c3cd0e01301e21484b097f31ce41b44be5871e0e2c10d816a97bb1d1c5e087471742415a164c0b705912f4e5b583a318892f463a192ee8d571d643554bcd82c2195c6c68bcb861e0a8a374c3130dd12f061a1916c97770f3c8ec41a18d9626ea054c181015104a65148129038a04440f881a11d912e8e8678b8f17452ed63b58abd0e75106e20d8b8e8fdf0fa43f74bad985a2eae1d18b5291a30e9c4684ba987ca32ca086c38f021a1cea5d3c3e51c092e8e093836897431db44654b9f874e2b7a5cec6d9059d) (q (ReplayFast.packedGroup 6 0x1b2456b83e911ce0e4c28e826507ae0f4c5218a0f15bd46b619089a6976f1bac5db51a99dde469643588370266067a8bfc5a30ded44061f29284a04745fc3d24eb38a7219026e9d023220205946e94a5d87aa0f2c52e441b80ce106a758ceb3097a3ac27c4cecf1f11468e00d80250285467e09c81270ea9027e071809ea33712dc26e40e981d2444a8ccc597093213f42585197809e012c0fa51918cbe1a828c4c431231143d608490f489ff181431c84ff0b2113261a18631099146365718279221d3fc608281ca89a701242694ef59fe212fc77a5171820a08340e5516d81c64596024809aa22f09e46dac797222e36d41b54dc58f5637120bbc5c102ed2f9e2fd8be6a2c318849af85dea2bf00a416782d5061a48128abc02500320a0a8a9c6c9242e029a8a6c5170ddd42d635c87ab2169227e3d5889e9dd304e47744dc58f0237121d4c15d06960ea28a0cb8f06d544d632983090d1544c61a183671b1a09dc0b2802aa25f1c4462c4f6582c216f4777829d106e3d942a684730b293d967b2912b809e01140d84f658056048c7264eef8686195a774c277219533ee11f863e822f045c62c4a03804e00740a0496992d2280c2d685af19f53a467748eee9bbf141c6ef4a0392d2280c6954a0b8a56438a501c9690b5634122f2c5e5145a285c2ce8a228bcb280c2f28a0c940716a450549ff93fe280c2d48a089d133a247b281811d213a260c8817d1d11449e39587390719424e06182a28bc7128436685e289271e0463d8492975f191437790930cc128165d78a049b5310bc6d451218a8e39d288fc5b71b01445e22184570ace28f288ac3dd0102493a888c74b0f3132a62228ca8a21f1afc23240358a8a00d2886c42f093625522acc54108621562882c3d51bf543be10f8610a1b709dc09f836a81cf039c04c4a198d8228623cfc3e70f3d435639b8729071527a61f489e8a1a71e4c0fb50cb868a0daa861c30106610cb6180832c8f9b0c048f345838d6a1e6215bc5830f99097612e82a2801b13ac0fe817f0af2430c00682b6a18705fc0fe8579001120262758808a17f1934232445f89de0bfc90f40098012117a85ec579056d42e60a681aea14b098416b509b8d120a8a14ac7f3109e0a52847d10502a942162be8294865b0b94196450d8a1a02ca840c5850fe541ae376935a97c7107c5f1405d843a05aa009c67b09f2486492c84610026017282bc08b03ed411e1b3886b1ec7013c0a14a2f876228ba73fc3e5163d0c8e1f48322940b281474781811ec528160cb8e7e8ef726841f28ebb07d2281236bc6d70ef540c655e8d8ca04f059c811c76d0b2540462f984daa01f1d1c3a5825305091f0e3e18580a00316744e24ff783fa15e40aa4fe380a611627ebc04902913f3e0288148856f0adc004801108bd396e72d8fe29f8f08dc31c4fb58432073273bca4f1ced3aee1f283e918a5293e1178227149d39de4da822d132d267e75d899f1ced3e6e116915e9edb151c4a34f558bda08ec22a4f538a82167c2ad4f518a3e19e40ee4f4b889628da7a4c7710c053c861e587ae846312848c685de83b33c8477681d91f41075e0eb8230917f172c45f4f458bde11448118d789b5336a489e4dbf89ca1384217849b1b7d3cfe8a384450a92300279dc6bf08ae4be279bc65104e635e271ec73d1c793cd61938da3009e3b7a799d0b905c53cc6218913c85cf0b9c9324665a3be1992786cf0d18412eae1d38baa9e1b10c46094d7388da16525e3c7450e9608aa5becaff185e09a45be40ab81562f1c1338b548f2b35cc46d478f8f2a1e3c77980c89df346c46e34ef38c0a468a777cd090b5e2842774c5a90b5a289a61fc3a3187d22de45b84c49dbf0b1c16682828ebf1d7c8d24edd8d163b741c0873a9dbb0c3c8df4edb92da00aa764c74907160e3c10d810d1be205aa6d5cdab1af93a9e02480a09d470d1c1b34e758bde11441dc4ba1974200aa663c219198d399e10081fb040a3d925dbcae706422eda72fc79703e539762a38e578eda05842ca4e4f8ea617e488b43258eb20c943d14e278a821d6494285fd0b3a0c9270fc5c907dd13362f681ca81c317c4266404180820382664c547199103ee2a186470862198425080fa9c2b394c2f485b1077701441dc433f87da0cfc1dd4dc38a8a393a63dc50f18f535562f8837e907b14c441e46d58daa21ba66dcd391476168468e4a078e56281a654c5ef07dd31f63a0851c98f70c4c3724baf82fa06440ca8e86952f00940a049cb92da050220cc41909e211824e3c5c5244d267e0c482231d7639d24bfc4ef09f23c0a4bec57920b925e6562822f133d25de3d4864092eb087486946198c32389a184c25b06120a820b4c10323de05a24b3c031008a02e48e5494d9c2a083c0f8410b821631ea282c505084602ca183c30724424352390c7211c1e1192499c4fb09de187a497c10302d9246610d816e92071da4238868a91f705840d948f9826e0db247bcb8f0056048c1b448df8bd214dc3d588de91eb15042cf932d0ab523c61a18cdb1799230e39f8e170e1e028a436c1370b9a0f8a3f4c13d10d51ee670f87a28daf1b5c4e585a9138d1dee5dc8bcf0b56275236bc5af0b5a2eba33bc7b90ef518c63a58a968af71b2490b89868adb17bc27244cda1460ee221ac4350dae0dea22ec3df05160e2a21bc63111d5) (ReplayFast.packedGroup 6 0x238639f88e0877b20bc43a83bd0e321782873c30101e5041e2e08161035e439c012854f020e05dc5e6487d888e42fa389c87d0da61e1c4768712a04f181c813407787f20c1403b50a588e2373a4c2c1650221007e3b690a4802f005c00f80611309439e0b081af11f6010c0a446df8dbe21ba2cbc597180e1652852c595210b449c1878c0ea0af11ec6e74ff7957a3fda0c6c3e503193fde3b6919d206139060668e409edb151c2e347138e2630ea6f4d0ab1bd13cce1d38f1c9cbb42846254c3f987e2d924f2c9e5137a0e9458349e587460eb44f24441874e11024d1ca2b045a268a4efc9df16020e944db49df875a0e8c4ef4e2f8e5a1c9439987392149143635786d50a1a0dea24ec7530a8a17e43ba849d0afd2ec609281350055075e0fd81d6975f1d5c5d744039762100a0bbc76902ed13de27b9084801b03740064e1582fe3fda666c759199937f63a48f6c801713bc00544358d5e10d216dc5cd05b533ee29c8cfa81d30184074481789d6205a080c2e9020118be2f7862e917f17bc45f483d8d7220f20b4c19b02d1373e2db8e5c89fb0c148f841c989fa0722017c065005d362e2d98d8a9b0f1ea471741ed83da45b2665c1e522e11b5635786d49903151c70a4c4d842a4652624c0611bf9311e3a1933e9883141c665410d869e04321f0c34507c130ee1e58c8097831d2c5e046d98d5e1b62440c76d110127464e489d0811b17ac0464c338be64742614c2550509038e071887a83cf038c0f34c1d809e453a0ebc0cf03ad16ee2f586410f22136a10bc3c5016e02e410b85bb020a415a10cc219020a07ac0e54c0f8e564922582c5eb0d7a14ac6e749938f56264a53fc495091e246a28ac6450b3e14524f1c4310b5236aa46ec137223d1e6e2f8813104df17346c3403f807e131a126c3150a261bca01fc697188200fc3cd8c330eae09bc614869f0b7e311c37086c90bf60934848426f8d2e31043ab803f0f3630cc2fe824d0d3e311c37086c91f2e424447685cb0bae1bec60e826f13c5100e1d08000807f1a7c01f43a18d820e8201fcc470f3630cc20185fb0d3a30ec46e8757007d100e3cd8c330b4a278c2ce8c1d160a303c34f879b1866311c28b840311ce23b443a86fb22e6439c0db8223045a29fc5b9c5f122752c163cd8c330b4a278c2ce8c1d23422a6c34f8c470806239c34e91f8933317f41f69232910f1d4470b456b8d92108228acf3311f9102603a808b01e909363cd824d0ae61822201c79b18663e5c46e42db826a11341f1424d933230a4623824d18761a7462492eb0f3630cc79c86c911d642b43e0859b0b523074890914d181d09be11785ab0c4109366148c47007e3104582826f183a1e6c6198819181e145c12682db110622c447386230de610243d142db8f3630cc39f851d153643e44f185af264909be3cd8c3304de1a5c6248e170b16314446786fb080509be3cd8c330b524c92126c79b1866187c44387c1189900fe39f879b18663ce436482a90c8a47f45b988e711d223ac28a888f0f761f044c386610cfe1bc401f8817049a211c2b5851d05b609ba8fccdfb18750aa636482a91e7131663a08c58a3e704d48f3c44d07dd382e2e485e91c15478621d83b8a3bf04c40da51db8b92249a8d9c1bd07312fbe2898db68f371e6c3d484c6916b101445a479b97de31248d9879a97df17445f741178e82045a8dac4710ed2151c2c74befa366278c1d88c49073a44dc3b38beea3672c141cd8bef1c36131a8d8c763226d46b6289863ea2f31b0465f51758c8a1d7a8acc3d711b5454e2de85909e670f04330489f8e92227a750d32d11f926664cc8771098d35867508d5f0d963582750c6c70d923572643c07900b203347504bdd8ed216525dec21b070a200a5dbc8f7026621aa5d7c6490d9619fa5c8c3dd01023cca5bdc31b22a52dce3228f39086e19f2219c6c7086644f2186c37b061a1b9a210c4210ddd270e3648bae928f17bc1dc464b8c96251a123c0ef048d1c362ca81030e191ebe19c83cd06c509761c6838f061e0972291c52306cd1b5e36490228c2f0d0c5ee4371976e1b5c3d7859d0b560dc44e186170d3a27324e1c69d1779185e5b983710c2e1a748ac46178c2e20dc8d4868f11e1185e34e839b17210dc62d5917516f60dc434b85ab0c2e273c4e18b8d91e220da4e1c39b1725185e5c685ab1386185c3ab86c907ae0aa49748eb7190e452452d49c393861d5c36482a91d6d2e3641b82650af52dee1b8859d15d21a5c5df86450d921bc445888b3111e1eec4c3875f04ca20dc5c643718b3a16ac5bd837122eb269c5b9d1b10d2e2bba1b8c59b06e2270434b8b810eae1b241548ad725d23ce45b983df0bee29d25bdcae906e22dea5d8c6b307410dc61e983708f5f1b5c34e869717622b9c5d987570d920aa456646d78dae16a48ba46d7a24a2e1c30a8bb90b3a2f143a086d7176e45e43d78b98a2f30e6c57947af9b2222141ef8a6d045a0f5c3d7512587462bca1b8c26b0e8213cc46d90fd0c4e44942ab8371249542fe35890be84ff05848bc912b157a09fa30bc6c90e82185a5dbcbb70b5246b41908af298fb0f5c63e51ad8d2e46b41908aeea35b16ac8d683212361185e28e8e3f11ce185a8d8c69d15da1d0436491b115c246cc45888e70dde185e30b8f38a367223c28e898707a6099441b8adea363))) (q (ReplayFast.packedGroup 6 0x5cc24b8519072202242478045201e094c70886870d221a043428285025e0d94429800d1cca423483f8ffb20da3c2c39d857903fa105406784bf0012421c2738c06801b00bc06d800d20e2130478740dba0ca1304782402f9fd6130477b400b890a125428c805f092e0e44044848f04a60114030800b005e0c2406f80db17960c4482c84071ff5036e0b982530d221a141428e65211a41fc7fd904120da16ec2bc81fd01b6105484384f10011037e005802f090a146402f84970722022402280611c220dbc0b9814d201e094c33886870d221a043428285025e0d9443391bd0e7616ec01d84eb03f60a5406f8157211641e40068ff4852b3b34822415780fa016c3f284df109e03f420c8fbe81db0dec953402f9c1e0c0c34a9224801703b4005802e807742cc7f8400b89de146412980450d220a1402f812f0246067c16c86810d2a1a1c3388485092a01d40b98497072202240a6805b091e403c03087e3065a0c2417581011db60dbc43385bb09ba104c6f585850c2a002c230803b00f6080407e8f7f09be034c77d403b82ae3eec7db8ee101be00ea005c84b2432440c42c849f0016055a017c51904a601140768691050a017c0978123033e0b6434086950d0e19c43618485092a01d40b98497072202240a6848f201e01843f1832d06120bac0808edb06de219c2dd837b082637ac95383f3005e139c14a84611096440c24f8fc31c2a3e9214ac4f520c1054e14a815281db125c28c806b0112053424282530546007c06380c317963c5c24a839101da184c31c41579f5a3d6c7d040ed8c221aa2065c1bd063901b61cf8ae080bf259c02291cb017237d43b580ed019602ec1b7851923de01b424b839101120534247900f04a6018424286970d221a0434287d3033e0a141b2838d0fc63b7476d90a30852104c6eb81d300be0b2431c405f8d0a1a04338860b0bca0bac1bd92a7076e0f1473385db02ae01f442387f5211a017c83d4847a0e2418c02fc2f900bd055e83b908902ae3f023fac05b09761fd420c908305f239323fac84724321fd442c8da100163f222edd043207a176c7d844f580b640d478190751fda0be427a81fd10b93b4603084850fa71db42ca90170e621ce44b445198fa63842274c31906422f82043c73f0e82345a01dc03b09d212f428c92a9010d3b3e2e285e907dd2e86851837e93b3105402f496993b22e822f2c9690bc93b369008fd89d9715e42bb90388fa7011434882530fa5393683d8fbd210640dc03d8f7e9ab7356c2be85772099356e827857920b532166a38d5b221235625dbcbb7073e0e6c5a94bb796220ebc64249ff875e2c3a40bc579102d017e02f84f92439219e3b5881a90b72ec41f1481b86860e32044c0891c211f9e203840f1ee102260228691033e0ba404447d98ea645fa044c0450d22067c17580888adf0f5c88e40898612094c0228691050a1254044848f00c215bc26e84e50f1a16ee10b8bb68adf094c022900f091e022424a8485092e1a1c34a86910d021a140cf82850fb20c2414f8e4d072215bc18487d90112161612980450d220a144428e4d026e1a1c1a1838d0d2e1a5480787ad237a17d43cc456f86860e3444280750c7e18d410f873b24d6489416c86350c2a2214338817300c22edc0648413042e139c2dd885303d615bc7b08f991eea3e3c7c58f571daa017c01d87e68adf15bc06980dd1d9515be2c2851910b2216c90c856f08c2075c7c38ed110ce3e320fcc1770a9a07e23ecc253008a1a44044819b0fa7393418446318c62325c1d78b148c630e7c1cd8b6487070e0c1cd83af15290e0e523839f14ad0226022900f04a6259c8e580b91bea1dac04483830d221a0440d87e3230624c476d4089808a472c05c8df50d2e022210bc4290c6107ae7678f890fb23b4a044c967008a472c05c8df50ed63754807825300c20224348828506863f4c1c6810524c600ac6eb81eb042d022602291cb017237d4342848512ce01148e580b91bea1dac33880ed019612240368dd5091e403c12980610d22067c14282d9068621ac1c691bd232a104c49886311bae152421481d3123607cc24b85ed0fa602247678f890fb313047c9408981121f647ca84eb0b091f664b489fe8fa73b2c2078ecc8b0b1f4c3ec92190b0a118428c8f910c3a3d7a8cac967008a472c05c8df50ed6403c12986811db53f4e348881a9f4f1b045054e67829a07f473382091f4d13f691184fc82a346540a841d7a06e3f4c7d68efb0c3a075a903c59f0b522d22901c211048913ae27584ef09d241e2900c00d2075206e129881aa3f30ebc4cb51d196e20c7c579519d89f20a528cac5790529460e0cd810323de05aa06ac2b901a945c63d38db2a14f190410986368dbf193436f830c8927124c00146db8c921b1411840af815e14dc36d4fa9a46a3f3c232487b8c9a0c3226cc4d910f529ce1e983d714e503d611f80f49ecf429c6a98d3f0b3a348a7adc00d1f6107ee7d48f6703f63d6a7d4c20103fa3ea28b6c18102f239e2835cf1503163a0a3e2c59f0f89205e40b887190e22102760c5ff18451a9625d86a4903b1d2440e48a1a30622847604edb80c2010c76d4f7f89de41aa725cb13163a16a458745338f2e1e442994cc39986392a73dc5750aee3dfa270c4e11cf6136a8a7ce750e6a35e289dc5cd195144863ab85fb0f45) (q (ReplayFast.packedGroup 6 0x23e41b4827704e21ce4317851090b302e486f44bb841e05ba0f5cfe71bba3fca05ac1eb030202d473884bb098239ba0ebc1d703e92156217807c849b093448d484f812e287a425c0531089211e634894c821f17c48ed81310b9208ec31d810f03e121060e58ff122ae432a009c01317411f4e00987d29067004c4b445bb802616ea40bc01310b507e600981f89013004c60e480580262ec23fac0131fed09fe009827e8fe7004c88b47eb80263d923f2c01322811f7e009918c8f1f004c6ef4761802644c23aac01321e91ade00987548d4b004c3b046878026467a30bc0131ba518560098db48993004c264461180262f8a305c01320611616009878e8afb004c5da457980262b8a28cc0131bdd038600980e08a23004c47b44fb802633f227bc01312b904a6009812889eb004c60444f180262e8a276c0130c2d13ae0098a2889cf004c5c740218026008226ac0131479132e0098abc897b004c44544978026464a230c0131c4910a60098e6a8833004c86c44158026444a209c0131bad0fde0098bf4849f004c12743c5802621fa11ec01304790f0600983f68733004c3ef43878026433a1c0c01321a1032600980c8865b004c857402b802600aa17cc01321450bce3a590b485430f7c20842958d824442142c2652239092621889e30e1e1c444198660841313b46be42058baa08ec4bb41fd830e1f22050c0a121ae012c85f41fb84ca044c86541e58e7606e600981b883bb229c1e0855883af341c0fb415787ae0e620aac6b921c5054610681e5048103460098fd70056428c067c43f128d03060098139172902fe07790c2817b040c0b540b59d6239b203cc54118b1019e25d85de80c7018c1b5406586d61ce491340638e720dfa030cd5b1f05015e38a8462802f025c36082f0802b0fa44b24013816a0e7c1d78917016a055403280630712303c1ef80c10026166c2e685d3123e005444284d51b46044c00b890b124a241a00bc74f07ae385a009c06300ca0e2405f80bd23d60554734811300c2018c0d98065181e03041c483df016a0ebc1cf81730e9a005c44281370446004c48588f5120d004e39e806700ca018c030805707ae48c428f88d50a3a19e4855883b03c607743d0841100f2034410284fb05f2321c90f80df1d02004c74240178ed601840aa80630366019460780c1016a0e9c39e8015127a005c11d8d7b255e10bc2258e7d127102d606780b503ad030603380630b82350a05ac0cf02ae265406080bf016a0194031806112560cc41cd832112b60e244a8898f101605420abc155019e075c0ab83d70796244c66a896282af033c0ab8695131d075e4a583a31255055e06781570d3626220abc73f21f6033c495839b0746256c4a5898722c613520aac0cf02aa0ec41d6892a82ab033c48083af11e5005e0318061002e06ca076c13d17f2355200bc23b002d033e0328063019e03b20a9c37920250546364815281db1a5c34f80bf02a2030437380b50662019403080ed12a6245c3648eb502a73aa480c40ed8d2e1a7c0a8806300c20e741ca839b1b72245447981b1036603b40978f1b049105464ac839b125103b605f80c10dce02f41fd80b50662019c03180ed12a6253c48b86c91d6a3dec81d8579208903b603383e90736248c48e86c91cc625f482840db855e3a52067cc0f126a243426a40b19ab63e02056c73f1cf902ae1858e2e81131d9c837407d8be20fba02fc6a50ddd016e2de8fc6807702ac5be40318bfe2ada017c3e7074e00462fd8ec0801b46f40014009808a00241798df50d22067c174804504a6403c28c805f090a00241798df500621a1c34086850d220a14091812f01120534433803b092e05cc03a84950d2a00440cf82d906de19c405880ad0722123c006802f00fa420c8388f0f10e2016a03ec07d01fa127c0a887eb20ca3c1491b884080fb3efc7dc88171dd500be05880ad05f201f406780db0af200ba06dc32d1f59033e07e849f02a247b440280ce80fb01f424f87f323da213c402805b019f0cb40eb403ba35e00ec76e407d865a3ec202dc8090832419a017d19d02a900461b78671016202b480787e31dba00ec01782f9065a40d481f80111f5d00be7e2908d20fe004607e8150801b017c00482f31bea00c412980450d220a1403087e30b75002e104857d211e13da004c51904a601140058bcb0d22067c3428681230a0e041c380090bee121424a805f00ea403c03087e305d6033c07685110995002e044814d04a6011470883090d22219c14240099c22146402f8045201e094c34386910d020a1409783650fc61cec004803b0611002600584b900120114807848f011214641c8849700be05cc24a84850ce21a1c34082530d220a14097836510a60034277814d005e07f406d80dd00c200441b78ad90542461406180c703f2184c354401180b6037c03e87e509be213c00884611f7612f4770407d80f201f477140df80f61ada06dc51904a60114348828506ca1a04343900f0fc6033a017c061005e21540fc80cf0c6a182470140cf8e7610a476d402f897a12ec778400d897200bc6ff8fe51ff21cec0068ef4805f07f40178f0312fe3c247838da70af2054c39d80fd24d63b92017c1fd00f2033c017906920c213e485e402f80f212e425f89d920fa395483a873b001b141c6034009801612e4242849500be) (ReplayFast.packedGroup 6 0xe0c0978e2c89ab1ffc71283bf873e0efc26a87710c670ebc72544d5950e135470b83af0ea21a445da44d5950e0e7c4e487ff0887110c49e8d751499110e5318632877f2a1c1cf89c909aa1ffc221913914c238c45458c6318a612841df4e31826e168c6c58771176d298626a8e1286670ccc2078db689ab2a1c1cf89c90f3624f426a8a60950f2a1c3b88630950f1ffc1cf8e4d075e27247188a870ee24474132836d0226392c1cf8e170e122c3a726c39f13921ffc7188a870ee223e41428630950f2a1c89c8a4c950f0f5c5458a87151a09245444e318ffe0e7c4e48e31075e283c132911d162938c64e487ff025e0f2c1d78e2d9b463072319c0010c6518be09b862e9c4b272470ac1372275216e09b885a9c07173422584650e6a0f8a6ffc88f10c237be33087150ab937ae2cf82089bbf150453548dd8bde2372626c5bd047617b4097885703e201040d68c4d2196012c04e80b911811d7e32486cb0ebd333e1eb8382984717dc289837c89ef038c178440989ee1022531c279141d015603980548c0f0f5c1ea8a5b0b3e298a26ac1370c0d115e17484dc80c7333c031845709a9305e35e85d30d22111c582852b141614149328498982b308c60a85a3182d36961618804976309e48f28367087a113c27349c79e6e254473a47f38a0a12623efc2710fc91a0e32386610d0612ba317c4510fbe18bc5d891fa8c0f1fcc13c86071b4a333c22b84e680cb3b3c4e3827100c9377692e8002915b110c456478b89ce0d9a113c2270f15375e05f8016888703b422184f0915722ac1784d79a1ee18aa542c91b09ea2862456c8ad027a212c076424d849a005a537c5e91e9529861eb83d314dd296e1eb83d514c129361eb83cb150924f61eb83d514b51f7e6bc8a4d1e891e2e1178ac88c0f43a43ef910f0e6e436a24ec5c9127909262d482488787168c24e42a98eae0aa2102c5a31c9d05562f6820481ab14c40aa405b8c0e016a019c03301a9021e39e808681570f0c055462f8a9218ba01cc78b00720bc23f5c7690fd514663c185188e131c2489744c98e96132266dc343208d32ae2f78f3e92fb25f466d4ac386862f32278c4f117e91a8e3518954933b32ac4ce822f1585374e3d587fa8a770f2c29d4db9827a474a52fc3d507ae297a534c3d507ae29a26dac6bb113d369e21c8a0a9b43107c22cc05108b135f64e38d7a95a3345463e8ad0938f113421d893505f2271a567c3d3159d2de61e983d516f12ace1eb8ab29ae70f5c547433d87a60cf2601c3cb07a6300a6b3c6c71999356e09b8e529a0715142ff91b2944316cc8da47c5a686086c0d945ad8f8a340c2d68a209aab2bfc2d48afa984716a42cf8c2291ef0f4447b4a7d87a629f26a1c1b5020606ca372c5030dc935062d98d889a2324d41b44d07889a013c1f7401385f233f40a0802b0876004a67ec5cd08ee17348f08804955b17ec5564cfba482070c08e80c895eb0fa457a4cd1846e18fa0e3c39f1625058e1a9854f02c6071c0884c8782be331c14c4c1d873e2c2a521c3d707aa290a533c3d707aa299a3edc327068a1f6a604c13d01da0da4226843b09cd301e0af817697eb0d9c1b6813909cd2f8e1cf86329713087c10d85908f7b139c06083688c670f541e58b8889f70f4c1ea8cd083eb0d9c1b491571ec5022e0e284fb03ea07c4088808b0c661ef420a4bb5873e2c5a5d8c54b070d2076360881c90e31d244384ba3900a447a5d0c74f0f412e563f787a083ef01040fb4b8f92da050a5bec04b009e07da571c73704b92b760b0915295b30be41dc4abd85f228ca55bc1a70c6d2a662628b6d0f412a062cf8b4c94cb2d142cf8b5094bb066c6074a4d8c9e194449a4a3d8172031c29e495ba40e256a519c8051ba127662a385b1204d164e2d989d90b2528a63a387810c9a28ca50fc3d315fd278e0b2825c93b3087c86249958b8235ca1f9c15d07e60e224c7c12115b925e64bc8227045a289a023c0470361262609183868a6b17f46e545258a6a1494064410f81760314122404d8bd21d243d5813104761724087807d0c821fec02681f692ff0f541eb8a6492fb25f467f85a714210bce3c182f292fb16b42cf8a1c864b0f4c54041ab8a8217f41928925010a044c0a681aa92d310ec2754967874e309a4b2c19d13e50a0e014801d0505042e085838892c734b46a089811a21257605b90728a770f5c54c407180e20a22294c22d149913de294853b0191102627b80c9049e10224adcb3b0b462cf2490c9e7124125661f883f30191104e00e8412926b04fc49a49538bde254423b83b9087e20124a8c5ef0a920be4402845307dd253e1eb8a5c929b08dc0d943bb877611da413c8270365252e09684ca927b08ec8ef4939820a073a49ac12b0055045e2a0811692570b2467d4929869e359a491c26502261eba086c10d17c9247e1f285fd010924761a1886b07320d9a352c54d0d49245e0828142877b0f441f68dbd0bf606f41de88e6922b16c47b649138f5614c42f58640921b166c68f490b812e17cc0f948f7837a23da483c7ad1f3d24063638e2c91ef235492391d8852b17ac14a48f38bda08ec0f88c4d035d05ee7c08ead02f63f72420c73f1c611f6e42087da911710bc0898d8890ff18441b545618ac22232438c5470d4921763cb82f086ff0dfc031854b0a9209dc138802a90b7)))) (q (q (ReplayFast.packedGroup 6 0x13ac17c802b0aca022a094c2cd0251350e247848b036a350c7e74f0f893635aa785c495164d19963328e409e1306d40d8820f02e13af633087fe9cff043c0d74c1da2ca02e416b4661976220dc33090bf04c525ee5a08e7f12f62d12330c661087a13c231ec5310c79198641b83270ee2198443e82628cc33af41d78631139223e44a7873d09e6189c2b4878713fe30741cf8b0d08621984783c71713d93af675e83af129e1d3c39e87ef0d3642542b48e290d921e1c348833f162d047e2d2811e9e0b335c0408bb89df726c47a989b283cb1e040f2450da3320dec2868efa9e07049c1a1874b04e20304308821712a9318605b8c608fbf0ebc4db41d78fbe075c02581d09df71bd424c47c38ea61f0a274c4e923a13bde24b84e4971f1a045c7465b868637c432d89349deb1d2c4064ef1947a03ca775c5a7137e2d4c2d28b5c9dcb26f428b89ae83cf214c0f381ac9dc733bc2508d589dc312a40644edb824604cc01545618ac2394276accbd1966167465c47dfa32e3cb21bfc13d06fe113421d87df00552b965768ae515ce37ac5744ed388b23f8c1b54ea38a8e21b259ac39b193929261e583d71491145613480a2854b2d0c5b08b3516ce2d3c218851480d70a940358ea280cb17140328e6900520d1c75a4ecd892e1372760c4311cf93ace75989b29d7b0ebc60e4eb5a1b60d9c13884e28b5f112c85f45a78b4e16bc2d189b28b4f2d242d389b49d67167c4d84eb187223acc8e54a8986322a22754c95b16ba2d4c2ce8b469d3b0e6c6504e979a1e10c46734d0587ae2ad2103cd05040e343a74ad1b723e207ca72ace55148134b63ac87571a591ff639f87fc9a6b34e468e859d1a9934660f684d30c812a8e1eb83cb154533c6322870a8ab31dd44638861111e1bdc4c38d3519e2156468c4a2f9c2e1c3c3a880a3145d1bbe39e851f1c2e19e435687110ea21bba085c10b07912ade8af802a8c7b2adc31e4e8d825604fc3a5802b083e2b6222ec39308ba25ba2bdc393080a15ea742c13710d5287670b87510ea60ec450e467f8c8a19fa741c50f0619039e07384da8ddf156c5578caf1f363422257c6ef0a2612ba3f9c7f309b53a0636192049ce32b6c7388cc31aa138662a380cf126a3af2168ce1905a23fc2634c6b90a5a15b6222856c85a3030c16848a78c0a3132385c4310e16229a10ccc691b8e086c1e44193998e08646e34183812e10e47d3417f8306064c0bf8e8283073a340c18f5c9cf340b42ab8f3c9ceb10ec49a44a78b5a129a738c3d715b539be51f86c71481062e0c58e7903223c8a0c5c18b03123a3243fc74b10fd39b6243864082f305e40c4817d1e2905e679181791eb9090685382410c8139ae2dc8e589cd304fc6be4e67832a06147ae4ad9827e2b62593cb27268507460e881d682a71f9c20781529ccb3d741bc8fca9cc745b48354e558d9228ea0e8c09d016e07424fec3cb13f9393e39587290859237e39c88de9c9b1cdc1b44e4b8692075a718c0b901761b9a259c93b0f0212ca716c23f036538961ea83d714d937f66638fc6990f11a46434a5f8d8e348a233cfe1081e40ca211c42308ce0c324e9c98d0b3e14ea2e7c5cf08ee1e4c89b44c392fe297c2618a5a939f290451d8393146927364e789d3072627325d9c52b0d66438a3e4cd1b0f922eca6bec2f91af9374632280a290031e044004197832e3e040c08eac832f06140cb8e829a2b34540c8817d1d0534567ae81811d19139e1a2915f09cd028e39f80a2973b1abc5ce837a9a2331a440383c88ddb3f447f086ed1fb5340e059849897931aac3cf437186e22f2263dc975093115ae3ab856a98c71cfc3a08d14989f28ec68e85ab1a992fd63ab81de97772fd413882770f7920b61e7882d1775166662782b90566401220dc41b0b31313e74b82ab1d39106e0ce858e80a3014420d48cb8f02194c352c8cb0d4a00aa626d1c3061930ee3c086531bf91856109926880c718540314bb587721e5c2324aab80a210742714a238bfe288a271c4e71a210ade2f784e2855b0adc1564a898e822e4215dc2bb055e0acc75242bb9d3e0aec80a498b93160de41ba8f809317262c80e4a8787a2340a531c027003a050a32ec2e50cb924f615d82b90566400a029c96d19b50146028805306d9237e39b842c8dcb31ec3728638907b031c921458786ce0da402790e489ab17ac3d589930a6220f48539210815f17a41f785c70f5614dc46f80af214e161a257c88f114644f487984d084c70e7c13183af16310efe36386cb1935098e1cf84d504c61ffc257873d212a2ec449e851d1162239c54342639392098c1df84af0ffe298c626823b025e17b40f88b050a56016c1be90f7004e368c0e84a878e9e1b1c2628a61880a1bc22aac52b1555135634d84af8ee218c44e487ff09aa0e7c530911d04ca0c9c50788e10e7a2354923864706ce0cd45448a870aaa1dcc2574a899512313c545c1bd1875298653087fe84c71ffc3a784d50ee2298470b83af04c6167c5db4a6194c2272226ac3bf13921ffc221c13717f237421dfc39f077e110c2d48a8a888727243ff84d5073e110c1d78e170ea21a4458b43bf93920efc3ff84d50c5e27fe1cf89fe89ab0e7c26a8a8b875e2c4a26ac9c9073e1ffc26a8a6113fe1dc42d48631150f447470b82650e220db40898c5894c31dc41eb83cb075e) (q (ReplayFast.packedGroup 6 0x239c33e49698d9213ac419c40b0b0b0ffc378911925d112962f383ab1c2d11b62dc80c90b0a1814236861724de1ce441940e192d20382119c2f919f906ee2f6823b0375047625282330239305635984ab08724042252c5f309492f662f9809326312f062f9809325292a86741837a953712ac01540f3812e1acc2f98dd7002e1de40f982c1058a03cc08283311cc246ac27244a9959e0c8476c44a5894a12a44ad4a31967a2d1459d8a9b1659196625584390cb2334a254c1c5024207c2248c6b30952140c808442388d6108a237c6a108de1262245c48b092127ee39389fa92b74814166802a894b04b425243ab92b60eac60a411d8d660dec08e8ee091bb00a49aa4633879a14722e2c39f04c6197c3ff8f3513921d3c2e28a4d154218cc46e90971c2d18ce3b88633075e28c43f7858a95431dc43ff85c513922f644ff8bc118a2167c5db82630e9e1cfc5268c1d212a147447383af172a1b0c3648aa1162d30762e287ff04c617ac3a58dc497b3172409b8ca8978323243b883830e7e456238fc71f1fd11a0e39f911d06b21a0a5d7c1bd1c4525be157896e9617166c2c54add845a3222558c2c70f612a863b48471226929d622280ae877b0ef459445c5953229d43ff805f04ca17143a789c91c2e43f484b842f08623a8c4ff4a9b8bfa495253aca7515330e7c7a74a758ffe017c13289c90b8a230c87e859b085e10c44ff85e9026e0fba2e2c771199d02be2e280ae94e7028c87e864508622d0249bc9871bd22232477c3d707a629ea3efc3b10fbd017e49b805e8cb71e042a38bc10cb2196a02fc3a700aa3c74477883700bd227660e88aa80bf017c1e983d71139229e2ff88a694531d4c6f547c78f8e180a02fc05f126f20dc477444187620ebc4d7405f80be1102275c6c909d6101471e471f86b2028a02fc8ef106e017c38f8e13126e168c55c49378ee20a3a38fc3af074e1c7c02f88ef0b82384c6aa854720ae42941dc878d0b251f1e85285928e3f23bc41b8f48872f0ec48fc405f91de20dc02f42df8862157202fc7c70bd20b7c3a787710e7a384c28e88db11aa166c45887b70bba131c32388e1223a1a0c02f842f06b202bc97642df8f8e23bc1cb82c70ee21cf42b4871f0c060e9c1d78adf148a020449b90a5157232ec20282de926f0ebc1d387711c26166c3e380550e7a2c0c73e842f015e1a823e3c8ef072e0d2c3b88e130c063cfc6bb83df2462041c2fb823f126e2b721cbc3af074e0e5c47787710e7a14744738603154229143e385f719922a1c55c439791de1dc439e8e130a3a166c47383a7075e180c5508f3f11a21f1c0b08ec10bee0e5c581465b8f02196c729457d8ca615f2477c771199e23ba486c6c922e923be1d787ff064e1cf446a9247073e2c2c1b3833513d91b7e32287b70f7623bc4c3467d9e7215d433e40a79352278405389c086cb384c486923085ab0d9414040cf8d621b7a022c549019d00e68e58489008a006c01c87810f060b520d5c759035526661eb8cc290971d644cc436586ca212a427c5f3109d045e2d0811681a30124068420187a246ca06fc20101bd1b7e06386de88f3110423c4971866e0ce4585495986362e42453c545046121562cd88548cd32d3c47a8b428b5f009c09387e480bf1b1c02f45938e92151c3b681611b9e0b6c12e853988d2132a230c26b1709113e2fb91ac81eb14e403a80f4887b373c344865680ab1a4433087710c0601543cd859280ab19843b8860300aa10f42c98ebd0b3619843a3877111a23cfc2d4876d02c20a3c571823b08ca23ec24a853280ab16bc21e85931d7a113c88780551c221ca44948578889f198421e90bf0e9e31443348e16887b19843b88603114e3af4330843d089e38442308f3e914f19843b886031d7a113c21e842f0cc2384475084618996195a1b8c79108c102461b88bd880ab024409680548cd3231c451866903d20c92450c6c31d8d164e2c985af8cc23d222c9c8a11d7a16bc45385928f431d1c2a385b702c2112c5718bb48b2719843b885930ea21e8455c85a3051d164e2a3876d0b6e058422585931a622ed2453c8a10d62380a2d7c69b0cc216bc45385e70cc2228453787510ee21cf446a90ab098e0ebc1d384c5160d229e75e86610b5e2284537873d089635ec55c872b0e6a443c3d8897107be32ea262cf17080a13122d7c5af1141205e2a385b7102d228633088a711421d4479f87a18eea231c45187a11c2522861d388a0926f11b44ac48a18cc2229c01f88a114e629f41ff89369143198475e88a70d3622843b9859b0e7a1474145c8e711361dc414586029143384c54d8a7d1142259a29acd0b0a6a2ac24b3c3d326151e8654d81e914f91d463a9875112cd0a2e3b884c705160f7c54c87a107564a6a145c1611b1a285453a834b051617dc5d78c8b22ba0f9466248a78cc21dc430188a70c9a42fc3588ebd0cc21a6c79b848b1e7a28a40b08c4d1f52043c0d64f3d914e3cf47a2c3af12b5229e33087710c0642fc75e847b0d36193435886611e8a229c56e4f459e7a3cfe468859f15713cf685f842f0cc23a864688ea11571380e2258e0308ca04d4092857895c71cd43978ae29e6f123c2324f2d88ca384486a4f238916443a78bc6c71c7939b62a385b70eda05848624565a54e47fc1c544eb8e7a1d3c7144461891639b2045c4610be2) (ReplayFast.packedGroup 6 0x3cd40dc86d91c220a941c4815d01920b9421a42a58a6e1eac03b8d1319a1082600f865f0ee2174c350802d10d6247423582090d8217ac29584390932136c1c88635042d0826016865f0ee21a8441b886b0266048c35b891d08d6099409b8113110a068422483df06061d3c15286f7041223d466e43038e960c0a224c3430d421dac41b8271110a219c1c591b9053e4732181c773054a167c1818cdf116e3372181c4310cce43f444a89d30d5a0c5c29f82de854b0a9445b8ab322390a961d78b4283430d0c3c086b5058e085c667868510dd00b655c802d1e7e068434a8ab9005a3cfc0d088d10a821d4c00f87710eea0824463847911461b042f5825b054a0c0c26384af0c8e36a435143038a561dac181918b089112be3b88775119a1f04468820908f2231c26384af12ce384a224c25b0a561dac181838d071605643428c1c86070f7c2c585f70c7e0b1c16091f0854b1cfc39c83350e6e132c45e846b0872191c21684ab098d096e04a84491f4d068646885410ea6007c3b8865f0d42174c1048479132617dc2c587c307be05347088388805b007c32f802d0d2a1dc40d087d904b6017a0d0c5e90b92237468382551579013624e848f14b100b600f85e90e921dc432f86a1009a374c0578a7500be179c217826521f9007e00f8695003e00b4435834306ce09c4152830307321db41a1836704e20994435804f0e961d54271812703ca06842968a8483431d3c22084a303420ebc1ff8a7289471bdc10484a283433a4449b83b1075e0682271c76d06860d9c138886b14c6161c3b0843da3020e3a1ccc5b30a8e0d0c1b3804f0e96138c73a861708d2441c3e991cb18f50c0e00f8695005a0d0c1b38265054a007c1cc827110d6013c21e852d0606146e0938a8486071dc42f28c51118e21842ec83430b0e090c28d858b07be0e24151830313e5146e0898e4513cd10f63b885e518a2231485588c7111e1d3c22082090ab2261c1638cff1a1244046574399803e1a5401682a50cbe0ecc3f4839706860d9c132839887670ebc2d3439987ae28ba152c02d06860d9c00f82a50d2a23c2152c01f0d2a00b448e886b026e22141a1836704ca044c3a782a51e8a1dd437b88c7118a233c43090ab0df6391449086c3240a14d468042a5805a21ac09b88850e9e0d0c1b382650226197c7a286f7054a0b1c17283b31c220e621d9d181076645da152c3af05490ece3a78f4507e614ec70b4399871206644b2402d8ee2180c00f802d008e331434a80470d7614b43b8828f11a216a43a7839917823844645439982c2041c11187bf0bee359415ece11181d023e0b088dd2256182c26591810cad011e0b085b71b9e023c21e8473069a132c40b8805008d023e2c9878d234d00b600f86950ee200b466284b90756007c375836f15720a3c46887510a821dd446388c5119e218489486fb130217f485686210c3e1604499806f01ba420428d402d803e1a543b885cd003e0af489d844522d214b40168c690e561ce4282808f093200dc1c68ab9051e1d441ef85a30eea3ca446242bd87320af402f43998b9a04c44938a590a7e123c1cc81b0857b0af42e682db225614fc1ccc14d0ee22ae4147802f0b461f0a15ec65f1851007e32f87710d42007c1cc83b3057925464ba8616876720dc138827710d61d541d983430e96232c3b584a50f7a159618b85648fc71d543e98617177a3772252c83704e209dc4358755068611c466d8a630b0e29e43b08e590bee0f7c58543b388e21dac2d98547144204ac2ca910702ce25d48e5860f093210ec87f4399873220dc15e4399803e197c3b886a10ed60af43a5834304e221ac1cc85e50bb212940938be5053e426c340800905ee1cec29f8f030ee217942ec82f702260d0c3a5876b0cbe368424c85130ee2179462888cf0df6231c430855b1462279c1d9896b141912961a1874b0ed6161c66d8cad02121a0400482f70e750e6615e801f04ca1fa41cb83af0b4e0f5c46142bd9e92007e32f87710d420af485284710b8205847a68e57003e153c2a69127181e2e2414e8399094a07e424b807308921262252c83719890e6689590ff0c1d0af61cc88370cbe1dc43f1825b0d820af404b83ab0ee22ae414788d10ea6377c3ba42bd857a0eac3b88ab9051e23443a98775118e21847a98e130bfa259c1af9335156200fa15ecab90ea6129212dc6c10d421dac2e6913b0bde011422291690e7225446d2825b057a0b146568c4d1dee460c24b808f08de03223f1c3990cbe1dc4350805f110a33143ecc76b0b9a04c44938a590be21ce4247844d046606c412d82c3057a34ba22bc3df140d0e6632f87710d421f8c3b58cbf0fb221ac0898271110a09941cc8439131a1e0c1d482bf0b76125c22b498d9e8a230c29dc98d11ea14ea3eccf450d821dc41328ab9051e23443a987d90a821dd42638cc3012e29aa661c8c3058e179a65fc65f0ee21a843f1913b026e04d461447e38ee2330c66287ad05d621ac0918277110a0d0c3a583990d6e11ac2fa8799197e1f8c667c76b195a0e2c345815d24e533163b88479051e09244684cc39d0a1dc41328ab9051e1d4c3ec85a31186131c3ba88c7111e0b1c33384750bcd322e50a865707be132c0558e8122f53136061815d1c5e0e3a257c6c7095d3076902802a91370d2c22e47f58fea11a400f467d9136))) (q (ReplayFast.packedGroup 6 0x11dc3ce83ad07462dec4f0447788ee0e9422e8b0288ef11744dc40e18e720d341a783bb08ee03840a0479d875a0e8c4e0477389fe26ca3b0c761075a0e8c4ee4761936a0e9457f43c38d3e099441b83c313ca0e941d68265106e2b7c39f86970ea32c0c36482208e3f468c05ec0bd1796378c5f240bd871a0e2c84980bc81b71c7c06d4723935e10c44d840db927a036c749471f856a0aac15c8e9a87870f0c4d3826b13811c0636585608def1ad437b87af04ca0bc403f81e311b21c0237bc823248e1c0236cca6d17362a1c5e246cf869e35b2344d18f09b91a0645888e7098519f628e88e71162130c1d284ff184d063e0c782de8c6b1cfc76046218eb217fc692460b91aa17740f446058e7e26422e4c88f0cf916e639f8e7d188a16b639f90fd11b60d843db91331bdd0d7e1ec835f17b62f3c5e28be10d922a722d3c73f1d82304a2cfc34b069e2554255894b109d165e13680a28b071b2471f457d9106239c6d745598b3a13fa2a7c6450e3d14ee446888f215622c426145378936250229acd391a6a36ba03cc5410d9e01e2285c7570d9213cc45a8e2889871b2426144ff8eb217f4552902a89c30f4c62544c394c24ba2260cc3724f63082257c15d12990ade65b8e7081cf17bc07382b6893b238487e8e7d007e09b45eb4493986e30b48808c0488eb39f4622446f869621ca221c47521f90f0e13691ce85c709b411a829300b50a2e445805a841309b402d41f982c205dc0fc829d181d016e39f8d68803f016c1a1801f0cbe0d9c0dcc86b0253013c907410387620ebc77d405b80b63d2203accad02062f9202dc129003e197c8d4801f02520824145805b0f6216f40dc85eb11a21cfc17186b90a62264c48985430bee08fc863849b09c1016e0dc828b025216f40b0823b09fe23ec0d780430a5601d43fa805b01910b8e1458129074e0ebc5838969054a1292145c771051e007c094820911a216a41e141b98cbe007c094820902c21db43b8828108f23314468805f0b7a08ec21884ff11f606bc2cb80410086044c090874f1bfe3d5415287f500ea0a2c37380c903720dec81390b31cbd082640c90f91c16082402f412982520b8c221846f110a007c39f83af1486124c2cd84f3106e099487e842f09aa299424e859f03fa2ba224ec3af03fa2b9a249c01f05c622141d78a431c2511be3a788851e8a007c22dc3af1486385a221c2e31c2a04a2171c2e31e7e007c1e1c3af159e384a171c129003e0b8c1e185cd227631a4222804524ca463c34a844287871dc432f86a1025217348b4872b12a60d342228ab90cbe17bc3b8829d195a0e2c249830b02ba125c24c846f08b60fdc495877107860a3a221c0bb0a5e340a171d1a10253007c0948443110a017c132874f05c6130c30380a30c8a1a541d784ae85c7017c132874f0e7e197c24e86071bf622c427990fd030e0ebc5728a65063e427c17184c1165e167c59644c38cbe1bdc461894f1e6a29a224ec05f04ca197c26188c2888704a43b88ab908f228a446841298252110c094801f0cbe0744140805e83ef4a6c01f41d18bd208ec09881f7093904a6742801f0cbe0a0400f805f026217c452c80ff08761134706854b03a204a400044fd8d820ba46d344c9906e09c4435804f1af910e63c0857c858310e425582e905823b32259c54f130912be5398b32894b0e9c1d78b028927251c52e83ee886b03cc1e28e110156195a1e2ce1114290d960048c0e84271704083808f10b2043c3e88e1105e2285410883c4841333246e7850b0b6e39b491c8213142a002447d416594b203fc22682c505f100b63c08582803f08243b8802d003e197c1b280770d2a05920b3c7ab0d7620dc138886b0e9622444ec85b1122a17a444f8e191a322aac3fd8003237647220b2c3650412197c3b8801f005a01dc2dc8471106e09c41a1874b04ee232c3b6886b0eaa35f43e98617094a059430287bd0d0e060c26484b30fc64a4424940778eda20dc138827706861d2c35086bb0f5614dc188838f071605940b380771afa289466d4365886a1a5421a8209106e09c413b886b005a007c6be83650882128c0c187bc89471dac1a1874b19b6161c0848cad071a1a143448681237a3b721b2c01f041220dc13882771afa10d43b5802d0e9e0994435834306ca049c3de8be50d0a085c25185ad0f3a0ec41d786470d8e229c4d942178f021ad410b886e86cb1dac08983430e96336c2c38109195a0e3414f86850d121a041ef8edd0f061e243c6853b23e20d9221ac209005a20dc138826510d61dc400f865f0d421aec3d585371cd20c4421a83430bda049c4fd8be486230c447078706886b0e5c1eb8771143a028c322897c84133d24016c01f0cbe00b41048303906e1fac4784209805a007c32f8209054b16f40b0817708e21c8c8938c0f210a3d345c4829d0c0a1f4c06480731c5908263b880470b7a05843b686a1011e1eac29b8f5500be016c083825b216e08fc3fa8995019100b61048695003e00b4104865f1256174c41b888510d60d0c48e82a5060610e426a43038e9e1aec1328123026e044c3a584af086a0c0c27e89d3223913f62e985371ba60f246fe84cc895f1d3c2ac443587be14dc3d58265026e044c1818e51111a42ac5d087a30d8617dc3838d71199613f2181c3af0cd10a9629b87ab0d7620dc43581230266) (q (ReplayFast.packedGroup 6 0xcac0238c2d0bf2182480545858076007c2a78563051e3c4427490a10b9a1cfc02d8db70226145c65484788a9f00ec301453b8d2a311229bc3d9041112a639f90fd1b6e10bc5fb8f0c864b308439f851d064a22c4217824d1e1911762fd820085170a2c87e443d92362864217849b19c50d5e24d90c683ef111448d89550a2614da01dc767029e00ea053c3430e3e21ac05e8271106d0246219910d067500ee01d87670e8a029c048834310d6221448e8e85106e0d5c0fb85d7226e1e243f084250d2e20dc48e802910d6044c4428343158603840ae91830932144c13284a9087a352c6948ac90c8a15041eb870b223a33941608d4e887b1cfc22e8b57087a2b12254cd0908ba34321abc7670f4e1a4c89b819d01c107de3a2803b014e024448e83430ece0d5c89b8789084a20dc742886b110a1f840fb802902261cfc34b8ac301c2460c24c8513095209745a68abb087a34da254c73f1682346c557843d86420f5c6db43578bae029a0fbc837123a00a443581131d0a22141a187670ce22b0c070815d0c8a099422e81f704ba2afc1eb8635223a337c1608d3a84bb2494203835683ef099455980a281c30d0c21e881a81231a7c34b809101c230c41d18b5681c3038457f822f186903861d1846116b502463b3803b014e175c34f8697226e1e44070825d0122154c39f865f03ee310c19083c3184e084c0478e11086a33b46068bff0a2e20fa0fbc7670076029c2eb869f0d2e44dc3c881f701c1109e21885ac84bb02440fb85530cbe08bc12e8213011e384421a8ced1822300c31a425d8e7e09741e1c59d0a7507de1d180918aa61cfc32f81f716062da41e9851d0b5a0244458842f0862084c047824d166507de39f81f7160e1a0436488330a3907de2a9865f07a618d42308b3703ee2d44109808f086907de1e987570a82153a070c767014e175c89b87890d2e1a7c01d873f07860e8c0708c1b1886164c1908c270bfa1d641188a7d07fe408c0b281f684631a5c34f8d25246607dc1f282c717fd03861e1869f046208bc07042318ece029c34f85d7226e0f0c01d83a30f121a5c2c982310bfa08bc61542318c8a1d9c2eb91370f261a5c15484270d2e1a7c4b38c031c564684163853f182200fc0fb8230884f1d5c39f8e7d246610bc1ef8e11140e0ee21e1c767014e175c89b87890d2e1a7c39f8427160e2bec58186810b260f0c28e44278ece029c2eb91370f121a5c34f873f084e164c5a2842b1681109e34b869f00761cfc21384a916d209b42fe83d309e648cc48083e516ce0b1c59244a98d3e1a5c213803b07a61d7434b869f0e7e17f430284a916520b1c5b68d2489530f4c6a444278e7e2d342158b5084bb0e8c61540e18746307a053c0a7007603843b3886b106e09c413b83430e8a1a5c05e85bf1eb21d5427186170f122eec213841f04ba441c4ba803709310e961d68a110e02284a053c69f13ca12a4053822f0d2e0e9229dc4ff07fe32d2117c7570d921b7c45986f1056a25ba053c69701c212a457d8761135216ac117869f13ca029c3ab86c917cd12a61d1869f13ca118434b80a688c31cfc215c3d30a150c965d287151081038601d876701c20d0c4358eb50052172c21d91370f262b62070c7670d3e172c89b89e50f261a5c070832507460e943ab86c908ba1b7c15a8f40874b0eb44f043258b961d9c89b879301c21a5c3c4869f0e8a0c9451b85471be2113421d847b1b060984015432593ca1d8439f83c30a3a0e94473842b064a2bf2215c5a51f2e26e21e1c3d315fa2c0c20583ff0bfa1b5a1d2c67d0ee50c961d289b284db1d5c3ac8b4c83fb0f2c1e98af6814f26e41d28b028077029c34b869f0cbe00ec0fe8259906e21ac099920e83fb09b429d873f09e6028c3228259074607f4621425983fa2da2048cb57169a15645a0403b80761d9c05385d70d3e0cac34b865f04b20d0c4428837234a21ac132838f242a02443e7845d14cd02466fd88b111ce0f0c15d8dd10121096612c842b09f63b6444d8324885737ec45888e707860e8c5c2868117010f0e57884c315dd096639f825908c21b24340851d0952161201dc767014e175c89b87930f121a7c34b873f1d0a164c01d826d0a7610ac1e1453b959e3b645bd83248787028c1718645160509b639f826904b209b43a8403b8ece1a7c742869707860d2c01d858907a60e8c6fd88e70a762baa2c4cb8508ba2e0229dcae915e23e5c577403b8d2e1cfc32f803b04b2118436487570a763c4c21788d30f6217ec69244619c022e021e1c4fb1bf6239c1e1846107462baa230c3c307462ba4407928487872e145c0890916e9096612c846115e10966134826d160d029e1e182590d2e1d9c34f80a706860cac32f871f0b7e3d643c481f510d620dc09c819f1dea0e2c1c783df0b121e741d6861d16ae0e4c5ad461d8e7e18745788b690bf60f548ee461d8c3a0e4c577479d8cbe27343ce8a2b0726289a3cec3d50e7e18745fa8a388c3b0f546fd831f07aa20ec4588411213e187430d90428e3f0d0c23b871f06d6455c0b5cbe5230237d41c680c302d511de1a1883710d604e4093819f17c9029e34b873f08ee1e741d683a307aa43ec0534477959e11dc1d28dd1160511de6e889b884b31d9c32f85cb0d3e44dc3c487930d2e11dc1a1886b106e04fc746819f04b23b2223bc9e501c2) (ReplayFast.packedGroup 6 0x3c442b19125065613a4804807d138a08242ab823480fb46840e8405b8a9e005c03e801f0076078495d80fb138a109c23c85eb0d82016c85084550446046c39f85ad0ad210bc38d80d480b714ac08d803b003e1cfc2d6805b0ad210bc135871b141601fc23081e316d6088c20382a50c7e2eac2fb931481f701f400b85e90a9e174c00f803b25761cfc7058bab11b623543ac87b70d06131c07d805b052643f207dc03b003e1cfc0f0826b058e2a1c595407d803e00ec00b854f0ba644940f092bb00fa17a417140d583c601fc06a407d938a046c1044017807609340f8828f002e153c00f81f9025a0d2c03e876d21f233b46bb83a918420c3c16384c7056a11e42fd80fa856b149450c862b0a0e1022042c6470e7e0ce203ec73f185a0b1c263807d0786308203ec1310c8e17f43ac82b5081a0ffc04292850b36239c03e888f15a90ad639f84ff10aa2102096c1f9007609340f8854f003e1cfc60283cb056a43e409684c70c8e0ce647088d5085e0ce4786412d8076007c12681f90a9e0ad487c8c21180a0f2c0f88017025a169c29d42b5803e00ec1268c050796124c6fd88e683f300ec00f824d161207c4147854f0e7e2a0c95d822d03f20d2c1a68d7707be0b1c263911d0a3a0ad46a2434d851e1cfc61687590bfa2354919912d069907e601d828f003e0934541822d25762c2439f8c0507ca07e4263911d056a3c820fcc01f00760a3c1268c05150607e41508c20864b3c3434a85b885430f942fd8baf037a1c4a0fcc781003e00ec147824d0f8e30141f292bb0e7e07e2126c1f100760a3c00b854f049a0a84263832506960d6c855912d06b22eac3b68ced1aee0ea418783df0bf61e8c38890dd0936128423c852514310d6e39f888d1ca20d7446a4359869642ac8969285069b0f7c8b383c8864b00ec2638647003e1cfc1e98325175643e44e285ad084e23542178479067317743514325803e00ec1e9828f0e7e1d641d18b2b07ca077a150c1f1058e093401d81f1002e153c00f83d3054243e40968479084e2712096c0970be604b41858e94825b05846c68a15069a0d3c2cf8e11109e1b5409684f4854300ec147801f17560e8c59582a10672239c41789ec849b00ec00b81f10d760a3c00f873f25760784126834b058e131c88e856904ca0d8438d89991e4e08b40db807f07920bc41ef8315188d093601d801f25761cfc12684c7223a15a413583590f0e110a126c01f007607c419292bb0e7e15a4126805a864b0a3c0f092bb0e7e09ac1b08b2b045a0f9437b83151e4107c601d801f03e22c245c38f1104d20c64145c73f217507e698b8c2c83e3153c00b803b051e07e400f85631e220a2c00086af007637ec05188e70c861c540f88bab19da1a5470841f18e7e147c36981f119990a868808b2a851700ec00f8f11003e00ec892873f0a6e15a4126c35b0f0e11720fcc01f0076158c78880170a9e447426386af051e37ec473911d098e1cfc28f80a30b0a1b4c321870f0e2a0a2c3cf81f18d860dec24d90dc808f49943f940178a9e00ec00f804703e2312c61b82a1002e308400f803b1612153c39f822f07863114616816103f2170409680730361005e00b803b003e30dc62590f9079a30b400f803b189630dc41086f311721bec126840d0bf2188a126c01f0076093200bc01f007620846258c370e7e30141e584391b6e12a428b826518260c9400b80f309820c0471792a70cad10e61e58821189630dc39f8db7079b145c8d08c128543007c01d81f1104230dc023854f15064aec1e68c05069610e4610822d0076007c39f83c318fa30b441d82a11aed10e601d801f257609361268c4a879b00ec00f81f1186e2a0c11688210e7e0f9479041f1808e153c21c81f107a60e8c1e6803b003e2d1c01d801f21420a3c39f87ad08c20f0c2d68b6b175610c40b08479219a05da1e6c3d30076007c850824d8e7e135a0f8c03b051e10e4023801f03e242841e683a307a637ec4418b4700b643f41268557085e10c4111847917ee189222ec3a3088727b459543cd87a64284132826b168e09342d68dd7086211e20f8c0470872153c01d801f07a60a3c22190f9175604c42f890a10e7e099428f86d30bf245cc0db81f10446375c89f851708f1093639f8b4716560f3431985690b5a22c43bf842f08622ce412689230ef110e6023803b003e428422e843925760b1c90684c6887300ec00f81e1257610e222ec03b051e007c85092bb008e1cfc22e84d78f060a3c3d6881d0a3a11e445884d7058e131a145c5b70515117601d801f25761cfc28e88e70746153c01d801f165611848808b6b214a2eaa21cc73f0a3e1b4c2798627087209ac925805b0e2a046c687845d196510e65ae8b47175e2caa100cacb15822b6c3cf86b51142426208ec2011979011e01d801f0cbe0a04023843918962c245c3831b04d215441958e09023a1a822c4c2690e7e061e27981871dcd154601d801f08722c245c3826918961cfc5419229112d10e6023803b003e197c14085631e220cac27490a11c121a842c2811d8ed6007c01d8f11051e153c39f911d1bf6028c87e8db7098e22c4321842f0a26145c37884790d861acc60a8703178210e408e81f90aa24304494458580b627141d1811b14ad068e91481a2808f00ec00f865f0502153c2c28c4b161230dc5c3831b04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f403887e9106e21ac09c811300ba01dc3b68017068600ec3a5801f0e7e197c03f86a1033e0e2c1ef809b037204b405a878322d645f4194928700b502d632f880d216a14fc8c481e081372dac5b783d51c09017600b8071007217b401d874b0cbe0172038c01700fa0d0c32f807109c607d2038c09b002e00e403e803b003e01c40b3883704ca02d2038c039013601f44ec85b11902151c72985e9002e1db41a1865f106e1f6c1418ef5033e08943c4838b1d6245f48c78070813701f43b68039002e0d0c32f809b03ea1d2c729812b0a8e32040f2409b8cb6138a03ec0390076005c3a5801f0cbe01f43f48837014e0994393809b016a0b4c85a807f022e06e40f080d5025b0eb450b411796de2d1c59c80d587aa1be204dc65f002e01f401c85ed00761d2c02e407d8072035403e803b003e005c08983430e961cfc04d883704ca09c405e8727016a1aec85a889f007a045c0dc81e11ca246243138d0509e5045e0bb812c816b02146b08117080206e204dc0170cbe04a441b407d8f02035401c8017068600ec3a5801f0cbe01f435a883704ca09dc13880bd0e5238440f590b5113e161c5318f35071211641ef917d0616472c04d83f9018a12c41bd86c303e2078437a850d016a166c8708a1683e324dc5b541eb802e20dc708826500720d0c01d801f0cbe021408b81eb0b0e0e241ef83ad139d07ae13882771af901f601c8017068600ec32f807d03e9045e2bd8b6a80fb1d2c2f4805d9b8a1a82026cb53022e2d1a01cc0170e960474435883704ee09c40268755007224740b08d911dde23c423983171706364a01cc0390d2a005c08e883704e209dc435804d0eaa1db4132834300761d2c00f805d09c6049c0f2807d03724474728888d21560eb41ff8a2d224228ea03ecb6b0e022dba02ec017023a20dc138886b0732013602686950071013600b811d106e099443581130076007c0268885026e01f4163805d1ca2223444a90ab0df61c0429a8d4c80fb099403e405d9a4234f412e8d50809b005c08e883704e209dc132886b022600e41a1803b003e02f4393805d0bca03ec0f581f103c2013416390e10749013602683ad13f907c63a585f30dfa146a0f5c01f0076005c435811301f617942ec8837068609dc1328243122e298c0f882c72446384417482bb092a472c24780bb12ba466c25b81e10bb6103c0f541f1803e00ec03ecaa300f9017600b811d106e00ec00f87e900ba05dc1d683d7134905de1eb8a5680bb01741328177223a0b1c5b7405d954601740bbc26502ed07861d68a0880ff01fc57941d9979e2f1412e8bb882af20dc4358139241d046e01d80170686007c32f80af02ae07d41328e251876447408d41b9875a28fa0abc0170686197c0ab81f482ef028c32283ad1475055e132803b003e389400b8343223a028c32186451be21e046ae412d9ba22daa026c0a30e2a1914026411d802e197c0dc883681f72d745a3825d16a501fe1d689d480bb39dc5ae826d1dd62d4c48f8b2a8073005c01d865f00ba01fc01c883710d6013c07d83430e9621ac0938837009e1db45dd854d03ca09c42b2919081f7197c907408596e20eb4520407f82c246a448e88370a9a05dc478403980ba005c01c886b106e09c403f8399094501fe41b827110d60e64271403980ba005c1a1803b003e197c274832b01aa46440579157009e336c0cf86b7187621c448188ff00720a6a02ec017068600ec00f865f00ba22143f4886b0bb21794089812d00fe2eec35080750c120f9c3428217212239bc36380fa80ff221423b876b0d41017601d80170f5a0d0c3a5801f00ba21ac41b826504ee09c404e876b02ae048c09b86b700fe1e0c1d485bb0c220bac17482bf22223b342fa407f807a0f9c39f8aa3010a44746fd88d50146239c896870f040201fc5d7811c82af027400b805d10d60d0c01d874b003e01d40ab878308263ad42514157954620dc138826510d6044c39f84a30d0a24d410b911d056d04b66a98d2304ba34fa08dca3f01f70eb45b7405d8076005c1a1874b003e197c274832b015e0a0c8ab809d0ed6017406a8137234a32b48c1829b21e2202206ac86b002d01763b5865f22ae00ec00f80170686090c5f28009033e0a7c025804f1b4601741c291b7133e28b44d2822d03b1017600b83430ed6090c01d801f071a01741f386a8815f20dc00b40758ed601d204ec03b2321021665e8ed509fe32e203fcab5040e32ca03ec73f0146236c38a86452266347469a855a80b70274144404d989e316468e403f9d4e06d200bc0170a9e00ec00f805b161201f47aa8c4b045e31141528c2d0eb201fc06a8479009a3084786803f07960ffc60282c7098e1fe4798403f8e7e23540428841248e00fc38b82c713da301203fcb091eaa312c5c38f110b1101f601d801f00b6005c95d807d0a9e01fc61083250ba61a5462287570c8a264c2fb873f108248cc21783df078a135203fc73f015e10bc34a847480fb00ec00f92bb00b62a0c58480170a9e1cfc625822f188a0a94616854519762a1c2ff83df180a11bc0ab405b8076007c00b805b0a9e01f403f89c501aa11e41e9842681ab174c11d86c1012e1de4295825b03060484500802b058a082a03fcf55214208ec8d090f916e611e40b28bab036e131c2ff85e280fb00ec00f80170a9e3d542e9865f0502) (q (ReplayFast.packedGroup 6 0x17344e384790a2e043401786ab13f104362528bd2815f046c72e409f8fa213da006c00d0c2101f6301869d002101e629c87d280a71d1c39a872f0c9e014a038c6bf1e59014e3b684cb13c600aa020c6bf0ca209cc23240138e6a3cec17c4011800a0044799869f187d004600f800500223ccc4ef8c3f1c6a1e4c8d387910d2e084a008c0051e6600440028c3e8023001402e847f11de004400b855900e900463b3800513be175c89b87930d2e01f400f8e111252004416191f300250046002860908fe073c020874314f600445fe81bd1bd9010600280710d2e0174477801f1a5a17ec4c883a3046100fe3b686ce80770f2c1e98c04803f001401d8053003e055c799401f803e001401d869b1e65007e01d8ab90ea600147998053003e174c01f80790bda1e6c11d88d11e7e15046b78775022623140da81af225201040a690d31a3e160203cc03b007e014c00f87b1157201e479f8e1280f31ec40028f3300aa174c39e85e904de112c8f185c708ae32ea01fc053003e174c01d811b000a3ccc2958c1700f21a445008f3f094a17dc96a403b807e00ec00f809f1e363c443018f550b7a058413f823b21f213a472e88fb035e2f444e280430a86044c09085790a3e1ab42ae842f08ca2fbc299409f807e00ec00f80531c363c445d6809f03a22f444e286911c363d542a085ff0c42431c3618f0f1ac1027e00f80531c3600fc01d8bad1e22027c5e889c50a8214ac1be8b050bee0d5a04fc5ed0262114470f405382ce007a01fc03b0d2200ec34d803b0e8e007c0b3813902c21db4571810d0b7a386c2af80af065613a472e805308f2027c01f808111f606bc6ce804312da052209cc01f0076059c70d81830d36157c05787b1065613a472e818f0a26305c23c923d010204e20c7c0af09d20cac355855f0f62305c23c80810ba618fc01f85f71dda366c55241838076007c0b38e1b0d360cac2748e5d182e027e05782230abe1ec404f84790102366c28e851f172219e40f183610d0231120b3c1a90c05045e1a784b28077007c00289df1c3630fa01acab51722335a00fc01f0076180c0028f3302ae045c1478ab90b461d4c3ba8e1307b200d20abc5c100a609fc02a401f8076001461f869b0076007c3018005187e055c5e8805308f23c4414784e9065e39720abc76d214a0432029c4470d221af43a3876d02c21704571827f08c9007e01d8005187e1a6c01d8157000a30fc34889c517a23c441478053003e0f0c6164157807602bc72e832b09d2001461f8f11051e180c3cd85cd00f2157c23c803f0102145c09ccd9b1b6d00fe932809f007d026e46a90ab1792358485f8265217501e62e6914f0b9a09544a9401f8d56026c28f88d50da242ac00f8d5f1a4634fc7b380790bfa33343398ec2803f13cc3e08139178a007c69c413993222f6c133818680a72dc45a98b6b00a62c2201ac4fb1dae0d2c01a411d932214747b3857c82370e9c9764117875e2e7a086c7a10b6e09fa037d1d700dd03560258d7e818334e465c8ba71a7902d63058d58815f44945c3409b87b20d7c5dc403b800a026c01d869d013b1a7c03e409b800a1a7423f403b8d3a001401d8017000a0cf403883a30d2e14743408c3880e3001404d403b807602243c48005013601c41d186970b2630e402e86c91f2e446488d409b96021d0c215869716bd01f69a48c3c80ef1b2470e911a80b717f402d4075a57a3062038ca5316fd017661283a31695016e30f892d1e71014e3a1899080771a7400289de80731d0c580401f8636142200bc7410e863062002c0170cbe00e40028303003e1a5401d80170072001400f811d110a21ac09b891d106e1dac1a1874b00a61e0c18b83a90fc2109415f85d3065a12648c1836480a7197c48e88370caa0d0c02985d308d6333c14f8009095e0fe422440538caa1dac1a1874b0f0210940d0401f802e001444280390076007c0578265023a21ac089813700ea027401e805b00a601743238d050e161c0467a405b8d761eac138886b110a0d0c2f5829505e614c403889fb062248ac1c5805b06264a1a03ac86b026e2474132888509fa0b1c551805c80e31eac298863d0d72082a02ed0fd014619148b7405b868634bc07040539a4235746788cf6800b00e400b83430e96197c02d876b000a014c435868702ae2eec2a6893108e60c5c440805d053e0e2c189868a80bb1e242f68ef30979014e002805b0072005c1a1805310d620dc13b82710eaa13242c38e6a80a7046c002c05b0ed600e400b803b003e197c02980050fd220dc4358127027211dc1328271022600ac01e805d0372060c03b812c80bb26fc5a98b6f168e168417081831671001602d876b002e0d0c01d801f00ba21ac03a8837053e002403e8587071a01c43c1825123e2344c14b800502fa288a038c01706861dac435883704ee01c403a407d802e017441b82770686016c4358075053a35f401c405d802e0d0c32f805d03e901de0c781e0809b26fc0268a5680e31d2c5c7405d80b6005c1a1865f10d620dc03a813f033d014e02d876b0072005c1a1874b0cbe1e04329810d0e760a7c14e8053106e21ac2f684770182085c16386dd05d208f44a284bc80a7016c3c080170e960d0c3b58653021a0a7401c805d00a621aa02ec74b0f02194c39d82f90a9604fc43f8ece80b700e400b803b0cbe) (ReplayFast.packedGroup 6 0x35f41d9845a806b00ec34d803b011e19ac008803b008200f4274832b009a3894047894900ea09f413a82650226026c3368107016a00d42cd804109d20cac7128275068601cc3708d6105a238ec31080c080e7010419589490e9613a408680f504fa09d409185791db60994708842300e60fcc16580c9065a12b424c8e4f03360382039c4e91c4a02740718072821b1eb42fa860907ce38e43cc40359c4a363c55a8bb9006a3c146cd4107808213a4712807f016a04b4071c7412175026e274832b1c4a04dc6be844b00fe026c30483e71c6d02f652d8e12809b01d4008808f007609d4089803d00820d0c22380bd009a041c60b8edb0d363d140718e1107e60b4416584ab240a125c7188688820f1d3c22386bd04ca044c02083430b0e1a6c0838b05141614ac2828489231e126405c859b1bea1dd41c488c707be1ed44308e450f924a848fa41078bca040e3ba88c710c2040a026c0bd007601d4008808f04ca044c01e8041009a305c34d832b1c4a13a40ec860907ce38dc85d404d8082099434d8e2500fe0214026812d0e82061a05ec03b0d7a01d4008808f04fa09d401e8343026e35f42f780bd0d361eb44fd40e3929e1bba05acb4716e22dac3a0850a814f0ebc3a7873d1c2e147453288b111ce130c540897a813b2ad466b8ba917723c1418c8b911b3e0ca46cd407397721d0436c4071929e01c425384eb12f901c64a78a1c808309e441b403d8d3a00ee0088005007601c4039804110d6044c03c805d075e021c5698d33007a0f5c2ff809d05e60b1c67790c91ab1027699980cb19810106039803b000a01d4089805d075e0014008803b00e601d4089805d00e201e43d5804112fe021c3a58ad31aae0c640478265172233bc2f588010169023e41b801080f3001403c83af1a66345c12e8d4680f32d2c5aa825d167d01d6435801080e70044742802e80e300ec350405d96962d9447a8b3e80832bb41d78bd480771a7c008802f1c360014742876706861d2c01d886b123a044c41b802901c206748c191370f12109420f84990a26010451e82a300ba0e2a020c011005e1d9c01d883701c2057470d891d0e960d0c435819d226e1e242129183083e1264409851312761e4c6f28113000a3a1442682ed008201761ef8d2d155a1e8c473886112c615ac5684041955a1aa201dc259005f0014009801f8fbe2d941d68a3480270d0c3b380a710d604ac0b588368023001400f8011005e386c02e87470ba6004c11d8f55015e1a44086803b0eae01c40b088fb008201cc768403b802200bc70d800500ba004c3cd807d0242150400f87590aaa3d540578bd1047604340718075023a00ea03ac6c91e7e0a9c61190ac80e3386c3cd8bd1047615542e9866d091e038c02a898f00760b0c20c4013805e00442e9801f000a386c02e86bf0e8e1a44009816100e201d448a804108ca041c5e6827b046e08fc39987f508d901d634d86bf0896111c03a8d42802700440178e1b00f2048404e808f0025038e3648583089e3492009c011005e386c00f800500ba004c03e8541013a02bc08680e3023b11e416385ff0db6131a071cbd10bce142a009c041002635ea04ec011005e386c002869b00b9023e008802f1c36001402e844b1a86007c008802f1c3601e4002805d0d7e01d6071866d00e901e6008802f1c360484008802f1c36001402e85d3003e271c03e85410d362c1424d85ff015e043479c88e710ea177a038c72915c501767998c3e805f059c008c01100ba05843b6801f005e1afc3a386910b822b8c038804108ca2f3413d807880e31704348816108f60af472b405b92a21262008c0110d2200ba008c05d005e004434e879b0d360a3c090810d023a02bc038805b07be00bc34e805d00221e6c03e811d02420a3c00f8a7f035501c600f802f0262010404e869d051e0174008879b0d3602bc5e8811d021a1afc038827b02721c841c4815d02b2023c23c8ef10a2e05341ff9054811f00ac1608a8512aa131c289808e827300bc00f8131002201c413d8041013a1a74147805d0f361a6c0578bd1023a043409086bf1c220e240ae81590056016c04b85f314fe0b044aa8ef70576131c24d82bf03fa3662098c02f0d3a0a3c02e80110f361a6c057811d02610276017869d051e0174008879b0d3602bc08e810d0242007c245805b88f2145c02d408f89361b14324833a80eb02fc178405d8c061a74017c011003e001402e8f3308fe277c61f85c30d3e1a5c04e802f011e1d5c3648435078a04e41ef851708410176002805d1e661a5c61f405d8022007c0028f3308fe277c02e802f187e02743648f970bfa239c47588ed10c21f0437d914d0272468403a859d1286260209ccb310746302a017cb5f074630e2008c0110d3600ba090cab9175900be00f80110d7e00bc00d80250ca209cc02086910d3a3cdc791844b088e121c1478603015e052423c81b10a2e05847088138805f0044348802e80fb23444e2402f80fa007c00886bf0e8e00bc3b68161179a170457187390e660d3c72b8593090a3ea40d8402f80221a74090811d005d053628b8332823b0a3c1d59001175900be008869d021a02bc3648121005e42b408e413980aa16645d689c50abe4754584411d97a20a3c5d692bb023904c634e810d088e11e428b82a700b62eb2090c07d00221a74057828f003e))) (q (ReplayFast.packedGroup 6 0x321c10f9139022606a40c981ab04c603ec24a8fc683571a4479a4193835218041fa80e9064e04b45fd8415068a0fdc6d1804f04aa144464387cd0f062f1c405876f032624ec09c8f350d6221ea0d4c60107ea03a41938bfb082a1f3434b880b032604e40a2c69d1e6904e60a28b6c825b18041fa80e9064e1f346d1804f068a2fec1ef8309239603d40388807140a0aec4d581390d2e26f440589b90d9204b209cc2650d2626e434c89b71dbe04e44dd41a18d2e26e2096d02906f23e72074c10d0d3e03a4096810d17f60f7c1848697101606840cf81a30d924ba47ff88eb0f82103c37841a396060e5458b41a183360e8c0d086c9021a0e6c34b8bec83430ac4418419f85622c1a0cdc195060a4892074c12d17f603a20cad029055e4112096c30b0259064e822840f1ffd04b61fd86e3042206cc5028a1b0259063e0028c6f07362cf20a2c6c90d8e2d9a0a0c4dd01ee4992084c145028204241dc4189874600141cd89d68123191c04b8dbf0a2602420c1c3cb086202f20bfc00513fd05ee1ca8afa82df089c4d1415f82be3be20b5cee9194a0ba42d7416182c22daa0b3c75b07da077a0b2c5fb1e5622846924161800a2cd2098c0050c61047e5b18b551696047c6b3816f16c1047e47686fb11d223245b18b4b0eb22d5408f8a5102622a9c5b2411f91da1bec47387b30bfa0f5c08f8dcb045a26dc2ce8623167e144c28b8b310d8244ec22285ef022629c2098cb6316aa2d2c2fe8161166249542d2859d136e2cfc0b2813082c32d545a5816b167e16740b3816116c614b421e41678bfa059c42f90ab02df44041638b2282d746844db85a503ed059e2a0859d130223f4089842f0ef22554111849b22c105862fe80970d822d846558d67167e239c47685410b3a218437d8dac81631d64363866280bb017405841118e6a1cdc08840178e7e005a00dc01b152d05760d192291505056608982232171055e364875b2156163497483750cfd054609b8bf90b9d053639f831f07aa44149198db71076186c20841498a8a17fc41c414384f2198209cc6cb126d04c65988b6116c62a7c5aa412d93ae0e6c4d4411d800a1ffa086c0050455042e57e83951621041e1f28b2a81c7038c081c17301eb00144e840e3844605cc0028195031203d48e5804302f2038c7a140f582fa00140b980b701d603d407187e681eb05cc002817d032a06247c088031e85038e2df80cf82de05b405b881e80eb00142e2404b80961ae42968bd90d36483a025c04b019e1a6c140920f009e007412a8075059e031c2588e4d173901d602580cf0d3601d2025c69b05021d2c907804b009e17b442b8dc507c231d2070d01b05663aaa067c00118e9032639f88e109e610bc33786a281830f7485d40bd8e7e1ff42b487170f0e27b205ac6472162210c43b40a7819e376204ec447217e193434d86910d7a0c346b580bb0a42124426e804b0fa9026e3a084f2811f0f2c2794085a4da06f46f0407f84d22c72001c3f5000501e623887690e1901d679a828080e73b2c7bc85751ee5016e061805a80e30544674406182fe05ea02ece7b00c1016e05b833080a70bbc195404d832618e46658ce88083031c910403f848e030c017403d8f520a5201dc73f0e822cfa017c0ef066100a617c83e2803f140c37340118a1e0a32006c73f093900262f88f4a800b00441a1800d000a007c398878306d200a4348800880533644777829f053a344c76d84731b29007e0028691001a00441a1874b000a24c401d8009809a00160068011171a0044006800510d601043b68343003e20dc02780090d360cac0144009a39600248e3838a80530a6c202840f03fe0a5c8aa8288803f0044002800d011e21ac027827500a613b2002c00d002200140148789106e23c47ac801e80530034008802f158600a401dc91d235100be0028011003e00343b68f5910d620dc0278f1b06861d2c3be802f007600fc1c78143241e2eec138854d08d2107c30b91072396016a01dc837009e37d412980c3018e1d543078616805f1db43a5854704ae0e62006c00d0d2a00ba006c02f0d2200f40088075024600bc09986b7026e044c3b5834300ba247401d8079001a32b41c5819d1bca11ac667868b058e0fc4372400d802200f403a8137022600ec03c8123005e017448e8029106e1dac1a1874b053e002403884af08d60cb424c841d001901c609b81130ba601e202ec011007a01d409b8113110a00bc3b58343000a25fc01d808700ba01c41c583df075e32ec6994071a34a0042026c0050d2e007a01ec005003e00ee34b802e806b3b8c642402f805e004401a88850fd200ec1d783b11d6500ee41b8885068621ac093816b0e9a044c3f48102805f004401a8885005e1a6c0088035110a20dc1a1886b024e05ac3b3802f008201fc3f483d5010a02d409683ad0e823954110403580761a6c01d808f0cd600ec0088075008200d4039874f0e7a044c22d8607007a147447383af14ca1314334403d802200ec020832b011e01344a4803d00ea099413a827d006a01cc038874f02463b6c2bc841908b63d1407a859b1c22108c04d83f31fe20b2c920832d07ee12642568391154218fa04dc607014d01c639e8113068611041cb80711c22042c1ef91150cee02f447a8bc325422efa039c011006a1d3c01d8041011e01d413e8275026e) (q (ReplayFast.packedGroup 6 0x2d140778b371d820f2c1eb8b2922922952077c69f0d2e2da478d8b5b07d203bc473912081df0dbc34f819f0eca0e744de8151168a1a745b1910515e203bc63e8a5481df3d643c99149121e04bc04b8e4a81db0fa400a8925044620d473b40eb8d9a370a074c28f01d21a5c61840e9851e1a7c61a800517d23adc47487bb0d3a30bc4868afe81cb03940028b13072a2bfa072c00507360e8c5f440af87da0c7203fc0af06aa01fc5b840d98f860ddc2c540d3800a034a06bcf13111a42ac75b40d398a60e6c59040cd847603d2060c3b907de15241668804817b172c2e680f4815310c43228f130b92077204cc5eb22f10256365875f086e2b5a048c7832221023e327846480ff0e6c032407b8e8e192a03bc74b0e8a0432034c6c70be61b040484065800a040c4fb8bf300ca325c5d88b99163a01a41a29139121e31e454a874107ba2e6434d8691194601dc0b04069800a2ec458e806906d20d9c4878133026e048c132827518f21d0454a8b99156e31b44ac869b194501a619a800518ba2ec45cc89a107ea01a43178c790e82076a034c005163a2ec45cc831918da01a463c88ad11f22a5413289490102367c5c84069800a2ec45cc8335079e1d0446a924713d901960028bf3163a040c4fb8069173201ec54a806518ba0c9c13282c70ade3282032c00500f62a541e8873f00fe328c190806518da1b0442d8c79054200fc0478db7191e10bc48085130bd603dc2728ca1012a12ac162851080cb001419083d10e7e36dc28b8c8f00ca021463c407f800a01ec54a83d10e7e01fc63688d5248e021463c813706d20cd45454085886200fa03fc3b7000a0fd44d0807b152a1d2c42d8c790542323c04290b480f704bc4878da30692213c002812f1b463174507826518da0f2c0c180bd18f210bc0764069800a2c744fb807b194601fc54a812f1b4631741e7806880ff0c6c03f873f0181020e0978a0f047617b45be884480f700144fb807b152a0f74002807f0146191434a816080f70b64025c04b141d01a618d807f051501664978f2523f5015600283ad161d014e00283ad161900fe39f90fd0a3e210413286ad1d8900de3b880f4806721f402a400f9802026465880e6801706244d44007801e002c18480070fde392480e80371d5a014c0df807b032e40bc01f803280a7003c00387ef001600dc75683091fba0644019812f024e03d44d589f300a6262a01bc00f000e1fbc0058309072205a47ee898b01c626ac097803380160c2400780070fde00cc756839102d201644c58a4712720b9c710403380160c2400780070fde4074019902f00f627ca019c00f000e1fbc089800b06120c540198223037e21244c58f811f662934523849f0822440c41d87cb0f6639040f1403380d2002c184800f000e1fbc80e83551fba00cc04180370ee227241c181b310a23882041ceff00b60cac0a582d91c42020a01bc007001e1fbc0058355061240747ee80331dfe39043e58571006e262c1da40378fde002c77f88511c4200dc041917105b21f5c40a4033a456039480682d9055a00ca03dc0d705ea06fc4248f8101523eca02cc00b01d100fe09781ef01ea0164195803f13061ea4177852280b31bfc6dd4053900605b48b8805a800f002c18480fb001e002c18480530722001c80e82ab1bb64032003c0eb075e0c244d084070d2e3f341918485000e3fbc33d8ffe80a70eb4007800b06122f1c066840713d2048c09681bf025e101c09682f70232016403d8e9f0572014c803407b85ee0aac1598e9900a720ac382885900a6183202cc407025a03bc02c82ab05663a64745922b000e034c7394059880e04b4077839b075a409474f8fab1ed6036402c807b0406127c8f6800708be40a2069c20300f60e6c1d682fb05663afc7438eb909de03f406984de825b3f341598e8e819b40741598eac806f002c1c189a11c41003e1938da3009e003c32e82e51dbe1a6c195400f9b460c9c027800b24820d143c18309178e00dc817901506ea0bec09689f307d60e440df8ceb041a3a947bb8181001e0364066903f02ea3bf2096c00b0612368c07dc2bb01d30e444f94037801649040db8da302260d141848037055e10144f9840f0816391c0df8ceb13163d44523403780160c24202901c80170c241ef860107ea03a41938da3068a044c3e6812d02e644e44878037057606940b480fb0706057c33884850d22021c31885c500160abc2078fcc801740547bb903706f2002c63c83d70e1248ca0afc0fb0c020fd4074832706121f3401b82bb1b4604b41a2890f009e2fec0af869b0c6217140b08193032a3b7c37441938d963b7c74e415f97f6202c0cd839b075e32743648ca281f70fd40748da30612180419387cd006e0aec09681a517f61a5c34f880b03361a5c6d18123068a243c193804f07360efc0af80fb0682064c4ad8c9e83270c843648add1fa903ee1a2890f0736057c1df9139064e099407d8279058e324c64c822f193d057e54986c9151d03ee07d8c6b18ee2a245cb40fb86421b247198b9312b2319a01bc0e907ea368c0968345121e180407d8037043606640af923e81f703a41fa8da3025a0d14487913902260c9c027860117f60fdc20a8255043e144464381930d3e1a6c6b886310b8a03ea0c9c60107ea03a4193812d17f610540d9834507ee368c02782550a22) (ReplayFast.packedGroup 6 0xd63f78618805f047402580050e9e1dc413187810b8a03d401a874b19aa283c487817f07ea1ce4396834900be166c0ba85a90ef600bc03a88e70f4617dc4b9858f00d611a40288bbb1892038457540758ee203d400285c5141e0994447866680bf012c0bf874f1b5600be3b880f5000a171448783470692098c3c0842f0862054c359802f0a5a241a025c0050b8a302400285c50ee203d487c8173051e048407f85a318a2233c37d88c52252231c43a8ac70bfa162c17f874f0a7e03643e1857f09f245cc10280751b6100d63a7803505b21dc400280f50b8a05cc87c88ad051e04842fe85a318a22b1c2c588c7118a233c17f887522521bec6d882050a8a45cc49980dd0b02036406f4035800a00d407e87710b8a0b6432f80f50e9e012c70b805f19aa243c507812f065605fc1fa877b05aa0c7c73c405f8ee20a3c904807c80971dc43d685c505b20f6402584fb09062de412485a916ee31442018725049500d62e282d90d2a00d408e804b8ee203d466a8be2806b1dc407a85c505b2012c3b8828f00fa12942d48886805f17cc359901109ca024c54d4003805e000c07a402f805e000c2d980050a8e1d947ac8793090211ec386402f800628dc3c98f5901e900663828ef08007000c51b879304be151c436810c800710ec0018019058a159c2a382db0b6600ac0ad81af0876151c16d881900060064162802b02b6159c2f486b521f216cc08791c3058e00bc1bd8615029900be8768fb50221006621d8ba3058a000e00c843b0a8e0b6c01780350586000a01ac1370fc9000e87c8819006a00bc00c844b085e151c00180050e9209842f3805f0eca1da41e38161015a059201ac0ab006a394c87c88190032151c16d910b0bd2000c3a4837102ad02ae2d985471c0e00d63b2810c805f10ec2a38a3308762e8c00c80ab087643e42d987970ace05640ad80351cfe00ba01ac79711560b5c05c84d8805f056c2a382db21f220642d98429057e058c0f382f1035e093c0174019815610ec225842f0a8e0b6c87c85b3103200143a48265024a10a48dc825505d60b946d281831cb22af4119816300321e4c3a6876504c600d40a6c47b053100d60b085f70c1e49a428087071ac200d432287ed08c50496001843b0a8e0b6c2d98749024a095c015880502b605340d84125a1f216cc0b3815b024a1fdc7da81cd0532083423e81ac82cf1d9421d854705b600ac138810c82cb325c6a38167198102ae2d9800508f62e24055883d02c902ae21d85b308f62e24055843b1b4902ae2a382db000a2224055830b07fa0b0c679802a830709540154165a30e0fda001c819000a1e0c3c0878d146e204400141599a821134015415784c222720a6c47d091a0f6a000c2c3000101a63228514804b0fbc02180688033009400c91230a3104ee0ab87f080731cfc01c41098bd217ac76941038d6e0042079c3ad073627d2076c5470e19035e28b8b2e815319142cb407581ba037a034c10907dd00de50280db0015004e09d879304bd002e0af801300d220dc4d58037015205644db800b0e7e01d44dd8647019215a40008787213a26b203ac01300d220dc4d58037136a02a403a80ef02b226dc07989a70eb60fa40a64069806e26d40548159136e004c005873f04ca44746fd89bb11ce1acc28f80a30da6190c38785fb02ca24fc4d587e9136100de03a80ef006e02a40ac89b7002626ec8f480690f0a269a01bc0a900261e043598983006d02a603a80ef02b226dc4d780370152040c0d040a9801605644db8723015a068203ac69f006d004e03a8013137d01d605489ab0eb6002c0ac89b70d3e1a5c03a80ef137209943f886c9064e42ac5ca4075801605644db873f0d2e01d2054c00b02b226dc39f88370d2e099403ac7951371004e0ac8075136d002e00989b100160f5c60489968027004c01bc037137d004e0ac89b707ae0f541e58997134e26b434f80ef002601a406b40138aa60f541e589ad0f06004c4d985bf0d3e03bc05489b5134e05644db87231dca10cc06bc2c7137502a64d3800b02b226dc3d48697007a456c4dc872301ae26aa009c3cb135a1e0c1ea89a707ae265c2a9800b0e9605644db8013135e1c8c0c1888311ce03b44da869705a626e405480ee81db17f42ce8956802715cc1e589ad0f060f544d383d7132e002c0ac803d136a03b44d58767106e004c781886a8307223c6ff81fb0ccd002e1e9800a82b31a7407a41038dd6040c4d9818302b226d20c1c6eb09723b944e186eb020626cc21781819ac61e4c7ac41598f52097a081c0ef00cf15142ff91fd1e72239c447887500ce3c4a077c01502062c1a00ac005163606040028b1b01fa2dc40578b5b0bae03bc5a88015168a302489c83bd14a900561f48015124a056471340af800a2c6c057839f16e106061ce89bc815f001458d83e9073a26f405785d516523c6c5a8831d036e040c5838345248233a46e387c5092a37f20bac005212d057e002899a82a7001454c414b8be20dfa096c005176d049e0028382823700146fc41198236312a07bc40702a502be07b8a55037a001458d8f1b015e2d42081c005056103de08189bd073a03da081c5ed0476040c07e8b7082071ea478d80fa81fb001484a40fb8baa386c4bb8f0b0c7503de0028b1a81df1a7434f8b630e7e1d941b7819f073a26f434b815116d2)))) (q (q (ReplayFast.packedGroup 6 0x66c15f82c70002037c0b58ee924822a140e1852481bf0b1c00082bf03a2037c3158d7906a6379c00e8a850782242a0e8c0970d8214b473041cf812e17cc360816b1dd20b0c6d3802a839b1b24077405780ae04c20e4c6c702cd071e0aa9099030d05263ac8148831300f40c440298d3a00a2075c4a10bfe03aa0ded1db01e906e628b8910835b00140ba41ab858e02820d4c03d029d06861368e28815303645748b4b01522bf20cdc2c701420f7c34d81310336067e34a816083371b2c3ab8f18826b00f402940a1807a0282013c0270269045e013811681c3009c070405f804e017a03fc02700fd0196013806482c3009c0b04107804e041a0cac02709c10576013815c82ef009c0bb4193804e3a5a0c8c0271c49063601384e88313009c1da4187804e34fa0c1c0271a5505fe0138cd682eb009c636416f804e33820b3c02719f105960138ce682c7009c52b415f804e2aa20acc0271595055e0138b5c82ab009c6a94153804e328a0a7c0271655050e0138b38827f009c5a9413d804e2e1a08ec02715e502be0138b08814f009c58e40a1804e2dba041c027158101b60138a9480a7009c5a3403f804e2ad2019c0271a4500be0138be10d8e2f7a013c771021a014c041800504c600bc3b881310066099401e873d1486009c34d80af112e020c01e800500d9009e0028263005e1dc4098803300a61e0435880f5004e262409b803f0d361eb42fa8024804f00143b880f5005e04c4131803304fa09d40418053024e368c1fa803d0fde02840138510814309d413e8ab70142073c167885903a9014e041800504c600bc3b88131006603d401e81d30f3605fc08e84f1025e335402980270d36029c24d81d710d217b40e34083805e1dc40988143021900be3b88083000a03d401782630b8a174c08e82c7025e23ca045c43f0115020e002877101ea1714017811d0cbe020a09acca319422a7c636408b88a6022a03bc0d916962cbc31a8b3a805b01dc01640f980ee24ea073c0770d49034603b84ce819301dc6e940c180ee2032030c07705a5016603b840280a301dc1d0404780ee42d2022c0770c2100de03b80f8806301dc8df402580ee1e6200dc03d1e8e002a007c0470d2e006c023869f0b9600946c38005088a206405c8059117e04f48a385490d3a00c46e0800e806324e401885fb07ea090c01b89e9031a105c11485a51ff900de12186191fbe144c0b780c912f100c61fa824301a63aec0188fdf133a05bc73b82a912f100c64ed803100c206f40718fa2804b011c45f801b027a02e42e585ef1032182416487a90a56090200dc01b008e451c395814e8037011c00d844511a603f200dc0470b96451c2a4853f0d3e22fc34e8005088a17bc40c801b026a370434b80250182369465580e700a20112012c5e7004a03a401e80ef16022c0c3028afc804b179c01e8971072a09b458b8fe91629006e02385cb088a370403b8047117e451c398872b0e6a272c027854b0b96006c06885ef088a009412180051032016434f856d0d2e38448738036808f03d489d81370219003e09f85ef126a0b34161800e808b1734022844514b217bc40c80471801054601e87ee81bb037456b414d807a0e7400540638d6e1a1c0314125868a049204cc0770131015e218805705bd049648780f4824300f4077411794be3482088c7c5248103fe452835081fb00f40af40f3807a002a018c5fb006103865f982911611037e620862a81bb23ac3e0915081b300f45a640c98bf647f205ec2431409027628790ea810b02143c582710a21021613b8df280eb2fec87740698c021f3201ec39b074600f41d7806480a7198413e8143024e139c487403f8956027201ec005007e014c01f80bd000a1a7c06c80050d3e00fc042869d192a1a5c64d80bd017200f40348b9718c619143ab80dd190601d454980c91776196464f4075800a1a7c01f869d192a1a5c64d80bd0c8a01d41b38265014501d605e869f007e001401e8c8d017231dc1a282a118b500f601f8005017a1a7c34b8c9b010a1a7464a852b038205543938a93007a01d45cb40dd800a02e463b8541191a09742ce81130afa336445e4085817a021405c869d007e001434b869f192a326c6358c770c6a03661e583d718b645245494085807e0014029c69f01e500fe05e8005010a00fc02989eb01721a5c62f8c670e8208bc3648c6504422ec45c5403f8d3a001405e80dd01721a5c06c803f1922037c285403f800a037434b80bd017203641178c73007e1c9c3968765121e31fc6b983c319121ea414a8b9304d2061a01fc0dd0d2e00141178321017a02e463980d90bae070489b8c890f221e4c06f803f0fe236dc217912d0a26136c24d8f2a810b1a7404280dd8d2e0374002822f075a27ba06ec005075a27c2042c005017a1a7405c869701b2037c28e80dd0a16021464840df8d2e02f400280df229235cc11783d71519037e34b83cb000a31541178c5681bb00143408c7281b31cfc3a08c70817b0e8c002811d17e61a5c5f6869f17e208bc34e8bea8173054409b8898815b1d041e140ab86161054413409385d6483a031c1c5022d00a6014813f0256024c2a483870f1500a6225806304fa09d405e80288127112c040c86d01e901f63a0856880d30f54034407587ba01a202fcc13150602045c340518d3e0722025c003031d) (q (ReplayFast.packedGroup 6 0x17c42f485ef00061e5c89b872b0032159c2478f09036a029404f402180021e4c89b872b0e5a00840148018804300043c9869d004203f40948522804300043c991370e5a0082014c56700430da407e401d800202e42f887b10e7e1e4c04488d5225a197c00180a904da15142ff8cbb0bc20f7c3f781b707920cd47f481a280330ee42e3894707c6471400e80210002009c26987930f2e000c89b8767092a00641788c290172090c4978022804f1a74000402180020ee43c985c707c6471400e8021226e1a7401380b91851009e000869d0ece1cb4001860904861f7409580270932238c8f786010396371c01e80350035009e497848500472814079402180020ee44a391c507c61e4c00191b10046459442981ed016e02ec010402380021a7c1dc8793236247141f1800310ba0c04912805b008202fc010c4990166148c0008003140602249a1401d8002000c00e83bb0f2646c422683e30086013c024885d0d3e0c0441580411a050006010800102190086010810c800330240004021800203d401e9139029e041c0008003027e032c0b1400980121e3a009c5cd0a920be440291e68013030c8a24001800201fc08d81350012049c000810d0042004c01e83d70e820a1c08e40218e820f5c2b48787007a019484e814e801300140198027079600f40118052800304341aa803d00ca014c3a08001023a0f540048143013601f431387870a3e1ab4010814f064e368c13281130d36015a010c3d5067d002601e8001023a014c3a0835500ca03d40048021029e1a6c0978a0f108a20b40db8c32801300f4000811d07aa014c3a0835500ca049c28e888311ce23dc0a7800905e604b47548daf02ad000601e805306aa0194000814f0796008e03e8787067d003610a820d0365000600282c70142004c0e880010262051c365819e800300bc009819b021a0d1401481b703a204c416380a100021e0c0bb803107ae0fa404a803702be0c740b08db50192128401180d1001a042425a9048805f00a40db801300021e0c023802f006200de1eb83e902b20c744828023000600fa018c3d700d900be00981d102621cfc16380a111aa17740f4819e8053012c009c2c70025008e1eb8082802701fc0508001000a004c363817707ae0374036401380fe0744098920d014100361eb803f0862057a004c02100120484004800d00461d040094023800604d2009c18d0322058427987c1007a0734378400d821a1e0c1a2800d070201ea006c009000604c4043800d0142064427981210f8247dc08e802f22a1002634d8009001b3cd40864009821a0c9c05080090d1a04c40c882848013064400181610d360284043860a8007002434d80030d2a0022001c00d004616cc6dc800303220034011813102c21914420800d0a8e10bc0404009801a002453786a10012004c2d9800d000a151c03c8d5b021900262a380050012004c2d98079026e008e006810c80130034350800d02c2004c08985b30006003c00285470052112c0048f4b1d4e05743cb80230e8620940188265176a023c328880501e900c61b1803d066e029a011c15d00460464057813d01c2017c18d8db70612365a009c00d01ea16cc6c0878d001a151c6c4844d1b16394c002847b0d422a445ee8769180e056c018860e801b00340094031818e00c4081400d84be01843c98a37087610bc3c4805900061a743b2805105021a7c19585471c561ec40028697006e123c06d8ba3059a0034031cb01072a2c52030c793146e1e2402c80030d3a1d9402882810d3e0cac2a38e2b0f62001434b803708f6123c06d841b007203bc3f785f711aa42ac3d2914b0d922c5a028c7650b6a001402840598b6a00143b280b900260146076847b0301008e01180e8806700840d44027807a029a011c1b902310086092810c8003000401980210a7e06f2010c0330002000c01181c3036e1e0c03081d102620b1c05086470042009c454866f0da623ac858816f0162059a010c2c3057e1b0404b80990042022c8714033804606dc3c1800100c2074409882c70142191c019810d039e009c45488a30da622c4858817f02ce072437840338142150c019811706a2228c458915100a5008e00080cd0045009e3538e430391008e00085ed03e6009c17483670219000616380010046012e0cd81d48047074409880a10c8e074c01180010e7e1e0c0aa81670bf6128443181610096054c1a582c31126361445481950da63ba40e3806301cd012e0b384a10bf6074409886470e7e1d6c0258719066a43741e486d307be23b46de40238dd6016400081d102620b1c05086c70046059425080eb09a2060c45280030f6e44cc0c9818f245a349c132811321960432011c0a10d8e074409886470bf62a7c472802305fa05d2013c345021900060008027038a06dc3d68051021a052c0e8813102ca064c0c78543016a06aa02cc7ad00b1012e0b384a1107205242a18187000600ca013c10d000a00040db82c701be17ec050802710ca239c43a8f2f22e6012c0b54001836e00040eb8165035a0fa4482831d02d5075e0d581d10262191c02588790cde390a025c4a1194e29dc78f804b03050756920810c83a7016400087ac83a335d4086417f82ce0c840a1416b82de000c0bf40df8be6025c7748ca505862a14290852f19f60fdc0e184151215000602885f30f4e) (ReplayFast.packedGroup 6 0x443008e31004609540158101241e011409c82d920963abc7809053097e1992008c0010d2e1a7c193800d007a00943e68011248249c401586e10272119a008c0011b46002400785bf17f602aa007c0010b7e0d143b28169090a0082004c001007a0034004860117f60fd46d1801f003a1a7c00380150a7a003c024814d2292480c008401f800200241fa8da3068a0c9c00680750c0200f42eb80290016011c471802f1d11005600483f51b460c9c300803d003a0054005804711c6281200ac001007a002434f80ef001a0fd46d18007003a0c9c027806904ca01d45fd860101721a5c8a481231016007c12281b3090a005434e802c802b1cfc00a402d96962cfc2ce8b54802b00f40168015058e256c5218033063e01cc46b80d7169100b672887b701fd007e00080090d2e003405c83f5007a0c9c13280c30056230409c8bb1023e158400ac03d169e2d640568b428013000401e8025001a002401680310d3e00542eb801f0d3a00d406180c5043a083c02d86e70c321bb45898b5516ae103409d4035801205c440a8df6803f1254000802d0d3e00c42eb8009006e48fc061801f036a04cc0068c61164e00f401280350f16481409c802f20bd00de000802d0bae00240068199041e03c478482450692243a01ac001005a1a74006869f0bae00c400488bb248248fc0da80c318c204cc00f920f010a48148e040318d2e0002016c009007a0094005892f008600c2008c4950365002600080090d2e01aa004c001007a00d400580250012014c00080110446002401e8035001602e4012800d0b3601240d78113025e1a7c34b801500a22d5c36480f7060e3e12008c001001a00f401a800b01720094008802d009200da016c001004a00d401e800b01720024016804b16760134029c5d71f0101360128f150b36155c0d8848f1ef9012e0008025006a00f400580b9001200440168da31b92389c58f83cb109500b60008011001200947ae803d006a002c05c800d025e069c0878859000e43ac0248f83000217f434f8697002a1b9c01680d88023000400480251eba3da401e8035001600345898373002204bc08788590d3e1a5c00a86e716ae00b63648f6e802300040068b49001602e40c785410eb600946e48f6906d21cb439b802d0bee027487587b91ede004433a8b5680130024000803d006a002c05c8025001a0d54111804b06f201342cd81af022604bc34f8697002a01445ab86c901ee0c1c810404d809a0002028c051124a14a2028c22d1495012e01e8b1116260624587882900de2492004c00d007a0094004804b00020024026c03d006a002c2eb898a80130004004803d006a002c05c8025001a01247328001001a00f401a800b017201241bc8025021e21648758e5b0aee1a7c34b80150dce0364364902080932c44589859d161d0026000803d006a002c012800d025e283c48782650e721ccc39680490b3644dc89581af0362123c34e86970f4e08e424280150182047c04288df001201741c980d88093003401e80250092012e01b8b1280930034012803d06f21824017901e806b00f4012800d02e6006c01a817d030a0e7401bc95f162100d60b98025006a038c7ae83911baa0db201ac025001a05cc01e81971a2a2584314802d805e3e0a015c14500010096002815100021a741f480010d2e3cd434f832704ca00f409c8b190ac22c52011c0011b460c9c12a9241020a013c01583450f061ddc07c400d80021ea401a800500460f7c2e8869d226e1c9c39680252482368c0828255009e35f4015809313060244531804d099a12540064025800a0544011c0010046009424a848f090a1a740e0872d121e1d8c39487270e56175405c80351e3600f401d802d006e0da40d28639009217dc38e808500ee10b42a28356806f00ec521804a805b00043d48295011a17ac6c38141050603542838bb3096d009601e800100461a740e087630baa02e40028f1b007600942f580530366007402840258002008c34e803700ae07043b18f1b0a0a1cb439385d5017200d43d480fb004a016414a8369005a01dc0cc925d00b9016600087a9006a008c0e080250d3e005405c869d0076147441d8f1b01f6088c3b180051b9a00ca02bc00100461a740e087630e9a175405c80351e361ea401e805700b20096396890f0e4e290c175802480b3000401d87a900b20b7431b4059807614ac0254057800200f4011869f002a02e434e803b03821d8c39485d5000a3c6c3cb805326862c9c0d980c519a2007418685130e3a04e471f405380021cb41b485eb017200ec3b185d5000a18b402680518e3a012e65d8076806f000400283f50046070401a869d2286013c39387a9006e024c0124037800200141fa914317f618040e0872d0baa013424a80aa8047000400280351e3600dc48c83f50c02368c47185d1008e008a024c0010ba20d1400287a9009a1902023c34500e100de0028001006a3c6c0798037008700fc06784bb031500de4978036807f398c6ea8178806f174400381970722399a01ac0010f521744291403395de0454570403182da24bc1a4836a805f17fc2fd8b48804316442ca8cc7004100a60ce8218804342a46e3401d9b4605a41a28d11037e22ec088401980021e4c8d8869d0042006400080b90f26022401e801d00c50066000802101721e4c044869f0d3a))) (q (ReplayFast.packedGroup 4 0x42016c03d00c500ae36486f1116222bc6fd90ab159a287a014d05d080a4112012c1390342008e1e983d71489000634f8000804303ec000401fa2e2000200ecd870001006e2eb8000802b1ea40004013807a001408540118a162c5a006c03d000a0032007c01319f900360bd8b0e80173c6c00040098eae1d6406c4007800a0004006803d0012000c00780070016170c8b880ef0022063c0698741079600545aa868f0a162d5a00ac001001a00f4008800f01a60f2c0048b13000e002c2e1917101de04ec34b8b568023000401e8009000e002c2e19171001e009434e8697002204bc001803d007603bc524850b000600ec58b875b03bd0046000803d0d2e1a74007836d04ca00445af8b2507961fc405192471e0d00460008025007a0024003800b0b8645c4077869d06da0994001800f00760e4c5918b1507960452003c001001e0fd40048003007a009400681730022006c2d58007149e090c2df8fdc800f000400485bf000200340b9801b0012000c00885ab001e0fd401280071b660db43c98847007d003e0008009000600f40068da30b7e001c00791490016006c2d58011873a0152007c001001216fc1a28da3007a003400780110016086405e4011800200246d1800f0d2e1a7c34e8f59064e013c1a287830eca00f401281730246) (q (ReplayFast.packedGroup 3 0x23ac3e086f1001a102c302400b800e00c4006803d01de000c0098027005a00e400585eb0022019c57c400b800e03f400a8031001a00f407786c90006002c0138039004208dc00786130c6d003e003803d01fa005400180210476008c2898e3e801b00f40d1400b800e03f4005800d00320b0c007400d800e2fec00080410062002c16386e1007a04e401480030026009c01c80ef01fa00342ce80e5002a149c0dd802500222bd200bc03d15f20e54586400b807a1fbc00381fd007a001c0018013004e00e465d4003800a007c00580070062009c01e80ef0006005c01e802d00222c0c015840b0a15004601e839507a6) (ReplayFast.packedGroup 2 0x4003801b01f90006018800b0006001c0008005001e009c004803d002600340168acf01de00e40088067002d0046364801d0bee3492007c0050002002c0018007007a004c00680e5159e03bc01386050059002e0028001000e00c40068003002600f407786c9004e00b400580e5199a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40414 : (runProg 6 (evenMask 217) (s40414,get4 s40414 0) p40414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h46 h54 h63 h64 h84 h85 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40414 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7487,(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4850,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1608 32),Z5336,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z6336,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩⟩,⟨⟨Z267,Z3758,Z7827,Z267⟩,⟨(R Z912 u84 84),Z4949,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1851 100),Z5477,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2643 116),Z6751,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u1 Z404 1),Z4042,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5082 u84 84),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u71 Z2012 71),Z5757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2921 116),Z7008,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u28 Z554 28),Z4655,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1378,Z5203,Z1378,Z1378⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7261,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3560,Z7604,(R u65 Z26 65)⟩,⟨Z754,Z4873,Z754,Z754⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6432,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),Z3801,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z964 u84 84),Z4976,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u45 Z1879 45),Z5504,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6815,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z467,(R Z4166 u84 84),Z467,Z467⟩,⟨(R u32 Z1200 32),(R Z5108 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2057 100),Z5784,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2951 121),Z7071,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z579,Z4747,Z579,Z579⟩,⟨(R u28 Z1403 28),Z5261,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7296,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7726,(R u65 Z62 65)⟩,⟨(R Z805 u96 96),Z4901,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1744,Z5408,Z1744,Z1744⟩,⟨Z2506,Z6576,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z329 71),Z3839,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1053 85),Z5027,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1937,Z5575,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z487,Z4297,Z487,Z487⟩,⟨Z1256,(R Z5152 u84 84),Z1256,Z1256⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7137,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z620,Z4768,Z620,Z620⟩,⟨(R (R Z1472 u21 21) u61 61),Z5281,(R (R Z1472 u21 21) u61 61),(R (R Z1472 u21 21) u61 61)⟩,⟨(R u100 Z2277 100),Z6176,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3335,Z7384,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,Z7798,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u65 Z854 65) 85),Z4927,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1788 u36 36),Z5455,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6672,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z361 71),Z3879,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1101 u21 21) u54 54),(R Z5058 u84 84),(R (R Z1101 u21 21) u54 54),(R (R Z1101 u21 21) u54 54)⟩,⟨Z1974,Z5723,Z1974,Z1974⟩,⟨(R Z2872 u127 127),Z6925,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z529,Z4407,Z529,Z529⟩,⟨(R u28 Z1302 28),(R Z5179 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2166,Z5869,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7197,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4794,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1554 32),Z5310,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6260,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3386,Z7460,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7518,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4857,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1614 32),Z5366,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6358,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨Z271,Z3762,Z7837,Z271⟩,⟨(R Z916 u84 84),Z4956,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1857 100),Z5489,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2649 116),Z6761,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4083,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5086 u84 84),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2933 57),Z7028,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4686,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),Z5208,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2228,Z6028,Z2228,Z2228⟩,⟨(R u126 Z3195 126),Z7266,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,Z7629,(R u65 Z33 65)⟩,⟨Z771,Z4885,Z771,Z771⟩,⟨(R u65 Z1703 65),Z5386,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z6500,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z971,Z5010,Z971,Z971⟩,⟨Z1900,Z5542,Z1900,Z1900⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6838,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z473,(R Z4178 u84 84),Z473,Z473⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5112 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 Z2062 100),Z5799,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2955 121),Z7078,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z587,(R Z4752 u84 84),Z587,Z587⟩,⟨(R u28 Z1408 28),Z5265,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2254,Z6092,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7306,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7770,(R u65 Z66 65)⟩,⟨(R Z810 u96 96),(R Z4907 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1751 100),Z5413,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2518 57),Z6588,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3860,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1060 85),Z5039,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨(R u63 Z2830 63),Z6901,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z491,Z4303,Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5158 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5843,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7151,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4775,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1496 u94 94),Z5293,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2281,Z6197,Z2281,Z2281⟩,⟨Z3353,Z7394,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7808,Z141⟩,⟨Z877,Z4933,Z877,Z877⟩,⟨(R u100 Z1793 100),Z5460,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2587 116),Z6708,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3883,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u85 Z1108 85),(R Z5064 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1981 7),Z5738,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z6929,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z540,Z4562,Z540,Z540⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5184 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2183,Z5930,Z2183,Z2183⟩,⟨(R u121 Z3058 121),Z7218,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,Z4799,Z683,Z683⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5320,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2386 126),Z6276,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,Z7558,(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4863,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5370,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2452 u127 127),Z6380,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z290,Z3778,Z7850,Z290⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5494,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6790,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z436,Z4107,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5093 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z5774,Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z7035,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4703,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1392 u92 92),Z5216,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨(R u126 Z3201 126),Z7274,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7702,(R u1 Z37 1)⟩,⟨Z780,Z4890,Z780,Z780⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨Z2498,Z6516,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z976,Z5017,Z976,Z976⟩,⟨(R (R Z1919 u69 69) u109 109),Z5547,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2803 126),Z6857,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z479,Z4275,Z479,Z479⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5142 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2070,Z5804,Z2070,Z2070⟩,⟨(R u121 Z2959 121),Z7087,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4758 u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5271,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2269,Z6112,Z2269,Z2269⟩,⟨Z3318,Z7349,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7781,(R u65 Z70 65)⟩,⟨(R u1 Z827 1),(R Z4915 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6628,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5044,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R u63 Z2842 63),Z6910,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z514,Z4342,Z514,Z514⟩,⟨(R u121 Z1279 121),(R Z5162 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u109 109),Z5848,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3020 57),Z7167,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4780,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u62 Z1510 62),Z5299,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2285 100),Z6216,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7435,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3722,Z7814,(R Z166 u36 36)⟩,⟨Z895,Z4938,Z895,Z895⟩,⟨(R u100 Z1799 100),Z5467,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2613,Z6726,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1128 u94 94),(R Z5070 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6938,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4575,Z545,Z545⟩,⟨(R u28 Z1342 28),(R Z5190 u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2188,Z5964,Z2188,Z2188⟩,⟨Z3071,Z7239,Z3071,Z3071⟩⟩,⟨⟨(R Z701 u94 94),Z4808,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1590,Z5324,Z1590,Z1590⟩,⟨(R u126 Z2393 126),Z6292,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7474,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7587,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4869,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6416,Z2461,Z2461⟩⟩,⟨⟨(R Z294 u69 69),Z3784,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z942,Z4970,Z942,Z942⟩,⟨(R u100 Z1866 100),Z5499,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2703 116),Z6802,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z456,(R Z4146 u84 84),Z456,Z456⟩,⟨(R u32 Z1193 32),(R Z5098 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2052 u36 36),Z5779,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z573,Z4735,Z573,Z573⟩,⟨(R u28 Z1398 28),Z5220,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7286,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7715,(R u1 Z41 1)⟩,⟨Z795,Z4895,Z795,Z795⟩,⟨(R u100 Z1739 100),Z5403,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2502,Z6524,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z321 71),Z3831,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z984 28),Z5023,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6874,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z483,Z4290,Z483,Z483⟩,⟨(R u57 Z1242 57),(R Z5146 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2074 100),Z5809,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2963 121),Z7094,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4763 u84 84),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1450,Z5275,Z1450,Z1450⟩,⟨(R u100 Z2273 100),Z6144,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3323,Z7376,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,Z7790,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z4921,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5427,Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6652,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5051,Z1076,Z1076⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2855,Z6919,Z2855,Z2855⟩⟩,⟨⟨Z522,Z4358,Z522,Z522⟩,⟨(R u28 Z1290 28),(R Z5174 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2157 u46 46),Z5858,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7185,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z657,Z4788,Z657,Z657⟩,⟨(R u62 Z1518 62),Z5304,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2291,Z6236,Z2291,Z2291⟩,⟨Z3380,Z7443,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,Z7822,(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,Z4945,Z908,Z908⟩,⟨(R u100 Z1846 100),Z5471,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2631,Z6739,Z2631,Z2631⟩⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5077 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2913,Z6956,Z2913,Z2913⟩⟩,⟨⟨(R u28 Z549 28),Z4602,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1349 28),Z5198,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨Z3103,Z7245,Z3103,Z3103⟩⟩,⟨⟨Z705,Z4821,Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),Z5331,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u45 Z2402 45),Z6316,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3447,Z7480,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7490,(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4852,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1609 32),Z5337,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6340,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩⟩,⟨⟨Z268,Z3759,Z7829,Z268⟩,⟨(R Z913 u84 84),Z4950,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5478,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2645 116),Z6755,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4058,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5083 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5758,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2922 116),Z7017,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z555,Z4659,Z555,Z555⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨Z2220,Z6012,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7262,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7615,(R u65 Z27 65)⟩,⟨Z758,Z4874,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6436,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3803,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z966 u84 84),Z4977,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u45 Z1885 45),Z5506,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2731,Z6832,Z2731,Z2731⟩⟩,⟨⟨Z469,(R Z4170 u84 84),Z469,Z469⟩,⟨Z1205,(R Z5109 u84 84),Z1205,Z1205⟩,⟨Z2058,Z5786,Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z7073,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z581,Z4748,Z581,Z581⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5262,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2248,Z6076,Z2248,Z2248⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7298,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7727,(R u65 Z63 65)⟩,⟨(R Z807 u96 96),(R Z4904 u84 84),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1746,Z5409,Z1746,Z1746⟩,⟨Z2507,Z6580,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1054 85),Z5036,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5577,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z6886,Z2825,Z2825⟩⟩,⟨⟨Z488,Z4298,Z488,Z488⟩,⟨(R u121 Z1265 121),(R Z5153 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5839,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7141,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z628,Z4769,Z628,Z628⟩,⟨(R u85 Z1484 85),Z5282,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2278,Z6180,Z2278,Z2278⟩,⟨Z3341,Z7388,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,Z7799,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u65 Z856 65) 85),Z4928,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1790 u36 36),Z5457,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6680,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3880,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1102 u54 54),(R Z5059 u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1975,Z5734,Z1975,Z1975⟩,⟨(R Z2873 u127 127),Z6926,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z532,Z4414,Z532,Z532⟩,⟨Z1313,(R Z5180 u84 84),Z1313,Z1313⟩,⟨Z2171,Z5886,Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z7198,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4795,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 Z1555 32),Z5313,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z6264,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3388,Z7462,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,Z7519,(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4859,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5367,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2449 u109 109),Z6360,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨Z287,Z3763,Z7839,Z287⟩,⟨Z917,Z4959,Z917,Z917⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5490,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2665,Z6775,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5088 u84 84),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2021 71),Z5770,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2935 57),Z7030,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4695,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),Z5211,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2232,Z6032,Z2232,Z2232⟩,⟨(R u126 Z3197 126),Z7267,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3585,Z7631,(R (R u65 Z34 65) u69 69)⟩,⟨Z773,Z4886,Z773,Z773⟩,⟨(R u65 Z1704 65),Z5387,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6508,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z310 7),Z3818,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z972 28),Z5014,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1903,Z5544,Z1903,Z1903⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6848,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z476,(R Z4182 u84 84),Z476,Z476⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5113 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u100 Z2067 100),Z5800,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),Z7079,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4753 u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1409 28),Z5266,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2255,Z6100,Z2255,Z2255⟩,⟨(R u126 Z3304 126),Z7328,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7775,(R u65 Z67 65)⟩,⟨Z811,(R Z4911 u84 84),Z811,Z811⟩,⟨(R u100 Z1752 100),Z5415,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u85 Z1064 85),Z5040,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1952,Z5582,Z1952,Z1952⟩,⟨(R u63 Z2836 63),Z6902,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z492,Z4306,Z492,Z492⟩,⟨(R u121 Z1274 121),(R Z5159 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7155,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4777,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5294,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u100 Z2282 100),Z6200,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3355,Z7414,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z162,Z3716,Z7809,Z162⟩,⟨Z879,Z4934,Z879,Z879⟩,⟨(R u100 Z1794 100),Z5461,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2599 116),Z6715,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3884,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 Z1109 85),(R Z5066 u84 84),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u7 Z1984 7),Z5739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z6931,Z2878,Z2878⟩⟩,⟨⟨Z541,Z4563,Z541,Z541⟩,⟨(R Z1339 u94 94),(R Z5185 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,Z5942,Z2185,Z2185⟩,⟨(R u121 Z3059 121),Z7223,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z685,Z4802,Z685,Z685⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5321,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 Z2388 126),Z6280,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7467,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,Z7579,(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4864,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z6392,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨Z291,Z3780,Z291,Z291⟩,⟨Z938,Z4963,Z938,Z938⟩,⟨(R u100 Z1862 100),Z5495,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2697 116),Z6793,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5095 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5775,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7038,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z564,Z4715,Z564,Z564⟩,⟨Z1393,Z5217,Z1393,Z1393⟩,⟨Z2238,Z6044,Z2238,Z2238⟩,⟨(R u126 Z3202 126),Z7278,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7704,(R u1 Z38 1)⟩,⟨Z785,Z4891,Z785,Z785⟩,⟨Z1732,Z5399,Z1732,Z1732⟩,⟨Z2499,Z6517,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z978 28),Z5018,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5549,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u126 Z2806 126),Z6858,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z480,Z4278,Z480,Z480⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5143 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2071,Z5805,Z2071,Z2071⟩,⟨(R u121 Z2960 121),Z7088,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4759 u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1414 28),Z5272,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2270 100),Z6120,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3319,Z7366,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7786,(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R Z4917 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5424,Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6632,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3868,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5045,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1959,Z5713,Z1959,Z1959⟩,⟨Z2848,Z6911,Z2848,Z2848⟩⟩,⟨⟨Z515,Z4350,Z515,Z515⟩,⟨(R u121 Z1280 121),(R Z5163 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7171,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,Z4781,Z652,Z652⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5300,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u100 Z2286 100),Z6220,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3375,Z7437,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3733,Z7816,(R u100 Z182 100)⟩,⟨Z897,Z4941,Z897,Z897⟩,⟨Z1805,Z5468,Z1805,Z1805⟩,⟨Z2625,Z6727,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z370 71),(R Z3978 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6940,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4579,Z546,Z546⟩,⟨(R u28 Z1343 28),Z5193,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u28 Z3081 28),Z7241,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z702 u94 94),Z4809,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1591,Z5325,Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z6296,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7475,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z7597,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4870,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5377,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6420,Z2463,Z2463⟩⟩,⟨⟨(R Z295 u69 69),Z3786,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z943,Z4973,Z943,Z943⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6807,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z459,(R Z4150 u84 84),Z459,Z459⟩,⟨Z1195,(R Z5099 u84 84),Z1195,Z1195⟩,⟨(R Z2053 u36 36),Z5780,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7059,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z574,Z4744,Z574,Z574⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5233,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2242,Z6057,Z2242,Z2242⟩,⟨(R u63 Z3230 63),Z7287,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7717,(R u1 Z42 1)⟩,⟨Z797,Z4896,Z797,Z797⟩,⟨(R u100 Z1740 100),Z5404,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2503,Z6529,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z987 28),Z5024,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,Z5568,Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6875,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z484,Z4291,Z484,Z484⟩,⟨(R u57 Z1244 57),(R Z5148 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2075 100),Z5811,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2964 121),Z7104,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4764 u84 84),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R Z1469 u21 21) u61 61),Z5278,(R (R Z1469 u21 21) u61 61),(R (R Z1469 u21 21) u61 61)⟩,⟨Z2274,Z6148,Z2274,Z2274⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3692,Z7791,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 (R u65 Z849 65) 85),Z4922,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1765,Z5428,Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6656,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3876,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1087,Z5052,Z1087,Z1087⟩,⟨Z1971,Z5719,Z1971,Z1971⟩,⟨Z2858,Z6921,Z2858,Z2858⟩⟩,⟨⟨Z523,Z4362,Z523,Z523⟩,⟨(R u28 Z1291 28),(R Z5175 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2159 u46 46),Z5860,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7187,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z663,Z4790,Z663,Z663⟩,⟨(R u62 Z1519 62),Z5305,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u45 Z2310 45),Z6240,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,Z7823,(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,Z4946,Z909,Z909⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5474,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),Z4014,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5078 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,Z6985,Z2914,Z2914⟩⟩,⟨⟨Z551,Z4603,Z551,Z551⟩,⟨Z1352,Z5199,Z1352,Z1352⟩,⟨Z2204,Z5988,Z2204,Z2204⟩,⟨(R u116 Z3105 116),Z7247,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4822,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5333,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6324,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,⟨Z3451,Z7482,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7496,(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4853,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5338,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2432,Z6348,Z2432,Z2432⟩⟩,⟨⟨Z269,Z3760,Z7831,Z269⟩,⟨(R Z914 u84 84),Z4952,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5479,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2646 116),Z6757,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5084 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2923 116),Z7021,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u28 Z556 28),Z4666,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1384,Z5205,Z1384,Z1384⟩,⟨Z2222,Z6016,Z2222,Z2222⟩,⟨(R u62 Z3190 62),Z7264,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7623,(R u65 Z31 65)⟩,⟨Z762,Z4883,Z762,Z762⟩,⟨(R u65 Z1700 65),Z5384,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6440,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z967 u84 84),Z5005,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u45 Z1888 45),Z5537,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6835,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z470,(R Z4171 u84 84),Z470,Z470⟩,⟨Z1212,(R Z5110 u84 84),Z1212,Z1212⟩,⟨Z2059,Z5796,Z2059,Z2059⟩,⟨(R u121 Z2953 121),Z7075,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z583,Z4749,Z583,Z583⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5263,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2249,Z6080,Z2249,Z2249⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7302,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7729,(R u65 Z64 65)⟩,⟨(R Z808 u96 96),(R Z4905 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1749 100),Z5410,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),Z6584,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1056 85),Z5037,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5578,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,Z6892,Z2826,Z2826⟩⟩,⟨⟨Z489,Z4299,Z489,Z489⟩,⟨(R u121 Z1268 121),(R Z5154 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5840,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7142,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,Z4773,Z631,Z631⟩,⟨(R u85 Z1487 85),Z5283,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u100 Z2279 100),Z6184,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3351,Z7391,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,Z7802,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z4931,Z864,Z864⟩,⟨Z1791,Z5458,Z1791,Z1791⟩,⟨(R Z2585 u54 54),Z6688,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u85 Z1103 85),(R Z5062 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1976,Z5735,Z1976,Z1976⟩,⟨(R Z2875 u127 127),Z6927,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z535,Z4535,Z535,Z535⟩,⟨Z1322,(R Z5181 u84 84),Z1322,Z1322⟩,⟨Z2177,Z5910,Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z7199,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z679,Z4796,Z679,Z679⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5317,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6268,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3390,Z7463,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7535,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4861,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5368,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6368,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨Z288,Z3775,Z7845,Z288⟩,⟨Z919,Z4960,Z919,Z919⟩,⟨(R u100 Z1859 100),Z5491,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2693 116),Z6784,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4099,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5091 u84 84),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2022 71),Z5771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2936 57),Z7031,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z561,Z4699,Z561,Z561⟩,⟨(R Z1390 u92 92),Z5213,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨(R u126 Z3198 126),Z7272,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7697,Z35⟩,⟨(R u32 Z774 32),Z4887,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1706,Z5388,Z1706,Z1706⟩,⟨Z2495,Z6512,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z973,Z5015,Z973,Z973⟩,⟨Z1909,Z5545,Z1909,Z1909⟩,⟨Z2766,Z6852,Z2766,Z2766⟩⟩,⟨⟨Z477,Z4235,Z477,Z477⟩,⟨(R Z1231 u84 84),(R Z5138 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2068 100),Z5802,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2957 121),Z7081,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z594,(R Z4754 u84 84),Z594,Z594⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5268,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2258,Z6104,Z2258,Z2258⟩,⟨(R (R Z3315 u96 96) u127 127),Z7346,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7778,(R u65 Z68 65)⟩,⟨(R u1 Z814 1),(R Z4912 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),Z5420,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),Z6600,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 Z1067 85),Z5042,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1954,Z5584,Z1954,Z1954⟩,⟨(R u63 Z2839 63),Z6906,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,Z4330,Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5160 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z7163,Z3018,Z3018⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4778,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u62 Z1507 62),Z5295,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2283 100),Z6208,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3357,Z7419,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3718,Z7811,(R Z163 u36 36)⟩,⟨Z882,Z4935,Z882,Z882⟩,⟨(R u100 Z1796 100),Z5462,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2602 116),Z6723,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3885,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R Z5067 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z6935,Z2888,Z2888⟩⟩,⟨⟨Z543,Z4567,Z543,Z543⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5187 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2186,Z5956,Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z7224,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,Z4803,Z689,Z689⟩,⟨(R u63 Z1566 63),Z5322,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2390 126),Z6281,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7584,(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4865,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5373,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6400,Z2454,Z2454⟩⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨Z940,Z4964,Z940,Z940⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5496,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6795,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z452,(R Z4126 u84 84),Z452,Z452⟩,⟨Z1182,(R Z5096 u84 84),Z1182,Z1182⟩,⟨Z2038,Z5776,Z2038,Z2038⟩,⟨(R u57 Z2945 57),Z7044,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4722,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5218,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2239,Z6048,Z2239,Z2239⟩,⟨(R u126 Z3205 126),Z7283,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7713,(R u1 Z39 1)⟩,⟨Z788,Z4892,Z788,Z788⟩,⟨(R Z1734 u36 36),Z5400,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2500,Z6520,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z981 28),Z5019,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5554,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u126 Z2807 126),Z6866,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z481,Z4286,Z481,Z481⟩,⟨Z1235,(R Z5144 u84 84),Z1235,Z1235⟩,⟨Z2072,Z5807,Z2072,Z2072⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4761 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1418 28),Z5273,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2271,Z6128,Z2271,Z2271⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z7787,Z87⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z4918 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1757,Z5425,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6636,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3873,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5047,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨Z2852,Z6912,Z2852,Z2852⟩⟩,⟨⟨Z518,Z4351,Z518,Z518⟩,⟨Z1288,(R Z5172 u84 84),Z1288,Z1288⟩,⟨Z2138,Z5854,Z2138,Z2138⟩,⟨(R u57 Z3022 57),Z7179,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,Z4782,Z653,Z653⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5301,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2287,Z6224,Z2287,Z2287⟩,⟨Z3376,Z7440,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3735,Z7818,(R u100 Z185 100)⟩,⟨Z899,Z4942,Z899,Z899⟩,⟨Z1808,Z5469,Z1808,Z1808⟩,⟨Z2626,Z6731,Z2626,Z2626⟩⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5073 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2910 116),Z6941,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z547,Z4582,Z547,Z547⟩,⟨(R u28 Z1346 28),Z5194,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2194,Z5972,Z2194,Z2194⟩,⟨(R (R Z3092 u52 52) u64 64),Z7243,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4810,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5329,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2396 u109 109),Z6300,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3443,Z7478,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,Z7601,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4871,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6424,Z2472,Z2472⟩⟩,⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z958,Z4974,Z958,Z958⟩,⟨(R u45 Z1876 45),Z5501,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6813,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z460,(R Z4154 u84 84),Z460,Z460⟩,⟨(R u32 Z1196 32),(R Z5100 u84 84),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2054,Z5781,Z2054,Z2054⟩,⟨(R u121 Z2949 121),Z7068,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z576,Z4745,Z576,Z576⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5258,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2243,Z6060,Z2243,Z2243⟩,⟨(R u63 Z3231 63),Z7289,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7719,(R u1 Z44 1)⟩,⟨Z799,Z4898,Z799,Z799⟩,⟨(R u100 Z1741 100),Z5405,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2504,Z6532,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1050 85),Z5025,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨(R u126 Z2815 126),Z6878,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z485,Z4294,Z485,Z485⟩,⟨(R u57 Z1245 57),(R Z5150 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,Z5812,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7119,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4765 u84 84),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1470 u61 61),Z5279,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2275,Z6168,Z2275,Z2275⟩,⟨Z3328,Z7379,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,Z7793,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z4923,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,Z5429,Z1779,Z1779⟩,⟨Z2556,Z6661,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z343 7),Z3877,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1098 u21 21) u54 54),Z5054,(R (R Z1098 u21 21) u54 54),(R (R Z1098 u21 21) u54 54)⟩,⟨Z1972,Z5721,Z1972,Z1972⟩,⟨Z2863,Z6923,Z2863,Z2863⟩⟩,⟨⟨Z525,Z4383,Z525,Z525⟩,⟨(R u28 Z1299 28),(R Z5176 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2161 u46 46),Z5864,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3032 57),Z7193,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4792,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),Z5307,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u45 Z2313 45),Z6244,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,Z4947,Z910,Z910⟩,⟨(R u100 Z1848 100),Z5475,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2634 u52 52),Z6745,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5079 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5755,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2916 116),Z6988,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u28 Z552 28),Z4610,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2207,Z5996,Z2207,Z2207⟩,⟨(R u116 Z3114 116),Z7257,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4824,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5334,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2407 63),Z6328,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3452,Z7483,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7497,(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4856,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5364,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2434,Z6352,Z2434,Z2434⟩⟩,⟨⟨Z270,Z3761,Z7836,Z270⟩,⟨Z915,Z4955,Z915,Z915⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5488,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2648 116),Z6760,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4082,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5085 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2928,Z7027,Z2928,Z2928⟩⟩,⟨⟨Z557,Z4675,Z557,Z557⟩,⟨Z1385,Z5206,Z1385,Z1385⟩,⟨Z2226,Z6020,Z2226,Z2226⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7265,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7627,(R u65 Z32 65)⟩,⟨(R u32 Z770 32),Z4884,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1701 65),Z5385,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6448,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨Z1898,Z5538,Z1898,Z1898⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6836,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z472,(R Z4174 u84 84),Z472,Z472⟩,⟨Z1224,(R Z5111 u84 84),Z1224,Z1224⟩,⟨(R u100 Z2061 100),Z5798,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2954 121),Z7077,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z585,(R Z4751 u84 84),Z585,Z585⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5264,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2252,Z6084,Z2252,Z2252⟩,⟨(R u126 Z3301 126),Z7304,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7731,(R u65 Z65 65)⟩,⟨(R Z809 u96 96),(R Z4906 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1750 100),Z5412,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2512 57),Z6585,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1058 85),Z5038,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5579,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2827 63),Z6898,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z490,Z4301,Z490,Z490⟩,⟨(R u121 Z1270 121),(R Z5155 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z5841,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7149,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z637,Z4774,Z637,Z637⟩,⟨(R u85 Z1490 85),Z5292,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,Z7804,(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z4932,Z875,Z875⟩,⟨(R u100 Z1792 100),Z5459,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6705,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z3882,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u85 Z1105 85),(R Z5063 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R Z2876 u127 127),Z6928,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z538,Z4554,Z538,Z538⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5183 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2180,Z5926,Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7201,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4797,Z680,Z680⟩,⟨(R u32 Z1558 32),Z5318,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6272,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3415,Z7464,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7536,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4862,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5369,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6376,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨Z289,Z3776,Z7847,Z289⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5492,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2694 116),Z6789,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4103,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5092 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7033,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4702,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1391 u92 92),Z5215,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,Z6037,Z2236,Z2236⟩,⟨(R u126 Z3200 126),Z7273,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7701,(R u1 Z36 1)⟩,⟨(R u32 Z777 32),Z4889,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨Z2497,Z6513,Z2497,Z2497⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z975 28),Z5016,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1918 u109 109),Z5546,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 Z2800 126),Z6855,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z478,Z4254,Z478,Z478⟩,⟨(R Z1232 u96 96),(R Z5139 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2069 100),Z5803,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2958 121),Z7086,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4757 u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5270,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2261,Z6108,Z2261,Z2261⟩,⟨Z3317,Z7348,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7779,(R u65 Z69 65)⟩,⟨(R u1 Z825 1),(R Z4914 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1754 100),Z5421,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z6604,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3863,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5043,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨(R u63 Z2840 63),Z6909,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u121 Z1277 121),(R Z5161 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z5847,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7164,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4779,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u62 Z1509 62),Z5296,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2284,Z6212,Z2284,Z2284⟩,⟨Z3372,Z7420,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,Z7812,(R Z164 u36 36)⟩,⟨Z885,Z4937,Z885,Z885⟩,⟨(R u100 Z1797 100),Z5466,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2611,Z6725,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,(R Z5068 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6937,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z544,Z4571,Z544,Z544⟩,⟨Z1341,(R Z5188 u84 84),Z1341,Z1341⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨(R Z3069 u127 127),Z7226,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z691,Z4807,Z691,Z691⟩,⟨(R u63 Z1569 63),Z5323,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),Z6284,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7585,(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z4866,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5375,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6408,Z2459,Z2459⟩⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z941,Z4969,Z941,Z941⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5497,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6801,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z453,(R Z4130 u84 84),Z453,Z453⟩,⟨(R u32 Z1187 32),(R Z5097 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2044,Z5777,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7049,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4733 u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1397 28),Z5219,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2240,Z6049,Z2240,Z2240⟩,⟨(R u126 Z3207 126),Z7284,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7714,(R u1 Z40 1)⟩,⟨Z791,Z4894,Z791,Z791⟩,⟨(R Z1735 u36 36),Z5401,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2501,Z6521,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z982,Z5022,Z982,Z982⟩,⟨(R (R Z1923 u69 69) u109 109),Z5555,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u126 Z2809 126),Z6869,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z482,Z4287,Z482,Z482⟩,⟨(R u57 Z1239 57),(R Z5145 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2073 100),Z5808,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2962 121),Z7092,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4762 u84 84),Z599,Z599⟩,⟨Z1447,Z5274,Z1447,Z1447⟩,⟨Z2272,Z6136,Z2272,Z2272⟩,⟨Z3322,Z7370,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7788,Z88⟩,⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5426,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6644,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3874,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5048,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨Z2854,Z6917,Z2854,Z2854⟩⟩,⟨⟨Z519,Z4357,Z519,Z519⟩,⟨(R u28 Z1289 28),(R Z5173 u84 84),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7183,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z654,Z4784,Z654,Z654⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5303,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u100 Z2288 100),Z6232,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3378,Z7441,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3737,Z7819,(R Z188 u84 84)⟩,⟨Z907,Z4943,Z907,Z907⟩,⟨Z1817,Z5470,Z1817,Z1817⟩,⟨Z2629,Z6733,Z2629,Z2629⟩⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5074 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2911 116),Z6945,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z548,Z4594,Z548,Z548⟩,⟨(R u28 Z1347 28),Z5197,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2196,Z5976,Z2196,Z2196⟩,⟨(R u116 Z3102 116),Z7244,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z704 u94 94),Z4811,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5330,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3445,Z7479,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7602,(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z4872,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6428,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z297 u69 69),Z3789,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z961,Z4975,Z961,Z961⟩,⟨Z1877,Z5503,Z1877,Z1877⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6814,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z461,(R Z4162 u84 84),Z461,Z461⟩,⟨(R u32 Z1197 32),(R Z5105 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2055 u36 36),Z5783,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2950 121),Z7069,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z577,Z4746,Z577,Z577⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5259,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2245,Z6065,Z2245,Z2245⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7291,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7723,(R u1 Z45 1)⟩,⟨Z802,Z4899,Z802,Z802⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨Z2505,Z6572,Z2505,Z2505⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1051 85),Z5026,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1931,Z5574,Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z6880,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z486,Z4295,Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7127,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4766 u84 84),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R Z1471 u21 21) u61 61),Z5280,(R (R Z1471 u21 21) u61 61),(R (R Z1471 u21 21) u61 61)⟩,⟨(R u100 Z2276 100),Z6172,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3333,Z7382,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,Z7795,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),Z5454,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,Z6664,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z344 7),Z3878,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1100 u21 21) u54 54),(R Z5057 u84 84),(R (R Z1100 u21 21) u54 54),(R (R Z1100 u21 21) u54 54)⟩,⟨Z1973,Z5722,Z1973,Z1973⟩,⟨Z2864,Z6924,Z2864,Z2864⟩⟩,⟨⟨Z526,Z4403,Z526,Z526⟩,⟨(R u28 Z1300 28),(R Z5178 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2162 u46 46),Z5866,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3033 57),Z7195,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4793,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z6252,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7826,Z247⟩,⟨(R Z911 u84 84),Z4948,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5476,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2635 u52 52),Z6749,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z402 1),Z4031,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R Z5081 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5756,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2917 116),Z7005,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z553,Z4614,Z553,Z553⟩,⟨Z1359,Z5202,Z1359,Z1359⟩,⟨Z2210,Z6004,Z2210,Z2210⟩,⟨(R Z3120 u92 92),Z7258,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u7 Z713 7),Z4849,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5335,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6332,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,⟨Z3454,Z7485,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40414 ok40414)
